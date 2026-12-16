//! VOLE-in-the-head zero-knowledge proof of knowledge of a witness to a [`Relation`].
//!
//! Pipeline: one GGM tree -> tau all-but-one vector commitments -> VOLE q = v + u*Delta over
//! GF(2^128) -> VOLE consistency check (universal hash) -> QuickSilver-style batched
//! check of degree-<=dmax constraints -> grind Delta -> open all leaves but Delta.
//!
//! A relation is a circuit built from `voleith-gadgets`; see `voleith-relations` for the
//! ones that exist, and `voleith-minikey` and `voleith-pq-recovery` for use cases on top of them.
//!
//! Research prototype: not audited, not constant time.

#[doc(hidden)]
pub mod backends;
#[doc(hidden)]
pub mod crt;
#[doc(hidden)]
pub mod gf;
mod hash;
mod prg;
mod proof;
mod relation;
#[doc(hidden)]
pub mod rows;
mod transcript;
#[doc(hidden)]
pub mod vole;
mod vole_check;

pub use proof::Proof;
use proof::Widths;
pub use relation::Relation;

use backends::*;
use gf::F;
use rand::{Rng, RngExt};
use rayon::prelude::*;
use transcript::Transcript;
use vole::*;
use vole_check::*;

/// Proof parameters. Prover and verifier must use the same ones; they are absorbed into
/// the transcript, so a proof never verifies under other parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    /// Number of committed vectors (small VOLEs); together they cover `128 - w_grind` bits of Delta. Time
    /// against size: the prover expands about `tau * 2^((128 - w_grind)/tau)` leaves, while
    /// the proof grows linearly in `tau`.
    pub tau: usize,
    /// Grinding: the top `w_grind` bits of Delta must be zero.
    /// The prover finds such a Delta with about `2^w_grind` hashes, and the vectors shrink by `w_grind` bits.
    pub w_grind: usize,
    /// Most seeds an opening may reveal. The prover rejects a Delta whose opening needs more.
    /// Lower means smaller proofs and more hashing; at most `128 - w_grind`.
    pub t_open: usize,
    /// Degree budget of the constraints, 2 to 16. The settings use 10, which commits the fewest bits for the hashes;
    /// each doubling costs one bit of soundness (see the README).
    pub dmax: usize,
    /// FAEST v3's CRT construction: vector `i` works modulo its own irreducible and Delta is
    /// the CRT lift of the vectors' challenges. Needs enough irreducibles of the vector
    /// degrees, which `tau = 22` does not have.
    pub crt: bool,
}

impl Params {
    /// Default grinding: 2^8 hashes, as in FAEST-128f. Smaller `tau` grind more, see [`Params::with_tau`].
    pub const W_GRIND: usize = 8;
    /// Most grinding bits. The counter has at most 32 bits (it is hashed as a `u32`), so 2^28 hashes, times the
    /// openings that `t_open` rejects, still find a Delta before it runs out but for a rare restart with fresh
    /// randomness.
    pub const MAX_W_GRIND: usize = 28;
    /// Bits of the grinding counter beyond `w_grind`, see [`Params::ctr_bits`].
    pub const CTR_SLACK: usize = 16;
    /// Fastest of the 128-bit settings: 16 vectors of 2^7-2^8 leaves (FAEST-128f-like).
    pub const FAST: Params = Params { tau: 16, w_grind: Self::W_GRIND, t_open: 95, dmax: 10, crt: true };
    /// Smaller proofs, slower: 11 vectors of 2^10-2^11 leaves (FAEST-128s-like), 12 grinding bits.
    pub const SMALL: Params = Params { tau: 11, w_grind: 12, t_open: 103, dmax: 10, crt: true };
    /// Numbers of vectors with a benchmarked setting, from the fastest prover and
    /// largest proof to the slowest prover and smallest proof. Memory does not depend on it, but time does:
    /// 5 vectors take under a second and 4 several seconds.
    pub const TAUS: [usize; 9] = [22, 16, 11, 10, 8, 7, 6, 5, 4];

    /// The degree-10 setting with `tau` vectors (any `tau` in `4..=120`), with CRT whenever `tau` allows it.
    /// For [`Params::TAUS`], `w_grind` and `t_open` are tuned: each grinding bit halves the vectors and each
    /// seed less in `t_open` saves 16 bytes, and the pair gives the smallest proof whose prover stays within
    /// about 10% of the fastest one for that `tau` (see the README).
    /// Other values of `tau` use the default grinding and never reject an opening.
    pub fn with_tau(tau: usize) -> Option<Params> {
        let (w_grind, t_open) = match tau {
            22 => (8, 90),
            16 => (8, 95),
            11 => (12, 103),
            10 => (13, 104),
            8 => (16, 104),
            7 => (18, 105),
            6 => (20, 103),
            5 => (24, 101),
            4 => (28, 98),
            _ => (Self::W_GRIND, 128 - Self::W_GRIND),
        };
        let p = Params { tau, w_grind, t_open, dmax: 10, crt: false };
        if !p.is_valid() {
            return None;
        }
        Some(Params { crt: Self::crt_supported(tau, w_grind), ..p })
    }

    /// Whether `tau` vectors and `w_grind` grinding bits allow the CRT construction.
    pub fn crt_supported(tau: usize, w_grind: usize) -> bool {
        w_grind <= Self::MAX_W_GRIND && tau >= 4 && tau <= 128 - w_grind && crt::Crt::get(tau, w_grind).is_some()
    }

    fn crt_tables(&self) -> Option<std::sync::Arc<crt::Crt>> {
        if self.crt { crt::Crt::get(self.tau, self.w_grind) } else { None }
    }

    /// Whether the parameters are supported: `w_grind <= 28`, `4 <= tau <= 128 - w_grind`,
    /// `t_open <= 128 - w_grind`, `2 <= dmax <= 16`, and `crt` only
    /// where [`Params::crt_supported`]. All give a 128-bit Delta.
    /// A `t_open` far below the typical opening makes proving slow.
    pub fn is_valid(&self) -> bool {
        self.w_grind <= Self::MAX_W_GRIND
            && self.tau >= 4
            && self.tau <= 128 - self.w_grind
            && self.t_open <= 128 - self.w_grind
            && self.dmax >= 2
            && self.dmax <= DMAX
            && (!self.crt || Self::crt_supported(self.tau, self.w_grind))
    }

    /// Number of leaves of the largest vector, as a power of two.
    pub fn max_tree_depth(&self) -> usize {
        (128 - self.w_grind).div_ceil(self.tau)
    }

    /// Bits of the grinding counter in the proof: `w_grind + 16`, at most 32. A counter passes with
    /// probability 2^-w_grind times the share of openings within `t_open` (at least 2^-6.4 in the tuned
    /// settings), so all of them fail with probability below e^-140 up to `w_grind = 24` and about e^-10 at
    /// 28. The prover then starts over with fresh randomness.
    pub fn ctr_bits(&self) -> usize {
        (self.w_grind + Self::CTR_SLACK).min(32)
    }

    /// Bits of Delta that the vectors cover: the low `128 - w_grind`; the top `w_grind` are the grinding bits.
    fn delta_bits(&self) -> usize {
        128 - self.w_grind
    }

    /// The covered bits of a challenge: Delta without its grinding bits.
    fn delta_low(&self, delta: u128) -> u128 {
        if self.delta_bits() >= 128 { delta } else { delta & ((1 << self.delta_bits()) - 1) }
    }

    /// The vector commitment: the covered bits of Delta split over `tau` vectors.
    fn bavc(&self) -> Bavc {
        Bavc::new(self.tau, 128 - self.w_grind)
    }
}

/// Where everything sits in the VOLE rows.
#[doc(hidden)]
pub struct Layout {
    /// Committed witness bits; rows `w0..w0 + l`.
    pub l: usize,
    /// The first witness row: 128 with CRT and dedicated labels (after them), otherwise 0.
    pub w0: usize,
    /// Without CRT: `l` rounded up to a multiple of 128, the first mask row.
    pub m0: usize,
    /// Without CRT: the end of the bit-by-bit masks, where the VOLE check's own mask starts.
    pub l1: usize,
    /// With CRT: the first of the 128 rows whose random bits are the free-XOR labels of the mask gates:
    /// 128 dedicated rows before the witness, or witness rows (see [`Relation::witness_labels`]).
    pub lab: usize,
    /// Rows that every vector is corrected to agree on; the corrections are this long.
    pub nc: usize,
    /// With CRT: the first mask block; mask `m` takes rows `mb + m d0 ..`.
    pub mb: usize,
    /// With CRT: rows per mask block.
    pub d0: usize,
    /// All rows, and the same in 64-bit words.
    pub len: usize,
    pub nw: usize,
    pub n_constraints: usize,
}

/// Evaluates the circuit in the clear: the committed bits, the number of constraints and
/// whether every constraint holds.
#[doc(hidden)]
pub fn witness<R: Relation>(p: &Params, rel: &R, witness: Option<&R::Witness>) -> (Vec<bool>, usize, bool) {
    let v = backends::values(rel, p.dmax, witness);
    (v.w, v.n_constraints, v.ok)
}

#[doc(hidden)]
pub fn layout<R: Relation>(p: &Params, rel: &R) -> Layout {
    let c = Circuit::get(rel, p.dmax, false);
    layout_from(p, rel, c.n_bits, c.n_constraints)
}

impl Layout {
    /// The dedicated label rows; empty when the labels are witness rows.
    fn own_labels(&self) -> std::ops::Range<usize> {
        if self.w0 == 0 { 0..0 } else { self.lab..self.lab + 128 }
    }
}

fn layout_from<R: Relation>(p: &Params, rel: &R, l: usize, n_constraints: usize) -> Layout {
    assert!(p.dmax >= 2 && p.dmax <= DMAX);
    let m0 = l.div_ceil(128) * 128;
    let l1 = m0 + (p.dmax - 1) * 128;
    match p.crt_tables() {
        // Labels, witness, then dmax - 1 + 4 uncorrected mask blocks of d0 rows. Nothing is padded.
        // The labels are the 128 witness rows from the 128-row chunk in the middle, if the relation allows it.
        Some(c) => {
            let mid = l / 2 / 128 * 128;
            let (w0, lab) = if rel.witness_labels() && mid + 128 <= l { (0, mid) } else { (128, 0) };
            let d0 = c.d0();
            let (nc, mb) = (w0 + l, w0 + l);
            let len = mb + (p.dmax + 3) * d0;
            Layout { l, w0, m0, l1, lab, nc, mb, d0, len, nw: len.div_ceil(64), n_constraints }
        }
        // Witness, dmax - 1 masks of 128 rows, the 144 rows of the VOLE check; all corrected.
        None => {
            let len = l1 + VOLE_CHECK_BITS;
            Layout { l, w0: 0, m0, l1, lab: 0, nc: len, mb: 0, d0: 0, len, nw: len.div_ceil(64), n_constraints }
        }
    }
}

/// Clears the bits of `words` from `nbits` on, so that every VOLE string is exactly as long as its encoding.
fn clear_tail(words: &mut [u64], nbits: usize) {
    for (i, w) in words.iter_mut().enumerate() {
        if 64 * i >= nbits {
            *w = 0;
        } else if 64 * (i + 1) > nbits {
            *w &= (1u64 << (nbits % 64)) - 1;
        }
    }
}

fn hash_vtilde(vt: &[u128]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    for v in vt {
        h.update(&v.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

fn bit(words: &[u64], j: usize) -> bool {
    (words[j / 64] >> (j % 64)) & 1 == 1
}

fn mask_elem(rows: &[u128], at: usize) -> F {
    let mut acc = F::ZERO;
    for b in 0..128 {
        acc += F(rows[at + b]) * F(1u128 << b);
    }
    acc
}

/// The free-XOR label columns: rows `lab..lab + 128` of each `Delta'` column.
fn label_cols(cols: &[Vec<u64>], lay: &Layout, n: usize) -> Vec<u128> {
    let w = lay.lab / 64;
    cols[..n].iter().map(|c| c[w] as u128 | (c[w + 1] as u128) << 64).collect()
}

/// The Delta challenge for grinding counter `ctr`: one short keyed hash, since grinding computes many
/// (see [`hash::delta_challenges`]).
fn delta_challenge(key: &[u8; 32], ctr: u32) -> u128 {
    u128::from_le_bytes(blake3::keyed_hash(key, &ctr.to_le_bytes()).as_bytes()[..16].try_into().unwrap())
}

/// Whether the top `w_grind` bits of `delta` are zero.
fn ground(p: &Params, delta: u128) -> bool {
    p.w_grind == 0 || delta >> (128 - p.w_grind) == 0
}

/// The VOLE rows from the columns. With CRT, rows below `lay.nc` (one bit per Delta' bit) become their field elements.
fn vole_rows(p: &Params, cols: &[Vec<u64>], lay: &Layout) -> Vec<u128> {
    let crt = p.crt_tables();
    rows::columns_to_rows(cols, 64 * lay.nw, crt.as_ref().map(|c| (c.lift_map(), lay.nc)))
}

/// Pads the VOLE columns with `w_grind` zero columns: the bits of Delta that grinding fixes to zero.
fn pad_columns(cols: &mut Vec<Vec<u64>>, nw: usize) {
    cols.resize(128, vec![0u64; nw]);
}

/// The hidden leaf of each vector: consecutive bit fields of Delta.
fn deltas(bavc: &Bavc, delta: u128) -> Vec<usize> {
    let mut off = 0;
    (0..bavc.tau())
        .map(|i| {
            let k = bavc.depth(i);
            let x = ((delta >> off) as usize) & ((1 << k) - 1);
            off += k;
            x
        })
        .collect()
}

/// Independent random coefficients for the constraints. Powers of one challenge would let a false
/// constraint pass with probability n / 2^128; a random linear combination keeps it at 2^-128.
fn quicksilver_coeffs(tr: &mut Transcript, n: usize) -> Vec<F> {
    coeffs(tr.challenge_stream(b"quicksilver"), n)
}

/// The prover's VOLE, its masks and its consistency check, all before the witness enters.
struct Vole {
    corrections: Vec<Vec<u64>>,
    cmult: Vec<Vec<u64>>,
    /// The random bits of the VOLE, and its rows.
    u: Vec<u64>,
    rows: Vec<u128>,
    /// The field masks and their tags.
    ustar: Vec<F>,
    vstar: Vec<F>,
    u_tilde: Vec<u128>,
    h_v: [u8; 32],
}

/// Steps 1 and 2 of the prover; `tops` are random top bits for the masks with CRT.
fn commit_vole(p: &Params, lay: &Layout, root: &[u8; 16], iv: &Iv, tops: &[u128], tr: &mut Transcript) -> Vole {
    let bavc = p.bavc();
    // 1. One GGM tree, walked once: leaf commitments and small VOLEs.
    let (h_com, sums) = bavc.sums(&bavc.top(Some(*root), iv, None), iv, lay.nw, None, &[]);
    let (us, mut cols): (Vec<Vec<u64>>, Vec<Vec<u64>>) = {
        let (us, cols): (Vec<_>, Vec<_>) = sums.into_iter().map(|s| (s.u, s.cols)).unzip();
        (us, cols.into_iter().flatten().collect())
    };
    let mut u = us[0].clone();
    clear_tail(&mut u, lay.nc);
    let corrections: Vec<Vec<u64>> = us[1..]
        .iter()
        .map(|t| {
            let mut c: Vec<u64> = t.iter().zip(&u).map(|(a, b)| a ^ b).collect();
            clear_tail(&mut c, lay.nc);
            c
        })
        .collect();
    pad_columns(&mut cols, lay.nw);
    // The rows that all vectors agree on become field elements; with CRT, the mask rows after them stay as they are.
    let rows = vole_rows(p, &cols, lay);
    let nm = p.dmax - 1;

    // Field masks: dmax - 1 for QuickSilver, then four for the VOLE check with CRT.
    let (ustar, vstar, cmult): (Vec<F>, Vec<F>, Vec<Vec<u64>>) = match p.crt_tables() {
        Some(c) => {
            // Mask m: residues from each vector's own bits in block m, plus w_grind random top bits.
            let nmask = nm + 4;
            let ubar: Vec<u128> = (0..nmask)
                .map(|m| {
                    let at = lay.mb + m * lay.d0;
                    let (mut ulow, mut s) = (0u128, 0);
                    for (t, &d) in us.iter().zip(&c.degs) {
                        for b in 0..d {
                            ulow |= (bit(t, at + b) as u128) << (s + b);
                        }
                        s += d;
                    }
                    c.mask(ulow, tops[m] & ((1 << p.w_grind) - 1))
                })
                .collect();
            // AND gates: each label pair hashes to one share and one correction bit per mask.
            let lab_u = chunks(&u, lay.lab, lay.lab + 128)[0];
            let labels = c.labels(&label_cols(&cols, lay, c.n_delta));
            let gates: Vec<(u32, u128)> = (0..).zip(labels).flat_map(|(e, l)| [(e, l), (e, l ^ lab_u)]).collect();
            let mut h = vec![0u32; gates.len()];
            hash::mask_hashes(iv, &gates, &mut h);
            let h: Vec<(u32, u32)> = h.chunks(2).map(|h| (h[0], h[1])).collect();
            let words = c.nmult().div_ceil(64);
            let (mut vbar, mut cm) = (vec![], vec![]);
            for (m, &um) in ubar.iter().enumerate() {
                let (mut gv, mut cr) = (vec![0u64; words], vec![0u64; words]);
                for (e, &(h0, h1)) in h.iter().enumerate() {
                    let v = (h0 >> m) & 1;
                    gv[e / 64] |= (v as u64) << (e % 64);
                    cr[e / 64] |= ((v ^ (h1 >> m) & 1 ^ c.left(e, um) as u32) as u64) << (e % 64);
                }
                let at = lay.mb + m * lay.d0;
                vbar.push(F(c.combine(c.tree_shares(&rows[at..at + lay.d0]), &gv)));
                cm.push(cr);
            }
            (ubar.into_iter().map(F).collect(), vbar, cm)
        }
        None => (
            (0..nm).map(|m| F(chunks(&u, lay.m0 + 128 * m, lay.m0 + 128 * (m + 1))[0])).collect(),
            (0..nm).map(|m| mask_elem(&rows, lay.m0 + 128 * m)).collect(),
            vec![],
        ),
    };

    tr.absorb(&h_com);
    tr.absorb_words(&corrections.iter().chain(&cmult).flatten().copied().collect::<Vec<_>>());

    // 2. VOLE consistency check.
    let (u_tilde, h_v) = if p.crt {
        // Over the field: the committed bits, the dedicated labels and the QuickSilver masks, hidden by four more masks.
        let key = KosKey::new(&tr.challenge(b"vole-hash", 9));
        let (bits, labs) = (lay.w0..lay.w0 + lay.l, lay.own_labels());
        let (us, vs): (Vec<u128>, Vec<u128>) = ustar[..nm].iter().zip(&vstar[..nm]).map(|(a, b)| (a.0, b.0)).unzip();
        let ut = kos_hash(
            &key,
            &[Part::Bits(&u, bits.clone()), Part::Bits(&u, labs.clone()), Part::Elems(&us)],
            std::array::from_fn(|m| ustar[nm + m]),
        );
        let vt = kos_hash(
            &key,
            &[Part::Elems(&rows[bits]), Part::Elems(&rows[labs]), Part::Elems(&vs)],
            std::array::from_fn(|m| vstar[nm + m]),
        );
        (ut.iter().map(|x| x.0).collect::<Vec<_>>(), hash_vtilde(&vt.map(|x| x.0)))
    } else {
        // Over GF(2), column by column.
        let key = VoleHashKey::new(&tr.challenge(b"vole-hash", 6));
        let mut h = vole_hashes(&cols.iter().chain([&u]).map(|c| &c[..]).collect::<Vec<_>>(), lay, &key);
        let uh = h.pop().unwrap();
        (uh.to_vec(), hash_vtilde(h.as_flattened()))
    };

    Vole { corrections, cmult, u, rows, ustar, vstar, u_tilde, h_v }
}

/// Proves in zero knowledge that the prover knows `witness` satisfying `rel`, bound to `msg`.
///
/// Panics if `p` or `rel` is not valid, or if `witness` does not satisfy `rel`.
pub fn prove<R: Relation>(p: &Params, rel: &R, witness: &R::Witness, msg: &[u8; 32]) -> Proof {
    assert!(p.is_valid(), "unsupported parameters {p:?}");
    assert!(rel.is_valid(), "unsupported relation instance");
    let (circuit, built) = Circuit::get_with(rel, p.dmax, Some(witness), true);
    prove_with(p, rel, &circuit, msg, 0, || {
        let (w, ok) = built.unwrap_or_else(|| {
            let v = backends::values(rel, p.dmax, Some(witness));
            (v.w, v.ok)
        });
        assert!(ok, "the witness does not satisfy the relation");
        w
    })
}

/// Runs the prover on an arbitrary assignment of the committed bits, satisfying or not.
/// For soundness tests only: the verifier must reject anything it produces from a bad
/// assignment.
#[doc(hidden)]
pub fn prove_with_witness<R: Relation>(p: &Params, rel: &R, msg: &[u8; 32], w: Vec<bool>) -> Proof {
    let circuit = Circuit::get(rel, p.dmax, true);
    assert_eq!(w.len(), circuit.n_bits, "one value per committed bit");
    prove_with(p, rel, &circuit, msg, 0, || w)
}

/// The prover, given the pass that gives the committed bits: it runs on this thread while the pool builds
/// the VOLE, which does not need them. `restarts` counts the earlier attempts whose grinding failed.
fn prove_with<R: Relation>(
    p: &Params,
    rel: &R,
    circuit: &Circuit,
    msg: &[u8; 32],
    restarts: u32,
    w: impl FnOnce() -> Vec<bool>,
) -> Proof {
    let lay = layout_from(p, rel, circuit.n_bits, circuit.n_constraints);
    let bavc = p.bavc();
    let mut rng = rand::rng();
    let mut iv_pre = [0u8; 16];
    rng.fill_bytes(&mut iv_pre);
    let mut root = [0u8; 16];
    rng.fill_bytes(&mut root);
    let mut tr = Transcript::new(p, rel, msg, &iv_pre);
    let iv = tr.iv();

    // 1-2. Everything before the witness correction, on the pool, while this thread runs the witness pass.
    // The masks' random top bits are drawn here, as the generator stays on this thread.
    let tops: Vec<u128> = (0..p.dmax + 3).map(|_| rng.random()).collect();
    let mut vole = None;
    let w = rayon::in_place_scope(|s| {
        s.spawn(|_| vole = Some(commit_vole(p, &lay, &root, &iv, &tops, &mut tr)));
        w()
    });
    let Vole { corrections, cmult, u, rows, ustar, vstar, u_tilde, h_v } = vole.expect("the VOLE");
    let nm = p.dmax - 1;

    // 3. Witness correction, a word at a time (the witness rows start at a word).
    debug_assert!(lay.w0.is_multiple_of(64));
    let mut d: Vec<u64> = w
        .chunks(64)
        .zip(&u[lay.w0 / 64..])
        .map(|(c, u)| c.iter().rev().fold(0, |a, &b| a << 1 | b as u64) ^ u)
        .collect();
    clear_tail(&mut d, lay.l);
    for x in &u_tilde {
        tr.absorb(&x.to_le_bytes());
    }
    tr.absorb(&h_v);
    tr.absorb_words(&d);
    let r = quicksilver_coeffs(&mut tr, circuit.n_constraints);

    // 4. Constraint check.
    let acc = circuit.prove(rel, &w, &rows[lay.w0..lay.w0 + lay.l], &r);
    drop(rows);
    let a_tilde: Vec<F> = (0..p.dmax)
        .map(|m| {
            let mut x = acc[m];
            if m < nm {
                x += vstar[m];
            }
            if m >= 1 {
                x += ustar[m - 1];
            }
            x
        })
        .collect();
    for a in &a_tilde {
        tr.absorb(&a.0.to_le_bytes());
    }
    // Grind until Delta has w_grind zero top bits and an opening of at most t_open seeds.
    // The hashes are computed 64 at a time, and the first hit in counter order wins, as in a serial loop.
    // The first 2^10 counters run on this thread, as a few hundred hashes are not worth waking the others;
    // then batches go to the pool, each twice the last, up to 2^16 counters, so that little work is wasted.
    // The counters end at 2^ctr_bits (at least 2^16, a multiple of every batch).
    const RUN: u64 = 64;
    let end = 1u64 << p.ctr_bits();
    let key = tr.delta_key();
    let hit = |lo: u64| {
        let mut d = [0u128; RUN as usize];
        hash::delta_challenges(&key, lo as u32, &mut d);
        (lo..)
            .zip(d)
            .find(|&(_, d)| ground(p, d) && bavc.open_size(&deltas(&bavc, d)) <= p.t_open)
            .map(|(c, d)| (c as u32, d))
    };
    let mut found = (0..1 << 10).step_by(RUN as usize).find_map(hit);
    let (mut lo, mut batch) = (1u64 << 10, 1u64 << 10);
    while found.is_none() && lo < end {
        found = (0..batch / RUN).into_par_iter().map(|r| lo + r * RUN).filter_map(hit).find_first(|_| true);
        lo += batch;
        batch = (2 * batch).min(1 << 16).min(end - lo);
    }
    // If all counters fail (rare, and only near the largest `w_grind`), start over with fresh randomness;
    // repeated failures mean that `t_open` is out of reach. The boxed pass keeps the recursion at one instance.
    let Some((ctr, delta)) = found else {
        assert!(restarts < 8, "grinding keeps exhausting the counter: t_open {} is too small", p.t_open);
        let w: Box<dyn FnOnce() -> Vec<bool>> = Box::new(move || w);
        return prove_with(p, rel, circuit, msg, restarts + 1, w);
    };

    // 5. Open all leaves but Delta_i.
    let ds = deltas(&bavc, delta);
    let (nodes, hidden) = bavc.open(&root, &iv, &ds);
    let hidden_coms = hidden.iter().enumerate().map(|(i, s)| leaf_com(&iv, i, ds[i], s)).collect();
    let a_tilde = a_tilde[1..].to_vec();
    let nbits = Widths::new(p, &lay);
    // The proof keeps the covered bits of Delta: the grinding bits are zero, and the verifier recomputes the rest.
    let delta = p.delta_low(delta);
    Proof { iv_pre, corrections, cmult, u_tilde, d, a_tilde, delta, ctr, nodes, hidden_coms, nbits }
}

/// Verifies a proof for the relation `rel`, bound to `msg`, under the parameters `p`.
pub fn verify<R: Relation>(p: &Params, rel: &R, msg: &[u8; 32], pf: &Proof) -> bool {
    if !p.is_valid() || !rel.is_valid() {
        return false;
    }
    let circuit = Circuit::get(rel, p.dmax, true);
    let lay = layout_from(p, rel, circuit.n_bits, circuit.n_constraints);
    let bavc = p.bavc();
    if pf.corrections.len() != p.tau - 1
        || pf.a_tilde.len() != p.dmax - 1
        || pf.hidden_coms.len() != p.tau
        || pf.u_tilde.len() != if p.crt { 4 } else { 2 }
        || (!p.crt && pf.u_tilde[1] >> 16 != 0)
        || pf.d.len() != lay.l.div_ceil(64)
        || pf.corrections.iter().any(|c| c.len() != lay.nw)
        || pf.cmult.len() != if p.crt { p.dmax + 3 } else { 0 }
    {
        return false;
    }
    // Delta comes as its covered bits alone (the field lifts them with CRT), and the counter within its bits:
    // a proof has one encoding.
    let dp = pf.delta;
    if p.delta_low(dp) != dp || pf.ctr as u64 >> p.ctr_bits() != 0 {
        return false;
    }
    let ds = deltas(&bavc, dp);

    // Rebuild the tree from exactly the seeds that Delta needs.
    let n_open = bavc.open_size(&ds);
    if n_open > p.t_open || pf.nodes.len() != n_open {
        return false;
    }
    let mut tr = Transcript::new(p, rel, msg, &pf.iv_pre);
    let iv = tr.iv();
    let Some(open) = bavc.opening(&pf.nodes, &ds) else {
        return false;
    };

    // The verifier's side of the VOLE: leaf j of vector i counts for the bits of j ^ Delta_i.
    let (h_com, sums) = bavc.sums(&bavc.top(None, &iv, Some(&open)), &iv, lay.nw, Some(&open), &pf.hidden_coms);
    let mut cols: Vec<Vec<u64>> = Vec::with_capacity(128);
    for (i, s) in sums.into_iter().enumerate() {
        for (b, mut col) in s.cols.into_iter().enumerate() {
            if (ds[i] >> b) & 1 == 1 {
                col.iter_mut().zip(&s.u).for_each(|(c, x)| *c ^= x);
                if i >= 1 {
                    col.iter_mut().zip(&pf.corrections[i - 1]).for_each(|(c, x)| *c ^= x);
                }
            }
            cols.push(col);
        }
    }
    pad_columns(&mut cols, lay.nw);

    tr.absorb(&h_com);
    tr.absorb_words(&pf.corrections.iter().chain(&pf.cmult).flatten().copied().collect::<Vec<_>>());
    let rows = vole_rows(p, &cols, &lay);
    let dl = F(p.crt_tables().map_or(dp, |c| c.lift(dp)));
    let nm = p.dmax - 1;

    // The verifier's side of the field masks.
    let qstar: Vec<F> = match p.crt_tables() {
        Some(c) => {
            if pf.cmult.iter().any(|r| r.len() != c.nmult().div_ceil(64)) {
                return false;
            }
            let gates: Vec<(u32, u128)> = (0..).zip(c.labels(&label_cols(&cols, &lay, c.n_delta))).collect();
            let mut he = vec![0u32; gates.len()];
            hash::mask_hashes(&iv, &gates, &mut he);
            let h: Vec<(u32, bool)> = he.into_iter().enumerate().map(|(e, he)| (he, c.right(e, dp))).collect();
            (0..nm + 4)
                .map(|m| {
                    let mut gq = vec![0u64; c.nmult().div_ceil(64)];
                    for (e, &(he, ge)) in h.iter().enumerate() {
                        let b = (he >> m) as u64 & 1 ^ (ge as u64 & (pf.cmult[m][e / 64] >> (e % 64)) & 1);
                        gq[e / 64] |= b << (e % 64);
                    }
                    let at = lay.mb + m * lay.d0;
                    F(c.combine(c.tree_shares(&rows[at..at + lay.d0]), &gq))
                })
                .collect()
        }
        None => (0..nm).map(|m| mask_elem(&rows, lay.m0 + 128 * m)).collect(),
    };

    // VOLE consistency check: the verifier rebuilds the prover's tags from its keys and u_tilde.
    let h_v = if p.crt {
        let key = KosKey::new(&tr.challenge(b"vole-hash", 9));
        let qs: Vec<u128> = qstar[..nm].iter().map(|q| q.0).collect();
        let x0 = [Part::Elems(&rows[lay.w0..lay.w0 + lay.l]), Part::Elems(&rows[lay.own_labels()]), Part::Elems(&qs)];
        let qt = kos_hash(&key, &x0, std::array::from_fn(|m| qstar[nm + m]));
        hash_vtilde(&std::array::from_fn::<u128, 4, _>(|j| (qt[j] + F(pf.u_tilde[j]) * dl).0))
    } else {
        let key = VoleHashKey::new(&tr.challenge(b"vole-hash", 6));
        // Column by column, shifted by u_tilde where Delta has a 1.
        let mut vt = vole_hashes(&cols.iter().map(|c| &c[..]).collect::<Vec<_>>(), &lay, &key);
        for (gb, h) in vt.iter_mut().enumerate() {
            if (dp >> gb) & 1 == 1 {
                h[0] ^= pf.u_tilde[0];
                h[1] ^= pf.u_tilde[1];
            }
        }
        hash_vtilde(vt.as_flattened())
    };
    for x in &pf.u_tilde {
        tr.absorb(&x.to_le_bytes());
    }
    tr.absorb(&h_v);
    tr.absorb_words(&pf.d);
    let r = quicksilver_coeffs(&mut tr, circuit.n_constraints);
    drop(cols);

    // Constraint check: recompute the coefficient a_0 that makes the identity hold.
    let mut delta_pow = [F::ONE; DMAX + 1];
    for i in 1..=DMAX {
        delta_pow[i] = delta_pow[i - 1] * dl;
    }
    let Some(mut a0) = circuit.verify(rel, &rows[lay.w0..lay.w0 + lay.l], &pf.d, &delta_pow, &r) else {
        return false;
    };
    for (&dp, &qm) in delta_pow.iter().zip(&qstar[..nm]) {
        a0 += dp * qm;
    }
    for (m, a) in pf.a_tilde.iter().enumerate() {
        a0 += *a * delta_pow[m + 1];
    }

    // The transcript must lead back to Delta.
    tr.absorb(&a0.0.to_le_bytes());
    for a in &pf.a_tilde {
        tr.absorb(&a.0.to_le_bytes());
    }
    let c = delta_challenge(&tr.delta_key(), pf.ctr);
    ground(p, c) && p.delta_low(c) == dp
}
