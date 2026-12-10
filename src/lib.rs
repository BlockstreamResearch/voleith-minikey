//! VOLE-in-the-head zero-knowledge proof of knowledge of a Casascius
//! minikey with `SHA256(minikey) = sk`
//!
//! Pipeline: one GGM tree -> tau all-but-one vector commitments -> VOLE q = v + u*Delta over
//! GF(2^128) -> VOLE consistency check (universal hash) -> QuickSilver-style batched
//! check of degree-<=dmax constraints -> open all leaves but Delta.
//!
//! ```
//! use voleith_minikey::{prove, verify, Params, Proof};
//!
//! let minikey = b"S6c56bnXQiBjk9mqSYE7ykVQ7NzrRy";
//! let msg = [0x42; 32];
//! let p = Params::FAST;
//! let (statement, proof) = prove(&p, minikey, &msg).unwrap();
//! assert!(verify(&p, &statement, &proof));
//!
//! let bytes = proof.to_bytes();
//! let back = Proof::from_bytes(&p, &statement, &bytes).unwrap();
//! assert!(verify(&p, &statement, &back));
//! ```
//!
//! Research prototype: not audited, not constant time.

#[doc(hidden)]
pub mod backends;
#[doc(hidden)]
pub mod circuit;
#[doc(hidden)]
pub mod crt;
#[doc(hidden)]
pub mod gf;
pub mod minikey;
#[doc(hidden)]
pub mod vole;

pub use minikey::Error;

use backends::*;
use circuit::{minikey_relation, Ctx};
use gf::{mul64, F};
use rand::{Rng, RngExt};
use rayon::prelude::*;
use vole::*;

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
    /// Degree budget of the constraints, from 2 to 10. The circuit commits fewer bits with a larger one: 6 and 10
    /// are the useful values.
    pub dmax: usize,
    /// FAEST v3's CRT construction: vector `i` works modulo its own irreducible and Delta is
    /// the CRT lift of the vectors' challenges. Needs enough irreducibles of the vector
    /// degrees, which `tau = 22` does not have.
    pub crt: bool,
}

impl Params {
    /// Default grinding: 2^8 hashes, as in FAEST-128f. Smaller `tau` grind more, see [`Params::with_tau`].
    pub const W_GRIND: usize = 8;
    /// Fastest of the 128-bit settings: 16 vectors of 2^7-2^8 leaves (FAEST-128f-like).
    pub const FAST: Params = Params { tau: 16, w_grind: Self::W_GRIND, t_open: 110, dmax: 6, crt: true };
    /// Smaller proofs, slower: 11 vectors of 2^10-2^11 leaves (FAEST-128s-like), 12 grinding bits.
    pub const SMALL: Params = Params { tau: 11, w_grind: 12, t_open: 108, dmax: 6, crt: true };
    /// Numbers of vectors with a benchmarked degree-6 setting, from the fastest prover and
    /// largest proof to the slowest prover and smallest proof. Memory does not depend on it, but time does:
    /// 5 vectors take a quarter of a second and 4 take several seconds.
    pub const TAUS: [usize; 9] = [22, 16, 11, 10, 8, 7, 6, 5, 4];

    /// The degree-6 setting with `tau` vectors (any `tau` in `4..=120`), with CRT whenever `tau` allows it.
    /// For [`Params::TAUS`], `w_grind` and `t_open` are tuned: smaller `tau` grind more, which halves the
    /// vectors per extra bit, and `t_open` is about the median opening, so grinding retries twice on average.
    /// Other values of `tau` use the default grinding and never reject an opening.
    pub fn with_tau(tau: usize) -> Option<Params> {
        let (w_grind, t_open) = match tau {
            22 => (8, 104),
            16 => (8, 110),
            11 => (12, 108),
            10 => (12, 109),
            8 => (16, 106),
            7 => (16, 107),
            6 => (20, 104),
            5 => (24, 101),
            4 => (24, 101),
            _ => (Self::W_GRIND, 128 - Self::W_GRIND),
        };
        let p = Params { tau, w_grind, t_open, dmax: 6, crt: false };
        if !p.is_valid() {
            return None;
        }
        Some(Params { crt: Self::crt_supported(tau, w_grind), ..p })
    }

    /// Whether `tau` vectors and `w_grind` grinding bits allow the CRT construction.
    pub fn crt_supported(tau: usize, w_grind: usize) -> bool {
        w_grind <= 24 && tau >= 4 && tau <= 128 - w_grind && crt::Crt::get(tau, w_grind).is_some()
    }

    fn crt_tables(&self) -> Option<std::sync::Arc<crt::Crt>> {
        if self.crt { crt::Crt::get(self.tau, self.w_grind) } else { None }
    }

    /// Whether the parameters are supported: `w_grind <= 24`, `4 <= tau <= 128 - w_grind`,
    /// `t_open <= 128 - w_grind`, `2 <= dmax <= 10`, and `crt` only
    /// where [`Params::crt_supported`]. All give a 128-bit Delta.
    /// A `t_open` far below the typical opening makes proving slow.
    pub fn is_valid(&self) -> bool {
        self.w_grind <= 24 && self.tau >= 4 && self.tau <= 128 - self.w_grind
            && self.t_open <= 128 - self.w_grind
            && self.dmax >= 2 && self.dmax <= DMAX
            && (!self.crt || Self::crt_supported(self.tau, self.w_grind))
    }

    /// Number of leaves of the largest vector, as a power of two.
    pub fn max_tree_depth(&self) -> usize {
        (128 - self.w_grind).div_ceil(self.tau)
    }

    /// The vector commitment: `128 - w_grind` bits of Delta split over `tau` vectors.
    fn bavc(&self) -> Bavc {
        Bavc::new(self.tau, 128 - self.w_grind)
    }
}

/// The public statement: the prover knows a minikey of length `minikey_len` with
/// `SHA256(minikey) = sk`, and the proof is bound to `msg`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    /// The private key `SHA256(minikey)`, big-endian.
    pub sk: [u8; 32],
    /// The message the proof is bound to, typically the digest of a transaction.
    pub msg: [u8; 32],
    /// 22 (series 1) or 30. It is public.
    pub minikey_len: usize,
}

#[doc(hidden)]
pub struct Layout {
    /// Number of committed bits.
    pub l: usize,
    /// The first of their rows.
    pub w0: usize,
    /// Without CRT: the first mask row, and the first row of the VOLE check.
    pub m0: usize,
    pub l1: usize,
    /// With CRT: the first of 128 random rows, the free-XOR labels of the mask gates.
    pub lab: usize,
    /// Rows that every vector is corrected to agree on; the corrections are this long.
    pub nc: usize,
    /// With CRT: the first mask block; mask `m` takes rows `mb + m d0 ..`.
    pub mb: usize,
    pub d0: usize,
    pub len: usize,
    pub nw: usize,
    pub n_constraints: usize,
}

/// Evaluates the circuit in the clear: the committed bits, the number of constraints and
/// whether every constraint holds.
#[doc(hidden)]
pub fn witness(p: &Params, minikey: &[u8], len: usize, sk: &[u8; 32]) -> (Vec<bool>, usize, bool) {
    let mut ctx = Ctx::new(WitnessCore { w: vec![], n_constraints: 0, ok: true }, p.dmax);
    minikey_relation(&mut ctx, minikey, len, sk);
    (ctx.core.w, ctx.core.n_constraints, ctx.core.ok)
}

#[doc(hidden)]
pub fn layout(p: &Params, len: usize, sk: &[u8; 32]) -> Layout {
    let (w, n_constraints, _) = witness(p, &[], len, sk);
    layout_from(p, w.len(), n_constraints)
}

fn layout_from(p: &Params, l: usize, n_constraints: usize) -> Layout {
    assert!(p.dmax >= 2 && p.dmax <= DMAX);
    let m0 = l.div_ceil(128) * 128;
    let l1 = m0 + (p.dmax - 1) * 128;
    match p.crt_tables() {
        // Labels, witness, then dmax - 1 + 4 uncorrected mask blocks of d0 rows. Nothing is padded.
        Some(c) => {
            let (w0, d0) = (128, c.d0());
            let (nc, mb) = (w0 + l, w0 + l);
            let len = mb + (p.dmax + 3) * d0;
            Layout { l, w0, m0, l1, lab: 0, nc, mb, d0, len, nw: len.div_ceil(64), n_constraints }
        }
        // Witness, dmax - 1 masks of 128 rows, the 144 rows of the VOLE check; all corrected.
        None => {
            let len = l1 + VOLE_CHECK_BITS;
            Layout { l, w0: 0, m0, l1, lab: 0, nc: len, mb: 0, d0: 0, len, nw: len.div_ceil(64), n_constraints }
        }
    }
}

/// A proof. Its fields are exposed for inspection and tests; use [`Proof::to_bytes`] and
/// [`Proof::from_bytes`] to move it around.
#[derive(Clone, Debug)]
///
/// The proof carries the last challenge `delta` instead of what the verifier can recompute.
/// The verifier rebuilds the transcript and accepts only if it leads back to `delta`.
pub struct Proof {
    /// Per-proof randomness; the PRG's IV is a hash of it and of the statement.
    pub iv_pre: [u8; 16],
    pub corrections: Vec<Vec<u64>>,
    /// With CRT: per mask, one correction bit per AND gate.
    pub cmult: Vec<Vec<u64>>,
    /// VOLE check of the committed values: four field elements with CRT, otherwise 128 + 16 bits.
    pub u_tilde: Vec<u128>,
    pub d: Vec<u64>,
    /// QuickSilver coefficients 1 to `dmax - 1`; the verifier recomputes coefficient 0.
    pub a_tilde: Vec<F>,
    /// The Delta challenge; with CRT, the residue bits that Delta is lifted from.
    pub delta: u128,
    /// Grinding counter
    pub ctr: u32,
    /// The seeds that open the vector commitment, padded with zeros to `t_open` seeds.
    pub nodes: Vec<Seed>,
    pub hidden_coms: Vec<Com>,
    /// Bit lengths of the witness correction, of each VOLE correction and of each gate correction row.
    nbits: (usize, usize, usize),
}

impl Proof {
    /// Serialized size in bytes (bit strings packed to their exact length).
    pub fn size(&self) -> usize {
        let (l, len, nmult) = self.nbits;
        16
            + self.corrections.len() * len.div_ceil(8)
            + self.cmult.len() * nmult.div_ceil(8)
            + if self.u_tilde.len() == 4 { 64 } else { VOLE_CHECK_BITS / 8 }
            + l.div_ceil(8)
            + 16 * self.a_tilde.len()
            + 16
            + 4
            + 16 * self.nodes.len()
            + 32 * self.hidden_coms.len()
    }

}

impl Proof {
    /// Packed encoding: every bit string at its exact length, no length prefixes (the
    /// parameters and the statement fix every length).
    pub fn to_bytes(&self) -> Vec<u8> {
        let (l, len, nmult) = self.nbits;
        let mut out = Vec::with_capacity(self.size());
        out.extend_from_slice(&self.iv_pre);
        for c in &self.corrections {
            put_bits(&mut out, c, len);
        }
        for c in &self.cmult {
            put_bits(&mut out, c, nmult);
        }
        if self.u_tilde.len() == 4 {
            for x in &self.u_tilde {
                out.extend_from_slice(&x.to_le_bytes());
            }
        } else {
            out.extend_from_slice(&self.u_tilde[0].to_le_bytes());
            out.extend_from_slice(&(self.u_tilde[1] as u16).to_le_bytes());
        }
        put_bits(&mut out, &self.d, l);
        for a in &self.a_tilde {
            out.extend_from_slice(&a.0.to_le_bytes());
        }
        out.extend_from_slice(&self.delta.to_le_bytes());
        out.extend_from_slice(&self.ctr.to_le_bytes());
        for s in &self.nodes {
            out.extend_from_slice(s);
        }
        for c in &self.hidden_coms {
            out.extend_from_slice(c);
        }
        out
    }

    /// Decodes a proof for the given parameters and statement. `None` if the encoding is
    /// malformed or has the wrong length. Decoding does not verify the proof.
    pub fn from_bytes(p: &Params, st: &Statement, bytes: &[u8]) -> Option<Proof> {
        if !p.is_valid() || !minikey::is_valid_len(st.minikey_len) {
            return None;
        }
        let lay = layout(p, st.minikey_len, &st.sk);
        let mut r = Reader(bytes);
        let iv_pre = r.take(16)?.try_into().ok()?;
        let corrections = (1..p.tau).map(|_| r.bits(lay.nc, lay.nw)).collect::<Option<Vec<_>>>()?;
        let nmult = p.crt_tables().map_or(0, |c| c.nmult());
        let nmask = if p.crt { p.dmax + 3 } else { 0 };
        let cmult = (0..nmask).map(|_| r.bits(nmult, nmult.div_ceil(64))).collect::<Option<Vec<_>>>()?;
        let u_tilde = if p.crt {
            (0..4).map(|_| r.u128()).collect::<Option<Vec<_>>>()?
        } else {
            vec![r.u128()?, u16::from_le_bytes(r.take(2)?.try_into().ok()?) as u128]
        };
        let d = r.bits(lay.l, lay.l.div_ceil(64))?;
        let a_tilde = (1..p.dmax).map(|_| r.u128().map(F)).collect::<Option<Vec<_>>>()?;
        let delta = r.u128()?;
        let ctr = u32::from_le_bytes(r.take(4)?.try_into().ok()?);
        let nodes = (0..p.t_open).map(|_| r.take(16).and_then(|b| b.try_into().ok())).collect::<Option<Vec<Seed>>>()?;
        let hidden_coms = (0..p.tau).map(|_| r.take(32).and_then(|b| b.try_into().ok())).collect::<Option<Vec<Com>>>()?;
        if !r.0.is_empty() {
            return None;
        }
        Some(Proof { iv_pre, corrections, cmult, u_tilde, d, a_tilde, delta, ctr, nodes, hidden_coms, nbits: (lay.l, lay.nc, nmult) })
    }
}

fn put_bits(out: &mut Vec<u8>, words: &[u64], nbits: usize) {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let nb = nbits.div_ceil(8);
    out.extend_from_slice(&bytes[..nb]);
    if !nbits.is_multiple_of(8) {
        let last = out.len() - 1;
        out[last] &= (1u8 << (nbits % 8)) - 1;
    }
}

struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        if self.0.len() < n {
            return None;
        }
        let (a, b) = self.0.split_at(n);
        self.0 = b;
        Some(a)
    }
    fn u128(&mut self) -> Option<u128> {
        Some(u128::from_le_bytes(self.take(16)?.try_into().ok()?))
    }
    /// A bit string of `nbits` bits into `nw` words; padding bits must be zero.
    fn bits(&mut self, nbits: usize, nw: usize) -> Option<Vec<u64>> {
        let b = self.take(nbits.div_ceil(8))?;
        if !nbits.is_multiple_of(8) && b[b.len() - 1] >> (nbits % 8) != 0 {
            return None;
        }
        let mut w = vec![0u64; nw];
        for (i, &x) in b.iter().enumerate() {
            w[i / 8] |= (x as u64) << (8 * (i % 8));
        }
        Some(w)
    }
}

struct Transcript(blake3::Hasher);
impl Transcript {
    fn new(p: &Params, len: usize, sk: &[u8; 32], msg: &[u8; 32], iv_pre: &[u8; 16]) -> Self {
        let mut h = blake3::Hasher::new();
        h.update(b"minikey-voleith v2");
        for x in [p.tau, p.w_grind, p.dmax, p.crt as usize, len] {
            h.update(&(x as u64).to_le_bytes());
        }
        h.update(sk);
        h.update(msg);
        h.update(iv_pre);
        Transcript(h)
    }
    fn absorb(&mut self, b: &[u8]) {
        self.0.update(b);
    }
    fn absorb_words(&mut self, w: &[u64]) {
        for x in w {
            self.0.update(&x.to_le_bytes());
        }
    }
    /// The PRG's IV: a hash of `iv_pre` and of the statement, so that no two statements share one.
    fn iv(&self) -> Iv {
        let mut h = self.0.clone();
        h.update(b"iv");
        let mut out = [0u8; 16];
        h.finalize_xof().fill(&mut out);
        out
    }

    /// The key of the Delta challenge: a hash of the whole transcript.
    fn delta_key(&self) -> [u8; 32] {
        let mut h = self.0.clone();
        h.update(b"delta");
        *h.finalize().as_bytes()
    }

    /// The output stream of a challenge.
    fn challenge_stream(&mut self, label: &[u8]) -> blake3::OutputReader {
        let mut h = self.0.clone();
        h.update(label);
        self.0.update(label);
        h.finalize_xof()
    }

    fn challenge(&mut self, label: &[u8], n: usize) -> Vec<u128> {
        let mut out = vec![0u8; 16 * n];
        self.challenge_stream(label).fill(&mut out);
        out.chunks(16).map(|c| u128::from_le_bytes(c.try_into().unwrap())).collect()
    }
}

fn chunks(words: &[u64], from: usize, to: usize) -> Vec<u128> {
    (from / 128..to / 128).map(|c| words[2 * c] as u128 | (words[2 * c + 1] as u128) << 64).collect()
}

/// Output length of the VOLE check: 128 + B bits with B = 16.
const VOLE_CHECK_BITS: usize = 128 + 16;

/// The key of [`vole_hash`]: r_0..r_3, s in GF(2^128) and t in GF(2^64).
struct VoleHashKey {
    r: [F; 4],
    s: F,
    t: u64,
}

impl VoleHashKey {
    fn new(c: &[u128]) -> Self {
        VoleHashKey { r: [F(c[0]), F(c[1]), F(c[2]), F(c[3])], s: F(c[4]), t: c[5] as u64 }
    }
}

/// FAEST v2 VOLEHash of one column: polynomial hashes over GF(2^128) and GF(2^64) of the first `l1` bits,
/// mixed by a 2x2 matrix, truncated to 144 bits and masked by the last 144 bits of the column.
/// The second output word holds 16 bits. GF(2)-linear, about 2^-144-almost universal for our input length.
fn vole_hash(words: &[u64], lay: &Layout, key: &VoleHashKey) -> [u128; 2] {
    let mut h0 = F::ZERO;
    for c in chunks(words, 0, lay.l1) {
        h0 = h0 * key.s + F(c);
    }
    let mut h1 = 0u64;
    for &w in &words[..lay.l1 / 64] {
        h1 = mul64(h1, key.t) ^ w;
    }
    let h1 = F(h1 as u128);
    let h2 = key.r[0] * h0 + key.r[1] * h1;
    let h3 = key.r[2] * h0 + key.r[3] * h1;
    let m = chunks(words, lay.l1, lay.l1 + 128)[0];
    let m16 = (words[lay.l1 / 64 + 2] & 0xffff) as u128;
    [h2.0 ^ m, (h3.0 & 0xffff) ^ m16]
}

/// The key of [`kos_hash`]: r_0..r_3 and s_0..s_3 in GF(2^128), s_4 in GF(2^64).
struct KosKey {
    r: [F; 4],
    s: [F; 5],
}

impl KosKey {
    fn new(c: &[u128]) -> Self {
        KosKey { r: [F(c[0]), F(c[1]), F(c[2]), F(c[3])], s: [F(c[4]), F(c[5]), F(c[6]), F(c[7]), F(c[8] as u64 as u128)] }
    }
}

/// FAEST v3's VOLEHash: polynomial hashes y_j of `x0` at s_0..s_4, mixed as
/// h_j = r_j y_0 + y_(j+1) and masked by `x1`. GF(2^128)-linear, 4 x 128 output bits.
fn kos_hash(key: &KosKey, x0: impl Iterator<Item = F>, x1: [F; 4]) -> [F; 4] {
    let mut y = [F::ZERO; 5];
    for x in x0 {
        for (yj, &sj) in y.iter_mut().zip(&key.s) {
            *yj = *yj * sj + x;
        }
    }
    std::array::from_fn(|j| key.r[j] * y[0] + y[j + 1] + x1[j])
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

/// FAEST v3's H5: hashes the label of gate `e`; bit `m` serves mask `m`.
fn h5(iv: &Iv, e: usize, label: u128) -> u32 {
    let mut h = blake3::Hasher::new();
    h.update(b"h5");
    h.update(iv);
    h.update(&(e as u32).to_le_bytes());
    h.update(&label.to_le_bytes());
    u32::from_le_bytes(h.finalize().as_bytes()[..4].try_into().unwrap())
}

/// The free-XOR label columns: rows `lab..lab + 128` of each `Delta'` column.
fn label_cols(cols: &[Vec<u64>], lay: &Layout, n: usize) -> Vec<u128> {
    cols[..n].iter().map(|c| chunks(c, lay.lab, lay.lab + 128)[0]).collect()
}

/// The Delta challenge for grinding counter `ctr`: one short keyed hash, since grinding computes many.
fn delta_challenge(key: &[u8; 32], ctr: u32) -> u128 {
    u128::from_le_bytes(blake3::keyed_hash(key, &ctr.to_le_bytes()).as_bytes()[..16].try_into().unwrap())
}

/// Whether the top `w_grind` bits of `delta` are zero.
fn ground(p: &Params, delta: u128) -> bool {
    p.w_grind == 0 || delta >> (128 - p.w_grind) == 0
}

/// With CRT, maps each VOLE row (one bit per Delta' bit) to its field element.
fn lift_rows(p: &Params, rows: &mut [u128]) {
    if let Some(c) = p.crt_tables() {
        rows.iter_mut().for_each(|r| *r = c.lift(*r));
    }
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
fn quicksilver_coeffs(tr: &mut Transcript) -> Coeffs {
    Coeffs::new(tr.challenge_stream(b"quicksilver"))
}

/// Runs the prover's side of the constraint check: the `dmax` QuickSilver coefficients.
fn constraint_sums<const N: usize>(p: &Params, w: &[bool], v: &[u128], r: Coeffs, minikey: &[u8], len: usize, sk: &[u8; 32]) -> Vec<F> {
    let core = ProverCore::<N> { w, v, next: 0, dmax: p.dmax, r, acc: [F::ZERO; N] };
    let mut ctx = Ctx::new(core, p.dmax);
    minikey_relation(&mut ctx, minikey, len, sk);
    ctx.core.acc[..p.dmax].to_vec()
}

/// Proves in zero knowledge that the prover knows `minikey` with `SHA256(minikey) = sk`,
/// bound to `msg`. Returns the public statement and the proof.
///
/// Fails for a minikey of the wrong length or one whose hash is not a valid secp256k1
/// private key. Panics if `p` is not [valid](Params::is_valid).
pub fn prove(p: &Params, minikey: &[u8], msg: &[u8; 32]) -> Result<(Statement, Proof), Error> {
    assert!(p.is_valid(), "unsupported parameters {p:?}");
    let sk = minikey::derive_sk(minikey)?;
    let (w, nc, ok) = witness(p, minikey, minikey.len(), &sk);
    assert!(ok, "the circuit disagrees with the reference SHA-256");
    let st = Statement { sk, msg: *msg, minikey_len: minikey.len() };
    Ok((st, prove_with(p, minikey, &sk, msg, w, nc)))
}

/// Runs the prover on an arbitrary assignment of the committed bits, satisfying or not.
/// For soundness tests only: the verifier must reject anything it produces from a bad
/// assignment.
#[doc(hidden)]
pub fn prove_with_witness(p: &Params, minikey: &[u8], sk: &[u8; 32], msg: &[u8; 32], w: Vec<bool>) -> Proof {
    let nc = witness(p, minikey, minikey.len(), sk).1;
    prove_with(p, minikey, sk, msg, w, nc)
}

fn prove_with(p: &Params, minikey: &[u8], sk: &[u8; 32], msg: &[u8; 32], w: Vec<bool>, nc: usize) -> Proof {
    let len = minikey.len();
    let lay = layout_from(p, w.len(), nc);
    let bavc = p.bavc();
    let mut rng = rand::rng();
    let mut iv_pre = [0u8; 16];
    rng.fill_bytes(&mut iv_pre);
    let mut root = [0u8; 16];
    rng.fill_bytes(&mut root);
    let mut tr = Transcript::new(p, len, sk, msg, &iv_pre);
    let iv = tr.iv();

    // 1. One GGM tree, walked once: leaf commitments and small VOLEs.
    let (h_com, sums) = bavc.sums(&bavc.top(Some(root), &iv, None), &iv, lay.nw, None, &[]);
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
    let mut rows = columns_to_rows(&cols, 64 * lay.nw);
    lift_rows(p, &mut rows[..lay.nc]);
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
                    c.mask(ulow, rng.random::<u128>() & ((1 << p.w_grind) - 1))
                })
                .collect();
            // AND gates: each label pair hashes to one share and one correction bit per mask.
            let a = label_cols(&cols, &lay, c.n_delta);
            let lab_u = chunks(&u, lay.lab, lay.lab + 128)[0];
            let h: Vec<(u32, u32)> = (0..c.nmult())
                .map(|e| {
                    let l0 = c.label(e, &a);
                    (h5(&iv, e, l0), h5(&iv, e, l0 ^ lab_u))
                })
                .collect();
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
    for c in corrections.iter().chain(&cmult) {
        tr.absorb_words(c);
    }

    // 2. VOLE consistency check.
    let (u_tilde, h_v) = if p.crt {
        // Over the field: the committed bits, the labels and the QuickSilver masks, hidden by four more masks.
        let key = KosKey::new(&tr.challenge(b"vole-hash", 9));
        let bits = (lay.w0..lay.w0 + lay.l).chain(lay.lab..lay.lab + 128);
        let ut = kos_hash(&key, bits.clone().map(|j| F::from_bit(bit(&u, j))).chain(ustar[..nm].iter().copied()),
            std::array::from_fn(|m| ustar[nm + m]));
        let vt = kos_hash(&key, bits.map(|j| F(rows[j])).chain(vstar[..nm].iter().copied()),
            std::array::from_fn(|m| vstar[nm + m]));
        (ut.iter().map(|x| x.0).collect::<Vec<_>>(), hash_vtilde(&vt.map(|x| x.0)))
    } else {
        // Over GF(2), column by column.
        let key = VoleHashKey::new(&tr.challenge(b"vole-hash", 6));
        let vt: Vec<u128> = cols.iter().flat_map(|c| vole_hash(c, &lay, &key)).collect();
        (vole_hash(&u, &lay, &key).to_vec(), hash_vtilde(&vt))
    };

    // 3. Witness correction.
    let mut d = vec![0u64; lay.l.div_ceil(64)];
    for (j, &b) in w.iter().enumerate() {
        if b ^ bit(&u, lay.w0 + j) {
            d[j / 64] |= 1 << (j % 64);
        }
    }
    for x in &u_tilde {
        tr.absorb(&x.to_le_bytes());
    }
    tr.absorb(&h_v);
    tr.absorb_words(&d);
    let r = quicksilver_coeffs(&mut tr);
    drop(cols);

    // 4. Constraint check.
    // Wires sized for degree 6 unless the budget needs more: copying them is most of the cost.
    let acc = if p.dmax <= 6 {
        constraint_sums::<7>(p, &w, &rows[lay.w0..lay.w0 + lay.l], r, minikey, len, sk)
    } else {
        constraint_sums::<{ DMAX + 1 }>(p, &w, &rows[lay.w0..lay.w0 + lay.l], r, minikey, len, sk)
    };
    drop(rows);
    let a_tilde: Vec<F> = (0..p.dmax)
        .map(|m| {
            let mut x = acc[m];
            if m < nm { x += vstar[m]; }
            if m >= 1 { x += ustar[m - 1]; }
            x
        })
        .collect();
    for a in &a_tilde {
        tr.absorb(&a.0.to_le_bytes());
    }
    // Grind until Delta has w_grind zero top bits and an opening of at most t_open seeds.
    // Batches of counters are tried in parallel; the first hit in counter order wins, as in a serial loop.
    // A few hundred hashes are not worth waking the other threads.
    let batch = 1u64 << p.w_grind.clamp(6, 16);
    let key = tr.delta_key();
    let hit = |c: u64| {
        let d = delta_challenge(&key, c as u32);
        (ground(p, d) && bavc.open_size(&deltas(&bavc, d)) <= p.t_open).then_some((c as u32, d))
    };
    let (ctr, delta) = (0..1u64 << 32)
        .step_by(batch as usize)
        .find_map(|lo| {
            let mut range = lo..(lo + batch).min(1 << 32);
            if p.w_grind <= 8 { range.find_map(hit) } else { range.into_par_iter().filter_map(hit).find_first(|_| true) }
        })
        .expect("grinding exhausted the counter");

    // 5. Open all leaves but Delta_i.
    let ds = deltas(&bavc, delta);
    let mut nodes = bavc.open(&root, &iv, &ds);
    nodes.resize(p.t_open, [0u8; 16]);
    let hidden_coms = (0..p.tau).map(|i| leaf_com(&iv, i, ds[i], &bavc.node_seed(&root, &iv, bavc.pos(i, ds[i])))).collect();
    let a_tilde = a_tilde[1..].to_vec();
    let nmult = p.crt_tables().map_or(0, |c| c.nmult());
    Proof { iv_pre, corrections, cmult, u_tilde, d, a_tilde, delta, ctr, nodes, hidden_coms, nbits: (lay.l, lay.nc, nmult) }
}

/// Verifies a proof of the statement under the parameters `p`.
pub fn verify(p: &Params, st: &Statement, pf: &Proof) -> bool {
    if !p.is_valid() || !minikey::is_valid_len(st.minikey_len) {
        return false;
    }
    let (sk, msg, len) = (&st.sk, &st.msg, st.minikey_len);
    let lay = layout(p, len, sk);
    let bavc = p.bavc();
    if pf.corrections.len() != p.tau - 1 || pf.nodes.len() != p.t_open || pf.a_tilde.len() != p.dmax - 1
        || pf.hidden_coms.len() != p.tau || pf.u_tilde.len() != if p.crt { 4 } else { 2 }
        || (!p.crt && pf.u_tilde[1] >> 16 != 0)
        || pf.d.len() != lay.l.div_ceil(64) || pf.corrections.iter().any(|c| c.len() != lay.nw)
        || pf.cmult.len() != if p.crt { p.dmax + 3 } else { 0 }
    {
        return false;
    }
    let delta = pf.delta;
    if !ground(p, delta) {
        return false;
    }
    let ds = deltas(&bavc, delta);

    // Rebuild the tree; the padding of the opening must be zero.
    let n_open = bavc.open_size(&ds);
    if n_open > p.t_open || pf.nodes[n_open..].iter().any(|s| *s != [0u8; 16]) {
        return false;
    }
    let mut tr = Transcript::new(p, len, sk, msg, &pf.iv_pre);
    let iv = tr.iv();
    let Some(open) = bavc.opening(&pf.nodes[..n_open], &ds) else {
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
    for c in pf.corrections.iter().chain(&pf.cmult) {
        tr.absorb_words(c);
    }
    let mut rows = columns_to_rows(&cols, 64 * lay.nw);
    lift_rows(p, &mut rows[..lay.nc]);
    let dl = F(p.crt_tables().map_or(delta, |c| c.lift(delta)));
    let nm = p.dmax - 1;

    // The verifier's side of the field masks.
    let qstar: Vec<F> = match p.crt_tables() {
        Some(c) => {
            if pf.cmult.iter().any(|r| r.len() != c.nmult().div_ceil(64)) {
                return false;
            }
            let a = label_cols(&cols, &lay, c.n_delta);
            let h: Vec<(u32, bool)> = (0..c.nmult()).map(|e| (h5(&iv, e, c.label(e, &a)), c.right(e, delta))).collect();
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
        let x0 = (lay.w0..lay.w0 + lay.l).chain(lay.lab..lay.lab + 128).map(|j| F(rows[j])).chain(qstar[..nm].iter().copied());
        let qt = kos_hash(&key, x0, std::array::from_fn(|m| qstar[nm + m]));
        hash_vtilde(&std::array::from_fn::<u128, 4, _>(|j| (qt[j] + F(pf.u_tilde[j]) * dl).0))
    } else {
        let key = VoleHashKey::new(&tr.challenge(b"vole-hash", 6));
        // Column by column, shifted by u_tilde where Delta has a 1.
        let vt: Vec<u128> = cols
            .iter()
            .enumerate()
            .flat_map(|(gb, c)| {
                let mut h = vole_hash(c, &lay, &key);
                if (delta >> gb) & 1 == 1 {
                    h[0] ^= pf.u_tilde[0];
                    h[1] ^= pf.u_tilde[1];
                }
                h
            })
            .collect();
        hash_vtilde(&vt)
    };
    for x in &pf.u_tilde {
        tr.absorb(&x.to_le_bytes());
    }
    tr.absorb(&h_v);
    tr.absorb_words(&pf.d);
    let r = quicksilver_coeffs(&mut tr);
    drop(cols);

    // Constraint check: recompute the coefficient a_0 that makes the identity hold.
    let mut delta_pow = [F::ONE; DMAX + 1];
    for i in 1..=DMAX {
        delta_pow[i] = delta_pow[i - 1] * dl;
    }
    let core = VerifierCore { q: &rows[lay.w0..lay.w0 + lay.l], d: &pf.d, next: 0, dmax: p.dmax, r, delta_pow, acc: F::ZERO, failed: false };
    let mut ctx = Ctx::new(core, p.dmax);
    minikey_relation(&mut ctx, &[], len, sk);
    if ctx.core.failed {
        return false;
    }
    let mut a0 = ctx.core.acc;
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
    delta_challenge(&tr.delta_key(), pf.ctr) == delta
}
