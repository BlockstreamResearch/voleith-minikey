//! The proof and its packed encoding.
use crate::gf::F;
use crate::vole::{Com, Seed};
use crate::vole_check::VOLE_CHECK_BITS;
use crate::{Layout, Params, Relation, deltas, layout};

/// A proof. Its fields are exposed for inspection and tests; use [`Proof::to_bytes`] and
/// [`Proof::from_bytes`] to move it around.
///
/// The proof carries the last challenge `delta` instead of what the verifier can recompute.
/// The verifier rebuilds the transcript and accepts only if it leads back to `delta`.
#[derive(Clone, Debug)]
pub struct Proof {
    /// Per-proof randomness; the PRG's IV is a hash of it and of the statement.
    pub iv_pre: [u8; 16],
    /// Vectors 1 to `tau - 1`: their random string XOR that of vector 0, so that all agree.
    pub corrections: Vec<Vec<u64>>,
    /// With CRT: per mask, one correction bit per AND gate.
    pub cmult: Vec<Vec<u64>>,
    /// VOLE check of the committed values: four field elements with CRT, otherwise 128 + 16 bits.
    pub u_tilde: Vec<u128>,
    /// The witness XOR the random string of vector 0.
    pub d: Vec<u64>,
    /// QuickSilver coefficients 1 to `dmax - 1`; the verifier recomputes coefficient 0.
    pub a_tilde: Vec<F>,
    /// The bits of the Delta challenge that the vectors cover (the rest are zero); with CRT, the residue
    /// bits that Delta is lifted from.
    pub delta: u128,
    /// Grinding counter
    pub ctr: u32,
    /// The seeds that open the vector commitment: as many as Delta needs, at most `t_open`.
    pub nodes: Vec<Seed>,
    /// The commitment of the hidden leaf of each vector.
    pub hidden_coms: Vec<Com>,
    /// The bit lengths of the fields.
    pub(crate) nbits: Widths,
}

/// The lengths in bits that the parameters and the statement fix.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Widths {
    /// The witness correction.
    pub(crate) l: usize,
    /// Each VOLE correction.
    pub(crate) nc: usize,
    /// Each gate correction row.
    pub(crate) nmult: usize,
    /// Delta: the bits that the vectors cover, `128 - w_grind`.
    pub(crate) delta: usize,
    /// The grinding counter, [`Params::ctr_bits`].
    pub(crate) ctr: usize,
}

impl Widths {
    pub(crate) fn new(p: &Params, lay: &Layout) -> Widths {
        let nmult = p.crt_tables().map_or(0, |c| c.nmult());
        Widths { l: lay.l, nc: lay.nc, nmult, delta: p.delta_bits(), ctr: p.ctr_bits() }
    }
}

impl Proof {
    /// Serialized size in bytes: all fields back to back at their exact bit lengths, rounded up to a byte once.
    pub fn size(&self) -> usize {
        let w = self.nbits;
        let bits = 128
            + self.corrections.len() * w.nc
            + self.cmult.len() * w.nmult
            + if self.u_tilde.len() == 4 { 4 * 128 } else { VOLE_CHECK_BITS }
            + w.l
            + 128 * self.a_tilde.len()
            + w.delta
            + w.ctr
            + 128 * self.nodes.len()
            + 256 * self.hidden_coms.len();
        bits.div_ceil(8)
    }

    /// Packed encoding: every field at its exact bit length, back to back, no length prefixes (the
    /// parameters, the statement and Delta fix every length). Delta has only the bits that the vectors cover,
    /// and the opening has as many seeds as Delta needs.
    pub fn to_bytes(&self) -> Vec<u8> {
        let w = self.nbits;
        let mut out = Writer::default();
        out.bytes(&self.iv_pre);
        for c in &self.corrections {
            out.bits(c, w.nc);
        }
        for c in &self.cmult {
            out.bits(c, w.nmult);
        }
        if self.u_tilde.len() == 4 {
            self.u_tilde.iter().for_each(|&x| out.int(x, 128));
        } else {
            out.int(self.u_tilde[0], 128);
            out.int(self.u_tilde[1], VOLE_CHECK_BITS - 128);
        }
        out.bits(&self.d, w.l);
        self.a_tilde.iter().for_each(|a| out.int(a.0, 128));
        out.int(self.delta, w.delta);
        out.int(self.ctr as u128, w.ctr);
        self.nodes.iter().for_each(|s| out.bytes(s));
        self.hidden_coms.iter().for_each(|c| out.bytes(c));
        out.finish()
    }

    /// Decodes a proof for the given parameters and relation. `None` if the encoding is
    /// malformed or has the wrong length. Decoding does not verify the proof.
    pub fn from_bytes<R: Relation>(p: &Params, rel: &R, bytes: &[u8]) -> Option<Proof> {
        if !p.is_valid() || !rel.is_valid() {
            return None;
        }
        let lay = layout(p, rel);
        let w = Widths::new(p, &lay);
        let mut r = Reader { bytes, pos: 0 };
        let iv_pre = r.array()?;
        // The corrections are as long as the VOLE strings: zero after `nc` bits.
        let corrections = (1..p.tau)
            .map(|_| {
                r.bits(w.nc).map(|mut c| {
                    c.resize(lay.nw, 0);
                    c
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let nmask = if p.crt { p.dmax + 3 } else { 0 };
        let cmult = (0..nmask).map(|_| r.bits(w.nmult)).collect::<Option<Vec<_>>>()?;
        let u_tilde = if p.crt {
            (0..4).map(|_| r.int(128)).collect::<Option<Vec<_>>>()?
        } else {
            vec![r.int(128)?, r.int(VOLE_CHECK_BITS - 128)?]
        };
        let d = r.bits(w.l)?;
        let a_tilde = (1..p.dmax).map(|_| r.int(128).map(F)).collect::<Option<Vec<_>>>()?;
        let delta = r.int(w.delta)?;
        let ctr = r.int(w.ctr)? as u32;
        // Delta fixes the size of the opening.
        let n_open = p.bavc().open_size(&deltas(&p.bavc(), delta));
        if n_open > p.t_open {
            return None;
        }
        let nodes = (0..n_open).map(|_| r.array()).collect::<Option<Vec<Seed>>>()?;
        let hidden_coms = (0..p.tau).map(|_| r.array()).collect::<Option<Vec<Com>>>()?;
        // Exactly the bytes needed, and the padding of the last one is zero.
        if r.pos.div_ceil(8) != bytes.len() || (!r.pos.is_multiple_of(8) && bytes[bytes.len() - 1] >> (r.pos % 8) != 0)
        {
            return None;
        }
        Some(Proof { iv_pre, corrections, cmult, u_tilde, d, a_tilde, delta, ctr, nodes, hidden_coms, nbits: w })
    }
}

/// A bit string, least significant bit of each byte first.
#[derive(Default)]
struct Writer {
    out: Vec<u8>,
    /// Bits written; the last byte holds `pos % 8` of them.
    pos: usize,
}

impl Writer {
    /// The low `n` bits of `x`, `n <= 64`.
    fn word(&mut self, x: u64, n: usize) {
        let x = if n == 64 { x } else { x & ((1 << n) - 1) };
        let (k, end) = (self.pos % 8, self.pos + n);
        self.out.resize(end.div_ceil(8), 0);
        let mut i = self.pos / 8;
        let mut v = (x as u128) << k;
        while v != 0 {
            self.out[i] |= v as u8;
            v >>= 8;
            i += 1;
        }
        self.pos = end;
    }
    fn bits(&mut self, words: &[u64], n: usize) {
        for (i, &x) in words.iter().enumerate().take(n.div_ceil(64)) {
            self.word(x, (n - 64 * i).min(64));
        }
    }
    fn int(&mut self, x: u128, n: usize) {
        self.bits(&[x as u64, (x >> 64) as u64], n);
    }
    fn bytes(&mut self, b: &[u8]) {
        b.iter().for_each(|&x| self.word(x as u64, 8));
    }
    fn finish(self) -> Vec<u8> {
        self.out
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl Reader<'_> {
    /// The next `n <= 64` bits.
    fn word(&mut self, n: usize) -> Option<u64> {
        let end = self.pos + n;
        if end > 8 * self.bytes.len() {
            return None;
        }
        let (mut v, mut got) = (0u128, 0);
        let mut i = self.pos / 8;
        while got < n + self.pos % 8 {
            v |= (self.bytes[i] as u128) << got;
            got += 8;
            i += 1;
        }
        let x = (v >> (self.pos % 8)) as u64;
        self.pos = end;
        Some(if n == 64 { x } else { x & ((1 << n) - 1) })
    }
    fn bits(&mut self, n: usize) -> Option<Vec<u64>> {
        (0..n.div_ceil(64)).map(|i| self.word((n - 64 * i).min(64))).collect()
    }
    fn int(&mut self, n: usize) -> Option<u128> {
        let w = self.bits(n)?;
        Some(w[0] as u128 | (w.get(1).copied().unwrap_or(0) as u128) << 64)
    }
    fn array<const N: usize>(&mut self) -> Option<[u8; N]> {
        let mut a = [0u8; N];
        for x in &mut a {
            *x = self.word(8)? as u8;
        }
        Some(a)
    }
}
