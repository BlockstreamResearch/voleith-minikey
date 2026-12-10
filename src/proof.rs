//! The proof and its packed encoding.
use crate::gf::F;
use crate::vole::{Com, Seed};
use crate::vole_check::VOLE_CHECK_BITS;
use crate::{layout, minikey, Params, Statement};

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
    /// The Delta challenge; with CRT, the residue bits that Delta is lifted from.
    pub delta: u128,
    /// Grinding counter
    pub ctr: u32,
    /// The seeds that open the vector commitment, padded with zeros to `t_open` seeds.
    pub nodes: Vec<Seed>,
    /// The commitment of the hidden leaf of each vector.
    pub hidden_coms: Vec<Com>,
    /// Bit lengths of the witness correction, of each VOLE correction and of each gate correction row.
    pub(crate) nbits: (usize, usize, usize),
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
