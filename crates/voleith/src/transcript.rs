//! The Fiat-Shamir transcript: BLAKE3 over the statement, the parameters and every prover message.
use crate::vole::Iv;
use crate::{Params, Relation};

pub(crate) struct Transcript(blake3::Hasher);
impl Transcript {
    pub(crate) fn new<R: Relation>(p: &Params, rel: &R, msg: &[u8; 32], iv_pre: &[u8; 16]) -> Self {
        let mut h = blake3::Hasher::new();
        h.update(R::DOMAIN);
        for x in [p.tau, p.w_grind, p.t_open, p.dmax, p.carry_cap, p.crt as usize] {
            h.update(&(x as u64).to_le_bytes());
        }
        h.update(&rel.public_inputs());
        h.update(msg);
        h.update(iv_pre);
        Transcript(h)
    }
    pub(crate) fn absorb(&mut self, b: &[u8]) {
        self.0.update(b);
    }
    pub(crate) fn absorb_words(&mut self, w: &[u64]) {
        for x in w {
            self.0.update(&x.to_le_bytes());
        }
    }
    /// The PRG's IV: a hash of `iv_pre` and of the statement, so that no two statements share one.
    pub(crate) fn iv(&self) -> Iv {
        let mut h = self.0.clone();
        h.update(b"iv");
        let mut out = [0u8; 16];
        h.finalize_xof().fill(&mut out);
        out
    }

    /// The Delta challenge for grinding counter `ctr`
    pub(crate) fn delta(&self, ctr: u32) -> u128 {
        let mut h = self.0.clone();
        h.update(b"delta");
        h.update(&ctr.to_le_bytes());
        let mut out = [0u8; 16];
        h.finalize_xof().fill(&mut out);
        u128::from_le_bytes(out)
    }

    pub(crate) fn challenge(&mut self, label: &[u8], n: usize) -> Vec<u128> {
        let mut h = self.0.clone();
        h.update(label);
        let mut out = vec![0u8; 16 * n];
        h.finalize_xof().fill(&mut out);
        self.0.update(label);
        out.chunks(16).map(|c| u128::from_le_bytes(c.try_into().unwrap())).collect()
    }
}
