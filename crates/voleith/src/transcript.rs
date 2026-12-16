//! The Fiat-Shamir transcript: BLAKE3 over the statement, the parameters and every prover message.
use crate::vole::Iv;
use crate::{Params, Relation};

pub(crate) struct Transcript(blake3::Hasher);
impl Transcript {
    pub(crate) fn new<R: Relation>(p: &Params, rel: &R, msg: &[u8; 32], iv_pre: &[u8; 16]) -> Self {
        let mut h = blake3::Hasher::new();
        h.update(R::DOMAIN);
        for x in [p.tau, p.w_grind, p.t_open, p.dmax, p.crt as usize] {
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
    /// The words in little-endian order, as one input: BLAKE3 is the same however the input is split.
    pub(crate) fn absorb_words(&mut self, w: &[u64]) {
        let bytes: Vec<u8> = w.iter().flat_map(|x| x.to_le_bytes()).collect();
        self.0.update(&bytes);
    }
    /// The PRG's IV: a hash of `iv_pre` and of the statement, so that no two statements share one.
    pub(crate) fn iv(&self) -> Iv {
        let mut h = self.0.clone();
        h.update(b"iv");
        let mut out = [0u8; 16];
        h.finalize_xof().fill(&mut out);
        out
    }

    /// The key of the Delta challenge: a hash of the whole transcript.
    pub(crate) fn delta_key(&self) -> [u8; 32] {
        let mut h = self.0.clone();
        h.update(b"delta");
        *h.finalize().as_bytes()
    }

    /// The output stream of a challenge.
    pub(crate) fn challenge_stream(&mut self, label: &[u8]) -> blake3::OutputReader {
        let mut h = self.0.clone();
        h.update(label);
        self.0.update(label);
        h.finalize_xof()
    }

    pub(crate) fn challenge(&mut self, label: &[u8], n: usize) -> Vec<u128> {
        let mut out = vec![0u8; 16 * n];
        self.challenge_stream(label).fill(&mut out);
        out.chunks(16).map(|c| u128::from_le_bytes(c.try_into().unwrap())).collect()
    }
}
