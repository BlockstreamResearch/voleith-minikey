//! `SHA256(m) = digest` for a secret message `m` of public length that fits one block.

use voleith::Relation;
use voleith_gadgets::sha256::{IV, assert_compress, block_words};
use voleith_gadgets::{Bit, Core, Ctx};

/// The prover knows a message of `len` bytes whose SHA-256 is `digest`. One compression
/// block, so `len <= 55`; the length is public.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sha256Preimage {
    pub len: usize,
    pub digest: [u8; 32],
}

impl Sha256Preimage {
    /// Longest message that fits one block with its padding.
    pub const MAX_LEN: usize = 55;
}

impl Relation for Sha256Preimage {
    type Witness = [u8];
    /// Kept from the minikey prover, so that its proofs stay valid.
    const DOMAIN: &'static [u8] = b"minikey-voleith v2";
    /// The middle of the circuit is about round 30 of the compression: words that depend on every message
    /// word, and that the public digest does not give without the message (unlike the last rounds).
    fn witness_labels(&self) -> bool {
        true
    }

    fn public_inputs(&self) -> Vec<u8> {
        let mut out = (self.len as u64).to_le_bytes().to_vec();
        out.extend_from_slice(&self.digest);
        out
    }

    fn is_valid(&self) -> bool {
        self.len <= Self::MAX_LEN
    }

    /// The message bytes are committed inputs, the padding is constant, and the output is
    /// fixed to the public digest.
    fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, witness: Option<&[u8]>) {
        let (len, msg) = (self.len, witness.unwrap_or(&[]));
        assert!(len <= Self::MAX_LEN);
        // Message block: message bytes are committed inputs, the rest is padding.
        let mut block: Vec<Bit<C::P>> = Vec::with_capacity(512); // big-endian byte order, bit 7 first
        let mut bytes = [0u8; 64];
        bytes[len] = 0x80;
        bytes[56..].copy_from_slice(&((len as u64) * 8).to_be_bytes());
        for (j, &byte) in bytes.iter().enumerate() {
            for bit in (0..8).rev() {
                if j < len {
                    let v = msg.get(j).is_some_and(|m| (m >> bit) & 1 == 1);
                    block.push(Bit::V(ctx.core.input(v)));
                } else {
                    block.push(Bit::C((byte >> bit) & 1 == 1));
                }
            }
        }
        let out: [u32; 8] =
            std::array::from_fn(|j| u32::from_be_bytes(self.digest[4 * j..4 * j + 4].try_into().unwrap()));
        assert_compress(ctx, &IV, block_words(&block), &out);
    }
}
