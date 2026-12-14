//! Hashes of a serialized secp256k1 public key, for outputs that show only a hash of it.
//!
//! The key is the witness and has a public length: 33 bytes with prefix 02 or 03, or 65 with prefix 04. The
//! prefix is part of the relation: its fixed bits are constants of the circuit. That the bytes encode a point of
//! the curve is not checked; [`PrivkeyHash160`] computes the point instead.

use voleith::Relation;
use voleith_gadgets::{ripemd160, secp256k1, sha256};
use voleith_gadgets::{Bit, Core, Ctx, Word};

/// Length of a compressed key.
pub const COMPRESSED_LEN: usize = 33;
/// Length of an uncompressed key.
pub const UNCOMPRESSED_LEN: usize = 65;

/// Whether `len` is the length of a serialized secp256k1 public key.
pub fn is_valid_len(len: usize) -> bool {
    len == COMPRESSED_LEN || len == UNCOMPRESSED_LEN
}

/// The bits of a key of `len` bytes, bit 7 of each byte first: committed inputs, except for the bits that the
/// prefix fixes.
fn key_bits<C: Core>(ctx: &mut Ctx<C>, len: usize, key: &[u8]) -> Vec<Bit<C::P>> {
    let mut bits = Vec::with_capacity(8 * len);
    for j in 0..len {
        for bit in (0..8).rev() {
            let fixed = match (j, len) {
                (0, COMPRESSED_LEN) => (bit > 0).then_some(bit == 1),
                (0, UNCOMPRESSED_LEN) => Some(bit == 2),
                _ => None,
            };
            bits.push(match fixed {
                Some(b) => Bit::C(b),
                None => Bit::V(ctx.core.input(key.get(j).is_some_and(|m| (m >> bit) & 1 == 1))),
            });
        }
    }
    bits
}

/// `RIPEMD160(SHA256(pk)) = hash` for a secret key `pk` of `len` bytes: both hashes are in the circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PubkeyHash160 {
    pub len: usize,
    pub hash: [u8; 20],
}

impl Relation for PubkeyHash160 {
    type Witness = [u8];
    const DOMAIN: &'static [u8] = b"voleith pubkey-hash160 v1";
    fn public_inputs(&self) -> Vec<u8> {
        [&(self.len as u64).to_le_bytes()[..], &self.hash].concat()
    }
    fn is_valid(&self) -> bool {
        is_valid_len(self.len)
    }
    fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, witness: Option<&[u8]>) {
        let bits = key_bits(ctx, self.len, witness.unwrap_or(&[]));
        let digest = sha256::hash(ctx, bits, None);
        ripemd160::hash_of_sha256(ctx, &digest, &self.hash);
    }
}

/// `SHA256(pk) = digest` for a secret key `pk` of `len` bytes. Whoever checks the proof applies RIPEMD-160 to
/// the digest itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PubkeySha256 {
    pub len: usize,
    pub digest: [u8; 32],
}

impl Relation for PubkeySha256 {
    type Witness = [u8];
    const DOMAIN: &'static [u8] = b"voleith pubkey-sha256 v1";
    fn public_inputs(&self) -> Vec<u8> {
        [&(self.len as u64).to_le_bytes()[..], &self.digest].concat()
    }
    fn is_valid(&self) -> bool {
        is_valid_len(self.len)
    }
    fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, witness: Option<&[u8]>) {
        let bits = key_bits(ctx, self.len, witness.unwrap_or(&[]));
        sha256::hash(ctx, bits, Some(&self.digest));
    }
}

/// `RIPEMD160(d) = hash` for a secret 32-byte `d`, meant to be `SHA256(pk)`. Any 32 bytes satisfy it: the
/// statement says nothing about a key, and `d` must stay as secret as the key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ripemd160Preimage {
    pub hash: [u8; 20],
}

impl Relation for Ripemd160Preimage {
    type Witness = [u8];
    const DOMAIN: &'static [u8] = b"voleith ripemd160-preimage v1";
    fn public_inputs(&self) -> Vec<u8> {
        self.hash.to_vec()
    }
    fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, witness: Option<&[u8]>) {
        let d = witness.unwrap_or(&[]);
        let bits: Vec<Bit<C::P>> =
            (0..256).map(|i| Bit::V(ctx.core.input(d.get(i / 8).is_some_and(|m| (m >> (7 - i % 8)) & 1 == 1)))).collect();
        // The digest as SHA-256 writes it: big-endian words, so bit i of word j is bit 32j + 31 - i.
        let digest: [Word<C::P>; 8] = std::array::from_fn(|j| std::array::from_fn(|i| bits[32 * j + 31 - i].clone()));
        ripemd160::hash_of_sha256(ctx, &digest, &self.hash);
    }
}

/// `RIPEMD160(SHA256(x * G)) = hash` for a secret private key `x` (32 bytes, big-endian), the public key
/// serialized in `len` bytes: the scalar multiplication on secp256k1 and both hashes are in the circuit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrivkeyHash160 {
    pub len: usize,
    pub hash: [u8; 20],
}

impl Relation for PrivkeyHash160 {
    type Witness = [u8];
    const DOMAIN: &'static [u8] = b"voleith privkey-hash160 v1";
    fn public_inputs(&self) -> Vec<u8> {
        [&(self.len as u64).to_le_bytes()[..], &self.hash].concat()
    }
    fn is_valid(&self) -> bool {
        is_valid_len(self.len)
    }
    fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, witness: Option<&[u8]>) {
        let bits = secp256k1::public_key_bits(ctx, witness.unwrap_or(&[]), self.len);
        let digest = sha256::hash(ctx, bits, None);
        ripemd160::hash_of_sha256(ctx, &digest, &self.hash);
    }
}
