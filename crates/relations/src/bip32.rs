//! The first step of BIP32, from the seed to the master key, as the statement: the experiment
//! `Bip32MasterDigest` of the pq-recovery work, on its own.
//!
//! The master key is `HMAC-SHA512(key = "Bitcoin seed", seed)_L`. The key is a constant, so the chaining values
//! after the key blocks are constants too, and with the inner digest `D = SHA512(key ^ ipad || seed)` as the
//! secret one compression is left: the outer one, on the block of `D`. The statement is "I know 64 bytes that the
//! outer hash takes to this master key", which is not knowledge of the seed; `D` is as secret as the master chain
//! code, which follows from it.

use sha2::{Digest, Sha512};
use voleith::Relation;
use voleith_gadgets::sha512::{self, BLOCK, IV};
use voleith_gadgets::{Bit, Core, Ctx, Out, Word64};

/// The order of secp256k1, big-endian.
const ORDER: [u8; 32] = [
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
    0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x41,
];

/// The key of the HMAC that takes a seed to the master key and its chain code.
pub const MASTER_KEY: &[u8] = b"Bitcoin seed";

/// Whether `k` is a private key: not zero and below the group order.
pub fn is_valid_key(k: &[u8; 32]) -> bool {
    k.iter().any(|b| *b != 0) && k[..] < ORDER[..]
}

/// The inner digest of the HMAC that makes the master key: `SHA512(MASTER_KEY ^ ipad || seed)`. It is the
/// secret of [`Bip32MasterDigest`].
pub fn master_digest(seed: &[u8]) -> [u8; 64] {
    let pad: Vec<u8> = (0..BLOCK).map(|i| MASTER_KEY.get(i).copied().unwrap_or(0) ^ 0x36).collect();
    Sha512::new().chain_update(pad).chain_update(seed).finalize().into()
}

/// The chaining value of the outer hash after its key block, `MASTER_KEY ^ opad`: a constant.
fn master_outer_state() -> [u64; 8] {
    let mut st = IV;
    let block: [u8; BLOCK] = std::array::from_fn(|i| MASTER_KEY.get(i).copied().unwrap_or(0) ^ 0x5c);
    sha512::compress(&mut st, &block);
    st
}

/// The master private key and chain code that the inner digest `d` gives: the outer hash of the HMAC.
pub fn master_from_digest(d: &[u8; 64]) -> ([u8; 32], [u8; 32]) {
    let mut st = master_outer_state();
    let mut block = [0u8; BLOCK];
    block[..64].copy_from_slice(d);
    block[64..].copy_from_slice(&sha512::padding(BLOCK + 64));
    sha512::compress(&mut st, &block);
    let i: Vec<u8> = st.iter().flat_map(|w| w.to_be_bytes()).collect();
    (i[..32].try_into().unwrap(), i[32..].try_into().unwrap())
}

/// Bit `i` (bit 7 of each byte first) of the witness, false where the verifier passes nothing.
fn wit_bit(wit: &[u8], i: usize) -> bool {
    wit.get(i / 8).is_some_and(|b| (b >> (7 - i % 8)) & 1 == 1)
}

/// The outer compression of `HMAC-SHA512("Bitcoin seed", seed)`, from its constant chaining value and the
/// secret inner digest `wit` (64 bytes), gives `master` as `I_L`.
fn master_circuit<C: Core>(ctx: &mut Ctx<C>, wit: &[u8], master: &[u8; 32]) {
    let il: Vec<Out<C::P, 64>> = master.chunks(8).map(|c| Out::Const(u64::from_be_bytes(c.try_into().unwrap()))).collect();
    let outer: Vec<Word64<C::P>> = master_outer_state().iter().map(|v| ctx.wide_const(*v)).collect();
    let mut block: Vec<Bit<C::P>> = (0..512).map(|i| Bit::V(ctx.core.input(wit_bit(wit, i)))).collect();
    block.extend(sha512::const_bits(&sha512::padding(BLOCK + 64)));
    sha512::compression(ctx, &outer, &block, Some(&il));
}

pub fn hmac_sha512(key: &[u8], data: &[u8]) -> [u8; 64] {
    assert!(key.len() <= BLOCK);
    let pad = |x: u8| -> Vec<u8> { (0..BLOCK).map(|i| key.get(i).copied().unwrap_or(0) ^ x).collect() };
    let inner = Sha512::new().chain_update(pad(0x36)).chain_update(data).finalize();
    Sha512::new().chain_update(pad(0x5c)).chain_update(inner).finalize().into()
}

/// The prover knows the inner digest of `HMAC-SHA512("Bitcoin seed", seed)`, 64 bytes that the outer hash takes
/// to the master private key. The witness is what [`master_digest`] gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bip32MasterDigest {
    pub master: [u8; 32],
}

impl Relation for Bip32MasterDigest {
    type Witness = [u8];
    /// The same as in pq-recovery (PR 15), so that proofs stay compatible with it.
    const DOMAIN: &'static [u8] = b"voleith bip32-master-digest v1";
    fn public_inputs(&self) -> Vec<u8> {
        self.master.to_vec()
    }
    fn is_valid(&self) -> bool {
        is_valid_key(&self.master)
    }
    fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, witness: Option<&[u8]>) {
        master_circuit(ctx, witness.unwrap_or(&[]), &self.master)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use voleith::Params;

    fn hex(s: &str) -> Vec<u8> {
        (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
    }

    /// The digest route to the master key is the HMAC: test vector 1 of BIP32 and other seeds.
    #[test]
    fn master_from_digest_is_the_hmac() {
        let seed = hex("000102030405060708090a0b0c0d0e0f");
        let (k, c) = master_from_digest(&master_digest(&seed));
        assert_eq!(k.to_vec(), hex("e8f32e723decf4051aefac8e2c93c9c5b214313817cdb01a1494b917c8436b35"));
        assert_eq!(c.to_vec(), hex("873dff81c02f525623fd1fe5167eac3a55a049de3d314bb42ee227ffed37d508"));
        for len in [16usize, 32, 64] {
            let seed = vec![len as u8; len];
            let i = hmac_sha512(MASTER_KEY, &seed);
            let (k, c) = master_from_digest(&master_digest(&seed));
            assert_eq!([&k[..], &c[..]].concat(), i.to_vec());
        }
    }

    #[test]
    fn key_range() {
        assert!(!is_valid_key(&[0; 32]));
        assert!(!is_valid_key(&ORDER));
        let mut below = ORDER;
        below[31] -= 1;
        assert!(is_valid_key(&below));
        assert!(is_valid_key(&[1; 32]));
    }

    /// The circuit holds for the honest digest at both budgets, and proofs verify and are bound to the
    /// statement and the message.
    #[test]
    fn prove_verify_and_soundness() {
        let seed = hex("000102030405060708090a0b0c0d0e0f");
        let d = master_digest(&seed);
        let rel = Bip32MasterDigest { master: master_from_digest(&d).0 };
        let msg = [7u8; 32];
        for p in [Params::FAST, Params { dmax: 10, ..Params::FAST }] {
            let (w, _, ok) = voleith::witness(&p, &rel, Some(&d[..]));
            assert!(ok);
            let mut bad = d;
            bad[5] ^= 1;
            assert!(!voleith::witness(&p, &rel, Some(&bad[..])).2, "another digest satisfies the circuit");
            let pf = voleith::prove(&p, &rel, &d[..], &msg);
            assert!(voleith::verify(&p, &rel, &msg, &pf));
            assert!(!voleith::verify(&p, &rel, &[8u8; 32], &pf), "accepted for another message");
            let mut other = rel;
            other.master[0] ^= 1;
            assert!(!voleith::verify(&p, &other, &msg, &pf), "accepted for another master key");
            assert!(w.len() > 512);
        }
    }
}
