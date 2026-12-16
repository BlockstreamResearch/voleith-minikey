//! One step of a BIP32 derivation as the statement: for outputs whose public key is already known.
//!
//! Once discrete logarithms are easy, a published public key gives its private key to everyone, and a proof of
//! knowledge of either protects nothing. What an attacker still lacks is the wallet's secret above the key: the
//! chain code of the parent, from which the key was derived as
//!
//! ```text
//! I = HMAC-SHA512(key = chain code, data),   child = I_L + parent  (mod n)
//! data = 0x00 || parent || index       (hardened, index >= 2^31)
//! data = ser_P(parent * G) || index    (otherwise)
//! ```
//!
//! [`Bip32Hop`] shows the private keys `child` and `parent` and the index. Whoever checks it computes the
//! public key `child * G` of the output, the HMAC input `data` and `I_L = child - parent mod n` on its own, with
//! ordinary curve arithmetic; the proof then says "I know the chain code under which `data` gives `I_L`". Only
//! HMAC-SHA512 is in the circuit, and its message is public.
//!
//! Showing `parent` gives the attacker of this model nothing: `parent * G` has to be shown anyway, as it is
//! hashed, and its logarithm is then easy. Neither the chain code nor `I_R`, the chain code of the child, appears.
//!
//! Each relation comes in two forms, by how much of HMAC is proved:
//!
//! * with the chain code as the secret, all four compressions of HMAC-SHA512 are in the circuit;
//! * with `midstate`, the secret is the pair of chaining values after the two key blocks (`key ^ ipad`,
//!   `key ^ opad`). Two compressions are left: the one that takes `data` and the outer one. Nothing ties the
//!   two values to a common key, so soundness asks more of SHA-512: that its compression function is hard to
//!   invert for a chaining value of the attacker's choice.
//!
//! For a hardened index the parent's private key is itself the HMAC input, so it can stay secret:
//! [`Bip32HardenedHop`] shows only the child's private key and the index, and adds `I_L + parent = child (mod n)`
//! to the circuit.
//!
//! [`Bip32MasterDigest`] is an experiment on the first step instead of the last: the master key is
//! `HMAC-SHA512(key = "Bitcoin seed", seed)_L`. The key is a constant, so the chaining values after the key blocks
//! are constants too, and with the inner digest `D = SHA512(key ^ ipad || seed)` as the secret one compression
//! is left: the outer one, on the block of `D`. The statement is "I know 64 bytes that the outer hash takes to
//! this master key", which is not knowledge of the seed; `D` is as secret as the master chain code, which
//! follows from it. Nothing is free here as `parent` is below: the chaining value is fixed.
//!
//! Proving the outer compression alone would not do for a derived key: the inner digest would be a free secret,
//! `data` and with it `parent` would not enter the proof, and any `parent` could be made to fit.

use num_bigint::BigUint;
use sha2::{Digest, Sha512};
use voleith::Relation;
use voleith_gadgets::secp256k1::{order, wide_sum};
use voleith_gadgets::sha512::{self, BLOCK, IV};
use voleith_gadgets::{Bit, Core, Ctx, Out, Word64};

/// Indices from here on are hardened.
pub const HARDENED: u32 = 1 << 31;
/// Bytes of the HMAC input of a derivation: 33 for the parent and 4 for the index.
pub const DATA_LEN: usize = 37;

/// The public part of a spend: the private key of the output, the private key it was derived from, and the index.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChildKey {
    pub child: [u8; 32],
    pub parent: [u8; 32],
    pub index: u32,
}

fn scalar(b: &[u8; 32]) -> Option<BigUint> {
    let v = BigUint::from_bytes_be(b);
    (v != BigUint::ZERO && v < order()).then_some(v)
}

fn bytes32(v: &BigUint) -> [u8; 32] {
    let b = v.to_bytes_be();
    let mut out = [0u8; 32];
    out[32 - b.len()..].copy_from_slice(&b);
    out
}

/// The serialized public key of any valid private key.
pub fn public_key(sk: &[u8; 32], compressed: bool) -> Option<Vec<u8>> {
    use k256::elliptic_curve::PrimeField;
    use k256::elliptic_curve::sec1::ToEncodedPoint;
    scalar(sk)?;
    let s = Option::<k256::Scalar>::from(k256::Scalar::from_repr((*sk).into()))?;
    Some((k256::ProjectivePoint::GENERATOR * s).to_affine().to_encoded_point(compressed).as_bytes().to_vec())
}

impl ChildKey {
    pub fn to_bytes(&self) -> [u8; 68] {
        let mut out = [0u8; 68];
        out[..32].copy_from_slice(&self.child);
        out[32..64].copy_from_slice(&self.parent);
        out[64..].copy_from_slice(&self.index.to_be_bytes());
        out
    }

    pub fn from_bytes(b: &[u8; 68]) -> ChildKey {
        ChildKey {
            child: b[..32].try_into().unwrap(),
            parent: b[32..64].try_into().unwrap(),
            index: u32::from_be_bytes(b[64..].try_into().unwrap()),
        }
    }

    /// What the circuit is given: `I_L = child - parent mod n` and the HMAC input of the derivation.
    /// `None` if a key is zero or not below the group order, or if the two are equal.
    pub fn hmac_inputs(&self) -> Option<([u8; 32], [u8; DATA_LEN])> {
        let (child, parent) = (scalar(&self.child)?, scalar(&self.parent)?);
        let n = order();
        let il = (child + &n - parent) % &n;
        if il == BigUint::ZERO {
            return None;
        }
        let mut data = [0u8; DATA_LEN];
        if self.index >= HARDENED {
            data[1..33].copy_from_slice(&self.parent);
        } else {
            data[..33].copy_from_slice(&public_key(&self.parent, true)?);
        }
        data[33..].copy_from_slice(&self.index.to_be_bytes());
        Some((bytes32(&il), data))
    }

    /// The public key of the output, which whoever checks the proof hashes and compares with the output.
    pub fn public_key(&self, compressed: bool) -> Option<Vec<u8>> {
        public_key(&self.child, compressed)
    }
}

/// The key of the HMAC that takes a seed to the master key and its chain code.
pub const MASTER_KEY: &[u8] = b"Bitcoin seed";

/// Whether `k` is a private key: not zero and below the group order.
pub fn is_valid_key(k: &[u8; 32]) -> bool {
    scalar(k).is_some()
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

/// The experiment on the master key: the outer compression of `HMAC-SHA512("Bitcoin seed", seed)`, from its
/// constant chaining value and the secret inner digest `wit` (64 bytes), gives `master` as `I_L`.
fn master_circuit<C: Core>(ctx: &mut Ctx<C>, wit: &[u8], master: &[u8; 32]) {
    let il: Vec<Out<C::P, 64>> =
        master.chunks(8).map(|c| Out::Const(u64::from_be_bytes(c.try_into().unwrap()))).collect();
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

/// The private child key and its chain code, as BIP32's `CKDpriv` gives them. `None` where BIP32 says the index
/// is invalid: `I_L` not below the group order, or a zero key.
pub fn ckd_priv(parent: &[u8; 32], chain_code: &[u8; 32], index: u32) -> Option<([u8; 32], [u8; 32])> {
    let k = scalar(parent)?;
    let mut data = Vec::with_capacity(DATA_LEN);
    if index >= HARDENED {
        data.push(0);
        data.extend_from_slice(parent);
    } else {
        data.extend(public_key(parent, true)?);
    }
    data.extend(index.to_be_bytes());
    let i = hmac_sha512(chain_code, &data);
    let n = order();
    let il = BigUint::from_bytes_be(&i[..32]);
    let child = (&il + k) % &n;
    (il < n && child != BigUint::ZERO).then(|| (bytes32(&child), i[32..].try_into().unwrap()))
}

/// The chaining values of SHA-512 after the blocks `key ^ ipad` and `key ^ opad`, as 2 x 64 big-endian bytes:
/// the secret of the midstate relations.
pub fn midstates(chain_code: &[u8; 32]) -> [u8; 128] {
    let mut out = [0u8; 128];
    for (half, x) in [0x36u8, 0x5c].into_iter().enumerate() {
        let mut block = [x; BLOCK];
        block.iter_mut().zip(chain_code).for_each(|(b, k)| *b ^= k);
        let mut st = IV;
        sha512::compress(&mut st, &block);
        for (j, w) in st.iter().enumerate() {
            out[64 * half + 8 * j..][..8].copy_from_slice(&w.to_be_bytes());
        }
    }
    out
}

/// The witness of [`Bip32Hop`] for a chain code: the chain code itself, or with `midstate` its two chaining values.
pub fn witness_of(midstate: bool, chain_code: &[u8; 32]) -> Vec<u8> {
    if midstate { midstates(chain_code).to_vec() } else { chain_code.to_vec() }
}

/// Bit `i` (bit 7 of each byte first) of the witness, false where the verifier passes nothing.
fn wit_bit(wit: &[u8], i: usize) -> bool {
    wit.get(i / 8).is_some_and(|b| (b >> (7 - i % 8)) & 1 == 1)
}

/// The public part of a spend with the parent kept secret: the private key of the output and its index, which
/// is hardened.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HardenedKey {
    pub child: [u8; 32],
    pub index: u32,
}

impl HardenedKey {
    pub fn to_bytes(&self) -> [u8; 36] {
        let mut out = [0u8; 36];
        out[..32].copy_from_slice(&self.child);
        out[32..].copy_from_slice(&self.index.to_be_bytes());
        out
    }

    pub fn from_bytes(b: &[u8; 36]) -> HardenedKey {
        HardenedKey { child: b[..32].try_into().unwrap(), index: u32::from_be_bytes(b[32..].try_into().unwrap()) }
    }

    /// Whether the key is a valid private key and the index hardened.
    pub fn is_valid(&self) -> bool {
        scalar(&self.child).is_some() && self.index >= HARDENED
    }

    /// The public key of the output.
    pub fn public_key(&self, compressed: bool) -> Option<Vec<u8>> {
        public_key(&self.child, compressed)
    }
}

/// The witness of [`Bip32HardenedHop`]: the chain code or the midstates, then the parent's private key.
pub fn hardened_witness_of(midstate: bool, parent: &[u8; 32], chain_code: &[u8; 32]) -> Vec<u8> {
    let mut wit = witness_of(midstate, chain_code);
    wit.extend_from_slice(parent);
    wit
}

/// The two chaining values that the last two compressions of HMAC start from: free words with `midstate`, and
/// otherwise the compressions of the key blocks of a committed 32-byte key. `wit` starts with that secret.
fn key_states<C: Core>(ctx: &mut Ctx<C>, wit: &[u8], midstate: bool) -> [Vec<Word64<C::P>>; 2] {
    if midstate {
        // Sixteen free words.
        std::array::from_fn(|half| {
            (0..8)
                .map(|j| std::array::from_fn(|i| Bit::V(ctx.core.input(wit_bit(wit, 512 * half + 64 * j + 63 - i)))))
                .collect()
        })
    } else {
        let iv: Vec<Word64<C::P>> = IV.iter().map(|v| ctx.wide_const(*v)).collect();
        let k: Vec<Bit<C::P>> = (0..256).map(|i| Bit::V(ctx.core.input(wit_bit(wit, i)))).collect();
        [0x36u8, 0x5c].map(|x| {
            let mut block = sha512::const_bits(&[x; BLOCK]);
            for (b, kb) in block.iter_mut().zip(&k) {
                *b = ctx.xor(b, kb);
            }
            sha512::compression(ctx, &iv, &block, None)
        })
    }
}

/// The hardened relation: for a secret parent key `k` and a secret HMAC key,
/// `HMAC-SHA512(key, 0x00 || k || index)_L + k = child (mod n)`.
/// `wit` is the chain code (or with `midstate` the two chaining values) followed by `k`.
///
/// `I_L` is not computed and then added: the circuit commits `t` with `t + k = child + beta n` for a committed
/// bit `beta`, an addition of 257 bits, and checks the first four words of the HMAC against `t`. Neither `k` nor
/// `t` is reduced: a `k` not below `n` only gives the prover another way to write a key it must know.
fn hardened_circuit<C: Core>(ctx: &mut Ctx<C>, wit: &[u8], key: &HardenedKey, midstate: bool) {
    assert!(key.is_valid(), "an invalid statement reached the circuit");
    let [inner, outer] = key_states(ctx, wit, midstate);
    let at = if midstate { 1024 } else { 256 };
    // The parent key, most significant bit first as it is hashed.
    let k: Vec<Bit<C::P>> = (0..256).map(|i| Bit::V(ctx.core.input(wit_bit(wit, at + i)))).collect();
    let n = order();
    let child = BigUint::from_bytes_be(&key.child);
    let kv = k.iter().fold(BigUint::ZERO, |a, b| (a << 1) | BigUint::from(ctx.val(b) as u8));
    let borrow = kv > child;
    let total = &child + if borrow { n.clone() } else { BigUint::ZERO };
    let tv = if total >= kv { total - kv } else { BigUint::ZERO };
    // Least significant bit first.
    let t: Vec<Bit<C::P>> = (0..256).map(|i| Bit::V(ctx.core.input(tv.bit(i)))).collect();
    let beta = Bit::V(ctx.core.input(borrow));
    // t + k + beta (2^256 - n) = child + beta 2^256
    let fold: BigUint = (BigUint::from(1u8) << 256usize) - &n;
    let fold: Vec<Bit<C::P>> =
        (0..fold.bits()).map(|i| if fold.bit(i) { beta.clone() } else { Bit::C(false) }).collect();
    let k_le: Vec<Bit<C::P>> = k.iter().rev().cloned().collect();
    let out: Vec<Bit<C::P>> = (0..256).map(|i| Bit::C(child.bit(i))).chain([beta]).collect();
    wide_sum(ctx, &[(0, t.as_slice()), (0, k_le.as_slice()), (0, fold.as_slice())], 0, &out);

    let mut block: Vec<Bit<C::P>> = sha512::const_bits(&[0]);
    block.extend(k);
    block.extend(sha512::const_bits(&key.index.to_be_bytes()));
    block.extend(sha512::const_bits(&sha512::padding(BLOCK + DATA_LEN)));
    let digest = sha512::compression(ctx, &inner, &block, None);
    let mut block = sha512::word_bits(&digest);
    block.extend(sha512::const_bits(&sha512::padding(BLOCK + 64)));
    // Word j of I_L holds bits 64 (3 - j) .. of t.
    let words: Vec<Word64<C::P>> = (0..4).map(|j| std::array::from_fn(|i| t[64 * (3 - j) + i].clone())).collect();
    let known: Vec<Out<C::P, 64>> = words.iter().map(Out::Word).collect();
    sha512::compression(ctx, &outer, &block, Some(&known));
}

/// The relation: HMAC-SHA512 under the secret key gives the statement's `I_L` for its `data`.
/// `wit` is the chain code, or with `midstate` the two chaining values; the verifier passes nothing.
fn hop_circuit<C: Core>(ctx: &mut Ctx<C>, wit: &[u8], key: &ChildKey, midstate: bool) {
    let (il, data) = key.hmac_inputs().expect("an invalid statement reached the circuit");
    let il: Vec<Out<C::P, 64>> = il.chunks(8).map(|c| Out::Const(u64::from_be_bytes(c.try_into().unwrap()))).collect();
    let [inner, outer] = key_states(ctx, wit, midstate);
    // The inner hash ends with the block of `data`, which is all constants.
    let mut block = sha512::const_bits(&data);
    block.extend(sha512::const_bits(&sha512::padding(BLOCK + DATA_LEN)));
    let digest = sha512::compression(ctx, &inner, &block, None);
    // The outer hash ends with the block of the inner digest. Only I_L is checked; I_R stays out.
    let mut block = sha512::word_bits(&digest);
    block.extend(sha512::const_bits(&sha512::padding(BLOCK + 64)));
    sha512::compression(ctx, &outer, &block, Some(&il));
}

/// The last hop of a derivation with both private keys public: the prover knows the parent's chain code, or
/// with `midstate` the two HMAC chaining values, under which BIP32 derives `key.child` from `key.parent`.
/// The witness is what [`witness_of`] gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bip32Hop {
    pub key: ChildKey,
    pub midstate: bool,
}

impl Relation for Bip32Hop {
    type Witness = [u8];
    const DOMAIN: &'static [u8] = b"voleith bip32-hop v1";
    fn public_inputs(&self) -> Vec<u8> {
        [&[self.midstate as u8][..], &self.key.to_bytes()].concat()
    }
    fn is_valid(&self) -> bool {
        self.key.hmac_inputs().is_some()
    }
    fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, witness: Option<&[u8]>) {
        hop_circuit(ctx, witness.unwrap_or(&[]), &self.key, self.midstate)
    }
}

/// A hardened last hop with the parent's private key secret as well. The witness is what
/// [`hardened_witness_of`] gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bip32HardenedHop {
    pub key: HardenedKey,
    pub midstate: bool,
}

impl Relation for Bip32HardenedHop {
    type Witness = [u8];
    const DOMAIN: &'static [u8] = b"voleith bip32-hardened-hop v1";
    fn public_inputs(&self) -> Vec<u8> {
        [&[self.midstate as u8][..], &self.key.to_bytes()].concat()
    }
    fn is_valid(&self) -> bool {
        self.key.is_valid()
    }
    fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, witness: Option<&[u8]>) {
        hardened_circuit(ctx, witness.unwrap_or(&[]), &self.key, self.midstate)
    }
}

/// The experiment on the first step: the prover knows the inner digest of `HMAC-SHA512("Bitcoin seed", seed)`,
/// 64 bytes that the outer hash takes to the master private key. The witness is what [`master_digest`] gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bip32MasterDigest {
    pub master: [u8; 32],
}

impl Relation for Bip32MasterDigest {
    type Witness = [u8];
    const DOMAIN: &'static [u8] = b"voleith bip32-master-digest v1";
    /// The middle of the circuit is about round 40 of the SHA-512 compression on the secret inner digest.
    fn witness_labels(&self) -> bool {
        true
    }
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

    /// Test vector 1 of BIP32: the master key from the seed, then m/0' (hardened) and m/0'/1.
    #[test]
    fn bip32_test_vector_1() {
        let m = hmac_sha512(b"Bitcoin seed", &hex("000102030405060708090a0b0c0d0e0f"));
        assert_eq!(m[..32], hex("e8f32e723decf4051aefac8e2c93c9c5b214313817cdb01a1494b917c8436b35"));
        assert_eq!(m[32..], hex("873dff81c02f525623fd1fe5167eac3a55a049de3d314bb42ee227ffed37d508"));
        let (k, c) = ckd_priv(m[..32].try_into().unwrap(), m[32..].try_into().unwrap(), HARDENED).unwrap();
        assert_eq!(k.to_vec(), hex("edb2e14f9ee77d26dd93b4ecede8d16ed408ce149b6cd80b0715a2d911a0afea"));
        assert_eq!(c.to_vec(), hex("47fdacbd0f1097043b78c63c20c34ef4ed9a111d980047ad16282c7ae6236141"));
        let (k1, c1) = ckd_priv(&k, &c, 1).unwrap();
        assert_eq!(k1.to_vec(), hex("3c6cb8d0f6a264c91ea8b5030fadaa8e538b020f0a387421a12de9319dc93368"));
        assert_eq!(c1.to_vec(), hex("2a7857631386ba23dacac34180dd1983734e444fdbf774041578e9b6adb37c19"));
        // The statement of that hop recovers I_L and the HMAC input.
        let key = ChildKey { child: k1, parent: k, index: 1 };
        let (il, data) = key.hmac_inputs().unwrap();
        assert_eq!(hmac_sha512(&c, &data)[..32], il);
    }

    /// The midstates continue to the same HMAC.
    #[test]
    fn midstates_give_the_hmac() {
        let chain = [7u8; 32];
        let data = [9u8; DATA_LEN];
        let ms = midstates(&chain);
        let state = |b: &[u8]| -> [u64; 8] {
            std::array::from_fn(|j| u64::from_be_bytes(b[8 * j..8 * j + 8].try_into().unwrap()))
        };
        let finish = |mut st: [u64; 8], msg: &[u8]| -> Vec<u8> {
            let mut block = msg.to_vec();
            block.extend(sha512::padding(BLOCK + msg.len()));
            sha512::compress(&mut st, &block.try_into().unwrap());
            st.iter().flat_map(|w| w.to_be_bytes()).collect()
        };
        let inner = finish(state(&ms[..64]), &data);
        assert_eq!(finish(state(&ms[64..]), &inner), hmac_sha512(&chain, &data).to_vec());
    }
}
