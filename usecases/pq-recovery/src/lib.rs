//! VOLE-in-the-head zero-knowledge proofs for Bitcoin outputs once elliptic-curve signatures are broken.
//!
//! For an output that shows only a hash of its public key, the key is the last secret:
//!
//! * [`Kind::Hash160`]: knowledge of `pk` with `RIPEMD160(SHA256(pk)) = h`;
//! * [`Kind::Sha256`]: knowledge of `pk` with `SHA256(pk) = d`, RIPEMD-160 left to whoever checks;
//! * [`Kind::Ripemd160`]: knowledge of `d` with `RIPEMD160(d) = h`;
//! * [`Kind::PrivKey`]: knowledge of the private key `x` with `RIPEMD160(SHA256(x * G)) = h` ([`prove_privkey`]).
//!
//! For an output whose public key is already known, the secret is the chain code that derived it with BIP32
//! ([`prove_bip32`]); see [`bip32`]. [`prove_master`] is an experiment on the first step of a derivation.
//!
//! The relations are those of `voleith-relations`; this crate adds the key formats, the out-of-circuit
//! hashes and a statement that names the relation and carries the message.
//!
//! ```
//! use voleith_pq_recovery::{prove, verify, Kind, Params, Proof};
//!
//! let pk = voleith_pq_recovery::pubkey::GENERATOR;
//! let msg = [0x42; 32];
//! let p = Params::FAST;
//! let (statement, proof) = prove(&p, Kind::Hash160, &pk, &msg).unwrap();
//! assert!(verify(&p, &statement, &proof));
//!
//! let bytes = proof.to_bytes();
//! let back = Proof::from_bytes(&p, &statement, &bytes).unwrap();
//! assert!(verify(&p, &statement, &back));
//! ```
//!
//! Research prototype: not audited, not constant time.

pub mod pubkey;
mod statement;

pub use pubkey::Error;
pub use statement::{Kind, Statement, Target};
pub use voleith::{Params, Proof};
pub use voleith_gadgets::secp256k1;
pub use voleith_relations::bip32;

use bip32::{ChildKey, HardenedKey};
use voleith::{Layout, Relation};
use voleith_gadgets::{Core, Ctx};

/// The secret that the circuit of `kind` takes for the key `pk`, and the length that its statement shows:
/// the key and its length, or for [`Kind::Ripemd160`] the digest `SHA256(pk)` and no length at all (zero).
pub fn witness_of(kind: Kind, pk: &[u8]) -> (Vec<u8>, usize) {
    match kind {
        Kind::Hash160 | Kind::Sha256 => (pk.to_vec(), pk.len()),
        Kind::Ripemd160 => (pubkey::sha256(pk).to_vec(), 0),
        _ => panic!("the witness of {kind:?} is not the public key"),
    }
}

/// Proves in zero knowledge that the prover knows a public key `pk` whose hash under `kind` is the
/// statement's target, bound to `msg`. Returns the public statement and the proof.
///
/// Fails for a key of the wrong length or prefix. Panics if `p` is not [valid](Params::is_valid).
pub fn prove(p: &Params, kind: Kind, pk: &[u8], msg: &[u8; 32]) -> Result<(Statement, Proof), Error> {
    assert!(kind != Kind::PrivKey, "a proof from the private key is made by prove_privkey");
    assert!(matches!(kind, Kind::Hash160 | Kind::Sha256 | Kind::Ripemd160), "a proof for a derived key is made by prove_bip32");
    pubkey::check_format(pk)?;
    let (wit, len) = witness_of(kind, pk);
    let st = Statement { target: Target::of(kind, pk), msg: *msg, pk_len: len };
    Ok((st, voleith::prove(p, &st, &wit, msg)))
}

/// Proves in zero knowledge that the prover knows a private key `sk` (big-endian) whose public key, serialized
/// compressed or not, has the HASH160 of the statement's target, bound to `msg`: [`Kind::PrivKey`].
///
/// The first call builds the tables of the scalar multiplication. Fails for a key that is zero, not below the
/// group order, or one of the few just below it that the circuit leaves out: those whose top 127 bits are all
/// ones. Panics if `p` is not [valid](Params::is_valid).
pub fn prove_privkey(p: &Params, sk: &[u8; 32], compressed: bool, msg: &[u8; 32]) -> Result<(Statement, Proof), Error> {
    let pk = secp256k1::public_key(sk, compressed).ok_or(Error::BadPrivateKey)?;
    let st = Statement { target: Target::PrivKey(pubkey::hash160(&pk)), msg: *msg, pk_len: pk.len() };
    Ok((st, voleith::prove(p, &st, sk, msg)))
}

/// Proves in zero knowledge that the prover knows the chain code under which BIP32 derives a child key from the
/// private key `parent` at `index`, bound to `msg`. With [`Kind::Bip32`] or [`Kind::Bip32Midstate`] the
/// statement shows the private keys of the child and of the parent. With [`Kind::Bip32Hardened`] or
/// [`Kind::Bip32HardenedMidstate`], for a hardened index only, the parent's key is a secret of the proof and
/// the statement shows the child's key alone. All are for outputs whose public key is already known. See [`bip32`].
///
/// Fails if `parent` is not a valid private key, BIP32 has no child at this index, or a hardened kind is
/// given an index that is not hardened.
/// Panics if `p` is not [valid](Params::is_valid).
pub fn prove_bip32(p: &Params, kind: Kind, parent: &[u8; 32], chain_code: &[u8; 32], index: u32, msg: &[u8; 32]) -> Result<(Statement, Proof), Error> {
    assert!(kind != Kind::MasterDigest, "the experiment on the master key is made by prove_master");
    let midstate = matches!(kind, Kind::Bip32Midstate | Kind::Bip32HardenedMidstate);
    let hardened = matches!(kind, Kind::Bip32Hardened | Kind::Bip32HardenedMidstate);
    if hardened && index < bip32::HARDENED {
        return Err(Error::NotHardened);
    }
    let (child, _) = bip32::ckd_priv(parent, chain_code, index).ok_or(Error::BadPrivateKey)?;
    let (target, wit) = if hardened {
        (Target::bip32_hardened(kind, &HardenedKey { child, index }), bip32::hardened_witness_of(midstate, parent, chain_code))
    } else {
        (Target::bip32(kind, &ChildKey { child, parent: *parent, index }), bip32::witness_of(midstate, chain_code))
    };
    let st = Statement { target, msg: *msg, pk_len: 0 };
    if !st.is_valid() {
        return Err(Error::BadPrivateKey);
    }
    Ok((st, voleith::prove(p, &st, &wit, msg)))
}

/// An experiment: proves knowledge of the inner digest of `HMAC-SHA512("Bitcoin seed", seed)`, 64 bytes that the
/// outer hash takes to the master private key of the statement, bound to `msg`: [`Kind::MasterDigest`]. One
/// compression of SHA-512 is in the circuit. It is not a proof of knowledge of the seed. See [`bip32`].
///
/// Fails if the seed gives no master key (BIP32 leaves out zero and values not below the group order).
/// Panics if `p` is not [valid](Params::is_valid).
pub fn prove_master(p: &Params, seed: &[u8], msg: &[u8; 32]) -> Result<(Statement, Proof), Error> {
    let wit = bip32::master_digest(seed);
    let st = Statement { target: Target::MasterDigest(bip32::master_from_digest(&wit).0), msg: *msg, pk_len: 0 };
    if !st.is_valid() {
        return Err(Error::BadPrivateKey);
    }
    Ok((st, voleith::prove(p, &st, &wit, msg)))
}

/// Verifies a proof of the statement under the parameters `p`.
pub fn verify(p: &Params, st: &Statement, pf: &Proof) -> bool {
    voleith::verify(p, st, &st.msg, pf)
}

fn statement(len: usize, target: &Target) -> Statement {
    Statement { target: *target, msg: [0; 32], pk_len: len }
}

/// Builds the circuit of a statement on any backend. `wit` is the secret (empty for the shape alone) and `len`
/// the key length that the statement shows.
#[doc(hidden)]
pub fn synthesize<C: Core>(ctx: &mut Ctx<C>, wit: &[u8], len: usize, target: &Target) {
    statement(len, target).synthesize(ctx, Some(wit))
}

/// Evaluates the circuit in the clear: the committed bits, the number of constraints and
/// whether every constraint holds.
#[doc(hidden)]
pub fn witness(p: &Params, wit: &[u8], len: usize, target: &Target) -> (Vec<bool>, usize, bool) {
    voleith::witness(p, &statement(len, target), Some(wit))
}

#[doc(hidden)]
pub fn layout(p: &Params, len: usize, target: &Target) -> Layout {
    voleith::layout(p, &statement(len, target))
}

/// Runs the prover on an arbitrary assignment of the committed bits, satisfying or not.
/// For soundness tests only: the verifier must reject anything it produces from a bad
/// assignment.
#[doc(hidden)]
pub fn prove_with_witness(p: &Params, len: usize, target: &Target, msg: &[u8; 32], w: Vec<bool>) -> Proof {
    voleith::prove_with_witness(p, &statement(len, target), msg, w)
}
