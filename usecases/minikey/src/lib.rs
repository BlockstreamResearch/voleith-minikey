//! VOLE-in-the-head zero-knowledge proof of knowledge of a Casascius
//! minikey with `SHA256(minikey) = sk`
//!
//! The relation is [`Sha256Preimage`] with `sk` as the digest; this crate adds the minikey
//! format, the secp256k1 range check on `sk`, and a statement that carries the message.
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

pub mod minikey;

pub use minikey::Error;
pub use voleith::{Params, Proof};

use voleith::{Layout, Relation};
use voleith_gadgets::{Core, Ctx};
use voleith_relations::Sha256Preimage;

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

impl Statement {
    /// The underlying relation: `SHA256(minikey) = sk`.
    pub fn relation(&self) -> Sha256Preimage {
        Sha256Preimage { len: self.minikey_len, digest: self.sk }
    }
}

/// The statement is the SHA-256 preimage relation, restricted to the minikey lengths.
impl Relation for Statement {
    type Witness = [u8];
    const DOMAIN: &'static [u8] = Sha256Preimage::DOMAIN;
    fn public_inputs(&self) -> Vec<u8> {
        self.relation().public_inputs()
    }
    fn is_valid(&self) -> bool {
        minikey::is_valid_len(self.minikey_len) && self.relation().is_valid()
    }
    fn witness_labels(&self) -> bool {
        self.relation().witness_labels()
    }
    fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, witness: Option<&[u8]>) {
        self.relation().synthesize(ctx, witness)
    }
}

/// Proves in zero knowledge that the prover knows `minikey` with `SHA256(minikey) = sk`,
/// bound to `msg`. Returns the public statement and the proof.
///
/// Fails for a minikey of the wrong length or one whose hash is not a valid secp256k1
/// private key. Panics if `p` is not [valid](Params::is_valid).
pub fn prove(p: &Params, minikey: &[u8], msg: &[u8; 32]) -> Result<(Statement, Proof), Error> {
    assert!(p.is_valid(), "unsupported parameters {p:?}");
    let sk = minikey::derive_sk(minikey)?;
    let st = Statement { sk, msg: *msg, minikey_len: minikey.len() };
    Ok((st, voleith::prove(p, &st, minikey, msg)))
}

/// Verifies a proof of the statement under the parameters `p`.
pub fn verify(p: &Params, st: &Statement, pf: &Proof) -> bool {
    voleith::verify(p, st, &st.msg, pf)
}

/// Evaluates the circuit in the clear: the committed bits, the number of constraints and
/// whether every constraint holds.
#[doc(hidden)]
pub fn witness(p: &Params, minikey: &[u8], len: usize, sk: &[u8; 32]) -> (Vec<bool>, usize, bool) {
    voleith::witness(p, &Sha256Preimage { len, digest: *sk }, Some(minikey))
}

#[doc(hidden)]
pub fn layout(p: &Params, len: usize, sk: &[u8; 32]) -> Layout {
    voleith::layout(p, &Sha256Preimage { len, digest: *sk })
}

/// Runs the prover on an arbitrary assignment of the committed bits, satisfying or not.
/// For soundness tests only: the verifier must reject anything it produces from a bad
/// assignment.
#[doc(hidden)]
pub fn prove_with_witness(p: &Params, minikey: &[u8], sk: &[u8; 32], msg: &[u8; 32], w: Vec<bool>) -> Proof {
    voleith::prove_with_witness(p, &Sha256Preimage { len: minikey.len(), digest: *sk }, msg, w)
}
