//! What a proof is about: the kind of statement, its public value, and the relation behind it.

use ripemd::{Digest, Ripemd160};
use voleith::Relation;
use voleith_gadgets::{Core, Ctx};
use voleith_relations::bip32::{self, ChildKey, HardenedKey};
use voleith_relations::{Bip32HardenedHop, Bip32Hop, Bip32MasterDigest, PrivkeyHash160, PubkeyHash160, PubkeySha256, Ripemd160Preimage};

use crate::pubkey::{hash160, sha256};

/// Which statement a proof makes. Each is a relation of `voleith-relations`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `RIPEMD160(SHA256(pk))`, the hash that a P2PKH or P2WPKH output carries. The proof covers both hashes.
    Hash160,
    /// `SHA256(pk)`. The proof covers SHA-256 only; whoever checks it applies RIPEMD-160 to this value and
    /// compares the result with the output.
    Sha256,
    /// `RIPEMD160(d)` for a secret 32-byte `d`, which the owner computes as `SHA256(pk)`. The proof covers
    /// RIPEMD-160 only, and neither `d` nor the form of the key is revealed. The statement no longer says that
    /// `d` is the hash of a key: any 32-byte preimage satisfies it. It is unsafe wherever `SHA256(pk)` may
    /// become public, as it does with [`Kind::Sha256`].
    Ripemd160,
    /// `RIPEMD160(SHA256(x * G))` for a secret private key `x`: the proof covers the scalar multiplication on
    /// secp256k1 and both hashes, so knowing the public key is not enough to make it. The statement shows whether
    /// the key behind the hash is serialized in 33 or 65 bytes.
    PrivKey,
    /// The last hop of a BIP32 derivation, for an output whose public key is known: the statement shows the
    /// private keys of the output and of its parent, and the proof covers HMAC-SHA512 under the parent's secret
    /// chain code. See [`bip32`].
    Bip32,
    /// The same with the two chaining values of HMAC-SHA512 after its key blocks as the secret: half the circuit,
    /// for a stronger assumption on SHA-512.
    Bip32Midstate,
    /// A hardened last hop with the parent's private key kept secret too: the statement shows only the child's
    /// private key and the index.
    Bip32Hardened,
    /// The same with the HMAC midstates as the secret in place of the chain code.
    Bip32HardenedMidstate,
    /// An experiment, not an approach: the first step of BIP32, from the seed to the master key, with the inner
    /// digest of its HMAC as the secret. The key of that HMAC is the constant "Bitcoin seed", so one compression
    /// of SHA-512 is the whole circuit. The statement shows the master private key.
    MasterDigest,
}

/// The public value of a statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Hash160([u8; 20]),
    Sha256([u8; 32]),
    /// The same 20-byte hash as [`Target::Hash160`], proved from the SHA-256 digest instead of the key.
    Ripemd160([u8; 20]),
    /// The same 20-byte hash again, proved from the private key.
    PrivKey([u8; 20]),
    /// The keys of a derivation, as [`ChildKey::to_bytes`] writes them: the child's private key, the parent's,
    /// and the index.
    Bip32([u8; 68]),
    Bip32Midstate([u8; 68]),
    /// The child's private key and the hardened index, as [`HardenedKey::to_bytes`] writes them.
    Bip32Hardened([u8; 36]),
    Bip32HardenedMidstate([u8; 36]),
    /// The master private key.
    MasterDigest([u8; 32]),
}

impl Target {
    /// The hash of `pk` that a statement of `kind` reveals, for the three kinds on a secret public key.
    pub fn of(kind: Kind, pk: &[u8]) -> Target {
        match kind {
            Kind::Hash160 => Target::Hash160(hash160(pk)),
            Kind::Sha256 => Target::Sha256(sha256(pk)),
            Kind::Ripemd160 => Target::Ripemd160(hash160(pk)),
            Kind::PrivKey => Target::PrivKey(hash160(pk)),
            _ => panic!("the statement of {kind:?} is made of private keys: see Target::bip32"),
        }
    }

    /// The statement of [`Kind::Bip32`] or [`Kind::Bip32Midstate`] for the keys of a derivation.
    pub fn bip32(kind: Kind, key: &ChildKey) -> Target {
        match kind {
            Kind::Bip32 => Target::Bip32(key.to_bytes()),
            Kind::Bip32Midstate => Target::Bip32Midstate(key.to_bytes()),
            _ => panic!("{kind:?} is not a kind with both keys public"),
        }
    }

    /// The statement of [`Kind::Bip32Hardened`] or [`Kind::Bip32HardenedMidstate`] for a hardened child.
    pub fn bip32_hardened(kind: Kind, key: &HardenedKey) -> Target {
        match kind {
            Kind::Bip32Hardened => Target::Bip32Hardened(key.to_bytes()),
            Kind::Bip32HardenedMidstate => Target::Bip32HardenedMidstate(key.to_bytes()),
            _ => panic!("{kind:?} is not a kind on a hardened key"),
        }
    }

    pub fn kind(&self) -> Kind {
        match self {
            Target::Hash160(_) => Kind::Hash160,
            Target::Sha256(_) => Kind::Sha256,
            Target::Ripemd160(_) => Kind::Ripemd160,
            Target::PrivKey(_) => Kind::PrivKey,
            Target::Bip32(_) => Kind::Bip32,
            Target::Bip32Midstate(_) => Kind::Bip32Midstate,
            Target::Bip32Hardened(_) => Kind::Bip32Hardened,
            Target::Bip32HardenedMidstate(_) => Kind::Bip32HardenedMidstate,
            Target::MasterDigest(_) => Kind::MasterDigest,
        }
    }

    pub fn bytes(&self) -> &[u8] {
        match self {
            Target::Hash160(h) | Target::Ripemd160(h) | Target::PrivKey(h) => h,
            Target::Sha256(h) | Target::MasterDigest(h) => h,
            Target::Bip32(k) | Target::Bip32Midstate(k) => k,
            Target::Bip32Hardened(k) | Target::Bip32HardenedMidstate(k) => k,
        }
    }

    /// The keys of a statement with both private keys public.
    pub fn child_key(&self) -> Option<ChildKey> {
        match self {
            Target::Bip32(b) | Target::Bip32Midstate(b) => Some(ChildKey::from_bytes(b)),
            _ => None,
        }
    }

    /// The key of a statement on a hardened child.
    pub fn hardened_key(&self) -> Option<HardenedKey> {
        match self {
            Target::Bip32Hardened(b) | Target::Bip32HardenedMidstate(b) => Some(HardenedKey::from_bytes(b)),
            _ => None,
        }
    }

    /// The 20-byte hash that the output carries: the target itself, RIPEMD-160 of it, or the hash of the
    /// compressed public key of the private key it shows (zeros for a key that is not valid).
    pub fn hash160(&self) -> [u8; 20] {
        let of_key = |k: &[u8; 32]| bip32::public_key(k, true).map_or([0; 20], |pk| hash160(&pk));
        match self {
            Target::Hash160(h) | Target::Ripemd160(h) | Target::PrivKey(h) => *h,
            Target::Sha256(d) => Ripemd160::digest(d).into(),
            Target::Bip32(_) | Target::Bip32Midstate(_) => of_key(&self.child_key().unwrap().child),
            Target::Bip32Hardened(_) | Target::Bip32HardenedMidstate(_) => of_key(&self.hardened_key().unwrap().child),
            Target::MasterDigest(k) => of_key(k),
        }
    }
}

/// The public statement: its value, the message the proof is bound to, and the length of the public key where
/// the statement shows it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    /// The public value, and with it the kind of statement.
    pub target: Target,
    /// The message the proof is bound to, typically the digest of a transaction.
    pub msg: [u8; 32],
    /// 33 (compressed) or 65 (uncompressed) for [`Kind::Hash160`], [`Kind::Sha256`] and [`Kind::PrivKey`]. Zero
    /// for the others, which do not show it.
    pub pk_len: usize,
}

/// Runs `$e` with `$r` bound to the relation of the statement `$st`.
macro_rules! with_relation {
    ($st:expr, $r:ident => $e:expr) => {
        match $st.target {
            Target::Hash160(hash) => {
                let $r = PubkeyHash160 { len: $st.pk_len, hash };
                $e
            }
            Target::Sha256(digest) => {
                let $r = PubkeySha256 { len: $st.pk_len, digest };
                $e
            }
            Target::Ripemd160(hash) => {
                let $r = Ripemd160Preimage { hash };
                $e
            }
            Target::PrivKey(hash) => {
                let $r = PrivkeyHash160 { len: $st.pk_len, hash };
                $e
            }
            Target::Bip32(b) | Target::Bip32Midstate(b) => {
                let $r = Bip32Hop { key: ChildKey::from_bytes(&b), midstate: matches!($st.target, Target::Bip32Midstate(_)) };
                $e
            }
            Target::Bip32Hardened(b) | Target::Bip32HardenedMidstate(b) => {
                let $r = Bip32HardenedHop { key: HardenedKey::from_bytes(&b), midstate: matches!($st.target, Target::Bip32HardenedMidstate(_)) };
                $e
            }
            Target::MasterDigest(master) => {
                let $r = Bip32MasterDigest { master };
                $e
            }
        }
    };
}

impl Statement {
    /// Whether the statement shows the length of a public key.
    fn shows_len(&self) -> bool {
        matches!(self.target.kind(), Kind::Hash160 | Kind::Sha256 | Kind::PrivKey)
    }
}

/// A statement is one of the relations of `voleith-relations`, chosen by its target. The kind is absorbed with
/// the public inputs, so a proof of one kind never verifies as another.
impl Relation for Statement {
    type Witness = [u8];
    const DOMAIN: &'static [u8] = b"pq-recovery-voleith v1";

    fn public_inputs(&self) -> Vec<u8> {
        let mut out = vec![self.target.kind() as u8];
        out.extend(with_relation!(self, r => [r.domain(), &r.public_inputs()[..]].concat()));
        out
    }

    fn is_valid(&self) -> bool {
        (self.shows_len() || self.pk_len == 0) && with_relation!(self, r => r.is_valid())
    }

    /// Those of the relation: only the master digest takes its labels from the witness.
    fn witness_labels(&self) -> bool {
        with_relation!(self, r => r.witness_labels())
    }

    fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, witness: Option<&[u8]>) {
        with_relation!(self, r => r.synthesize(ctx, witness))
    }
}

/// The domain separator of a relation, from a value of it.
trait Domain {
    fn domain(&self) -> &'static [u8];
}
impl<R: Relation> Domain for R {
    fn domain(&self) -> &'static [u8] {
        R::DOMAIN
    }
}
