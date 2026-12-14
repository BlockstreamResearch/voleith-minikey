//! Relations for the VOLEitH prover: which inputs are public, which are witness, and the
//! circuit that ties them together, built from `voleith-gadgets`.

pub mod bip32;
pub mod sha256_preimage;

pub use bip32::Bip32MasterDigest;
pub use sha256_preimage::Sha256Preimage;
