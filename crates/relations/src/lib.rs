//! Relations for the VOLEitH prover: which inputs are public, which are witness, and the
//! circuit that ties them together, built from `voleith-gadgets`.

pub mod sha256_preimage;

pub use sha256_preimage::Sha256Preimage;
