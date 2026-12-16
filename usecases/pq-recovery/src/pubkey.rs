//! secp256k1 public keys as hash preimages: format checks and the out-of-circuit hashes.

use ripemd::Ripemd160;
use sha2::{Digest, Sha256};

pub use voleith_relations::pubkey::{COMPRESSED_LEN, UNCOMPRESSED_LEN, is_valid_len};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The public key is neither 33 nor 65 bytes long.
    BadLength(usize),
    /// The first byte is not 02 or 03 (33 bytes) or 04 (65 bytes).
    BadPrefix(u8),
    /// The private key is zero, not below the group order, or one of the few just below it that the circuit
    /// leaves out (the top 127 bits all ones).
    BadPrivateKey,
    /// The relation is for hardened indices and the index is not one.
    NotHardened,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::BadLength(n) => write!(f, "public key has length {n}, expected 33 or 65"),
            Error::BadPrefix(b) => {
                write!(f, "public key starts with {b:#04x}, expected 02 or 03 (33 bytes) or 04 (65 bytes)")
            }
            Error::BadPrivateKey => write!(f, "private key out of range"),
            Error::NotHardened => write!(f, "the index is not hardened"),
        }
    }
}

impl std::error::Error for Error {}

/// Checks the length and the prefix byte of a serialized public key. It does not check that the point is on the
/// curve: the relation is knowledge of a hash preimage of this form, whatever it encodes.
pub fn check_format(pk: &[u8]) -> Result<(), Error> {
    match (pk.len(), pk.first()) {
        (COMPRESSED_LEN, Some(2 | 3)) | (UNCOMPRESSED_LEN, Some(4)) => Ok(()),
        (COMPRESSED_LEN | UNCOMPRESSED_LEN, Some(&b)) => Err(Error::BadPrefix(b)),
        (n, _) => Err(Error::BadLength(n)),
    }
}

pub fn sha256(pk: &[u8]) -> [u8; 32] {
    Sha256::digest(pk).into()
}

/// `RIPEMD160(SHA256(pk))`.
pub fn hash160(pk: &[u8]) -> [u8; 20] {
    Ripemd160::digest(Sha256::digest(pk)).into()
}

/// The secp256k1 generator, compressed and uncompressed: real public keys (of the private key 1) for tests.
pub const GENERATOR: [u8; 33] = [
    0x02, 0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac, 0x55, 0xa0, 0x62, 0x95, 0xce, 0x87, 0x0b, 0x07, 0x02, 0x9b,
    0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9, 0x59, 0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17, 0x98,
];
pub const GENERATOR_UNCOMPRESSED: [u8; 65] = [
    0x04, 0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac, 0x55, 0xa0, 0x62, 0x95, 0xce, 0x87, 0x0b, 0x07, 0x02, 0x9b,
    0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9, 0x59, 0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17, 0x98, 0x48, 0x3a, 0xda, 0x77, 0x26,
    0xa3, 0xc4, 0x65, 0x5d, 0xa4, 0xfb, 0xfc, 0x0e, 0x11, 0x08, 0xa8, 0xfd, 0x17, 0xb4, 0x48, 0xa6, 0x85, 0x54, 0x19,
    0x9c, 0x47, 0xd0, 0x8f, 0xfb, 0x10, 0xd4, 0xb8,
];

/// Deterministically builds a string with the format of a public key of the given length from a seed.
/// It is not a point of the curve. For tests and benchmarks only.
pub fn test_pubkey(len: usize, seed: u64) -> Vec<u8> {
    assert!(is_valid_len(len));
    let mut pk = Vec::with_capacity(len + 32);
    let mut counter = 0u64;
    while pk.len() < len {
        let mut h = Sha256::new();
        h.update(seed.to_le_bytes());
        h.update(counter.to_le_bytes());
        pk.extend_from_slice(&h.finalize());
        counter += 1;
    }
    pk.truncate(len);
    pk[0] = if len == UNCOMPRESSED_LEN { 4 } else { 2 + (pk[0] & 1) };
    pk
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Kind, Target};

    fn hex(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }

    /// The hashes behind the addresses of the private key 1.
    #[test]
    fn generator_vectors() {
        assert_eq!(hex(&hash160(&GENERATOR)), "751e76e8199196d454941c45d1b3a323f1433bd6");
        assert_eq!(hex(&hash160(&GENERATOR_UNCOMPRESSED)), "91b24bf9f5288532960ac687abb035127b1d28a5");
        assert_eq!(Target::of(Kind::Sha256, &GENERATOR).hash160(), hash160(&GENERATOR));
        assert_eq!(Target::of(Kind::Ripemd160, &GENERATOR).hash160(), hash160(&GENERATOR));
        assert_eq!(crate::witness_of(Kind::Ripemd160, &GENERATOR), (sha256(&GENERATOR).to_vec(), 0));
        assert_eq!(check_format(&GENERATOR), Ok(()));
        assert_eq!(check_format(&GENERATOR_UNCOMPRESSED), Ok(()));
    }

    #[test]
    fn format() {
        assert_eq!(check_format(&[2; 32]), Err(Error::BadLength(32)));
        assert_eq!(check_format(&[]), Err(Error::BadLength(0)));
        assert_eq!(check_format(&[4; 33]), Err(Error::BadPrefix(4)));
        assert_eq!(check_format(&[2; 65]), Err(Error::BadPrefix(2)));
        for len in [COMPRESSED_LEN, UNCOMPRESSED_LEN] {
            for seed in 0..8 {
                let pk = test_pubkey(len, seed);
                assert_eq!(pk.len(), len);
                assert_eq!(check_format(&pk), Ok(()));
            }
        }
    }
}
