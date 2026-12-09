//! Casascius minikeys: format checks and the out-of-circuit relation `sk = SHA256(minikey)`.

use sha2::{Digest, Sha256};

/// Length of the original (series 1) minikeys.
pub const MINIKEY_LEN_SERIES1: usize = 22;
/// Length of the later, standard minikeys.
pub const MINIKEY_LEN: usize = 30;

/// Order of the secp256k1 group, big-endian.
const SECP256K1_N: [u8; 32] = [
    0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
    0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The minikey is neither 22 nor 30 characters long.
    BadLength(usize),
    /// SHA256(minikey) is zero or not below the secp256k1 group order.
    InvalidScalar,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::BadLength(n) => write!(f, "minikey has length {n}, expected 22 or 30"),
            Error::InvalidScalar => write!(f, "SHA256(minikey) is not a valid secp256k1 private key"),
        }
    }
}

impl std::error::Error for Error {}

/// Whether `len` is the length of a minikey format that exists in the wild.
pub fn is_valid_len(len: usize) -> bool {
    len == MINIKEY_LEN || len == MINIKEY_LEN_SERIES1
}

/// Derives the private key `sk = SHA256(minikey)` (big-endian), checking the length and
/// that `sk` is a valid secp256k1 scalar.
pub fn derive_sk(minikey: &[u8]) -> Result<[u8; 32], Error> {
    if !is_valid_len(minikey.len()) {
        return Err(Error::BadLength(minikey.len()));
    }
    let sk: [u8; 32] = Sha256::digest(minikey).into();
    if !is_valid_scalar(&sk) {
        return Err(Error::InvalidScalar);
    }
    Ok(sk)
}

/// Whether `sk` (big-endian) lies in `[1, n)`, `n` the secp256k1 group order.
fn is_valid_scalar(sk: &[u8; 32]) -> bool {
    // Big-endian byte arrays compare as integers.
    *sk != [0u8; 32] && *sk < SECP256K1_N
}

/// The typo check of the minikey format: the first byte of SHA256(minikey || '?') is zero.
///
/// It is not part of the proven relation: it guards against typing errors and adds
/// nothing to the knowledge-of-preimage claim.
pub fn typo_check(minikey: &[u8]) -> bool {
    let mut h = Sha256::new();
    h.update(minikey);
    h.update(b"?");
    h.finalize()[0] == 0
}

/// Deterministically builds a well-formed minikey of the given length from a seed (it
/// searches for one that passes the typo check). For tests and benchmarks only.
pub fn test_minikey(len: usize, seed: u64) -> Vec<u8> {
    const ALPHABET: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut counter = 0u64;
    loop {
        let mut key = vec![b'S'];
        let mut block = [0u8; 32];
        let mut used = 32;
        while key.len() < len {
            if used == 32 {
                let mut h = Sha256::new();
                h.update(seed.to_le_bytes());
                h.update(counter.to_le_bytes());
                h.update((key.len() as u64).to_le_bytes());
                block = h.finalize().into();
                used = 0;
            }
            // Rejection sampling keeps the characters uniform over the alphabet.
            let b = block[used];
            used += 1;
            if (b as usize) < 232 {
                key.push(ALPHABET[b as usize % 58]);
            }
        }
        if typo_check(&key) && derive_sk(&key).is_ok() {
            return key;
        }
        counter += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The sample key from the "Mini private key format" page of the Bitcoin wiki.
    #[test]
    fn wiki_vector() {
        let minikey = b"S6c56bnXQiBjk9mqSYE7ykVQ7NzrRy";
        assert!(typo_check(minikey));
        let sk = derive_sk(minikey).unwrap();
        let hex: String = sk.iter().map(|b| format!("{b:02X}")).collect();
        assert_eq!(hex, "4C7A9640C72DC2099F23715D0C8A0D8A35F8906E3CAB61DD3F78B67BF887C9AB");
    }

    #[test]
    fn generated_keys_are_well_formed() {
        for len in [MINIKEY_LEN, MINIKEY_LEN_SERIES1] {
            let k = test_minikey(len, 7);
            assert_eq!(k.len(), len);
            assert_eq!(k[0], b'S');
            assert!(typo_check(&k));
        }
    }

    #[test]
    fn rejects_other_lengths() {
        assert_eq!(derive_sk(b"S123").unwrap_err(), Error::BadLength(4));
    }

    #[test]
    fn scalar_range() {
        let mut below = SECP256K1_N;
        below[31] -= 1;
        assert!(is_valid_scalar(&below));
        assert!(!is_valid_scalar(&SECP256K1_N));
        assert!(!is_valid_scalar(&[0xFF; 32]));
        assert!(!is_valid_scalar(&[0; 32]));
        let mut one = [0u8; 32];
        one[31] = 1;
        assert!(is_valid_scalar(&one));
    }
}
