//! The VOLE consistency checks: FAEST v2's VOLEHash on each bit column without CRT, FAEST v3's on field elements with it.
use crate::gf::{mul64, F};
use crate::vole::chunks;
use crate::Layout;

/// Output length of the VOLE check: 128 + B bits with B = 16.
pub(crate) const VOLE_CHECK_BITS: usize = 128 + 16;

/// The key of [`vole_hash`]: r_0..r_3, s in GF(2^128) and t in GF(2^64).
pub(crate) struct VoleHashKey {
    r: [F; 4],
    s: F,
    t: u64,
}

impl VoleHashKey {
    pub(crate) fn new(c: &[u128]) -> Self {
        VoleHashKey { r: [F(c[0]), F(c[1]), F(c[2]), F(c[3])], s: F(c[4]), t: c[5] as u64 }
    }
}

/// FAEST v2 VOLEHash of one column: polynomial hashes over GF(2^128) and GF(2^64) of the first `l1` bits,
/// mixed by a 2x2 matrix, truncated to 144 bits and masked by the last 144 bits of the column.
/// The second output word holds 16 bits. GF(2)-linear, about 2^-144-almost universal for our input length.
pub(crate) fn vole_hash(words: &[u64], lay: &Layout, key: &VoleHashKey) -> [u128; 2] {
    let mut h0 = F::ZERO;
    for c in chunks(words, 0, lay.l1) {
        h0 = h0 * key.s + F(c);
    }
    let mut h1 = 0u64;
    for &w in &words[..lay.l1 / 64] {
        h1 = mul64(h1, key.t) ^ w;
    }
    let h1 = F(h1 as u128);
    let h2 = key.r[0] * h0 + key.r[1] * h1;
    let h3 = key.r[2] * h0 + key.r[3] * h1;
    let m = chunks(words, lay.l1, lay.l1 + 128)[0];
    let m16 = (words[lay.l1 / 64 + 2] & 0xffff) as u128;
    [h2.0 ^ m, (h3.0 & 0xffff) ^ m16]
}

/// The key of [`kos_hash`]: r_0..r_3 and s_0..s_3 in GF(2^128), s_4 in GF(2^64).
pub(crate) struct KosKey {
    r: [F; 4],
    s: [F; 5],
}

impl KosKey {
    pub(crate) fn new(c: &[u128]) -> Self {
        KosKey { r: [F(c[0]), F(c[1]), F(c[2]), F(c[3])], s: [F(c[4]), F(c[5]), F(c[6]), F(c[7]), F(c[8] as u64 as u128)] }
    }
}

/// FAEST v3's VOLEHash: polynomial hashes y_j of `x0` at s_0..s_4, mixed as
/// h_j = r_j y_0 + y_(j+1) and masked by `x1`. GF(2^128)-linear, 4 x 128 output bits.
pub(crate) fn kos_hash(key: &KosKey, x0: impl Iterator<Item = F>, x1: [F; 4]) -> [F; 4] {
    let mut y = [F::ZERO; 5];
    for x in x0 {
        for (yj, &sj) in y.iter_mut().zip(&key.s) {
            *yj = *yj * sj + x;
        }
    }
    std::array::from_fn(|j| key.r[j] * y[0] + y[j + 1] + x1[j])
}
