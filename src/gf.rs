//! GF(2^128) with the GCM-style modulus x^128 + x^7 + x^2 + x + 1, polynomial basis,
//! bit i of the u128 = coefficient of x^i.
use std::ops::{Add, AddAssign, Mul, MulAssign};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct F(pub u128);

impl F {
    pub const ZERO: F = F(0);
    pub const ONE: F = F(1);
    #[inline]
    pub fn from_bit(b: bool) -> F {
        F(b as u128)
    }
}

#[inline(always)]
fn reduce(hi: u128, lo: u128) -> u128 {
    let o = (hi >> 127) ^ (hi >> 126) ^ (hi >> 121);
    let t = hi ^ (hi << 1) ^ (hi << 2) ^ (hi << 7);
    lo ^ t ^ o ^ (o << 1) ^ (o << 2) ^ (o << 7)
}

pub fn mul_soft(a: u128, b: u128) -> u128 {
    let mut r = 0u128;
    let mut a = a;
    for i in 0..128 {
        if (b >> i) & 1 == 1 {
            r ^= a;
        }
        let carry = a >> 127;
        a <<= 1;
        if carry == 1 {
            a ^= 0x87;
        }
    }
    r
}

/// x86-64: carry-less multiply, detected at run time so that no RUSTFLAGS are needed.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq,sse2")]
unsafe fn mul_clmul(a: u128, b: u128) -> u128 {
    use std::arch::x86_64::*;
    let x = _mm_set_epi64x((a >> 64) as i64, a as i64);
    let y = _mm_set_epi64x((b >> 64) as i64, b as i64);
    let lo = _mm_clmulepi64_si128(x, y, 0x00);
    let hi = _mm_clmulepi64_si128(x, y, 0x11);
    let mid = _mm_xor_si128(_mm_clmulepi64_si128(x, y, 0x01), _mm_clmulepi64_si128(x, y, 0x10));
    // SAFETY: __m128i and u128 have the same size.
    let (lo, hi, mid): (u128, u128, u128) =
        unsafe { (std::mem::transmute(lo), std::mem::transmute(hi), std::mem::transmute(mid)) };
    reduce(hi ^ (mid >> 64), lo ^ (mid << 64))
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn mul_impl(a: u128, b: u128) -> u128 {
    use std::sync::LazyLock;
    static CLMUL: LazyLock<bool> = LazyLock::new(|| std::arch::is_x86_feature_detected!("pclmulqdq"));
    if *CLMUL {
        // SAFETY: the CPU supports PCLMULQDQ (checked above).
        unsafe { mul_clmul(a, b) }
    } else {
        mul_soft(a, b)
    }
}

/// AArch64 (Apple Silicon included): PMULL, part of the AES extension every Apple core has.
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
#[inline(always)]
fn mul_impl(a: u128, b: u128) -> u128 {
    use std::arch::aarch64::*;
    let (a0, a1) = (a as u64, (a >> 64) as u64);
    let (b0, b1) = (b as u64, (b >> 64) as u64);
    // SAFETY: the `aes` target feature is enabled at compile time.
    let (lo, hi, mid) = unsafe { (vmull_p64(a0, b0), vmull_p64(a1, b1), vmull_p64(a0, b1) ^ vmull_p64(a1, b0)) };
    reduce(hi ^ (mid >> 64), lo ^ (mid << 64))
}

#[cfg(not(any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "aes"))))]
#[inline(always)]
fn mul_impl(a: u128, b: u128) -> u128 {
    mul_soft(a, b)
}

impl Add for F {
    type Output = F;
    #[inline(always)]
    fn add(self, o: F) -> F {
        F(self.0 ^ o.0)
    }
}
impl AddAssign for F {
    #[inline(always)]
    fn add_assign(&mut self, o: F) {
        self.0 ^= o.0
    }
}
impl Mul for F {
    type Output = F;
    #[inline(always)]
    fn mul(self, o: F) -> F {
        F(mul_impl(self.0, o.0))
    }
}
impl MulAssign for F {
    #[inline(always)]
    fn mul_assign(&mut self, o: F) {
        *self = *self * o
    }
}

/// Polynomial hash of a bit string given as 128-bit chunks: sum_c x_c r^(c+1).
/// GF(2)-linear in the input bits.
pub fn poly_hash(chunks: &[u128], r: F) -> F {
    let mut acc = F::ZERO;
    for &c in chunks.iter().rev() {
        acc = (acc + F(c)) * r;
    }
    acc
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn mul_matches_soft() {
        let mut x: u128 = 0x0123456789abcdef_fedcba9876543210;
        let mut y: u128 = 0xdeadbeefcafebabe_1122334455667788;
        for _ in 0..1000 {
            assert_eq!(mul_impl(x, y), mul_soft(x, y));
            x = x.rotate_left(13) ^ y.wrapping_mul(3);
            y = y.rotate_left(7) ^ x;
        }
    }
}
