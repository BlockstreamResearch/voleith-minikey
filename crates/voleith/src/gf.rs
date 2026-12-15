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

/// x86-64: whether the CPU has carry-less multiply, detected at run time so that no RUSTFLAGS are needed.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub(crate) fn has_clmul() -> bool {
    use std::sync::LazyLock;
    static CLMUL: LazyLock<bool> = LazyLock::new(|| std::arch::is_x86_feature_detected!("pclmulqdq"));
    *CLMUL
}

/// The 255-bit carry-less product of `a` and `b`, as (high, low) halves.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq,sse2")]
#[inline]
unsafe fn clmul128_x86(a: u128, b: u128) -> (u128, u128) {
    use std::arch::x86_64::*;
    let x = _mm_set_epi64x((a >> 64) as i64, a as i64);
    let y = _mm_set_epi64x((b >> 64) as i64, b as i64);
    let lo = _mm_clmulepi64_si128(x, y, 0x00);
    let hi = _mm_clmulepi64_si128(x, y, 0x11);
    let mid = _mm_xor_si128(_mm_clmulepi64_si128(x, y, 0x01), _mm_clmulepi64_si128(x, y, 0x10));
    // SAFETY: __m128i and u128 have the same size.
    let (lo, hi, mid): (u128, u128, u128) =
        unsafe { (std::mem::transmute(lo), std::mem::transmute(hi), std::mem::transmute(mid)) };
    (hi ^ (mid >> 64), lo ^ (mid << 64))
}

/// The 255-bit carry-less product of `a` and `b`, as (high, low) halves.
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn clmul128(a: u128, b: u128) -> (u128, u128) {
    if has_clmul() {
        // SAFETY: the CPU supports PCLMULQDQ (checked above).
        unsafe { clmul128_x86(a, b) }
    } else {
        clmul128_soft(a, b)
    }
}

/// AArch64 (Apple Silicon included): PMULL, part of the AES extension every Apple core has.
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
#[inline(always)]
fn clmul128(a: u128, b: u128) -> (u128, u128) {
    use std::arch::aarch64::*;
    let (a0, a1) = (a as u64, (a >> 64) as u64);
    let (b0, b1) = (b as u64, (b >> 64) as u64);
    // SAFETY: the `aes` target feature is enabled at compile time.
    let (lo, hi, mid) = unsafe { (vmull_p64(a0, b0), vmull_p64(a1, b1), vmull_p64(a0, b1) ^ vmull_p64(a1, b0)) };
    (hi ^ (mid >> 64), lo ^ (mid << 64))
}

#[cfg(not(any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "aes"))))]
#[inline(always)]
fn clmul128(a: u128, b: u128) -> (u128, u128) {
    clmul128_soft(a, b)
}

#[cfg_attr(all(target_arch = "aarch64", target_feature = "aes"), allow(dead_code))]
fn clmul128_soft(a: u128, b: u128) -> (u128, u128) {
    let (a0, a1) = (a as u64, (a >> 64) as u64);
    let (b0, b1) = (b as u64, (b >> 64) as u64);
    let mid = clmul64_soft(a0, b1) ^ clmul64_soft(a1, b0);
    (clmul64_soft(a1, b1) ^ (mid >> 64), clmul64_soft(a0, b0) ^ (mid << 64))
}

#[inline(always)]
fn mul_impl(a: u128, b: u128) -> u128 {
    let (hi, lo) = clmul128(a, b);
    reduce(hi, lo)
}

/// A product in GF(2^128) before its reduction. Sums of products reduce once, at the end.
#[derive(Clone, Copy, Debug, Default)]
pub struct Wide {
    hi: u128,
    lo: u128,
}

impl Wide {
    pub const ZERO: Wide = Wide { hi: 0, lo: 0 };
    /// `a * b`, unreduced.
    #[inline(always)]
    pub fn mul(a: F, b: F) -> Wide {
        let (hi, lo) = clmul128(a.0, b.0);
        Wide { hi, lo }
    }
    #[inline(always)]
    pub fn reduce(self) -> F {
        F(reduce(self.hi, self.lo))
    }
}

impl AddAssign for Wide {
    #[inline(always)]
    fn add_assign(&mut self, o: Wide) {
        self.hi ^= o.hi;
        self.lo ^= o.lo;
    }
}

impl Add for F {
    type Output = F;
    // Addition in GF(2^128) is XOR.
    #[allow(clippy::suspicious_arithmetic_impl)]
    #[inline(always)]
    fn add(self, o: F) -> F {
        F(self.0 ^ o.0)
    }
}
impl AddAssign for F {
    #[allow(clippy::suspicious_op_assign_impl)]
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

/// Carry-less product of two 64-bit polynomials.
#[inline(always)]
fn clmul64(a: u64, b: u64) -> u128 {
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    {
        // SAFETY: the `aes` target feature is enabled at compile time.
        unsafe { std::arch::aarch64::vmull_p64(a, b) }
    }
    #[cfg(target_arch = "x86_64")]
    {
        if has_clmul() {
            // SAFETY: the CPU supports PCLMULQDQ (checked above).
            unsafe { clmul64_x86(a, b) }
        } else {
            clmul64_soft(a, b)
        }
    }
    #[cfg(not(any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "aes"))))]
    {
        clmul64_soft(a, b)
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq,sse2")]
unsafe fn clmul64_x86(a: u64, b: u64) -> u128 {
    use std::arch::x86_64::*;
    let p = _mm_clmulepi64_si128(_mm_set_epi64x(0, a as i64), _mm_set_epi64x(0, b as i64), 0x00);
    // SAFETY: __m128i and u128 have the same size.
    unsafe { std::mem::transmute(p) }
}

#[cfg_attr(all(target_arch = "aarch64", target_feature = "aes"), allow(dead_code))]
fn clmul64_soft(a: u64, b: u64) -> u128 {
    let mut r = 0u128;
    for i in 0..64 {
        if (b >> i) & 1 == 1 {
            r ^= (a as u128) << i;
        }
    }
    r
}

/// Multiplication in GF(2^64) with the modulus x^64 + x^4 + x^3 + x + 1, bit i = coefficient of x^i.
#[inline(always)]
pub fn mul64(a: u64, b: u64) -> u64 {
    let p = clmul64(a, b);
    let (lo, hi) = (p as u64, (p >> 64) as u64);
    // x^64 = x^4 + x^3 + x + 1; the overflow of hi * x^4 has at most 4 bits.
    let fold = |h: u64| h ^ (h << 1) ^ (h << 3) ^ (h << 4);
    let over = (hi >> 60) ^ (hi >> 61) ^ (hi >> 63);
    lo ^ fold(hi) ^ fold(over)
}

#[cfg(test)]
mod tests {
    use super::*;
    /// Schoolbook GF(2^64) multiplication, bit by bit.
    fn mul64_slow(a: u64, b: u64) -> u64 {
        let (mut r, mut a) = (0u64, a);
        for i in 0..64 {
            if (b >> i) & 1 == 1 {
                r ^= a;
            }
            let carry = a >> 63;
            a <<= 1;
            if carry == 1 {
                a ^= 0x1b;
            }
        }
        r
    }

    #[test]
    fn mul64_matches_slow() {
        let mut x: u64 = 0x0123456789abcdef;
        let mut y: u64 = 0xfedcba9876543210;
        for _ in 0..1000 {
            assert_eq!(mul64(x, y), mul64_slow(x, y));
            assert_eq!(clmul64(x, y), clmul64_soft(x, y));
            x = x.rotate_left(13) ^ y.wrapping_mul(3);
            y = y.rotate_left(7) ^ x;
        }
        assert_eq!(mul64(u64::MAX, u64::MAX), mul64_slow(u64::MAX, u64::MAX));
    }

    #[test]
    fn mul_matches_soft() {
        let mut x: u128 = 0x0123456789abcdef_fedcba9876543210;
        let mut y: u128 = 0xdeadbeefcafebabe_1122334455667788;
        for _ in 0..1000 {
            assert_eq!(mul_impl(x, y), mul_soft(x, y));
            assert_eq!(clmul128(x, y), clmul128_soft(x, y));
            let mut s = Wide::mul(F(x), F(y));
            s += Wide::mul(F(y), F(x ^ y));
            assert_eq!(s.reduce().0, mul_soft(x, y) ^ mul_soft(y, x ^ y));
            x = x.rotate_left(13) ^ y.wrapping_mul(3);
            y = y.rotate_left(7) ^ x;
        }
    }
}
impl Wide { #[inline(always)] pub fn fake(a: F, b: F) -> Wide { Wide { hi: a.0, lo: b.0 } } }
