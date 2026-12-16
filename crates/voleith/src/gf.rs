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
    /// The inverse, `self^(2^128 - 2)`; zero for zero.
    pub fn inv(self) -> F {
        // 2^128 - 2 has every bit set but the lowest.
        let mut r = F::ONE;
        for _ in 0..127 {
            r = r * r * self;
        }
        r * r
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

/// Multiplication in GF(2^128) as kernels inline it: hot loops take the multiplier as a type parameter and are
/// compiled once per multiplier, the hardware ones under their target features (see `backends::Tape`).
pub(crate) trait Clmul {
    /// `a * b`, unreduced.
    fn wide(a: F, b: F) -> Wide;
    /// `a * b`.
    fn mul(a: F, b: F) -> F;
}

/// Bit by bit, for CPUs without carry-less multiply.
#[cfg_attr(all(target_arch = "aarch64", target_feature = "aes"), allow(dead_code))]
pub(crate) struct Soft;
impl Clmul for Soft {
    #[inline(always)]
    fn wide(a: F, b: F) -> Wide {
        let (a0, a1, b0, b1) = (a.0 as u64, (a.0 >> 64) as u64, b.0 as u64, (b.0 >> 64) as u64);
        let mid = clmul64_soft(a0, b1) ^ clmul64_soft(a1, b0);
        Wide { hi: clmul64_soft(a1, b1) ^ (mid >> 64), lo: clmul64_soft(a0, b0) ^ (mid << 64) }
    }
    #[inline(always)]
    fn mul(a: F, b: F) -> F {
        Self::wide(a, b).reduce()
    }
}

/// x86-64 PCLMULQDQ. Only for code that runs after [`has_clmul`] under `#[target_feature(enable = "pclmulqdq")]`,
/// where it inlines.
#[cfg(target_arch = "x86_64")]
pub(crate) struct Pclmul;
#[cfg(target_arch = "x86_64")]
impl Pclmul {
    /// The 255-bit product, as its high and low halves.
    #[inline(always)]
    fn clmul(a: F, b: F) -> [std::arch::x86_64::__m128i; 2] {
        use std::arch::x86_64::*;
        // SAFETY: the callers run with PCLMULQDQ (see above); __m128i and u128 have the same size.
        unsafe {
            let (x, y) = (std::mem::transmute::<u128, __m128i>(a.0), std::mem::transmute::<u128, __m128i>(b.0));
            let mid = _mm_xor_si128(_mm_clmulepi64_si128(x, y, 0x01), _mm_clmulepi64_si128(x, y, 0x10));
            let (lo, hi) = (_mm_clmulepi64_si128(x, y, 0x00), _mm_clmulepi64_si128(x, y, 0x11));
            [_mm_xor_si128(hi, _mm_srli_si128(mid, 8)), _mm_xor_si128(lo, _mm_slli_si128(mid, 8))]
        }
    }
}
#[cfg(target_arch = "x86_64")]
impl Clmul for Pclmul {
    #[inline(always)]
    fn wide(a: F, b: F) -> Wide {
        let [hi, lo] = Self::clmul(a, b);
        use std::arch::x86_64::__m128i;
        // SAFETY: __m128i and u128 have the same size.
        unsafe { Wide { hi: std::mem::transmute::<__m128i, u128>(hi), lo: std::mem::transmute::<__m128i, u128>(lo) } }
    }
    #[inline(always)]
    fn mul(a: F, b: F) -> F {
        use std::arch::x86_64::*;
        let [hi, lo] = Self::clmul(a, b);
        // SAFETY: as in `clmul`.
        unsafe {
            // x^128 = x^7 + x^2 + x + 1 (0x87): fold the top 64 bits, then the 64 bits and the overflow at x^128.
            let p = _mm_set_epi64x(0, 0x87);
            let t = _mm_clmulepi64_si128(hi, p, 0x01);
            let (lo, g) = (_mm_xor_si128(lo, _mm_slli_si128(t, 8)), _mm_xor_si128(hi, _mm_srli_si128(t, 8)));
            F(std::mem::transmute::<__m128i, u128>(_mm_xor_si128(lo, _mm_clmulepi64_si128(g, p, 0x00))))
        }
    }
}

/// AArch64 (Apple Silicon included): PMULL, part of the AES extension every Apple core has.
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
pub(crate) struct Pmull;
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
impl Pmull {
    /// The 255-bit product, as its high and low halves.
    #[inline(always)]
    fn clmul(a: F, b: F) -> [std::arch::aarch64::uint8x16_t; 2] {
        use std::arch::aarch64::*;
        let (a0, a1, b0, b1) = (a.0 as u64, (a.0 >> 64) as u64, b.0 as u64, (b.0 >> 64) as u64);
        // SAFETY: the `aes` target feature is enabled at compile time.
        unsafe {
            let m = |x, y| vreinterpretq_u8_p128(vmull_p64(x, y));
            let (z, mid) = (vdupq_n_u8(0), veorq_u8(m(a0, b1), m(a1, b0)));
            [veorq_u8(m(a1, b1), vextq_u8(mid, z, 8)), veorq_u8(m(a0, b0), vextq_u8(z, mid, 8))]
        }
    }
}
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
impl Clmul for Pmull {
    #[inline(always)]
    fn wide(a: F, b: F) -> Wide {
        let [hi, lo] = Self::clmul(a, b);
        use std::arch::aarch64::uint8x16_t;
        // SAFETY: uint8x16_t and u128 have the same size.
        unsafe {
            Wide { hi: std::mem::transmute::<uint8x16_t, u128>(hi), lo: std::mem::transmute::<uint8x16_t, u128>(lo) }
        }
    }
    #[inline(always)]
    fn mul(a: F, b: F) -> F {
        use std::arch::aarch64::*;
        let [hi, lo] = Self::clmul(a, b);
        // SAFETY: the `aes` target feature is enabled at compile time; uint8x16_t and u128 have the same size.
        unsafe {
            // x^128 = x^7 + x^2 + x + 1 (0x87): fold the top 64 bits, then the 64 bits and the overflow at x^128.
            let z = vdupq_n_u8(0);
            let t = vreinterpretq_u8_p128(vmull_p64(vgetq_lane_u64(vreinterpretq_u64_u8(hi), 1), 0x87));
            let (lo, g) = (veorq_u8(lo, vextq_u8(z, t, 8)), veorq_u8(hi, vextq_u8(t, z, 8)));
            let g = vreinterpretq_u8_p128(vmull_p64(vgetq_lane_u64(vreinterpretq_u64_u8(g), 0), 0x87));
            F(std::mem::transmute::<uint8x16_t, u128>(veorq_u8(lo, g)))
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq,sse2")]
#[inline]
unsafe fn mul_x86(a: F, b: F) -> F {
    Pclmul::mul(a, b)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq,sse2")]
#[inline]
unsafe fn wide_x86(a: F, b: F) -> Wide {
    Pclmul::wide(a, b)
}

#[inline(always)]
fn mul_impl(a: u128, b: u128) -> u128 {
    #[cfg(target_arch = "x86_64")]
    let p = if has_clmul() {
        // SAFETY: the CPU supports PCLMULQDQ (checked above).
        unsafe { mul_x86(F(a), F(b)) }
    } else {
        Soft::mul(F(a), F(b))
    };
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    let p = Pmull::mul(F(a), F(b));
    #[cfg(not(any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "aes"))))]
    let p = Soft::mul(F(a), F(b));
    p.0
}

/// `a[i] * b[i]` for every `i`, unreduced, with multiplier `M`.
#[inline(always)]
fn wide_each_with<M: Clmul, const L: usize>(a: [F; L], b: [F; L]) -> [Wide; L] {
    // A loop rather than `from_fn`, whose closure would not inherit the target features of the caller.
    let mut o = [Wide::ZERO; L];
    for i in 0..L {
        o[i] = M::wide(a[i], b[i]);
    }
    o
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq,sse2")]
unsafe fn wide_each_x86<const L: usize>(a: [F; L], b: [F; L]) -> [Wide; L] {
    wide_each_with::<Pclmul, L>(a, b)
}

/// `a[i] * b[i]` for every `i`, unreduced, with the best multiplier the CPU has, in one call: for code outside
/// the kernels, where every product on its own would be a call.
#[inline(always)]
pub(crate) fn wide_each<const L: usize>(a: [F; L], b: [F; L]) -> [Wide; L] {
    #[cfg(target_arch = "x86_64")]
    let p = if has_clmul() {
        // SAFETY: the CPU supports PCLMULQDQ (checked above).
        unsafe { wide_each_x86(a, b) }
    } else {
        wide_each_with::<Soft, L>(a, b)
    };
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    let p = wide_each_with::<Pmull, L>(a, b);
    #[cfg(not(any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "aes"))))]
    let p = wide_each_with::<Soft, L>(a, b);
    p
}

/// A product in GF(2^128) before its reduction. Sums of products reduce once, at the end.
#[derive(Clone, Copy, Debug, Default)]
pub struct Wide {
    hi: u128,
    lo: u128,
}

impl Wide {
    pub const ZERO: Wide = Wide { hi: 0, lo: 0 };
    /// `a * b`, unreduced, with the best multiplier the CPU has (for code outside the kernels).
    #[inline(always)]
    pub fn mul(a: F, b: F) -> Wide {
        #[cfg(target_arch = "x86_64")]
        let p = if has_clmul() {
            // SAFETY: the CPU supports PCLMULQDQ (checked above).
            unsafe { wide_x86(a, b) }
        } else {
            Soft::wide(a, b)
        };
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        let p = Pmull::wide(a, b);
        #[cfg(not(any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "aes"))))]
        let p = Soft::wide(a, b);
        p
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

    /// The products of `M`, reduced and unreduced, against the bit-by-bit ones.
    fn check<M: Clmul>(x: u128, y: u128) {
        assert_eq!(M::mul(F(x), F(y)).0, mul_soft(x, y));
        let mut s = M::wide(F(x), F(y));
        s += M::wide(F(y), F(x ^ y));
        assert_eq!(s.reduce().0, mul_soft(x, y) ^ mul_soft(y, x ^ y));
    }

    #[test]
    fn mul_matches_soft() {
        let mut x: u128 = 0x0123456789abcdef_fedcba9876543210;
        let mut y: u128 = 0xdeadbeefcafebabe_1122334455667788;
        for _ in 0..1000 {
            assert_eq!(mul_impl(x, y), mul_soft(x, y));
            check::<Soft>(x, y);
            #[cfg(target_arch = "x86_64")]
            if has_clmul() {
                check::<Pclmul>(x, y);
            }
            #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
            check::<Pmull>(x, y);
            x = x.rotate_left(13) ^ y.wrapping_mul(3);
            y = y.rotate_left(7) ^ x;
        }
        assert_eq!(mul_impl(u128::MAX, u128::MAX), mul_soft(u128::MAX, u128::MAX));
    }

    #[test]
    fn inverse() {
        let mut x = F(0x0123456789abcdef_fedcba9876543210);
        for _ in 0..100 {
            assert_eq!(x * x.inv(), F::ONE);
            x = x * x + F(3);
        }
        assert_eq!(F::ONE.inv(), F::ONE);
        assert_eq!(F::ZERO.inv(), F::ZERO);
    }
}
