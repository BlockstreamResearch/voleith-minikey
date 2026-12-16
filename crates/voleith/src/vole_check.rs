//! The VOLE consistency checks: FAEST v2's VOLEHash on each bit column without CRT, FAEST v3's on field elements with it.
use crate::Layout;
use crate::gf::{F, Wide, mul64};
use crate::vole::chunks;

/// Output length of the VOLE check: 128 + B bits with B = 16.
pub(crate) const VOLE_CHECK_BITS: usize = 128 + 16;

/// The key of [`vole_hashes`]: r_0..r_3, s in GF(2^128) and t in GF(2^64).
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

/// FAEST v2 VOLEHash of each column: polynomial hashes over GF(2^128) and GF(2^64) of the first `l1` bits,
/// mixed by a 2x2 matrix, truncated to 144 bits and masked by the last 144 bits of the column.
/// The second output word holds 16 bits. GF(2)-linear, about 2^-144-almost universal for our input length.
///
/// Horner's rule runs on all the columns side by side, so that their products do not wait for each other.
pub(crate) fn vole_hashes(cols: &[&[u64]], lay: &Layout, key: &VoleHashKey) -> Vec<[u128; 2]> {
    #[inline(always)]
    fn imp(cols: &[&[u64]], lay: &Layout, key: &VoleHashKey) -> Vec<[u128; 2]> {
        let mut h0 = vec![F::ZERO; cols.len()];
        for c in 0..lay.l1 / 128 {
            for (h, w) in h0.iter_mut().zip(cols) {
                *h = *h * key.s + F(w[2 * c] as u128 | (w[2 * c + 1] as u128) << 64);
            }
        }
        let mut h1 = vec![0u64; cols.len()];
        for i in 0..lay.l1 / 64 {
            for (h, w) in h1.iter_mut().zip(cols) {
                *h = mul64(*h, key.t) ^ w[i];
            }
        }
        cols.iter()
            .zip(h0.into_iter().zip(h1))
            .map(|(w, (h0, h1))| {
                let h1 = F(h1 as u128);
                let h2 = key.r[0] * h0 + key.r[1] * h1;
                let h3 = key.r[2] * h0 + key.r[3] * h1;
                let m = chunks(w, lay.l1, lay.l1 + 128)[0];
                let m16 = (w[lay.l1 / 64 + 2] & 0xffff) as u128;
                [h2.0 ^ m, (h3.0 & 0xffff) ^ m16]
            })
            .collect()
    }
    #[cfg(target_arch = "x86_64")]
    if crate::gf::has_clmul() {
        /// Compiled with PCLMULQDQ, so that the products inline.
        #[target_feature(enable = "pclmulqdq")]
        fn clmul(cols: &[&[u64]], lay: &Layout, key: &VoleHashKey) -> Vec<[u128; 2]> {
            imp(cols, lay, key)
        }
        // SAFETY: the CPU has PCLMULQDQ.
        return unsafe { clmul(cols, lay, key) };
    }
    imp(cols, lay, key)
}

/// The key of [`kos_hash`]: r_0..r_3 and s_0..s_3 in GF(2^128), s_4 in GF(2^64).
pub(crate) struct KosKey {
    r: [F; 4],
    s: [F; 5],
}

impl KosKey {
    pub(crate) fn new(c: &[u128]) -> Self {
        KosKey {
            r: [F(c[0]), F(c[1]), F(c[2]), F(c[3])],
            s: [F(c[4]), F(c[5]), F(c[6]), F(c[7]), F(c[8] as u64 as u128)],
        }
    }
}

/// A piece of the input of [`kos_hash`]: bits `from..to` of a bit string (each one a field element 0 or 1), or field elements.
pub(crate) enum Part<'a> {
    Bits(&'a [u64], std::ops::Range<usize>),
    Elems(&'a [u128]),
}

/// FAEST v3's VOLEHash: polynomial hashes y_j of `x0` (the concatenation of the parts) at s_0..s_4, mixed as
/// h_j = r_j y_0 + y_(j+1) and masked by `x1`. GF(2^128)-linear, 4 x 128 output bits.
///
/// `y_j = sum_i x_i s_j^(n-1-i)`, so the hash of `A || B` is `y(A) s^|B| + y(B)`: each part is hashed on its own.
pub(crate) fn kos_hash(key: &KosKey, x0: &[Part], x1: [F; 4]) -> [F; 4] {
    let mut y = [F::ZERO; 5];
    for part in x0 {
        let (n, h) = match part {
            Part::Bits(w, r) => (r.len(), hash_bits(&key.s, w, r.clone())),
            Part::Elems(x) => (x.len(), blocks(&powers(&key.s), [x; 5])),
        };
        append(&mut y, &key.s, n, h);
    }
    std::array::from_fn(|j| key.r[j] * y[0] + y[j + 1] + x1[j])
}

/// The hashes of `A || B` from those of `A` (in `y`) and of the `n` elements of `B`.
fn append(y: &mut [F; 5], s: &[F; 5], n: usize, h: [F; 5]) {
    for ((yj, &sj), hj) in y.iter_mut().zip(s).zip(h) {
        *yj = *yj * pow(sj, n) + hj;
    }
}

fn pow(mut s: F, mut n: usize) -> F {
    let mut r = F::ONE;
    while n > 0 {
        if n & 1 == 1 {
            r *= s;
        }
        s *= s;
        n >>= 1;
    }
    r
}

/// Elements per block of [`blocks`].
const BLOCK: usize = 8;

/// `pw[j][k] = s_j^k` for `k <= BLOCK`.
fn powers(s: &[F; 5]) -> [[F; BLOCK + 1]; 5] {
    s.map(|sj| {
        let mut p = [F::ONE; BLOCK + 1];
        for k in 1..=BLOCK {
            p[k] = p[k - 1] * sj;
        }
        p
    })
}

/// Bits a byte at a time: the byte is the element `T_j[byte]` at the point `s_j^8`, where `T_j` holds the sums of the
/// powers `s_j^7..s_j^0` that the byte selects.
fn hash_bits(s: &[F; 5], words: &[u64], r: std::ops::Range<usize>) -> [F; 5] {
    let pw = powers(s);
    let bits = |from: usize, to: usize, y: &mut [F; 5]| {
        for i in from..to {
            tail(y, &pw, [&[(words[i / 64] >> (i % 64)) as u128 & 1]; 5]);
        }
    };
    // Single bits up to a byte boundary, the bytes, then the last bits.
    let lo = r.start.next_multiple_of(8).min(r.end);
    let nb = (r.end - lo) / 8;
    let mut y = [F::ZERO; 5];
    bits(r.start, lo, &mut y);
    let bytes: Vec<Vec<u128>> = pw
        .iter()
        .map(|p| {
            let mut tab = [0u128; 256];
            for x in 1..256usize {
                tab[x] = tab[x & (x - 1)] ^ p[7 - x.trailing_zeros() as usize].0;
            }
            (0..nb).map(|b| tab[(words[(lo / 8 + b) / 8] >> (8 * ((lo / 8 + b) % 8))) as u8 as usize]).collect()
        })
        .collect();
    let s8 = pw.map(|p| p[8]);
    append(&mut y, &s8, nb, blocks(&powers(&s8), std::array::from_fn(|j| &bytes[j][..])));
    bits(lo + 8 * nb, r.end, &mut y);
    y
}

/// The polynomial hashes of `x[j]` at `s_j` (all of the same length), [`BLOCK`] elements at a time; `pw[j][k] = s_j^k`.
/// Uses the widest carry-less multiplier the CPU has.
fn blocks(pw: &[[F; BLOCK + 1]; 5], x: [&[u128]; 5]) -> [F; 5] {
    #[cfg(target_arch = "x86_64")]
    {
        if x86::has_vpclmul() {
            // SAFETY: the CPU has the features of the function.
            return unsafe { x86::blocks4(pw, x) };
        }
        if crate::gf::has_clmul() {
            // SAFETY: the CPU has PCLMULQDQ.
            return unsafe { x86::blocks1(pw, x) };
        }
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    return neon::blocks(pw, x);
    #[allow(unreachable_code)]
    blocks_any(pw, x)
}

/// [`blocks`] on any CPU.
#[inline(always)]
fn blocks_any(pw: &[[F; BLOCK + 1]; 5], x: [&[u128]; 5]) -> [F; 5] {
    let n = x[0].len() / BLOCK * BLOCK;
    let mut y = [F::ZERO; 5];
    for i in (0..n).step_by(BLOCK) {
        for ((yj, p), x) in y.iter_mut().zip(pw).zip(x) {
            let mut acc = Wide::mul(*yj, p[BLOCK]);
            for (t, &xt) in x[i..i + BLOCK - 1].iter().enumerate() {
                acc += Wide::mul(F(xt), p[BLOCK - 1 - t]);
            }
            *yj = acc.reduce() + F(x[i + BLOCK - 1]);
        }
    }
    tail(&mut y, pw, x.map(|x| &x[n..]));
    y
}

/// `y_j = y_j s_j + x` for each `x` of `x[j]`.
#[inline(always)]
fn tail(y: &mut [F; 5], pw: &[[F; BLOCK + 1]; 5], x: [&[u128]; 5]) {
    for ((yj, p), x) in y.iter_mut().zip(pw).zip(x) {
        for &xt in x {
            *yj = *yj * p[1] + F(xt);
        }
    }
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use super::*;
    use std::arch::x86_64::*;

    /// Whether the CPU multiplies four pairs at once, in 512-bit vectors.
    pub(super) fn has_vpclmul() -> bool {
        use std::sync::LazyLock;
        static HAS: LazyLock<bool> = LazyLock::new(|| {
            is_x86_feature_detected!("avx512f")
                && is_x86_feature_detected!("avx512bw")
                && is_x86_feature_detected!("vpclmulqdq")
        });
        *HAS
    }

    /// [`blocks_any`], compiled with PCLMULQDQ so that the products inline.
    #[target_feature(enable = "pclmulqdq")]
    pub(super) fn blocks1(pw: &[[F; BLOCK + 1]; 5], x: [&[u128]; 5]) -> [F; 5] {
        blocks_any(pw, x)
    }

    /// Four interleaved Horner sums, one per lane: lane `l` takes the elements `l mod 4`, eight elements a step as
    /// `Y s^8 + X_a s^4 + X_b`, with one reduction a step. Then `y = sum_l Y_l s^(3-l)`.
    #[target_feature(enable = "avx512f,avx512bw,vpclmulqdq")]
    pub(super) fn blocks4(pw: &[[F; BLOCK + 1]; 5], x: [&[u128]; 5]) -> [F; 5] {
        let splat = |f: F| _mm512_broadcast_i32x4(_mm_set_epi64x((f.0 >> 64) as i64, f.0 as i64));
        let (s4, s8): ([__m512i; 5], [__m512i; 5]) = (pw.map(|p| splat(p[4])), pw.map(|p| splat(p[8])));
        // x^128 = x^7 + x^2 + x + 1.
        let k = _mm512_set1_epi64(0x87);
        let mut y = [_mm512_setzero_si512(); 5];
        let n = x[0].len() / 8 * 8;
        for i in (0..n).step_by(8) {
            for j in 0..5 {
                let p = x[j][i..i + 8].as_ptr();
                // SAFETY: `p` points to 8 elements.
                let (xa, xb) = unsafe { (_mm512_loadu_si512(p.cast()), _mm512_loadu_si512(p.add(4).cast())) };
                let (a, b, s) = (y[j], s8[j], s4[j]);
                let lo =
                    _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x00>(a, b), _mm512_clmulepi64_epi128::<0x00>(xa, s));
                let hi =
                    _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x11>(a, b), _mm512_clmulepi64_epi128::<0x11>(xa, s));
                let mid = _mm512_ternarylogic_epi64::<0x96>(
                    _mm512_clmulepi64_epi128::<0x01>(a, b),
                    _mm512_clmulepi64_epi128::<0x10>(a, b),
                    _mm512_xor_si512(_mm512_clmulepi64_epi128::<0x01>(xa, s), _mm512_clmulepi64_epi128::<0x10>(xa, s)),
                );
                // The product is h x^128 + l; fold the top half of h, then the bottom half, by x^128 = 0x87.
                let l = _mm512_xor_si512(lo, _mm512_bslli_epi128::<8>(mid));
                let h = _mm512_xor_si512(hi, _mm512_bsrli_epi128::<8>(mid));
                let c = _mm512_clmulepi64_epi128::<0x01>(h, k);
                let (l, h) = (
                    _mm512_xor_si512(l, _mm512_bslli_epi128::<8>(c)),
                    _mm512_xor_si512(h, _mm512_bsrli_epi128::<8>(c)),
                );
                y[j] = _mm512_ternarylogic_epi64::<0x96>(l, _mm512_clmulepi64_epi128::<0x00>(h, k), xb);
            }
        }
        let mut out = [F::ZERO; 5];
        for ((o, yj), p) in out.iter_mut().zip(y).zip(pw) {
            let mut lanes = [0u128; 4];
            // SAFETY: `lanes` has room for 64 bytes.
            unsafe { _mm512_storeu_si512(lanes.as_mut_ptr().cast(), yj) };
            *o = lanes.iter().zip(p[..4].iter().rev()).fold(F::ZERO, |acc, (&l, &q)| acc + F(l) * q);
        }
        tail(&mut out, pw, x.map(|x| &x[n..]));
        out
    }
}

/// [`blocks_any`] with the products and the reduction in NEON registers.
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
mod neon {
    use super::*;
    use std::arch::aarch64::*;

    /// The 256-bit product of `a` and `b`, as (low, middle, high) partial products.
    #[inline(always)]
    fn mul(a: uint64x2_t, b: uint64x2_t) -> (uint64x2_t, uint64x2_t, uint64x2_t) {
        // SAFETY: the `aes` and `neon` target features are enabled at compile time.
        unsafe {
            let (pa, pb) = (vreinterpretq_p64_u64(a), vreinterpretq_p64_u64(b));
            let lo = vreinterpretq_u64_p128(vmull_p64(vgetq_lane_u64(a, 0), vgetq_lane_u64(b, 0)));
            let hi = vreinterpretq_u64_p128(vmull_high_p64(pa, pb));
            let m0 = vreinterpretq_u64_p128(vmull_p64(vgetq_lane_u64(a, 0), vgetq_lane_u64(b, 1)));
            let m1 = vreinterpretq_u64_p128(vmull_p64(vgetq_lane_u64(a, 1), vgetq_lane_u64(b, 0)));
            (lo, veorq_u64(m0, m1), hi)
        }
    }

    pub(super) fn blocks(pw: &[[F; BLOCK + 1]; 5], x: [&[u128]; 5]) -> [F; 5] {
        // SAFETY: the `aes` and `neon` target features are enabled at compile time.
        unsafe {
            let ld = |f: u128| vreinterpretq_u64_p128(f);
            let p: [[uint64x2_t; BLOCK + 1]; 5] = pw.map(|q| q.map(|f| ld(f.0)));
            let zero = vdupq_n_u64(0);
            let mut y = [zero; 5];
            let n = x[0].len() / BLOCK * BLOCK;
            for i in (0..n).step_by(BLOCK) {
                for ((yj, p), x) in y.iter_mut().zip(&p).zip(x) {
                    let blk = &x[i..i + BLOCK];
                    let (mut lo, mut mid, mut hi) = mul(*yj, p[BLOCK]);
                    for (t, &xt) in blk[..BLOCK - 1].iter().enumerate() {
                        let (a, b, c) = mul(ld(xt), p[BLOCK - 1 - t]);
                        (lo, mid, hi) = (veorq_u64(lo, a), veorq_u64(mid, b), veorq_u64(hi, c));
                    }
                    // h x^128 + l; fold the top half of h, then the bottom half, by x^128 = 0x87.
                    let l = veorq_u64(lo, vextq_u64(zero, mid, 1));
                    let h = veorq_u64(hi, vextq_u64(mid, zero, 1));
                    let c = vreinterpretq_u64_p128(vmull_p64(vgetq_lane_u64(h, 1), 0x87));
                    let l = veorq_u64(l, vextq_u64(zero, c, 1));
                    let h0 = vgetq_lane_u64(h, 0) ^ vgetq_lane_u64(c, 1);
                    let d = vreinterpretq_u64_p128(vmull_p64(h0, 0x87));
                    *yj = veorq_u64(veorq_u64(l, d), ld(blk[BLOCK - 1]));
                }
            }
            let mut out = y.map(|v| F(vreinterpretq_p128_u64(v)));
            tail(&mut out, pw, x.map(|x| &x[n..]));
            out
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::RngExt;

    /// The chunked, blocked hash is Horner's rule over the concatenated input.
    #[test]
    fn kos_hash_is_horner() {
        let mut rng = rand::rng();
        let key = KosKey::new(&(0..9).map(|_| rng.random()).collect::<Vec<u128>>());
        let words: Vec<u64> = (0..200).map(|_| rng.random()).collect();
        let elems: Vec<u128> = (0..3013).map(|_| rng.random()).collect();
        let x1 = [F(1), F(2), F(3), F(4)];
        for (from, to, n) in [(128, 128 + 7328, elems.len()), (3, 5, 0), (5, 12000, 7), (0, 0, 9), (64, 72, BLOCK)] {
            let parts = [Part::Bits(&words, from..to), Part::Bits(&words, 0..128), Part::Elems(&elems[..n])];
            let bits = (from..to).chain(0..128).map(|i| F::from_bit((words[i / 64] >> (i % 64)) & 1 == 1));
            let xs = bits.chain(elems[..n].iter().map(|&x| F(x)));
            let mut y = [F::ZERO; 5];
            for x in xs {
                for (yj, &sj) in y.iter_mut().zip(&key.s) {
                    *yj = *yj * sj + x;
                }
            }
            let want: [F; 4] = std::array::from_fn(|j| key.r[j] * y[0] + y[j + 1] + x1[j]);
            assert_eq!(kos_hash(&key, &parts, x1), want, "{from}..{to}, {n}");
        }
        // The portable blocks agree with the fast ones.
        let pw = key.s.map(|sj| std::array::from_fn(|k| pow(sj, k)));
        for n in [0, 7, 8, 13, 100] {
            let x = std::array::from_fn(|j| &elems[j..j + n]);
            assert_eq!(blocks_any(&pw, x), blocks(&pw, x));
        }
    }
}
