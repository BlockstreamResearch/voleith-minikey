//! AES-128 for the GGM tree and the leaf expansion, many independent keys at a time.
//!
//! Every key is used for a few blocks only, so the key schedule matters as much as the blocks: it runs on the AES
//! units too (`SubWord` is the last AES round of a block whose four words are `RotWord(w3)`), several keys per
//! vector, and many keys and blocks are in flight at once to hide the latency of the AES instructions.
//! Backends: VAES on 512-bit vectors (four blocks per instruction) and AES-NI on x86, the AES instructions on
//! aarch64, and the `aes` crate elsewhere. All give the same output.
use crate::vole::{Iv, Seed};

/// AES-CTR block `j` under tweak `twk`: the IV with `twk` added to its upper 32-bit word and `j` to its lower one.
#[inline]
pub(crate) fn ctr_block(iv: &Iv, twk: u32, j: u32) -> [u8; 16] {
    let word = |i: usize| u32::from_le_bytes(iv[4 * i..4 * i + 4].try_into().unwrap());
    let mut b = *iv;
    b[0..4].copy_from_slice(&word(0).wrapping_add(j).to_le_bytes());
    b[12..16].copy_from_slice(&word(3).wrapping_add(twk).to_le_bytes());
    b
}

/// Round constants of the AES-128 key schedule.
const RCON: [u32; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];
/// Byte shuffle that puts `RotWord(w3)` into every word of a round key.
const ROT_W3: [u8; 16] = [13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 15, 12];

/// A vector of [`Aes::LANES`] AES blocks and the operations on it. A value of the type proves that the CPU has
/// the instructions, so the methods are safe.
trait Aes: Copy {
    type V: Copy;
    const LANES: usize;
    /// `LANES` consecutive blocks of `b`.
    fn load(self, b: &[[u8; 16]]) -> Self::V;
    fn store(self, x: Self::V, out: &mut [[u8; 16]]);
    /// Stores the `LANES` blocks as `2 LANES` little-endian words.
    fn store_words(self, x: Self::V, out: &mut [u64]);
    /// Lane `l` of `x` in every lane.
    fn broadcast(self, x: Self::V, l: usize) -> Self::V;
    /// `x` with `t + l` added to word `W` of lane `l`.
    fn add_lanes<const W: usize>(self, x: Self::V, t: u32) -> Self::V;
    /// The round key after `w` in each lane, with round constant `RCON[r]`.
    fn key_round(self, w: Self::V, r: usize) -> Self::V;
    /// Encrypts block `n` of `x` under the round keys `rk[n % K]`.
    fn encrypt<const N: usize, const K: usize>(self, x: &mut [Self::V; N], rk: &[[Self::V; 11]; K]);
    /// Encrypts block `n` of `x` under the key `k[n % K]`, expanding the keys round by round.
    fn encrypt_fresh<const N: usize, const K: usize>(self, x: &mut [Self::V; N], k: [Self::V; K]);
}

/// The round keys of the key in each lane of `k`.
#[inline(always)]
fn expand_key<A: Aes>(a: A, k: A::V) -> [A::V; 11] {
    let mut rk = [k; 11];
    for r in 0..10 {
        rk[r + 1] = a.key_round(rk[r], r);
    }
    rk
}

/// Most lanes of a backend.
const MAX_LANES: usize = 4;
/// Keys per call of the length-doubling PRG, in vectors.
const PRG_VECS: usize = 4;
/// Blocks of one leaf expansion in flight, in vectors.
const CTR_VECS: usize = 8;

/// Length-doubling PRG of consecutive GGM nodes: `out[2n]` and `out[2n + 1]` are the children of node `first + n`,
/// whose seed is `seeds[n]`.
#[inline(always)]
fn prg2_with<A: Aes>(a: A, seeds: &[Seed], iv: &Iv, first: usize, out: &mut [Seed]) {
    let per = PRG_VECS * A::LANES;
    let base = [a.load(&[ctr_block(iv, 0, 0); MAX_LANES]), a.load(&[ctr_block(iv, 0, 1); MAX_LANES])];
    let mut blocks = [[[0u8; 16]; PRG_VECS * MAX_LANES]; 2];
    for (c, (seeds, out)) in seeds.chunks(per).zip(out.chunks_mut(2 * per)).enumerate() {
        let mut keys = [[0u8; 16]; PRG_VECS * MAX_LANES];
        keys[..seeds.len()].copy_from_slice(seeds);
        let (mut k, mut x) = ([base[0]; PRG_VECS], [base[0]; 2 * PRG_VECS]);
        for v in 0..PRG_VECS {
            k[v] = a.load(&keys[v * A::LANES..]);
            let node = (first + c * per + v * A::LANES) as u32;
            x[v] = a.add_lanes::<3>(base[0], node);
            x[PRG_VECS + v] = a.add_lanes::<3>(base[1], node);
        }
        a.encrypt_fresh(&mut x, k);
        for v in 0..PRG_VECS {
            a.store(x[v], &mut blocks[0][v * A::LANES..]);
            a.store(x[PRG_VECS + v], &mut blocks[1][v * A::LANES..]);
        }
        for (n, o) in out.chunks_mut(2).enumerate() {
            o.copy_from_slice(&[blocks[0][n], blocks[1][n]]);
        }
    }
}

// No closures in the code that runs for each backend: they would not be compiled for its CPU features.

/// Encrypts the `N` vectors of counter blocks from block `j` on into `out`, which they fill or overfill.
#[inline(always)]
fn ctr_run<A: Aes, const N: usize>(a: A, base: A::V, rk: &[A::V; 11], j: usize, out: &mut [u64]) {
    let w = 2 * A::LANES;
    let mut x = [base; N];
    for (n, x) in x.iter_mut().enumerate() {
        *x = a.add_lanes::<0>(base, (j + n * A::LANES) as u32);
    }
    a.encrypt(&mut x, &[*rk]);
    if out.len() == N * w {
        for (n, x) in x.into_iter().enumerate() {
            a.store_words(x, &mut out[n * w..]);
        }
    } else {
        let mut tmp = [0u64; CTR_VECS * 2 * MAX_LANES];
        for (n, x) in x.into_iter().enumerate() {
            a.store_words(x, &mut tmp[n * w..]);
        }
        out.copy_from_slice(&tmp[..out.len()]);
    }
}

/// Expands each seed into `nw` words of `out` (AES-CTR under the seed, tweak `twk`).
#[inline(always)]
fn expand_with<A: Aes>(a: A, seeds: &[Seed], iv: &Iv, twk: u32, nw: usize, out: &mut [u64]) {
    let base = a.load(&[ctr_block(iv, twk, 0); MAX_LANES]);
    let w = 2 * A::LANES;
    for (seeds, out) in seeds.chunks(A::LANES).zip(out.chunks_mut(A::LANES * nw)) {
        let mut keys = [[0u8; 16]; MAX_LANES];
        keys[..seeds.len()].copy_from_slice(seeds);
        let rk = expand_key(a, a.load(&keys));
        for (l, out) in out.chunks_mut(nw).enumerate() {
            let mut k = rk;
            for k in &mut k {
                *k = a.broadcast(*k, l);
            }
            let rk = k;
            let mut at = 0;
            // The last block may fill half a pair of words.
            while nw - at > (CTR_VECS - 1) * w {
                let end = nw.min(at + CTR_VECS * w);
                ctr_run::<A, CTR_VECS>(a, base, &rk, at / 2, &mut out[at..end]);
                at = end;
            }
            // The rest in fewer vectors.
            let rest = (nw - at).div_ceil(w);
            if rest & 4 != 0 {
                let end = nw.min(at + 4 * w);
                ctr_run::<A, 4>(a, base, &rk, at / 2, &mut out[at..end]);
                at = end;
            }
            if rest & 2 != 0 {
                let end = nw.min(at + 2 * w);
                ctr_run::<A, 2>(a, base, &rk, at / 2, &mut out[at..end]);
                at = end;
            }
            if rest & 1 != 0 {
                ctr_run::<A, 1>(a, base, &rk, at / 2, &mut out[at..]);
            }
        }
    }
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use super::{Aes, RCON, ROT_W3};
    use std::arch::x86_64::*;

    /// VAES on 512-bit vectors: four blocks per instruction.
    #[derive(Clone, Copy)]
    pub struct Vaes512(());

    impl Vaes512 {
        pub fn new() -> Option<Self> {
            (is_x86_feature_detected!("vaes")
                && is_x86_feature_detected!("avx512f")
                && is_x86_feature_detected!("avx512bw"))
            .then_some(Vaes512(()))
        }
    }

    // SAFETY (all `unsafe` blocks of this impl): `Vaes512` exists only if the CPU has VAES, AVX-512F and AVX-512BW,
    // and every load or store stays within its slice, as the asserts check.
    impl Aes for Vaes512 {
        type V = __m512i;
        const LANES: usize = 4;
        #[inline(always)]
        fn load(self, b: &[[u8; 16]]) -> __m512i {
            assert!(b.len() >= 4);
            unsafe { _mm512_loadu_si512(b.as_ptr().cast()) }
        }
        #[inline(always)]
        fn store(self, x: __m512i, out: &mut [[u8; 16]]) {
            assert!(out.len() >= 4);
            unsafe { _mm512_storeu_si512(out.as_mut_ptr().cast(), x) }
        }
        #[inline(always)]
        fn store_words(self, x: __m512i, out: &mut [u64]) {
            assert!(out.len() >= 8);
            unsafe { _mm512_storeu_si512(out.as_mut_ptr().cast(), x) }
        }
        #[inline(always)]
        fn broadcast(self, x: __m512i, l: usize) -> __m512i {
            unsafe {
                match l {
                    0 => _mm512_shuffle_i32x4::<0x00>(x, x),
                    1 => _mm512_shuffle_i32x4::<0x55>(x, x),
                    2 => _mm512_shuffle_i32x4::<0xaa>(x, x),
                    _ => _mm512_shuffle_i32x4::<0xff>(x, x),
                }
            }
        }
        #[inline(always)]
        fn add_lanes<const W: usize>(self, x: __m512i, t: u32) -> __m512i {
            let mut d = [0u32; 16];
            for l in 0..4 {
                d[4 * l + W] = t.wrapping_add(l as u32);
            }
            unsafe { _mm512_add_epi32(x, _mm512_loadu_si512(d.as_ptr().cast())) }
        }
        #[inline(always)]
        fn key_round(self, w: __m512i, r: usize) -> __m512i {
            unsafe {
                let rot = _mm512_broadcast_i32x4(_mm_loadu_si128(ROT_W3.as_ptr().cast()));
                let t = _mm512_aesenclast_epi128(_mm512_shuffle_epi8(w, rot), _mm512_set1_epi32(RCON[r] as i32));
                let w = _mm512_xor_si512(w, _mm512_bslli_epi128::<4>(w));
                let w = _mm512_xor_si512(w, _mm512_bslli_epi128::<8>(w));
                _mm512_xor_si512(w, t)
            }
        }
        #[inline(always)]
        #[allow(clippy::needless_range_loop)] // the round index picks the round key of every key
        fn encrypt<const N: usize, const K: usize>(self, x: &mut [__m512i; N], rk: &[[__m512i; 11]; K]) {
            unsafe {
                for (n, x) in x.iter_mut().enumerate() {
                    *x = _mm512_xor_si512(*x, rk[n % K][0]);
                }
                for r in 1..10 {
                    for (n, x) in x.iter_mut().enumerate() {
                        *x = _mm512_aesenc_epi128(*x, rk[n % K][r]);
                    }
                }
                for (n, x) in x.iter_mut().enumerate() {
                    *x = _mm512_aesenclast_epi128(*x, rk[n % K][10]);
                }
            }
        }
        #[inline(always)]
        fn encrypt_fresh<const N: usize, const K: usize>(self, x: &mut [__m512i; N], mut k: [__m512i; K]) {
            unsafe {
                for (n, x) in x.iter_mut().enumerate() {
                    *x = _mm512_xor_si512(*x, k[n % K]);
                }
                for r in 0..10 {
                    for k in &mut k {
                        *k = self.key_round(*k, r);
                    }
                    for (n, x) in x.iter_mut().enumerate() {
                        *x = if r < 9 {
                            _mm512_aesenc_epi128(*x, k[n % K])
                        } else {
                            _mm512_aesenclast_epi128(*x, k[n % K])
                        };
                    }
                }
            }
        }
    }

    /// AES-NI: one block per instruction.
    #[derive(Clone, Copy)]
    pub struct AesNi(());

    impl AesNi {
        pub fn new() -> Option<Self> {
            (is_x86_feature_detected!("aes") && is_x86_feature_detected!("ssse3")).then_some(AesNi(()))
        }
    }

    // SAFETY (all `unsafe` blocks of this impl): `AesNi` exists only if the CPU has AES-NI and SSSE3, and every load
    // or store stays within its slice, as the indexing or the asserts check.
    impl Aes for AesNi {
        type V = __m128i;
        const LANES: usize = 1;
        #[inline(always)]
        fn load(self, b: &[[u8; 16]]) -> __m128i {
            unsafe { _mm_loadu_si128(b[0].as_ptr().cast()) }
        }
        #[inline(always)]
        fn store(self, x: __m128i, out: &mut [[u8; 16]]) {
            unsafe { _mm_storeu_si128(out[0].as_mut_ptr().cast(), x) }
        }
        #[inline(always)]
        fn store_words(self, x: __m128i, out: &mut [u64]) {
            assert!(out.len() >= 2);
            unsafe { _mm_storeu_si128(out.as_mut_ptr().cast(), x) }
        }
        #[inline(always)]
        fn broadcast(self, x: __m128i, _: usize) -> __m128i {
            x
        }
        #[inline(always)]
        fn add_lanes<const W: usize>(self, x: __m128i, t: u32) -> __m128i {
            let mut d = [0u32; 4];
            d[W] = t;
            unsafe { _mm_add_epi32(x, _mm_loadu_si128(d.as_ptr().cast())) }
        }
        #[inline(always)]
        fn key_round(self, w: __m128i, r: usize) -> __m128i {
            unsafe {
                let rot = _mm_loadu_si128(ROT_W3.as_ptr().cast());
                let t = _mm_aesenclast_si128(_mm_shuffle_epi8(w, rot), _mm_set1_epi32(RCON[r] as i32));
                let w = _mm_xor_si128(w, _mm_slli_si128::<4>(w));
                let w = _mm_xor_si128(w, _mm_slli_si128::<8>(w));
                _mm_xor_si128(w, t)
            }
        }
        #[inline(always)]
        #[allow(clippy::needless_range_loop)] // the round index picks the round key of every key
        fn encrypt<const N: usize, const K: usize>(self, x: &mut [__m128i; N], rk: &[[__m128i; 11]; K]) {
            unsafe {
                for (n, x) in x.iter_mut().enumerate() {
                    *x = _mm_xor_si128(*x, rk[n % K][0]);
                }
                for r in 1..10 {
                    for (n, x) in x.iter_mut().enumerate() {
                        *x = _mm_aesenc_si128(*x, rk[n % K][r]);
                    }
                }
                for (n, x) in x.iter_mut().enumerate() {
                    *x = _mm_aesenclast_si128(*x, rk[n % K][10]);
                }
            }
        }
        #[inline(always)]
        fn encrypt_fresh<const N: usize, const K: usize>(self, x: &mut [__m128i; N], mut k: [__m128i; K]) {
            unsafe {
                for (n, x) in x.iter_mut().enumerate() {
                    *x = _mm_xor_si128(*x, k[n % K]);
                }
                for r in 0..10 {
                    for k in &mut k {
                        *k = self.key_round(*k, r);
                    }
                    for (n, x) in x.iter_mut().enumerate() {
                        *x = if r < 9 { _mm_aesenc_si128(*x, k[n % K]) } else { _mm_aesenclast_si128(*x, k[n % K]) };
                    }
                }
            }
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
mod arm {
    use super::{Aes, RCON, ROT_W3};
    use std::arch::aarch64::*;

    /// The ARMv8 AES instructions: one block per instruction.
    #[derive(Clone, Copy)]
    pub struct ArmAes(());

    impl ArmAes {
        pub fn new() -> Option<Self> {
            std::arch::is_aarch64_feature_detected!("aes").then_some(ArmAes(()))
        }
    }

    // SAFETY (all `unsafe` blocks of this impl): `ArmAes` exists only if the CPU has the AES instructions (and NEON,
    // which they imply), and every load or store stays within its slice, as the indexing or the asserts check.
    impl Aes for ArmAes {
        type V = uint8x16_t;
        const LANES: usize = 1;
        #[inline(always)]
        fn load(self, b: &[[u8; 16]]) -> uint8x16_t {
            unsafe { vld1q_u8(b[0].as_ptr()) }
        }
        #[inline(always)]
        fn store(self, x: uint8x16_t, out: &mut [[u8; 16]]) {
            unsafe { vst1q_u8(out[0].as_mut_ptr(), x) }
        }
        #[inline(always)]
        fn store_words(self, x: uint8x16_t, out: &mut [u64]) {
            assert!(out.len() >= 2);
            unsafe { vst1q_u64(out.as_mut_ptr(), vreinterpretq_u64_u8(x)) }
        }
        #[inline(always)]
        fn broadcast(self, x: uint8x16_t, _: usize) -> uint8x16_t {
            x
        }
        #[inline(always)]
        fn add_lanes<const W: usize>(self, x: uint8x16_t, t: u32) -> uint8x16_t {
            let mut d = [0u32; 4];
            d[W] = t;
            unsafe { vreinterpretq_u8_u32(vaddq_u32(vreinterpretq_u32_u8(x), vld1q_u32(d.as_ptr()))) }
        }
        #[inline(always)]
        fn key_round(self, w: uint8x16_t, r: usize) -> uint8x16_t {
            unsafe {
                let (rot, zero) = (vld1q_u8(ROT_W3.as_ptr()), vdupq_n_u8(0));
                // AESE with a zero key is SubBytes after ShiftRows, which leaves four equal words alone.
                let t = veorq_u8(vaeseq_u8(vqtbl1q_u8(w, rot), zero), vreinterpretq_u8_u32(vdupq_n_u32(RCON[r])));
                let w = veorq_u8(w, vextq_u8::<12>(zero, w));
                let w = veorq_u8(w, vextq_u8::<8>(zero, w));
                veorq_u8(w, t)
            }
        }
        #[inline(always)]
        #[allow(clippy::needless_range_loop)] // the round index picks the round key of every key
        fn encrypt<const N: usize, const K: usize>(self, x: &mut [uint8x16_t; N], rk: &[[uint8x16_t; 11]; K]) {
            unsafe {
                for r in 0..9 {
                    for (n, x) in x.iter_mut().enumerate() {
                        *x = vaesmcq_u8(vaeseq_u8(*x, rk[n % K][r]));
                    }
                }
                for (n, x) in x.iter_mut().enumerate() {
                    *x = veorq_u8(vaeseq_u8(*x, rk[n % K][9]), rk[n % K][10]);
                }
            }
        }
        #[inline(always)]
        fn encrypt_fresh<const N: usize, const K: usize>(self, x: &mut [uint8x16_t; N], mut k: [uint8x16_t; K]) {
            unsafe {
                for r in 0..10 {
                    for (n, x) in x.iter_mut().enumerate() {
                        *x = vaeseq_u8(*x, k[n % K]);
                        if r < 9 {
                            *x = vaesmcq_u8(*x);
                        }
                    }
                    for k in &mut k {
                        *k = self.key_round(*k, r);
                    }
                }
                for (n, x) in x.iter_mut().enumerate() {
                    *x = veorq_u8(*x, k[n % K]);
                }
            }
        }
    }
}

/// The `aes` crate, for CPUs without AES instructions.
mod soft {
    use super::{Iv, Seed, ctr_block};
    use aes::Aes128;
    use aes::cipher::{Array, BlockCipherEncrypt, KeyInit};

    pub fn prg2(seeds: &[Seed], iv: &Iv, first: usize, out: &mut [Seed]) {
        for (n, (s, o)) in seeds.iter().zip(out.chunks_mut(2)).enumerate() {
            let mut b = [0, 1].map(|j| Array(ctr_block(iv, (first + n) as u32, j)));
            Aes128::new(&Array(*s)).encrypt_blocks(&mut b);
            o.copy_from_slice(&b.map(|b| b.0));
        }
    }

    pub fn expand(seeds: &[Seed], iv: &Iv, twk: u32, nw: usize, out: &mut [u64]) {
        for (s, out) in seeds.iter().zip(out.chunks_mut(nw)) {
            let c = Aes128::new(&Array(*s));
            for (n, words) in out.chunks_mut(16).enumerate() {
                let mut blocks: [_; 8] = std::array::from_fn(|j| Array(ctr_block(iv, twk, (8 * n + j) as u32)));
                c.encrypt_blocks(&mut blocks[..words.len().div_ceil(2)]);
                for (w, x) in words.iter_mut().zip(blocks.iter().flat_map(|b| b.chunks(8))) {
                    *w = u64::from_le_bytes(x.try_into().unwrap());
                }
            }
        }
    }
}

/// Generates the dispatch of `prg2` and `expand` to the backends; `$a` is the backend in scope of `$body`.
macro_rules! dispatch {
    ($(#[$m:meta])* fn $name:ident($($arg:ident: $t:ty),*) via $generic:ident, $soft:path) => {
        $(#[$m])*
        pub fn $name($($arg: $t),*) {
            #[cfg(target_arch = "x86_64")]
            {
                #[target_feature(enable = "avx512f,avx512bw,vaes")]
                fn vaes(a: x86::Vaes512, $($arg: $t),*) { $generic(a, $($arg),*) }
                #[target_feature(enable = "aes,ssse3")]
                fn aesni(a: x86::AesNi, $($arg: $t),*) { $generic(a, $($arg),*) }
                // SAFETY: the backend value proves that the CPU has the features of the function.
                if let Some(a) = x86::Vaes512::new() {
                    return unsafe { vaes(a, $($arg),*) };
                }
                if let Some(a) = x86::AesNi::new() {
                    return unsafe { aesni(a, $($arg),*) };
                }
            }
            #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
            {
                #[target_feature(enable = "aes,neon")]
                fn arm(a: arm::ArmAes, $($arg: $t),*) { $generic(a, $($arg),*) }
                // SAFETY: the backend value proves that the CPU has the features of the function.
                if let Some(a) = arm::ArmAes::new() {
                    return unsafe { arm(a, $($arg),*) };
                }
            }
            $soft($($arg),*)
        }
    };
}

dispatch! {
    /// Length-doubling PRG of consecutive GGM nodes: `out[2n]` and `out[2n + 1]` are the two blocks of the PRG
    /// with tweak `first + n` under `seeds[n]`.
    fn prg2(seeds: &[Seed], iv: &Iv, first: usize, out: &mut [Seed]) via prg2_with, soft::prg2
}

dispatch! {
    /// Expands each seed into the next `nw` words of `out`: AES-CTR under the seed, tweak `twk`.
    fn expand(seeds: &[Seed], iv: &Iv, twk: u32, nw: usize, out: &mut [u64]) via expand_with, soft::expand
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rand_bytes(seed: u64, n: usize) -> Vec<u8> {
        (0..n as u64).map(|i| ((seed ^ i).wrapping_mul(0x9E3779B97F4A7C15) >> 56) as u8).collect()
    }

    /// A backend agrees with the `aes` crate, on any number of seeds and words.
    fn check<A: Aes>(a: A) {
        let iv: Iv = rand_bytes(1, 16).try_into().unwrap();
        for n in [1, 3, 4, 5, 16, 17, 40] {
            let seeds: Vec<Seed> = rand_bytes(n as u64, 16 * n).chunks(16).map(|c| c.try_into().unwrap()).collect();
            let first = (1 << 31) - 7;
            let (mut want, mut got) = (vec![[0u8; 16]; 2 * n], vec![[0u8; 16]; 2 * n]);
            soft::prg2(&seeds, &iv, first, &mut want);
            prg2_with(a, &seeds, &iv, first, &mut got);
            assert_eq!(got, want);
            for nw in (1..=72).chain([127, 128, 131, 319]) {
                let (mut want, mut got) = (vec![0u64; n * nw], vec![0u64; n * nw]);
                soft::expand(&seeds, &iv, u32::MAX - 5, nw, &mut want);
                expand_with(a, &seeds, &iv, u32::MAX - 5, nw, &mut got);
                assert_eq!(got, want, "{n} seeds, {nw} words");
            }
        }
    }

    #[test]
    fn backends_match_aes_crate() {
        #[cfg(target_arch = "x86_64")]
        {
            if let Some(a) = x86::Vaes512::new() {
                check(a);
            }
            if let Some(a) = x86::AesNi::new() {
                check(a);
            }
        }
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        if let Some(a) = arm::ArmAes::new() {
            check(a);
        }
    }
}
