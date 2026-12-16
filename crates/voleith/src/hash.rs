//! Many short BLAKE3 hashes at once: inputs of one block, one per SIMD lane, byte for byte as `blake3::hash` and
//! `blake3::keyed_hash` would hash them. Backends: AVX-512 (16 lanes) and AVX2 (8 lanes) on x86, NEON (4 lanes)
//! on aarch64, and the `blake3` crate one input at a time elsewhere.
use crate::vole::{Com, Iv, Seed};

const IV: [u32; 8] = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19];
const MSG_PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
/// Flags of a whole input in one block: CHUNK_START | CHUNK_END | ROOT.
const ONE_BLOCK: u32 = 1 | 2 | 8;
const KEYED_HASH: u32 = 16;
/// Most lanes of a backend.
const MAX_LANES: usize = 16;

/// A vector of [`Lanes::LANES`] words and the operations of BLAKE3 on it. A value of the type proves that the CPU
/// has the instructions, so the methods are safe.
trait Lanes: Copy {
    type V: Copy;
    const LANES: usize;
    fn splat(self, x: u32) -> Self::V;
    /// The first `LANES` words of `x`.
    fn load(self, x: &[u32]) -> Self::V;
    fn store(self, v: Self::V, out: &mut [u32]);
    fn add(self, a: Self::V, b: Self::V) -> Self::V;
    fn xor(self, a: Self::V, b: Self::V) -> Self::V;
    fn ror16(self, a: Self::V) -> Self::V;
    fn ror12(self, a: Self::V) -> Self::V;
    fn ror8(self, a: Self::V) -> Self::V;
    fn ror7(self, a: Self::V) -> Self::V;
}

#[inline(always)]
fn g<B: Lanes>(b: B, v: &mut [B::V; 16], [i, j, k, l]: [usize; 4], x: B::V, y: B::V) {
    v[i] = b.add(b.add(v[i], v[j]), x);
    v[l] = b.ror16(b.xor(v[l], v[i]));
    v[k] = b.add(v[k], v[l]);
    v[j] = b.ror12(b.xor(v[j], v[k]));
    v[i] = b.add(b.add(v[i], v[j]), y);
    v[l] = b.ror8(b.xor(v[l], v[i]));
    v[k] = b.add(v[k], v[l]);
    v[j] = b.ror7(b.xor(v[j], v[k]));
}

/// The hash of a single block `m` of `len` bytes under chaining value `cv`, in each lane: the first 8 words
/// of the root output, into `out` (8 rows of `LANES` words).
#[inline(always)]
fn compress<B: Lanes>(b: B, cv: &[u32; 8], mut m: [B::V; 16], len: u32, flags: u32, out: &mut [u32]) {
    let mut v = [b.splat(0); 16];
    for i in 0..8 {
        v[i] = b.splat(cv[i]);
    }
    for i in 0..4 {
        v[8 + i] = b.splat(IV[i]);
    }
    (v[14], v[15]) = (b.splat(len), b.splat(flags));
    for r in 0..7 {
        g(b, &mut v, [0, 4, 8, 12], m[0], m[1]);
        g(b, &mut v, [1, 5, 9, 13], m[2], m[3]);
        g(b, &mut v, [2, 6, 10, 14], m[4], m[5]);
        g(b, &mut v, [3, 7, 11, 15], m[6], m[7]);
        g(b, &mut v, [0, 5, 10, 15], m[8], m[9]);
        g(b, &mut v, [1, 6, 11, 12], m[10], m[11]);
        g(b, &mut v, [2, 7, 8, 13], m[12], m[13]);
        g(b, &mut v, [3, 4, 9, 14], m[14], m[15]);
        if r < 6 {
            let old = m;
            for i in 0..16 {
                m[i] = old[MSG_PERMUTATION[i]];
            }
        }
    }
    for i in 0..8 {
        b.store(b.xor(v[i], v[i + 8]), &mut out[i * B::LANES..]);
    }
}

fn words<const N: usize>(b: &[u8]) -> [u32; N] {
    std::array::from_fn(|i| u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap()))
}

/// The input of a leaf commitment: what [`crate::vole::leaf_com`] hashes.
pub(crate) fn leaf_input(iv: &Iv, tree: usize, leaf: usize, seed: &Seed) -> [u8; 60] {
    let mut buf = [0u8; 60];
    buf[..20].copy_from_slice(b"minikey-voleith leaf");
    buf[20..36].copy_from_slice(iv);
    buf[36..40].copy_from_slice(&(tree as u32).to_le_bytes());
    buf[40..44].copy_from_slice(&(leaf as u32).to_le_bytes());
    buf[44..].copy_from_slice(seed);
    buf
}

/// The input of FAEST v3's H5 for gate `e` and label `label`: what [`soft::mask_hashes`] hashes.
fn h5_input(iv: &Iv, e: u32, label: u128) -> [u8; 38] {
    let mut buf = [0u8; 38];
    buf[..2].copy_from_slice(b"h5");
    buf[2..18].copy_from_slice(iv);
    buf[18..22].copy_from_slice(&e.to_le_bytes());
    buf[22..].copy_from_slice(&label.to_le_bytes());
    buf
}

// No closures in the code that runs for each backend: they would not be compiled for its CPU features.

/// [`leaf_coms`] with backend `b`.
#[inline(always)]
fn leaf_coms_with<B: Lanes>(b: B, iv: &Iv, leaves: &[(usize, usize, Seed)], out: &mut [Com]) {
    let mut pad = [0u8; 64];
    pad[..60].copy_from_slice(&leaf_input(iv, 0, 0, &[0; 16]));
    let fixed: [u32; 16] = words(&pad);
    let mut m = [b.splat(0); 16];
    for i in 0..16 {
        m[i] = b.splat(fixed[i]);
    }
    // Words 9 to 14 differ between leaves, lane by lane; then the 8 output words, lane by lane.
    let (mut var, mut h) = ([[0u32; MAX_LANES]; 6], [0u32; 8 * MAX_LANES]);
    for (leaves, out) in leaves.chunks(B::LANES).zip(out.chunks_mut(B::LANES)) {
        for (l, (tree, leaf, seed)) in leaves.iter().enumerate() {
            (var[0][l], var[1][l]) = (*tree as u32, *leaf as u32);
            for k in 0..4 {
                var[2 + k][l] = u32::from_le_bytes(seed[4 * k..4 * k + 4].try_into().unwrap());
            }
        }
        for k in 0..6 {
            m[9 + k] = b.load(&var[k]);
        }
        compress(b, &IV, m, 60, ONE_BLOCK, &mut h);
        for (l, o) in out.iter_mut().enumerate() {
            for k in 0..8 {
                o[4 * k..4 * k + 4].copy_from_slice(&h[k * B::LANES + l].to_le_bytes());
            }
        }
    }
}

/// [`delta_challenges`] with backend `b`.
#[inline(always)]
fn delta_challenges_with<B: Lanes>(b: B, key: &[u8; 32], ctr: u32, out: &mut [u128]) {
    let key: [u32; 8] = words(key);
    let (mut c, mut h) = ([0u32; MAX_LANES], [0u32; 8 * MAX_LANES]);
    let mut m = [b.splat(0); 16];
    for (n, out) in out.chunks_mut(B::LANES).enumerate() {
        for (l, c) in c.iter_mut().enumerate() {
            *c = ctr.wrapping_add((n * B::LANES + l) as u32);
        }
        m[0] = b.load(&c);
        compress(b, &key, m, 4, ONE_BLOCK | KEYED_HASH, &mut h);
        for (l, o) in out.iter_mut().enumerate() {
            *o = 0;
            for k in 0..4 {
                *o |= (h[k * B::LANES + l] as u128) << (32 * k);
            }
        }
    }
}

/// [`mask_hashes`] with backend `b`.
#[inline(always)]
fn mask_hashes_with<B: Lanes>(b: B, iv: &Iv, gates: &[(u32, u128)], out: &mut [u32]) {
    let mut pad = [0u8; 64];
    pad[..38].copy_from_slice(&h5_input(iv, 0, 0));
    let fixed: [u32; 16] = words(&pad);
    let mut m = [b.splat(0); 16];
    for i in 0..16 {
        m[i] = b.splat(fixed[i]);
    }
    // Words 4 to 9 differ between gates, lane by lane.
    let (mut var, mut h) = ([[0u32; MAX_LANES]; 6], [0u32; 8 * MAX_LANES]);
    for (gates, out) in gates.chunks(B::LANES).zip(out.chunks_mut(B::LANES)) {
        for (l, &(e, label)) in gates.iter().enumerate() {
            pad[..38].copy_from_slice(&h5_input(iv, e, label));
            let w: [u32; 10] = words(&pad);
            for k in 0..6 {
                var[k][l] = w[4 + k];
            }
        }
        for k in 0..6 {
            m[4 + k] = b.load(&var[k]);
        }
        compress(b, &IV, m, 38, ONE_BLOCK, &mut h);
        out.copy_from_slice(&h[..out.len()]);
    }
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use super::Lanes;
    use std::arch::x86_64::*;

    #[derive(Clone, Copy)]
    pub struct Avx512(());

    impl Avx512 {
        pub fn new() -> Option<Self> {
            is_x86_feature_detected!("avx512f").then_some(Avx512(()))
        }
    }

    // SAFETY (all `unsafe` blocks of this impl): `Avx512` exists only if the CPU has AVX-512F, and every load or
    // store stays within its slice, as the asserts check.
    impl Lanes for Avx512 {
        type V = __m512i;
        const LANES: usize = 16;
        #[inline(always)]
        fn splat(self, x: u32) -> __m512i {
            unsafe { _mm512_set1_epi32(x as i32) }
        }
        #[inline(always)]
        fn load(self, x: &[u32]) -> __m512i {
            assert!(x.len() >= 16);
            unsafe { _mm512_loadu_si512(x.as_ptr().cast()) }
        }
        #[inline(always)]
        fn store(self, v: __m512i, out: &mut [u32]) {
            assert!(out.len() >= 16);
            unsafe { _mm512_storeu_si512(out.as_mut_ptr().cast(), v) }
        }
        #[inline(always)]
        fn add(self, a: __m512i, b: __m512i) -> __m512i {
            unsafe { _mm512_add_epi32(a, b) }
        }
        #[inline(always)]
        fn xor(self, a: __m512i, b: __m512i) -> __m512i {
            unsafe { _mm512_xor_si512(a, b) }
        }
        #[inline(always)]
        fn ror16(self, a: __m512i) -> __m512i {
            unsafe { _mm512_ror_epi32::<16>(a) }
        }
        #[inline(always)]
        fn ror12(self, a: __m512i) -> __m512i {
            unsafe { _mm512_ror_epi32::<12>(a) }
        }
        #[inline(always)]
        fn ror8(self, a: __m512i) -> __m512i {
            unsafe { _mm512_ror_epi32::<8>(a) }
        }
        #[inline(always)]
        fn ror7(self, a: __m512i) -> __m512i {
            unsafe { _mm512_ror_epi32::<7>(a) }
        }
    }

    #[derive(Clone, Copy)]
    pub struct Avx2(());

    impl Avx2 {
        pub fn new() -> Option<Self> {
            is_x86_feature_detected!("avx2").then_some(Avx2(()))
        }
    }

    // SAFETY (all `unsafe` blocks of this impl): `Avx2` exists only if the CPU has AVX2, and every load or store
    // stays within its slice, as the asserts check.
    impl Lanes for Avx2 {
        type V = __m256i;
        const LANES: usize = 8;
        #[inline(always)]
        fn splat(self, x: u32) -> __m256i {
            unsafe { _mm256_set1_epi32(x as i32) }
        }
        #[inline(always)]
        fn load(self, x: &[u32]) -> __m256i {
            assert!(x.len() >= 8);
            unsafe { _mm256_loadu_si256(x.as_ptr().cast()) }
        }
        #[inline(always)]
        fn store(self, v: __m256i, out: &mut [u32]) {
            assert!(out.len() >= 8);
            unsafe { _mm256_storeu_si256(out.as_mut_ptr().cast(), v) }
        }
        #[inline(always)]
        fn add(self, a: __m256i, b: __m256i) -> __m256i {
            unsafe { _mm256_add_epi32(a, b) }
        }
        #[inline(always)]
        fn xor(self, a: __m256i, b: __m256i) -> __m256i {
            unsafe { _mm256_xor_si256(a, b) }
        }
        #[inline(always)]
        fn ror16(self, a: __m256i) -> __m256i {
            let m = [2u8, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13];
            unsafe { _mm256_shuffle_epi8(a, _mm256_broadcastsi128_si256(_mm_loadu_si128(m.as_ptr().cast()))) }
        }
        #[inline(always)]
        fn ror12(self, a: __m256i) -> __m256i {
            unsafe { _mm256_or_si256(_mm256_srli_epi32::<12>(a), _mm256_slli_epi32::<20>(a)) }
        }
        #[inline(always)]
        fn ror8(self, a: __m256i) -> __m256i {
            let m = [1u8, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12];
            unsafe { _mm256_shuffle_epi8(a, _mm256_broadcastsi128_si256(_mm_loadu_si128(m.as_ptr().cast()))) }
        }
        #[inline(always)]
        fn ror7(self, a: __m256i) -> __m256i {
            unsafe { _mm256_or_si256(_mm256_srli_epi32::<7>(a), _mm256_slli_epi32::<25>(a)) }
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
mod arm {
    use super::Lanes;
    use std::arch::aarch64::*;

    #[derive(Clone, Copy)]
    pub struct Neon(());

    impl Neon {
        pub fn new() -> Option<Self> {
            std::arch::is_aarch64_feature_detected!("neon").then_some(Neon(()))
        }
    }

    // SAFETY (all `unsafe` blocks of this impl): `Neon` exists only if the CPU has NEON, and every load or store
    // stays within its slice, as the asserts check.
    impl Lanes for Neon {
        type V = uint32x4_t;
        const LANES: usize = 4;
        #[inline(always)]
        fn splat(self, x: u32) -> uint32x4_t {
            unsafe { vdupq_n_u32(x) }
        }
        #[inline(always)]
        fn load(self, x: &[u32]) -> uint32x4_t {
            assert!(x.len() >= 4);
            unsafe { vld1q_u32(x.as_ptr()) }
        }
        #[inline(always)]
        fn store(self, v: uint32x4_t, out: &mut [u32]) {
            assert!(out.len() >= 4);
            unsafe { vst1q_u32(out.as_mut_ptr(), v) }
        }
        #[inline(always)]
        fn add(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
            unsafe { vaddq_u32(a, b) }
        }
        #[inline(always)]
        fn xor(self, a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
            unsafe { veorq_u32(a, b) }
        }
        #[inline(always)]
        fn ror16(self, a: uint32x4_t) -> uint32x4_t {
            unsafe { vreinterpretq_u32_u16(vrev32q_u16(vreinterpretq_u16_u32(a))) }
        }
        #[inline(always)]
        fn ror12(self, a: uint32x4_t) -> uint32x4_t {
            unsafe { vsriq_n_u32::<12>(vshlq_n_u32::<20>(a), a) }
        }
        #[inline(always)]
        fn ror8(self, a: uint32x4_t) -> uint32x4_t {
            unsafe { vsriq_n_u32::<8>(vshlq_n_u32::<24>(a), a) }
        }
        #[inline(always)]
        fn ror7(self, a: uint32x4_t) -> uint32x4_t {
            unsafe { vsriq_n_u32::<7>(vshlq_n_u32::<25>(a), a) }
        }
    }
}

/// The `blake3` crate, one input at a time, for other CPUs.
mod soft {
    use super::{Com, Iv, Seed, h5_input, leaf_input};

    pub fn mask_hashes(iv: &Iv, gates: &[(u32, u128)], out: &mut [u32]) {
        for (&(e, label), o) in gates.iter().zip(out) {
            *o = u32::from_le_bytes(blake3::hash(&h5_input(iv, e, label)).as_bytes()[..4].try_into().unwrap());
        }
    }

    pub fn leaf_coms(iv: &Iv, leaves: &[(usize, usize, Seed)], out: &mut [Com]) {
        for (&(tree, leaf, seed), o) in leaves.iter().zip(out) {
            *o = *blake3::hash(&leaf_input(iv, tree, leaf, &seed)).as_bytes();
        }
    }

    pub fn delta_challenges(key: &[u8; 32], ctr: u32, out: &mut [u128]) {
        for (n, o) in out.iter_mut().enumerate() {
            let h = blake3::keyed_hash(key, &ctr.wrapping_add(n as u32).to_le_bytes());
            *o = u128::from_le_bytes(h.as_bytes()[..16].try_into().unwrap());
        }
    }
}

/// Generates the dispatch to the widest backend the CPU has.
macro_rules! dispatch {
    ($(#[$m:meta])* fn $name:ident($($arg:ident: $t:ty),*) via $generic:ident, $soft:path) => {
        $(#[$m])*
        pub fn $name($($arg: $t),*) {
            #[cfg(target_arch = "x86_64")]
            {
                #[target_feature(enable = "avx512f")]
                fn avx512(b: x86::Avx512, $($arg: $t),*) { $generic(b, $($arg),*) }
                #[target_feature(enable = "avx2")]
                fn avx2(b: x86::Avx2, $($arg: $t),*) { $generic(b, $($arg),*) }
                // SAFETY: the backend value proves that the CPU has the features of the function.
                if let Some(b) = x86::Avx512::new() {
                    return unsafe { avx512(b, $($arg),*) };
                }
                if let Some(b) = x86::Avx2::new() {
                    return unsafe { avx2(b, $($arg),*) };
                }
            }
            #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
            {
                #[target_feature(enable = "neon")]
                fn neon(b: arm::Neon, $($arg: $t),*) { $generic(b, $($arg),*) }
                // SAFETY: the backend value proves that the CPU has the features of the function.
                if let Some(b) = arm::Neon::new() {
                    return unsafe { neon(b, $($arg),*) };
                }
            }
            $soft($($arg),*)
        }
    };
}

dispatch! {
    /// `out[n]` is the commitment to leaf `leaves[n] = (tree, leaf, seed)`.
    fn leaf_coms(iv: &Iv, leaves: &[(usize, usize, Seed)], out: &mut [Com]) via leaf_coms_with, soft::leaf_coms
}

dispatch! {
    /// `out[n]` is the Delta challenge of grinding counter `ctr + n`: the first 16 bytes of the keyed hash of
    /// the counter.
    fn delta_challenges(key: &[u8; 32], ctr: u32, out: &mut [u128]) via delta_challenges_with, soft::delta_challenges
}

dispatch! {
    /// FAEST v3's H5: `out[n]` hashes the label of gate `gates[n] = (e, label)`; bit `m` serves mask `m`.
    fn mask_hashes(iv: &Iv, gates: &[(u32, u128)], out: &mut [u32]) via mask_hashes_with, soft::mask_hashes
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A backend agrees with the `blake3` crate.
    fn check<B: Lanes>(b: B) {
        let iv = [0xa5; 16];
        let leaves: Vec<_> = (0..37).map(|n| (n % 7, n * 1001, [n as u8 ^ 0x3c; 16])).collect();
        let (mut got, mut want) = (vec![[0u8; 32]; leaves.len()], vec![[0u8; 32]; leaves.len()]);
        leaf_coms_with(b, &iv, &leaves, &mut got);
        soft::leaf_coms(&iv, &leaves, &mut want);
        assert_eq!(got, want);
        let (key, ctr) = ([0x17; 32], u32::MAX - 20);
        let (mut got, mut want) = (vec![0u128; 37], vec![0u128; 37]);
        delta_challenges_with(b, &key, ctr, &mut got);
        soft::delta_challenges(&key, ctr, &mut want);
        assert_eq!(got, want);
        let gates: Vec<(u32, u128)> =
            (0..37).map(|n| (n * 9, (n as u128).wrapping_mul(0x9E37_79B9_7F4A_7C15_F39C_C060))).collect();
        let (mut got, mut want) = (vec![0u32; 37], vec![0u32; 37]);
        mask_hashes_with(b, &iv, &gates, &mut got);
        soft::mask_hashes(&iv, &gates, &mut want);
        assert_eq!(got, want);
    }

    #[test]
    fn backends_match_blake3() {
        #[cfg(target_arch = "x86_64")]
        {
            if let Some(b) = x86::Avx512::new() {
                check(b);
            }
            if let Some(b) = x86::Avx2::new() {
                check(b);
            }
        }
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        if let Some(b) = arm::Neon::new() {
            check(b);
        }
    }
}
