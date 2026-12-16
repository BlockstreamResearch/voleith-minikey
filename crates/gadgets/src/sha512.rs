//! SHA-512 and HMAC-SHA512 in the circuit, for the child key derivation of BIP32.
//!
//! The rounds are those of SHA-256 in [`crate::sha256`] on 64-bit words: every sum is one carry-save tree whose
//! output is committed, and a round commits the new `a` and `e` and, below degree 10, one partial sum. A block of
//! constants has a constant schedule and commits nothing for it.

use crate::{Bit, Core, Ctx, Out, Word64};

pub const K: [u64; 80] = [
    0x428a2f98d728ae22,
    0x7137449123ef65cd,
    0xb5c0fbcfec4d3b2f,
    0xe9b5dba58189dbbc,
    0x3956c25bf348b538,
    0x59f111f1b605d019,
    0x923f82a4af194f9b,
    0xab1c5ed5da6d8118,
    0xd807aa98a3030242,
    0x12835b0145706fbe,
    0x243185be4ee4b28c,
    0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f,
    0x80deb1fe3b1696b1,
    0x9bdc06a725c71235,
    0xc19bf174cf692694,
    0xe49b69c19ef14ad2,
    0xefbe4786384f25e3,
    0x0fc19dc68b8cd5b5,
    0x240ca1cc77ac9c65,
    0x2de92c6f592b0275,
    0x4a7484aa6ea6e483,
    0x5cb0a9dcbd41fbd4,
    0x76f988da831153b5,
    0x983e5152ee66dfab,
    0xa831c66d2db43210,
    0xb00327c898fb213f,
    0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2,
    0xd5a79147930aa725,
    0x06ca6351e003826f,
    0x142929670a0e6e70,
    0x27b70a8546d22ffc,
    0x2e1b21385c26c926,
    0x4d2c6dfc5ac42aed,
    0x53380d139d95b3df,
    0x650a73548baf63de,
    0x766a0abb3c77b2a8,
    0x81c2c92e47edaee6,
    0x92722c851482353b,
    0xa2bfe8a14cf10364,
    0xa81a664bbc423001,
    0xc24b8b70d0f89791,
    0xc76c51a30654be30,
    0xd192e819d6ef5218,
    0xd69906245565a910,
    0xf40e35855771202a,
    0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8,
    0x1e376c085141ab53,
    0x2748774cdf8eeb99,
    0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63,
    0x4ed8aa4ae3418acb,
    0x5b9cca4f7763e373,
    0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc,
    0x78a5636f43172f60,
    0x84c87814a1f0ab72,
    0x8cc702081a6439ec,
    0x90befffa23631e28,
    0xa4506cebde82bde9,
    0xbef9a3f7b2c67915,
    0xc67178f2e372532b,
    0xca273eceea26619c,
    0xd186b8c721c0c207,
    0xeada7dd6cde0eb1e,
    0xf57d4f7fee6ed178,
    0x06f067aa72176fba,
    0x0a637dc5a2c898a6,
    0x113f9804bef90dae,
    0x1b710b35131c471b,
    0x28db77f523047d84,
    0x32caab7b40c72493,
    0x3c9ebe0a15c9bebc,
    0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6,
    0x597f299cfc657e2a,
    0x5fcb6fab3ad6faec,
    0x6c44198c4a475817,
];
pub const IV: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];
/// Bytes of a SHA-512 block.
pub const BLOCK: usize = 128;

/// The compression function on plain values: `state` becomes the chaining value after `block`.
pub fn compress(state: &mut [u64; 8], block: &[u8; BLOCK]) {
    let mut w = [0u64; 80];
    for (t, c) in block.chunks(8).enumerate() {
        w[t] = u64::from_be_bytes(c.try_into().unwrap());
    }
    for t in 16..80 {
        let s0 = w[t - 15].rotate_right(1) ^ w[t - 15].rotate_right(8) ^ (w[t - 15] >> 7);
        let s1 = w[t - 2].rotate_right(19) ^ w[t - 2].rotate_right(61) ^ (w[t - 2] >> 6);
        w[t] = w[t - 16].wrapping_add(s0).wrapping_add(w[t - 7]).wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for t in 0..80 {
        let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
        let t1 = h.wrapping_add(s1).wrapping_add((e & f) ^ (!e & g)).wrapping_add(K[t]).wrapping_add(w[t]);
        let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
        let t2 = s0.wrapping_add((a & b) ^ (a & c) ^ (b & c));
        (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
    }
    for (s, v) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        *s = s.wrapping_add(v);
    }
}

/// The 80 rounds from the state `st` on a block of 1024 bits (big-endian, bit 7 of each byte first): the state
/// after the rounds, before the feed-forward.
fn rounds<C: Core>(ctx: &mut Ctx<C>, st: &[Word64<C::P>], block: &[Bit<C::P>]) -> Vec<Word64<C::P>> {
    assert_eq!(block.len(), 8 * BLOCK);
    // Word t, bit i (LSB = 0) is block bit 64t + (63 - i). Only the last 16 words are kept.
    let mut w: Vec<Word64<C::P>> = (0..16).map(|t| std::array::from_fn(|i| block[64 * t + 63 - i].clone())).collect();
    let mut st = st.to_vec();
    for t in 0..80 {
        if t >= 16 {
            let s1 = ctx.sigma(&w[(t - 2) % 16], [19, 61, 6], true);
            let s0 = ctx.sigma(&w[(t - 15) % 16], [1, 8, 7], true);
            w[t % 16] = ctx.sum(&[&s1, &w[(t - 7) % 16], &s0, &w[t % 16]], false, Out::Commit);
        }
        let [a, b, c, d, e, f, g, h] = &st[..] else { panic!("a SHA-512 state has eight words") };
        let big_s1 = ctx.sigma(e, [14, 18, 41], false);
        let big_s0 = ctx.sigma(a, [28, 34, 39], false);
        // ch = g ^ e(f ^ g), maj = b ^ (a ^ b)(b ^ c)
        let ch: Word64<C::P> = std::array::from_fn(|i| {
            let fg = ctx.xor(&f[i], &g[i]);
            let m = ctx.and(&e[i], &fg);
            ctx.xor(&g[i], &m)
        });
        let maj: Word64<C::P> = std::array::from_fn(|i| {
            let ab = ctx.xor(&a[i], &b[i]);
            let bc = ctx.xor(&b[i], &c[i]);
            let m = ctx.and(&ab, &bc);
            ctx.xor(&b[i], &m)
        });
        let kw: Word64<C::P> = ctx.wide_const(K[t]);
        // e' = d + T1 and a' = T1 + T2 = e' - d + T2, with -d = !d + 1.
        let new_e = ctx.sum(&[d, h, &big_s1, &ch, &kw, &w[t % 16]], false, Out::Commit);
        let nd: Word64<C::P> = std::array::from_fn(|i| ctx.not(&d[i]));
        let new_a = ctx.sum(&[&new_e, &nd, &big_s0, &maj], true, Out::Commit);
        st.rotate_right(1);
        st[0] = new_a;
        st[4] = new_e;
    }
    st
}

/// One compression: the chaining value after `block`, as committed words. With `known`, the first words of the
/// result are given, as constants or as words that are already there: they are checked against it and the rest
/// of the result is not computed. States are vectors of eight words: on the stack they would take hundreds of
/// kilobytes with the prover's wires.
pub fn compression<C: Core>(
    ctx: &mut Ctx<C>,
    h: &[Word64<C::P>],
    block: &[Bit<C::P>],
    known: Option<&[Out<C::P, 64>]>,
) -> Vec<Word64<C::P>> {
    let st = rounds(ctx, h, block);
    (0..8)
        .map(|j| match known {
            None => ctx.sum(&[&h[j], &st[j]], false, Out::Commit),
            Some(k) if j < k.len() => ctx.sum(&[&h[j], &st[j]], false, k[j]),
            Some(_) => ctx.wide_const(0),
        })
        .collect()
}

/// The bytes as bits of a block, bit 7 of each byte first.
pub fn const_bits<P>(bytes: &[u8]) -> Vec<Bit<P>> {
    bytes.iter().flat_map(|b| (0..8).rev().map(move |i| Bit::C((b >> i) & 1 == 1))).collect()
}

/// The words of a chaining value as the bits of a message, big-endian.
pub fn word_bits<P: Clone>(words: &[Word64<P>]) -> Vec<Bit<P>> {
    words.iter().flat_map(|w| w.iter().rev().cloned()).collect()
}

/// The padding of a message of `len` bytes that ends a block: `0x80`, zeros and the length in bits.
pub fn padding(len: usize) -> Vec<u8> {
    let mut pad = vec![0x80u8];
    pad.resize(BLOCK - len % BLOCK - 16, 0);
    pad.extend(((8 * len) as u128).to_be_bytes());
    pad
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha512};

    #[test]
    fn plain_compression_is_sha512() {
        for len in [0usize, 3, 37, 111] {
            let msg: Vec<u8> = (0..len).map(|i| (7 * i + len) as u8).collect();
            let mut padded = msg.clone();
            padded.extend(padding(len));
            assert_eq!(padded.len(), BLOCK);
            let mut st = IV;
            compress(&mut st, &padded.try_into().unwrap());
            let got: Vec<u8> = st.iter().flat_map(|w| w.to_be_bytes()).collect();
            assert_eq!(got, Sha512::digest(&msg).to_vec());
        }
    }
}
