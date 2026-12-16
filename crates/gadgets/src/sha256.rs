//! SHA-256: one compression with a public result, and the hash of a message of any length.

use crate::{Bit, Core, Ctx, Out, Word};

pub const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98,
    0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
    0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8,
    0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819,
    0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
    0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
    0xc67178f2,
];
pub const IV: [u32; 8] =
    [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

/// The message block as 16 words: word `t`, bit `i` (LSB = 0) is block bit `32t + (31 - i)`,
/// the block being in big-endian byte order, bit 7 first.
pub fn block_words<P: Clone>(block: &[Bit<P>]) -> Vec<Word<P>> {
    assert_eq!(block.len(), 512);
    (0..16).map(|t| std::array::from_fn(|i| block[32 * t + 31 - i].clone())).collect()
}

/// One compression from the constant state `iv`, constrained to output the constant `out`:
/// `out = iv + rounds(iv, block)`. The final working state `out - iv` is known, so the last
/// four rounds end in constant checks rather than commitments.
pub fn assert_compress<C: Core>(ctx: &mut Ctx<C>, iv: &[u32; 8], block: Vec<Word<C::P>>, out: &[u32; 8]) {
    let st: [Word<C::P>; 8] = iv.map(|v| ctx.word_const(v));
    rounds(ctx, &st, block, Some(std::array::from_fn(|j| out[j].wrapping_sub(iv[j]))));
}

/// The 64 rounds of one SHA-256 compression from the state `st` on the 16 words of `block` (see [`block_words`]). With `fin`, the state after the rounds is known and the last four rounds end in constraints
/// against it instead of committed words.
pub fn rounds<C: Core>(
    ctx: &mut Ctx<C>,
    st: &[Word<C::P>; 8],
    block: Vec<Word<C::P>>,
    fin: Option<[u32; 8]>,
) -> [Word<C::P>; 8] {
    assert_eq!(block.len(), 16);
    // Only the last 16 words are kept: word t is `w[t % 16]`.
    let mut w = block;
    // a_64..a_61 = fin[0..4], e_64..e_61 = fin[4..8].
    let known = |t: usize, at: usize| match fin {
        Some(h) if t >= 61 => Out::Const(h[at + 64 - t] as u64),
        _ => Out::Commit,
    };
    let mut st = st.clone();
    for t in 0..64 {
        if t >= 16 {
            let s1 = ctx.sigma(&w[(t - 2) % 16], [17, 19, 10], true);
            let s0 = ctx.sigma(&w[(t - 15) % 16], [7, 18, 3], true);
            w[t % 16] = ctx.sum(&[&s1, &w[(t - 7) % 16], &s0, &w[t % 16]], false, Out::Commit);
        }
        let [a, b, c, d, e, f, g, h] = &st;
        let big_s1 = ctx.sigma(e, [6, 11, 25], false);
        let big_s0 = ctx.sigma(a, [2, 13, 22], false);
        // ch = g ^ e(f ^ g), maj = b ^ (a ^ b)(b ^ c)
        let ch: Word<C::P> = std::array::from_fn(|i| {
            let fg = ctx.xor(&f[i], &g[i]);
            let m = ctx.and(&e[i], &fg);
            ctx.xor(&g[i], &m)
        });
        let maj: Word<C::P> = std::array::from_fn(|i| {
            let ab = ctx.xor(&a[i], &b[i]);
            let bc = ctx.xor(&b[i], &c[i]);
            let m = ctx.and(&ab, &bc);
            ctx.xor(&b[i], &m)
        });
        let kw = ctx.word_const(K[t]);
        // e' = d + T1 and a' = T1 + T2 = e' - d + T2, with -d = !d + 1.
        let new_e = ctx.sum(&[d, h, &big_s1, &ch, &kw, &w[t % 16]], false, known(t + 1, 4));
        let nd: Word<C::P> = std::array::from_fn(|i| ctx.not(&d[i]));
        let new_a = ctx.sum(&[&new_e, &nd, &big_s0, &maj], true, known(t + 1, 0));
        st.rotate_right(1);
        st[0] = new_a;
        st[4] = new_e;
    }
    st
}

/// SHA-256 of a message given as bits (whole bytes, bit 7 first), over as many blocks as the padding needs.
///
/// With `known`, the digest is public: the words of the last feed-forward are checked against it, and if the
/// message fits in one block the last rounds are too. Otherwise the digest words are committed.
pub fn hash<C: Core>(ctx: &mut Ctx<C>, mut bits: Vec<Bit<C::P>>, known: Option<&[u8; 32]>) -> [Word<C::P>; 8] {
    let len = bits.len() as u64;
    bits.push(Bit::C(true));
    while bits.len() % 512 != 448 {
        bits.push(Bit::C(false));
    }
    bits.extend((0..64).rev().map(|i| Bit::C((len >> i) & 1 == 1)));
    let known: Option<[u32; 8]> =
        known.map(|d| std::array::from_fn(|j| u32::from_be_bytes(d[4 * j..4 * j + 4].try_into().unwrap())));
    let n = bits.len() / 512;
    let mut h: [Word<C::P>; 8] = IV.map(|v| ctx.word_const(v));
    for (b, block) in bits.chunks(512).enumerate() {
        match known {
            // One block: the state after the rounds is the digest minus the IV.
            Some(d) if n == 1 => {
                rounds(ctx, &h, block_words(block), Some(std::array::from_fn(|j| d[j].wrapping_sub(IV[j]))));
                return d.map(|v| ctx.word_const(v));
            }
            _ => {
                let st = rounds(ctx, &h, block_words(block), None);
                h = std::array::from_fn(|j| {
                    let out = match known {
                        Some(d) if b == n - 1 => Out::Const(d[j] as u64),
                        _ => Out::Commit,
                    };
                    ctx.sum(&[&h[j], &st[j]], false, out)
                });
            }
        }
    }
    h
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::Plain;

    /// One SHA-256 block costs the message, plus per round: the schedule word, the two new state words and,
    /// below degree 10, one partial sum.
    #[test]
    fn committed_bits() {
        let count = |dmax: usize| {
            let mut ctx = Plain::new(dmax);
            let mk = b"S6c56bnXQiBjk9mqSYE7ykVQ7NzrRy";
            let sk: [u8; 32] = <sha2::Sha256 as sha2::Digest>::digest(mk).into();
            // The padded block, the message bytes as committed inputs.
            let mut bytes = [0u8; 64];
            bytes[..30].copy_from_slice(mk);
            bytes[30] = 0x80;
            bytes[56..].copy_from_slice(&(30u64 * 8).to_be_bytes());
            let block: Vec<Bit<_>> = (0..512)
                .map(|j| {
                    let v = (bytes[j / 8] >> (7 - j % 8)) & 1 == 1;
                    if j < 240 { Bit::V(ctx.core.input(v)) } else { Bit::C(v) }
                })
                .collect();
            let out: [u32; 8] = std::array::from_fn(|j| u32::from_be_bytes(sk[4 * j..4 * j + 4].try_into().unwrap()));
            assert_compress(&mut ctx, &IV, block_words(&block), &out);
            assert!(ctx.core.ok);
            ctx.core.commits
        };
        assert!(count(6) <= 7100, "{}", count(6));
        assert!(count(10) <= 5350, "{}", count(10));
        assert!(count(2) <= 22300, "{}", count(2));
    }
}
