//! RIPEMD-160 of a SHA-256 digest: one block, with a public result.
//!
//! The step `t = rol(a + f + x + k, s) + e` is two sums with a rotation between them. Only `t` is committed, as
//! free bits, and the inner sum is checked against `ror(t - e, s)`: see `Ctx::ripemd160_step`.

use crate::{Bit, Core, Ctx, Out, Word};

impl<C: Core> Ctx<C> {
    /// The largest degree that the bits of a word may have for `ops` to sum to it in one carry-save tree.
    fn target_degree(&mut self, ops: &[&Word<C::P>]) -> usize {
        let mut degs: Vec<u8> = ops.iter().map(|w| self.word_deg(w)).filter(|&d| d > 0).collect();
        degs.sort();
        let k = ops.iter().filter(|w| self.word_deg(w) == 0).fold(0u32, |a, w| a.wrapping_add(self.word_val(w)));
        if k != 0 || degs.is_empty() {
            degs.insert(0, 0);
        }
        if degs.len() < 2 {
            return self.dmax - 1;
        }
        (1..self.dmax).rev().find(|&g| self.plan(&degs, g as u8).is_some()).unwrap_or(1)
    }

    /// `t = rol(a + f + x + k, s) + e`, the step of RIPEMD-160, with `t` committed.
    ///
    /// Both sums cost 32 committed bits if their outputs are committed. Here only `t` is, as free bits, and the
    /// inner sum is checked against `ror(t - e, s)`. The difference `u = t - e` needs no committed word: its carry is
    /// `(e ^ c)(t ^ e) ^ c`, one degree more per bit, and is committed only when it reaches the degree that the
    /// inner sum can take as its output. A step then costs `32 + 31 / g` bits for that degree `g`.
    fn ripemd160_step(
        &mut self,
        a: &Word<C::P>,
        f: &Word<C::P>,
        x: &Word<C::P>,
        k: u32,
        s: usize,
        e: &Word<C::P>,
    ) -> Word<C::P> {
        let inner = self.word_val(a).wrapping_add(self.word_val(f)).wrapping_add(self.word_val(x)).wrapping_add(k);
        let t = self.input_word(inner.rotate_left(s as u32).wrapping_add(self.word_val(e)));
        let kw = self.word_const(k);
        let ops = [a, f, x, &kw];
        let g = self.target_degree(&ops);
        let mut c = Bit::C(false);
        let mut u: Vec<Bit<C::P>> = Vec::with_capacity(32);
        for i in 0..32 {
            let te = self.xor(&t[i], &e[i]);
            u.push(self.xor(&te, &c));
            if i < 31 {
                let ec = self.xor(&e[i], &c);
                let m = self.and(&ec, &te);
                c = self.xor(&m, &c);
                if self.deg(&c) > g {
                    c = self.commit(&c);
                }
            }
        }
        // u = rol(inner, s), so bit i of the inner sum is bit i + s of u.
        let inner: Word<C::P> = std::array::from_fn(|i| u[(i + s) % 32].clone());
        self.sum(&ops, false, Out::Word(&inner));
        t
    }
}

pub const IV: [u32; 5] = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0];
/// Per line (left, right): the round constants, then for each of the 80 steps the message word and the rotation.
const K: [[u32; 5]; 2] = [
    [0x00000000, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e],
    [0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0x00000000],
];
const R: [[u8; 80]; 2] = [
    [
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8, 3,
        10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12, 1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2, 4, 0,
        5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13,
    ],
    [
        5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12, 6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2, 15,
        5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13, 8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14, 12, 15,
        10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11,
    ],
];
const S: [[u8; 80]; 2] = [
    [
        11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8, 7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
        11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5, 11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
        9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6,
    ],
    [
        8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6, 9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
        9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5, 15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
        8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11,
    ],
];

/// The boolean function of RIPEMD-160 number `n` (0 to 4) on one bit of each word.
fn f_bit<C: Core>(ctx: &mut Ctx<C>, n: usize, x: &Bit<C::P>, y: &Bit<C::P>, z: &Bit<C::P>) -> Bit<C::P> {
    match n {
        // x ^ y ^ z
        0 => {
            let t = ctx.xor(x, y);
            ctx.xor(&t, z)
        }
        // (x & y) | (!x & z) = z ^ x(y ^ z)
        1 => {
            let yz = ctx.xor(y, z);
            let m = ctx.and(x, &yz);
            ctx.xor(z, &m)
        }
        // (x | !y) ^ z = !(!x & y) ^ z
        2 => {
            let nx = ctx.not(x);
            let m = ctx.and(&nx, y);
            let o = ctx.not(&m);
            ctx.xor(&o, z)
        }
        // (x & z) | (y & !z) = y ^ z(x ^ y)
        3 => {
            let xy = ctx.xor(x, y);
            let m = ctx.and(z, &xy);
            ctx.xor(y, &m)
        }
        // x ^ (y | !z) = x ^ !(!y & z)
        _ => {
            let ny = ctx.not(y);
            let m = ctx.and(&ny, z);
            let o = ctx.not(&m);
            ctx.xor(x, &o)
        }
    }
}

/// RIPEMD-160 of the 32-byte SHA-256 digest `digest` (its eight big-endian words), checked against `h160`.
/// One block: the digest, the padding and the length. Both lines run all 80 steps; nothing is known before the end.
pub fn hash_of_sha256<C: Core>(ctx: &mut Ctx<C>, digest: &[Word<C::P>; 8], h160: &[u8; 20]) {
    // RIPEMD-160 reads its words little-endian: bit 8k + m of word i is bit m of byte k, bit 24 - 8k + m of the SHA word.
    let x: Vec<Word<C::P>> = (0..16)
        .map(|i| match i {
            0..8 => std::array::from_fn(|b| digest[i][24 - 8 * (b / 8) + b % 8].clone()),
            8 => ctx.word_const(0x80),
            14 => ctx.word_const(256),
            _ => ctx.word_const(0),
        })
        .collect();
    let lines: Vec<[Word<C::P>; 5]> = (0..2)
        .map(|line| {
            let mut st: [Word<C::P>; 5] = IV.map(|v| ctx.word_const(v));
            for j in 0..80 {
                let round = j / 16;
                let [a, b, c, d, e] = &st;
                let f: Word<C::P> =
                    std::array::from_fn(|i| f_bit(ctx, if line == 0 { round } else { 4 - round }, &b[i], &c[i], &d[i]));
                let t = ctx.ripemd160_step(a, &f, &x[R[line][j] as usize], K[line][round], S[line][j] as usize, e);
                st = [e.clone(), t, b.clone(), Ctx::<C>::rol(c, 10), d.clone()];
            }
            st
        })
        .collect();
    // h0' = h1 + c + d', h1' = h2 + d + e', h2' = h3 + e + a', h3' = h4 + a + b', h4' = h0 + b + c'.
    for j in 0..5 {
        let iv = ctx.word_const(IV[(j + 1) % 5]);
        let want = u32::from_le_bytes(h160[4 * j..4 * j + 4].try_into().unwrap());
        ctx.sum(&[&iv, &lines[0][(j + 2) % 5], &lines[1][(j + 3) % 5]], false, Out::Const(want as u64));
    }
}
