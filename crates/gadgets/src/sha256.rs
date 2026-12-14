//! SHA-256 compression.

use crate::{Bit, Core, Ctx, Word};

pub const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];
pub const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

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
    assert_eq!(block.len(), 16);
    let mut w = block;

    // Final state is known: H = out - iv.
    let hfin: [u32; 8] = std::array::from_fn(|j| out[j].wrapping_sub(iv[j]));
    // a_64..a_61 = H0..H3, e_64..e_61 = H4..H7.
    let known_a = |t: usize| -> Option<u32> { if t >= 61 { Some(hfin[64 - t]) } else { None } };
    let known_e = |t: usize| -> Option<u32> { if t >= 61 { Some(hfin[4 + 64 - t]) } else { None } };

    let mut st: Vec<Word<C::P>> = iv.iter().map(|&v| ctx.word_const(v)).collect();
    for t in 0..64 {
        if t >= 16 {
            let s1 = {
                let x = &w[t - 2];
                ctx.xor3w(&Ctx::<C>::rotr(x, 17), &Ctx::<C>::rotr(x, 19), &Ctx::<C>::shr(x, 10))
            };
            let s0 = {
                let x = &w[t - 15];
                ctx.xor3w(&Ctx::<C>::rotr(x, 7), &Ctx::<C>::rotr(x, 18), &Ctx::<C>::shr(x, 3))
            };
            let w7 = w[t - 7].clone();
            let w16 = w[t - 16].clone();
            let p = ctx.add(&s1, &w7, false);
            let q = ctx.add(&s0, &w16, false);
            let nw = ctx.add(&p, &q, true);
            w.push(nw);
        }
        let [a, b, c, d, e, f, g, h] = [0, 1, 2, 3, 4, 5, 6, 7].map(|i| st[i].clone());
        let big_s1 = ctx.xor3w(&Ctx::<C>::rotr(&e, 6), &Ctx::<C>::rotr(&e, 11), &Ctx::<C>::rotr(&e, 25));
        let big_s0 = ctx.xor3w(&Ctx::<C>::rotr(&a, 2), &Ctx::<C>::rotr(&a, 13), &Ctx::<C>::rotr(&a, 22));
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
        let wt = w[t].clone();
        let t1 = {
            let x = ctx.add(&kw, &wt, false);
            let x = ctx.add(&x, &h, false);
            let x = ctx.add(&x, &big_s1, false);
            ctx.add(&x, &ch, false)
        };
        let t2 = ctx.add(&big_s0, &maj, false);
        let tt = t + 1;
        let new_e = match known_e(tt) {
            Some(v) => {
                let s = ctx.add(&d, &t1, false);
                for (i, b) in s.iter().enumerate() {
                    ctx.assert_eq_const(b, (v >> i) & 1 == 1);
                }
                ctx.word_const(v)
            }
            None => ctx.add(&d, &t1, true),
        };
        let new_a = match known_a(tt) {
            Some(v) => {
                let s = ctx.add(&t1, &t2, false);
                for (i, b) in s.iter().enumerate() {
                    ctx.assert_eq_const(b, (v >> i) & 1 == 1);
                }
                ctx.word_const(v)
            }
            None => ctx.add(&t1, &t2, true),
        };
        st = vec![new_a, a, b, c, new_e, e, f, g];
    }
}
