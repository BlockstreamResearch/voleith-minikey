//! SHA-256 of the minikey, written once over an abstract "constraint backend".
//!
//! Every wire is either a public constant or a polynomial of some degree in the committed
//! bits. XOR is free, AND multiplies degrees. A wire is *committed* (becomes a fresh
//! witness bit plus one constraint) only when a product would exceed the degree budget
//! `dmax`, or when the circuit asks for it. All three backends (witness, prover,
//! verifier) run this same code, so they agree on the commit order.

pub trait Core {
    type P: Clone;
    fn deg(&self, p: &Self::P) -> usize;
    fn xor(&mut self, a: &Self::P, b: &Self::P) -> Self::P;
    /// a XOR 1
    fn not(&mut self, a: &Self::P) -> Self::P;
    fn mul(&mut self, a: &Self::P, b: &Self::P) -> Self::P;
    /// Fresh committed bit holding the witness value `val` (used for the minikey).
    fn input(&mut self, val: bool) -> Self::P;
    /// Fresh committed bit equal to `a`, plus the constraint `new - a = 0`.
    fn commit(&mut self, a: &Self::P) -> Self::P;
    fn assert_zero(&mut self, a: &Self::P);
}

#[derive(Clone)]
pub enum Bit<P> {
    C(bool),
    V(P),
}

pub type Word<P> = [Bit<P>; 32];

pub struct Ctx<C: Core> {
    pub core: C,
    pub dmax: usize,
    /// Cap on the degree of an uncommitted carry, as a fraction of the budget (tuning knob).
    pub carry_cap: usize,
}

impl<C: Core> Ctx<C> {
    pub fn deg(&self, a: &Bit<C::P>) -> usize {
        match a {
            Bit::C(_) => 0,
            Bit::V(p) => self.core.deg(p),
        }
    }
    pub fn xor(&mut self, a: &Bit<C::P>, b: &Bit<C::P>) -> Bit<C::P> {
        match (a, b) {
            (Bit::C(x), Bit::C(y)) => Bit::C(x ^ y),
            (Bit::C(x), Bit::V(p)) | (Bit::V(p), Bit::C(x)) => {
                if *x {
                    Bit::V(self.core.not(p))
                } else {
                    Bit::V(p.clone())
                }
            }
            (Bit::V(p), Bit::V(q)) => Bit::V(self.core.xor(p, q)),
        }
    }
    pub fn commit(&mut self, a: &Bit<C::P>) -> Bit<C::P> {
        match a {
            Bit::C(_) => a.clone(),
            Bit::V(p) => Bit::V(self.core.commit(p)),
        }
    }
    /// Commits `a` if its degree is above 1 (so it costs one witness bit at most once).
    pub fn lower(&mut self, a: &Bit<C::P>) -> Bit<C::P> {
        if self.deg(a) > 1 { self.commit(a) } else { a.clone() }
    }
    pub fn and(&mut self, a: &Bit<C::P>, b: &Bit<C::P>) -> Bit<C::P> {
        match (a, b) {
            (Bit::C(false), _) | (_, Bit::C(false)) => Bit::C(false),
            (Bit::C(true), x) | (x, Bit::C(true)) => x.clone(),
            _ => {
                let (mut a, mut b) = (a.clone(), b.clone());
                while self.deg(&a) + self.deg(&b) > self.dmax {
                    if self.deg(&a) >= self.deg(&b) { a = self.commit(&a) } else { b = self.commit(&b) }
                }
                match (&a, &b) {
                    (Bit::V(p), Bit::V(q)) => Bit::V(self.core.mul(p, q)),
                    _ => unreachable!(),
                }
            }
        }
    }
    pub fn assert_eq_const(&mut self, a: &Bit<C::P>, k: bool) {
        match a {
            Bit::C(x) => assert_eq!(*x, k, "constant mismatch"),
            Bit::V(p) => {
                let z = if k { self.core.not(p) } else { p.clone() };
                self.core.assert_zero(&z)
            }
        }
    }

    pub fn word_const(&self, v: u32) -> Word<C::P> {
        std::array::from_fn(|i| Bit::C((v >> i) & 1 == 1))
    }
    pub fn lower_word(&mut self, w: &Word<C::P>) -> Word<C::P> {
        std::array::from_fn(|i| self.lower(&w[i]))
    }
    fn rotr(w: &Word<C::P>, n: usize) -> Word<C::P> {
        std::array::from_fn(|i| w[(i + n) % 32].clone())
    }
    fn shr(w: &Word<C::P>, n: usize) -> Word<C::P> {
        std::array::from_fn(|i| if i + n < 32 { w[i + n].clone() } else { Bit::C(false) })
    }
    fn xor3w(&mut self, a: &Word<C::P>, b: &Word<C::P>, c: &Word<C::P>) -> Word<C::P> {
        std::array::from_fn(|i| {
            let t = self.xor(&a[i], &b[i]);
            self.xor(&t, &c[i])
        })
    }

    /// x + y mod 2^32. The carry is kept as an uncommitted polynomial while the next
    /// product stays within budget and its degree is at most `carry_cap`; otherwise it is
    /// committed. With `commit_sum`, the output bits are committed (degree 1) and the
    /// carry is re-expressed as z ^ x ^ y, which is often of lower degree.
    pub fn add(&mut self, x: &Word<C::P>, y: &Word<C::P>, commit_sum: bool) -> Word<C::P> {
        let mut z: Vec<Bit<C::P>> = Vec::with_capacity(32);
        let mut c = Bit::C(false);
        for i in 0..32 {
            let xy = self.xor(&x[i], &y[i]);
            let budget_c = self.dmax.saturating_sub(self.deg(&xy)).max(1);
            if !commit_sum && i < 31 && self.deg(&c) > budget_c.min(self.carry_cap) {
                c = self.commit(&c);
            }
            let s = self.xor(&xy, &c);
            let zi = if commit_sum { self.lower(&s) } else { s };
            if i < 31 {
                if commit_sum {
                    // c = z ^ x ^ y holds by the constraint just added; use the cheaper form.
                    let alt = self.xor(&zi, &xy);
                    if self.deg(&alt) < self.deg(&c) {
                        c = alt;
                    }
                }
                // next carry = x*y ^ c*(x^y)
                let p1 = self.and(&x[i], &y[i]);
                let p2 = self.and(&c, &xy);
                c = self.xor(&p1, &p2);
            }
            z.push(zi);
        }
        z.try_into().ok().unwrap()
    }
}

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

/// The relation: SHA256(minikey) == sk, one compression block, `sk` public.
/// `minikey` is the witness (ignored by the verifier backend, which passes zeros).
pub fn minikey_relation<C: Core>(ctx: &mut Ctx<C>, minikey: &[u8], len: usize, sk: &[u8; 32]) {
    assert!(len <= 55);
    // Message block: minikey bytes are committed inputs, the rest is padding.
    let mut block: Vec<Bit<C::P>> = Vec::with_capacity(512); // big-endian byte order, bit 7 first
    let mut bytes = [0u8; 64];
    bytes[len] = 0x80;
    bytes[56..].copy_from_slice(&((len as u64) * 8).to_be_bytes());
    for (j, &byte) in bytes.iter().enumerate() {
        for bit in (0..8).rev() {
            if j < len {
                let v = minikey.get(j).is_some_and(|m| (m >> bit) & 1 == 1);
                block.push(Bit::V(ctx.core.input(v)));
            } else {
                block.push(Bit::C((byte >> bit) & 1 == 1));
            }
        }
    }
    // Word t, bit i (LSB = 0) is block bit 32t + (31 - i).
    let mut w: Vec<Word<C::P>> = (0..16)
        .map(|t| std::array::from_fn(|i| block[32 * t + 31 - i].clone()))
        .collect();

    // Final state is known: H = sk - IV.
    let skw: [u32; 8] = std::array::from_fn(|j| u32::from_be_bytes(sk[4 * j..4 * j + 4].try_into().unwrap()));
    let hfin: [u32; 8] = std::array::from_fn(|j| skw[j].wrapping_sub(IV[j]));
    // a_64..a_61 = H0..H3, e_64..e_61 = H4..H7.
    let known_a = |t: usize| -> Option<u32> { if t >= 61 { Some(hfin[64 - t]) } else { None } };
    let known_e = |t: usize| -> Option<u32> { if t >= 61 { Some(hfin[4 + 64 - t]) } else { None } };

    let mut st: Vec<Word<C::P>> = IV.iter().map(|&v| ctx.word_const(v)).collect();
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
