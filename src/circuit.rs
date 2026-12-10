//! SHA-256 of the minikey, written once over an abstract "constraint backend".
//!
//! Every wire is either a public constant or a polynomial of some degree in the committed
//! bits. XOR is free, AND multiplies degrees. A wire is *committed* (becomes a fresh
//! witness bit plus one constraint) only when a product would exceed the degree budget
//! `dmax`, or when the circuit asks for it. All three backends (witness, prover,
//! verifier) run this same code, so they agree on the commit order.
//!
//! Additions mod 2^32 are carry-save trees whose output is committed, see [`Ctx::sum`].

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
    /// A constraint between constants that does not hold: the statement is false whatever the witness.
    fn fail(&mut self);
}

#[derive(Clone)]
pub enum Bit<P> {
    C(bool),
    V(P),
}

pub type Word<P> = [Bit<P>; 32];

/// A carry-save tree for one column of a multi-operand sum, the same in every column.
///
/// Bits are numbered: the `n` operand bits, the `n - 1` carries from the column below, then the sum bit of each
/// full adder. Full adder `j` sends its carry to carry slot `j` of the next column; the last three bits (`fin`)
/// give the output bit and the last carry.
#[derive(Clone, PartialEq, Eq)]
struct Plan {
    fas: Vec<[u8; 3]>,
    fin: [u8; 3],
}

pub struct Ctx<C: Core> {
    pub core: C,
    pub dmax: usize,
    /// Plans found so far, by operand degrees and output degree.
    plans: Vec<(Vec<u8>, u8, Option<Plan>)>,
}

impl<C: Core> Ctx<C> {
    pub fn new(core: C, dmax: usize) -> Self {
        Ctx { core, dmax, plans: Vec::new() }
    }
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
            Bit::C(x) => {
                if *x != k {
                    self.core.fail()
                }
            }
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
    /// `rotr(x, r[0]) ^ rotr(x, r[1]) ^ rotr(x, r[2])`; with `shift`, the last one is `x >> r[2]`.
    fn sigma(&mut self, x: &Word<C::P>, r: [usize; 3], shift: bool) -> Word<C::P> {
        std::array::from_fn(|i| {
            let t = self.xor(&x[(i + r[0]) % 32], &x[(i + r[1]) % 32]);
            if shift && i + r[2] >= 32 { t } else { self.xor(&t, &x[(i + r[2]) % 32]) }
        })
    }

    /// The three bits sorted by degree.
    fn by_degree<'a>(&self, b: [&'a Bit<C::P>; 3]) -> [&'a Bit<C::P>; 3] {
        let mut b = b;
        b.sort_by_key(|x| self.deg(x));
        b
    }

    /// Carry of a full adder: `maj(x, y, w) = (x ^ w)(y ^ w) ^ w` with `w` the bit of lowest degree.
    fn carry(&mut self, bits: [&Bit<C::P>; 3]) -> Bit<C::P> {
        let [w, x, y] = self.by_degree(bits);
        let (xw, yw) = (self.xor(x, w), self.xor(y, w));
        let m = self.and(&xw, &yw);
        self.xor(&m, w)
    }

    /// The carry-save plan for words of bit degrees `degs` and output bits of degree `dz`, or `None` if some carry
    /// would exceed the degree budget. Full adders take the bits of lowest degree first; the degrees of one column
    /// are iterated until plan and carries settle, so every column can use the same plan.
    fn plan(&mut self, degs: &[u8], dz: u8) -> Option<Plan> {
        if let Some((_, _, p)) = self.plans.iter().find(|(d, z, _)| d == degs && *z == dz) {
            return p.clone();
        }
        let n = degs.len();
        let mut carries = vec![0u8; n - 1];
        let mut prev: Option<Plan> = None;
        let mut found = None;
        for _ in 0..16 {
            let mut d: Vec<u8> = degs.iter().chain(&carries).copied().collect();
            let mut avail: Vec<u8> = (0..d.len() as u8).collect();
            let (mut fas, mut next) = (Vec::new(), Vec::new());
            while avail.len() > 3 {
                avail.sort_by_key(|&i| (d[i as usize], i));
                let t = [avail[0], avail[1], avail[2]];
                next.push(d[t[1] as usize] + d[t[2] as usize]);
                avail.drain(..3);
                avail.push(d.len() as u8);
                d.push(d[t[2] as usize]);
                fas.push(t);
            }
            avail.sort_by_key(|&i| (d[i as usize], i));
            let t = [d[avail[0] as usize], d[avail[1] as usize], d[avail[2] as usize]];
            next.push((t[1] + t[2]).min(t[1] + t[0].max(dz)));
            if next.iter().any(|&x| x as usize > self.dmax) {
                break;
            }
            let p = Plan { fas, fin: [avail[0], avail[1], avail[2]] };
            if next == carries && prev.as_ref() == Some(&p) {
                found = Some(p);
                break;
            }
            (carries, prev) = (next, Some(p));
        }
        self.plans.push((degs.to_vec(), dz, found.clone()));
        found
    }

    /// Sum of `ops` (plus one if `cin`) mod 2^32 as one carry-save tree.
    ///
    /// Output bit `z` is the XOR of its column: a constant of `known`, or else a committed bit. As `z = x ^ y ^ w`
    /// is then a constraint, the last carry of a column is taken as `(x ^ y)(z ^ x) ^ y`, which leaves out
    /// the bit `w` of highest degree.
    fn sum_direct(&mut self, ops: &[&Word<C::P>], cin: bool, known: Option<u32>, plan: &Plan) -> Word<C::P> {
        let n = ops.len();
        // Bits of the column beyond the operands: the carries from below, then the sum bits.
        let mut own: Vec<Bit<C::P>> = Vec::with_capacity(2 * n);
        own.resize(n - 1, Bit::C(false));
        if cin {
            own[n - 2] = Bit::C(true);
        }
        let mut carries: Vec<Bit<C::P>> = Vec::with_capacity(n);
        let mut out: Vec<Bit<C::P>> = Vec::with_capacity(32);
        for i in 0..32 {
            for f in &plan.fas {
                let [x, y, w] = f.map(|j| if (j as usize) < n { &ops[j as usize][i] } else { &own[j as usize - n] });
                let xy = self.xor(x, y);
                let s = self.xor(&xy, w);
                if i < 31 {
                    let c = self.carry([x, y, w]);
                    carries.push(c);
                }
                own.push(s);
            }
            let fin = plan.fin.map(|j| if (j as usize) < n { &ops[j as usize][i] } else { &own[j as usize - n] });
            let [x, y, w] = self.by_degree(fin);
            let xy = self.xor(x, y);
            let s = self.xor(&xy, w);
            let z = match known {
                Some(v) => {
                    let k = (v >> i) & 1 == 1;
                    self.assert_eq_const(&s, k);
                    Bit::C(k)
                }
                None => self.lower(&s),
            };
            if i < 31 {
                let c = if self.deg(&z).max(self.deg(x)) < self.deg(w) {
                    let zx = self.xor(&z, x);
                    let m = self.and(&xy, &zx);
                    self.xor(&m, y)
                } else {
                    self.carry([x, y, w])
                };
                carries.push(c);
            }
            out.push(z);
            own.clear();
            own.append(&mut carries);
        }
        out.try_into().ok().unwrap()
    }

    /// Sum of `ops` (plus one if `cin`) mod 2^32, as committed bits or, with `known`, checked against a constant.
    ///
    /// Constant words are folded. The words go into one carry-save tree if it stays within the degree budget.
    /// Otherwise those of lowest degree that fit are summed and committed, and the rest is added to that.
    pub fn sum(&mut self, ops: &[&Word<C::P>], mut cin: bool, known: Option<u32>) -> Word<C::P> {
        let wdeg = |c: &Self, w: &Word<C::P>| w.iter().map(|b| c.deg(b)).max().unwrap() as u8;
        let mut k = 0u32;
        // Words made here: partial sums and lowered words. `vars` points into `ops` or, from `ops.len()` on, into `made`.
        let mut made: Vec<Word<C::P>> = Vec::new();
        let mut vars: Vec<(u8, usize)> = Vec::new();
        for (j, op) in ops.iter().enumerate() {
            let d = wdeg(self, op);
            if d == 0 {
                k = k.wrapping_add(op.iter().enumerate().fold(0, |a, (i, b)| a | (matches!(b, Bit::C(true)) as u32) << i));
            } else {
                vars.push((d, j));
            }
        }
        loop {
            // The carry-in needs a carry slot, which two words give.
            if cin && vars.len() + (k != 0) as usize <= 1 {
                (k, cin) = (k.wrapping_add(1), false);
            }
            vars.sort_by_key(|v| v.0);
            let kw = self.word_const(k);
            let has_k = k != 0 || vars.is_empty();
            let mut words: Vec<&Word<C::P>> = Vec::with_capacity(vars.len() + 1);
            let mut degs: Vec<u8> = Vec::with_capacity(vars.len() + 1);
            if has_k {
                words.push(&kw);
                degs.push(0);
            }
            for &(d, j) in &vars {
                words.push(if j < ops.len() { ops[j] } else { &made[j - ops.len()] });
                degs.push(d);
            }
            if words.len() == 1 {
                let w = words[0];
                return std::array::from_fn(|i| match known {
                    Some(v) => {
                        self.assert_eq_const(&w[i], (v >> i) & 1 == 1);
                        Bit::C((v >> i) & 1 == 1)
                    }
                    None => self.lower(&w[i]),
                });
            }
            if let Some(plan) = self.plan(&degs, known.is_none() as u8) {
                return self.sum_direct(&words, cin, known, &plan);
            }
            // The longest prefix that fits as a committed partial sum.
            let fit = (2..words.len()).rev().find_map(|n| self.plan(&degs[..n], 1).map(|p| (n, p)));
            let (drop, word) = match fit {
                Some((n, plan)) => {
                    let m = self.sum_direct(&words[..n], cin, None, &plan);
                    (k, cin) = (0, false);
                    (n - has_k as usize, m)
                }
                // Not even two words fit: commit the bits of the word of highest degree.
                None => {
                    let low = self.lower_word(words[words.len() - 1]);
                    vars.rotate_right(1);
                    (1, low)
                }
            };
            vars.drain(..drop);
            vars.push((wdeg(self, &word).max(1), ops.len() + made.len()));
            made.push(word);
        }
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
    // Word t, bit i (LSB = 0) is block bit 32t + (31 - i). Only the last 16 words are kept: word t is `w[t % 16]`.
    let mut w: Vec<Word<C::P>> = (0..16)
        .map(|t| std::array::from_fn(|i| block[32 * t + 31 - i].clone()))
        .collect();
    drop(block);

    // Final state is known: H = sk - IV.
    let skw: [u32; 8] = std::array::from_fn(|j| u32::from_be_bytes(sk[4 * j..4 * j + 4].try_into().unwrap()));
    let hfin: [u32; 8] = std::array::from_fn(|j| skw[j].wrapping_sub(IV[j]));
    // a_64..a_61 = H0..H3, e_64..e_61 = H4..H7.
    let known_a = |t: usize| -> Option<u32> { if t >= 61 { Some(hfin[64 - t]) } else { None } };
    let known_e = |t: usize| -> Option<u32> { if t >= 61 { Some(hfin[4 + 64 - t]) } else { None } };

    let mut st: [Word<C::P>; 8] = IV.map(|v| ctx.word_const(v));
    for t in 0..64 {
        if t >= 16 {
            let s1 = ctx.sigma(&w[(t - 2) % 16], [17, 19, 10], true);
            let s0 = ctx.sigma(&w[(t - 15) % 16], [7, 18, 3], true);
            w[t % 16] = ctx.sum(&[&s1, &w[(t - 7) % 16], &s0, &w[t % 16]], false, None);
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
        let tt = t + 1;
        let new_e = ctx.sum(&[d, h, &big_s1, &ch, &kw, &w[t % 16]], false, known_e(tt));
        let nd: Word<C::P> = std::array::from_fn(|i| ctx.xor(&d[i], &Bit::C(true)));
        let new_a = ctx.sum(&[&new_e, &nd, &big_s0, &maj], true, known_a(tt));
        st.rotate_right(1);
        st[0] = new_a;
        st[4] = new_e;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Plain values with degrees; checks that no wire or constraint exceeds the budget.
    struct Plain {
        dmax: usize,
        commits: usize,
        ok: bool,
    }
    impl Core for Plain {
        type P = (usize, bool);
        fn deg(&self, p: &Self::P) -> usize { p.0 }
        fn xor(&mut self, a: &Self::P, b: &Self::P) -> Self::P { (a.0.max(b.0), a.1 ^ b.1) }
        fn not(&mut self, a: &Self::P) -> Self::P { (a.0, !a.1) }
        fn mul(&mut self, a: &Self::P, b: &Self::P) -> Self::P {
            assert!(a.0 + b.0 <= self.dmax, "product of degree {} at budget {}", a.0 + b.0, self.dmax);
            (a.0 + b.0, a.1 & b.1)
        }
        fn input(&mut self, val: bool) -> Self::P { (1, val) }
        fn commit(&mut self, a: &Self::P) -> Self::P {
            assert!(a.0 <= self.dmax);
            self.commits += 1;
            (1, a.1)
        }
        fn assert_zero(&mut self, a: &Self::P) {
            assert!(a.0 <= self.dmax);
            self.ok &= !a.1;
        }
        fn fail(&mut self) { self.ok = false; }
    }

    fn value(w: &Word<(usize, bool)>) -> u32 {
        w.iter().enumerate().fold(0, |a, (i, b)| a | (matches!(b, Bit::C(true) | Bit::V((_, true))) as u32) << i)
    }

    /// Sums of words of mixed degrees and constants equal the integer sum mod 2^32 at every degree budget,
    /// and a wrong known output breaks a constraint.
    #[test]
    fn sum_matches_integers() {
        let mut state = 0x243f_6a88_85a3_08d3u64;
        let mut rnd = move || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 32) as u32
        };
        for dmax in 2..=10 {
            for trial in 0..300 {
                let mut ctx = Ctx::new(Plain { dmax, commits: 0, ok: true }, dmax);
                let n = 1 + rnd() as usize % 7;
                let (mut words, mut total) = (Vec::new(), 0u32);
                for _ in 0..n {
                    let (v, kind) = (rnd(), rnd() % 6);
                    // A constant, a word of degree 1 to 3, or one with constant bits in it.
                    let d = 1 + (rnd() as usize % 3).min(dmax - 1);
                    let mask = if kind == 5 { rnd() } else { 0 };
                    let w: Word<(usize, bool)> = std::array::from_fn(|i| {
                        let b = (v >> i) & 1 == 1;
                        if kind == 0 || (mask >> i) & 1 == 1 { Bit::C(b) } else { Bit::V((d, b)) }
                    });
                    total = total.wrapping_add(v);
                    words.push(w);
                }
                let cin = rnd() % 2 == 1;
                total = total.wrapping_add(cin as u32);
                let refs: Vec<&Word<_>> = words.iter().collect();
                match trial % 3 {
                    0 => {
                        let z = ctx.sum(&refs, cin, None);
                        assert_eq!(value(&z), total, "dmax {dmax}, {n} words");
                        assert!(z.iter().all(|b| ctx.deg(b) <= 1));
                        assert!(ctx.core.ok);
                    }
                    1 => {
                        ctx.sum(&refs, cin, Some(total));
                        assert!(ctx.core.ok);
                    }
                    _ => {
                        ctx.sum(&refs, cin, Some(total ^ 1 << (rnd() % 32)));
                        assert!(!ctx.core.ok, "dmax {dmax}: a wrong sum passed");
                    }
                }
            }
        }
    }

    /// The trees reach the degrees that an exhaustive search over carry-save trees gives.
    #[test]
    fn plans_are_tight() {
        // Operand degrees, and the least budget at which they fit in one tree with a committed output.
        for (degs, need) in [(&[1u8, 1][..], 2), (&[1, 1, 1], 3), (&[1, 1, 1, 1], 5), (&[1, 1, 1, 2], 6), (&[0, 1, 1, 1, 1], 6), (&[1, 1, 1, 1, 2], 8), (&[0, 1, 1, 1, 1, 2], 10)] {
            for dmax in 2..=10 {
                let mut ctx = Ctx::new(Plain { dmax, commits: 0, ok: true }, dmax);
                assert_eq!(ctx.plan(degs, 1).is_some(), dmax >= need, "{degs:?} at budget {dmax}");
            }
        }
    }

    /// One SHA-256 block costs the message, plus per round: the schedule word, the two new state words and,
    /// below degree 10, one partial sum.
    #[test]
    fn committed_bits() {
        let count = |dmax: usize| {
            let mut ctx = Ctx::new(Plain { dmax, commits: 0, ok: true }, dmax);
            let mk = b"S6c56bnXQiBjk9mqSYE7ykVQ7NzrRy";
            let sk: [u8; 32] = <sha2::Sha256 as sha2::Digest>::digest(mk).into();
            minikey_relation(&mut ctx, mk, 30, &sk);
            assert!(ctx.core.ok);
            ctx.core.commits
        };
        assert!(count(6) <= 7100, "{}", count(6));
        assert!(count(10) <= 5350, "{}", count(10));
        assert!(count(2) <= 22300, "{}", count(2));
    }
}
