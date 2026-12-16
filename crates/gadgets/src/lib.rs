//! Circuit building blocks, written once over an abstract "constraint backend".
//!
//! Every wire is either a public constant or a polynomial of some degree in the committed
//! bits. XOR is free, AND multiplies degrees. A wire is *committed* (becomes a fresh
//! witness bit plus one constraint) only when a product would exceed the degree budget
//! `dmax`, or when the circuit asks for it. All three backends (witness, prover,
//! verifier) run this same code, so they agree on the commit order.
//!
//! Additions mod 2^32 and mod 2^64 are carry-save trees whose output is committed, see [`Ctx::sum`].
//!
//! The gadgets: [`sha256`], [`ripemd160`] and [`sha512`] are the hash functions, and [`secp256k1`] has the
//! sums modulo the group order that BIP32 derivation takes.

pub mod ripemd160;
pub mod secp256k1;
pub mod sha256;
pub mod sha512;

pub trait Core {
    type P: Clone;
    fn deg(&self, p: &Self::P) -> usize;
    fn xor(&mut self, a: &Self::P, b: &Self::P) -> Self::P;
    /// a XOR 1
    fn not(&mut self, a: &Self::P) -> Self::P;
    fn mul(&mut self, a: &Self::P, b: &Self::P) -> Self::P;
    /// Fresh committed bit holding the witness value `val`, under no constraint yet.
    fn input(&mut self, val: bool) -> Self::P;
    /// Fresh committed bit equal to `a`, plus the constraint `new - a = 0`.
    fn commit(&mut self, a: &Self::P) -> Self::P;
    fn assert_zero(&mut self, a: &Self::P);
    /// A constraint between constants that does not hold: the statement is false whatever the witness.
    fn fail(&mut self);
    /// The value of a wire, where the backend knows the witness (the verifier answers `false`).
    /// It only chooses the values of bits committed with [`Core::input`], never the shape of the circuit.
    fn val(&self, a: &Self::P) -> bool;
}

#[derive(Clone)]
pub enum Bit<P> {
    C(bool),
    V(P),
}

pub type Word<P> = [Bit<P>; 32];

/// What a sum is made to equal.
pub enum Out<'a, P, const N: usize = 32> {
    /// Fresh committed bits.
    Commit,
    /// A public constant (its low `N` bits).
    Const(u64),
    /// A word that is already there; its bits may have any degree within the budget.
    Word(&'a [Bit<P>; N]),
}
impl<P, const N: usize> Clone for Out<'_, P, N> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<P, const N: usize> Copy for Out<'_, P, N> {}

/// A word of 64 bits, least significant first, for SHA-512.
pub type Word64<P> = [Bit<P>; 64];

/// Most words in one carry-save tree.
const MAX_WORDS: usize = 16;

/// A carry-save tree for one column of a multi-operand sum, the same in every column.
///
/// Bits are numbered: the `n` operand bits, the `n - 1` carries from the column below, then the sum bit of each
/// full adder. Full adder `j` sends its carry to carry slot `j` of the next column; the last three bits (`fin`)
/// give the output bit and the last carry. A tree of `n` words has `n - 2` full adders.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Plan {
    fas: [[u8; 3]; MAX_WORDS - 2],
    nfa: u8,
    fin: [u8; 3],
}
impl Plan {
    fn fas(&self) -> &[[u8; 3]] {
        &self.fas[..self.nfa as usize]
    }
}

/// What a plan is looked up by: the operand degrees, their number and the output degree.
type PlanKey = ([u8; MAX_WORDS], u8, u8);

pub struct Ctx<C: Core> {
    pub core: C,
    pub dmax: usize,
    /// Plans found so far.
    plans: Vec<(PlanKey, Option<Plan>)>,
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
            (Bit::V(p), Bit::V(q)) => {
                if self.core.deg(p) + self.core.deg(q) <= self.dmax {
                    return Bit::V(self.core.mul(p, q));
                }
                let (mut p, mut q) = (p.clone(), q.clone());
                while self.core.deg(&p) + self.core.deg(&q) > self.dmax {
                    if self.core.deg(&p) >= self.core.deg(&q) {
                        p = self.core.commit(&p)
                    } else {
                        q = self.core.commit(&q)
                    }
                }
                Bit::V(self.core.mul(&p, &q))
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
    /// The low `N` bits of `v` as constants.
    pub fn wide_const<const N: usize>(&self, v: u64) -> [Bit<C::P>; N] {
        std::array::from_fn(|i| Bit::C(i < 64 && (v >> i) & 1 == 1))
    }
    pub fn lower_word<const N: usize>(&mut self, w: &[Bit<C::P>; N]) -> [Bit<C::P>; N] {
        std::array::from_fn(|i| self.lower(&w[i]))
    }
    pub fn not(&mut self, a: &Bit<C::P>) -> Bit<C::P> {
        self.xor(a, &Bit::C(true))
    }
    pub fn val(&self, a: &Bit<C::P>) -> bool {
        match a {
            Bit::C(x) => *x,
            Bit::V(p) => self.core.val(p),
        }
    }
    pub fn word_val(&self, w: &Word<C::P>) -> u32 {
        w.iter().enumerate().fold(0, |a, (i, b)| a | (self.val(b) as u32) << i)
    }
    /// 32 fresh committed bits with the value `v`, under no constraint yet.
    pub fn input_word(&mut self, v: u32) -> Word<C::P> {
        std::array::from_fn(|i| Bit::V(self.core.input((v >> i) & 1 == 1)))
    }
    /// `w` rotated left by `n`.
    pub fn rol(w: &Word<C::P>, n: usize) -> Word<C::P> {
        std::array::from_fn(|i| w[(i + 32 - n) % 32].clone())
    }
    pub fn word_deg<const N: usize>(&self, w: &[Bit<C::P>; N]) -> u8 {
        w.iter().map(|b| self.deg(b)).max().unwrap() as u8
    }
    /// `rotr(x, r[0]) ^ rotr(x, r[1]) ^ rotr(x, r[2])`; with `shift`, the last one is `x >> r[2]`.
    pub fn sigma<const N: usize>(&mut self, x: &[Bit<C::P>; N], r: [usize; 3], shift: bool) -> [Bit<C::P>; N] {
        std::array::from_fn(|i| {
            let t = self.xor(&x[(i + r[0]) % N], &x[(i + r[1]) % N]);
            if shift && i + r[2] >= N { t } else { self.xor(&t, &x[(i + r[2]) % N]) }
        })
    }

    /// The three bits sorted by degree, stably.
    fn by_degree<'a>(&self, b: [&'a Bit<C::P>; 3]) -> [&'a Bit<C::P>; 3] {
        let mut b = b;
        for i in [0, 1, 0] {
            if self.deg(b[i]) > self.deg(b[i + 1]) {
                b.swap(i, i + 1);
            }
        }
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
    pub(crate) fn plan(&mut self, degs: &[u8], dz: u8) -> Option<Plan> {
        let n = degs.len();
        assert!(n <= MAX_WORDS, "a sum of more than {MAX_WORDS} words");
        let mut key: PlanKey = ([0; MAX_WORDS], n as u8, dz);
        key.0[..n].copy_from_slice(degs);
        if let Some((_, p)) = self.plans.iter().find(|(k, _)| *k == key) {
            return *p;
        }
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
            let mut p =
                Plan { fas: [[0; 3]; MAX_WORDS - 2], nfa: fas.len() as u8, fin: [avail[0], avail[1], avail[2]] };
            p.fas[..fas.len()].copy_from_slice(&fas);
            if next == carries && prev.as_ref() == Some(&p) {
                found = Some(p);
                break;
            }
            (carries, prev) = (next, Some(p));
        }
        self.plans.push((key, found));
        found
    }

    /// Sum of `ops` (plus one if `cin`) mod 2^N as one carry-save tree.
    ///
    /// Output bit `z` is the XOR of its column: a bit of `out`, or else a committed bit. As `z = x ^ y ^ w`
    /// is then a constraint, the last carry of a column is taken as `(x ^ y)(z ^ x) ^ y`, which leaves out
    /// the bit `w` of highest degree.
    fn sum_direct<const N: usize>(
        &mut self,
        ops: &[&[Bit<C::P>; N]],
        cin: bool,
        out_word: Out<C::P, N>,
        plan: &Plan,
    ) -> [Bit<C::P>; N] {
        let n = ops.len();
        // Bits of the column beyond the operands: the carries from below, then the sum bits.
        let mut own: Vec<Bit<C::P>> = Vec::with_capacity(2 * n);
        own.resize(n - 1, Bit::C(false));
        if cin {
            own[n - 2] = Bit::C(true);
        }
        let mut carries: Vec<Bit<C::P>> = Vec::with_capacity(n);
        std::array::from_fn(|i| {
            for f in plan.fas() {
                let [x, y, w] = f.map(|j| if (j as usize) < n { &ops[j as usize][i] } else { &own[j as usize - n] });
                let xy = self.xor(x, y);
                let s = self.xor(&xy, w);
                if i < N - 1 {
                    let c = self.carry([x, y, w]);
                    carries.push(c);
                }
                own.push(s);
            }
            let fin = plan.fin.map(|j| if (j as usize) < n { &ops[j as usize][i] } else { &own[j as usize - n] });
            let [x, y, w] = self.by_degree(fin);
            let xy = self.xor(x, y);
            let s = self.xor(&xy, w);
            let z = self.settle(&s, out_word, i);
            if i < N - 1 {
                let c = if self.deg(&z).max(self.deg(x)) < self.deg(w) {
                    let zx = self.xor(&z, x);
                    let m = self.and(&xy, &zx);
                    self.xor(&m, y)
                } else {
                    self.carry([x, y, w])
                };
                carries.push(c);
            }
            own.clear();
            own.append(&mut carries);
            z
        })
    }

    /// Bit `i` of a sum whose column XORs to `s`: committed, or checked against `out` and replaced by it.
    fn settle<const N: usize>(&mut self, s: &Bit<C::P>, out: Out<C::P, N>, i: usize) -> Bit<C::P> {
        match out {
            Out::Commit => self.lower(s),
            Out::Const(v) => {
                let k = (v >> i) & 1 == 1;
                self.assert_eq_const(s, k);
                Bit::C(k)
            }
            Out::Word(t) => {
                let diff = self.xor(s, &t[i]);
                self.assert_eq_const(&diff, false);
                t[i].clone()
            }
        }
    }

    /// Sum of `ops` (plus one if `cin`) mod 2^N, for words of 32 or 64 bits: as committed bits, or checked against
    /// `out`, which it returns.
    ///
    /// Constant words are folded. The words go into one carry-save tree if it stays within the degree budget.
    /// Otherwise those of lowest degree that fit are summed and committed, and the rest is added to that.
    pub fn sum<const N: usize>(&mut self, ops: &[&[Bit<C::P>; N]], mut cin: bool, out: Out<C::P, N>) -> [Bit<C::P>; N] {
        assert!(N == 32 || N == 64);
        let mask = u64::MAX >> (64 - N);
        let wdeg = |c: &Self, w: &[Bit<C::P>; N]| c.word_deg(w);
        let dz = match out {
            Out::Commit => 1,
            Out::Const(_) => 0,
            Out::Word(t) => self.word_deg(t),
        };
        assert!(dz as usize <= self.dmax);
        let mut k = 0u64;
        // Words made here: partial sums and lowered words. `vars` points into `ops` or, from `ops.len()` on, into `made`.
        let mut made: Vec<[Bit<C::P>; N]> = Vec::new();
        let mut vars: Vec<(u8, usize)> = Vec::new();
        for (j, op) in ops.iter().enumerate() {
            let d = wdeg(self, op);
            if d == 0 {
                k = k.wrapping_add(
                    op.iter().enumerate().fold(0, |a, (i, b)| a | (matches!(b, Bit::C(true)) as u64) << i),
                ) & mask;
            } else {
                vars.push((d, j));
            }
        }
        loop {
            // The carry-in needs a carry slot, which two words give.
            if cin && vars.len() + (k != 0) as usize <= 1 {
                (k, cin) = (k.wrapping_add(1) & mask, false);
            }
            vars.sort_by_key(|v| v.0);
            let kw: [Bit<C::P>; N] = self.wide_const(k);
            let has_k = k != 0 || vars.is_empty();
            let mut words: Vec<&[Bit<C::P>; N]> = Vec::with_capacity(vars.len() + 1);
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
                return std::array::from_fn(|i| self.settle(&w[i], out, i));
            }
            if let Some(plan) = self.plan(&degs, dz) {
                return self.sum_direct(&words, cin, out, &plan);
            }
            // The longest prefix that fits as a committed partial sum.
            let fit = (2..words.len()).rev().find_map(|n| self.plan(&degs[..n], 1).map(|p| (n, p)));
            let (drop, word) = match fit {
                Some((n, plan)) => {
                    let m = self.sum_direct(&words[..n], cin, Out::Commit, &plan);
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

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    /// Plain values with degrees; checks that no wire or constraint exceeds the budget.
    pub(crate) struct Plain {
        pub(crate) dmax: usize,
        pub(crate) inputs: usize,
        pub(crate) commits: usize,
        pub(crate) ok: bool,
    }
    impl Plain {
        pub(crate) fn new(dmax: usize) -> Ctx<Plain> {
            Ctx::new(Plain { dmax, inputs: 0, commits: 0, ok: true }, dmax)
        }
    }
    impl Core for Plain {
        type P = (usize, bool);
        fn deg(&self, p: &Self::P) -> usize {
            p.0
        }
        fn xor(&mut self, a: &Self::P, b: &Self::P) -> Self::P {
            (a.0.max(b.0), a.1 ^ b.1)
        }
        fn not(&mut self, a: &Self::P) -> Self::P {
            (a.0, !a.1)
        }
        fn mul(&mut self, a: &Self::P, b: &Self::P) -> Self::P {
            assert!(a.0 + b.0 <= self.dmax, "product of degree {} at budget {}", a.0 + b.0, self.dmax);
            (a.0 + b.0, a.1 & b.1)
        }
        fn input(&mut self, val: bool) -> Self::P {
            self.inputs += 1;
            (1, val)
        }
        fn commit(&mut self, a: &Self::P) -> Self::P {
            assert!(a.0 <= self.dmax);
            self.commits += 1;
            (1, a.1)
        }
        fn assert_zero(&mut self, a: &Self::P) {
            assert!(a.0 <= self.dmax);
            self.ok &= !a.1;
        }
        fn fail(&mut self) {
            self.ok = false;
        }
        fn val(&self, a: &Self::P) -> bool {
            a.1
        }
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
                let mut ctx = Plain::new(dmax);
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
                        let z = ctx.sum(&refs, cin, Out::Commit);
                        assert_eq!(value(&z), total, "dmax {dmax}, {n} words");
                        assert!(z.iter().all(|b| ctx.deg(b) <= 1));
                        assert!(ctx.core.ok);
                    }
                    1 => {
                        ctx.sum(&refs, cin, Out::Const(total as u64));
                        assert!(ctx.core.ok);
                    }
                    _ => {
                        ctx.sum(&refs, cin, Out::Const((total ^ 1 << (rnd() % 32)) as u64));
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
        for (degs, need) in [
            (&[1u8, 1][..], 2),
            (&[1, 1, 1], 3),
            (&[1, 1, 1, 1], 5),
            (&[1, 1, 1, 2], 6),
            (&[0, 1, 1, 1, 1], 6),
            (&[1, 1, 1, 1, 2], 8),
            (&[0, 1, 1, 1, 1, 2], 10),
        ] {
            for dmax in 2..=10 {
                let mut ctx = Plain::new(dmax);
                assert_eq!(ctx.plan(degs, 1).is_some(), dmax >= need, "{degs:?} at budget {dmax}");
            }
        }
    }
}
