//! Circuit building blocks.
//!
//! Every wire is either a public constant or a polynomial of some degree in the committed
//! bits. XOR is free, AND multiplies degrees. A wire is *committed* (becomes a fresh
//! witness bit plus one constraint) only when a product would exceed the degree budget
//! `dmax`, or when the circuit asks for it. All three backends (witness, prover,
//! verifier) run this same code, so they agree on the commit order.

pub mod sha256;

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
    /// Cap on the degree of an uncommitted carry (tuning knob, at most `dmax`).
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
    pub fn rotr(w: &Word<C::P>, n: usize) -> Word<C::P> {
        std::array::from_fn(|i| w[(i + n) % 32].clone())
    }
    pub fn shr(w: &Word<C::P>, n: usize) -> Word<C::P> {
        std::array::from_fn(|i| if i + n < 32 { w[i + n].clone() } else { Bit::C(false) })
    }
    pub fn xor3w(&mut self, a: &Word<C::P>, b: &Word<C::P>, c: &Word<C::P>) -> Word<C::P> {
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
