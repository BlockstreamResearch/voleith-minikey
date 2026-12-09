//! The three backends of the circuit: witness extraction, prover and verifier.
use crate::circuit::Core;
use crate::gf::F;

pub const DMAX: usize = 6;

/// Pass 1: degrees and plain values; collects the committed witness bits.
pub struct WitnessCore {
    pub w: Vec<bool>,
    pub n_constraints: usize,
    pub ok: bool,
}
impl Core for WitnessCore {
    type P = (u8, bool);
    fn deg(&self, p: &Self::P) -> usize { p.0 as usize }
    fn xor(&mut self, a: &Self::P, b: &Self::P) -> Self::P { (a.0.max(b.0), a.1 ^ b.1) }
    fn not(&mut self, a: &Self::P) -> Self::P { (a.0, !a.1) }
    fn mul(&mut self, a: &Self::P, b: &Self::P) -> Self::P { (a.0 + b.0, a.1 & b.1) }
    fn input(&mut self, val: bool) -> Self::P { self.w.push(val); (1, val) }
    fn commit(&mut self, a: &Self::P) -> Self::P {
        self.w.push(a.1);
        self.n_constraints += 1;
        (1, a.1)
    }
    fn assert_zero(&mut self, a: &Self::P) {
        self.n_constraints += 1;
        if a.1 { self.ok = false; }
    }
}

/// Prover wire: a polynomial in the formal variable X (= Delta), homogeneous of degree `d`.
/// Its top coefficient is the wire's value; the verifier sees it evaluated at Delta.
#[derive(Clone, Copy)]
pub struct Poly {
    pub d: u8,
    pub c: [F; DMAX + 1],
}

pub struct ProverCore<'a> {
    pub w: &'a [bool],
    pub v: &'a [F],
    pub next: usize,
    pub dmax: usize,
    pub chi: F,
    pub acc: [F; DMAX],
}
impl<'a> ProverCore<'a> {
    fn fresh(&mut self) -> Poly {
        let j = self.next;
        self.next += 1;
        let mut c = [F::ZERO; DMAX + 1];
        c[0] = self.v[j];
        c[1] = F::from_bit(self.w[j]);
        Poly { d: 1, c }
    }
}
impl<'a> Core for ProverCore<'a> {
    type P = Poly;
    fn deg(&self, p: &Poly) -> usize { p.d as usize }
    fn xor(&mut self, a: &Poly, b: &Poly) -> Poly {
        let (hi, lo) = if a.d >= b.d { (a, b) } else { (b, a) };
        let mut r = *hi;
        let s = (hi.d - lo.d) as usize;
        for k in 0..=lo.d as usize {
            r.c[k + s] += lo.c[k];
        }
        r
    }
    fn not(&mut self, a: &Poly) -> Poly {
        let mut r = *a;
        r.c[a.d as usize] += F::ONE;
        r
    }
    fn mul(&mut self, a: &Poly, b: &Poly) -> Poly {
        let mut c = [F::ZERO; DMAX + 1];
        for i in 0..=a.d as usize {
            for j in 0..=b.d as usize {
                c[i + j] += a.c[i] * b.c[j];
            }
        }
        Poly { d: a.d + b.d, c }
    }
    fn input(&mut self, _val: bool) -> Poly { self.fresh() }
    fn commit(&mut self, a: &Poly) -> Poly {
        let n = self.fresh();
        let z = self.xor(&n, a);
        self.assert_zero(&z);
        n
    }
    fn assert_zero(&mut self, a: &Poly) {
        let s = self.dmax - a.d as usize;

        for m in 0..self.dmax {
            let coef = if m >= s { a.c[m - s] } else { F::ZERO };
            self.acc[m] = self.acc[m] * self.chi + coef;
        }
    }
}

/// Verifier wire: (degree, value at Delta).
pub struct VerifierCore<'a> {
    pub q: &'a [F],
    pub next: usize,
    pub dmax: usize,
    pub chi: F,
    pub delta_pow: [F; DMAX + 1],
    pub acc: F,
}
impl<'a> Core for VerifierCore<'a> {
    type P = (u8, F);
    fn deg(&self, p: &Self::P) -> usize { p.0 as usize }
    fn xor(&mut self, a: &Self::P, b: &Self::P) -> Self::P {
        if a.0 == b.0 {
            (a.0, a.1 + b.1)
        } else if a.0 > b.0 {
            (a.0, a.1 + b.1 * self.delta_pow[(a.0 - b.0) as usize])
        } else {
            (b.0, b.1 + a.1 * self.delta_pow[(b.0 - a.0) as usize])
        }
    }
    fn not(&mut self, a: &Self::P) -> Self::P { (a.0, a.1 + self.delta_pow[a.0 as usize]) }
    fn mul(&mut self, a: &Self::P, b: &Self::P) -> Self::P { (a.0 + b.0, a.1 * b.1) }
    fn input(&mut self, _val: bool) -> Self::P {
        let j = self.next;
        self.next += 1;
        (1, self.q[j])
    }
    fn commit(&mut self, a: &Self::P) -> Self::P {
        let n = self.input(false);
        let z = self.xor(&n, a);
        self.assert_zero(&z);
        n
    }
    fn assert_zero(&mut self, a: &Self::P) {
        self.acc = self.acc * self.chi + a.1 * self.delta_pow[self.dmax - a.0 as usize];
    }
}
