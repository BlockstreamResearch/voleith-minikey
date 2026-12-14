//! The three backends of the circuit: witness extraction, prover and verifier.
use voleith_gadgets::Core;
use crate::gf::F;

/// Largest supported degree budget. The defaults use 6; 10 gives smaller proofs.
pub const DMAX: usize = 10;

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
/// `N` is one more than the largest degree, kept small so wires stay cheap to copy.
#[derive(Clone, Copy)]
pub struct Poly<const N: usize> {
    pub d: u8,
    pub c: [F; N],
}

pub struct ProverCore<'a, const N: usize> {
    pub w: &'a [bool],
    pub v: &'a [F],
    pub next: usize,
    pub dmax: usize,
    /// One random coefficient per constraint: the constraints are combined as sum r_k * c_k.
    pub r: &'a [F],
    pub k: usize,
    /// QuickSilver coefficients 0 to `dmax - 1`.
    pub acc: [F; N],
}
impl<'a, const N: usize> ProverCore<'a, N> {
    fn fresh(&mut self) -> Poly<N> {
        let j = self.next;
        self.next += 1;
        let mut c = [F::ZERO; N];
        c[0] = self.v[j];
        c[1] = F::from_bit(self.w[j]);
        Poly { d: 1, c }
    }
}
impl<'a, const N: usize> Core for ProverCore<'a, N> {
    type P = Poly<N>;
    fn deg(&self, p: &Poly<N>) -> usize { p.d as usize }
    fn xor(&mut self, a: &Poly<N>, b: &Poly<N>) -> Poly<N> {
        let (hi, lo) = if a.d >= b.d { (a, b) } else { (b, a) };
        let mut r = *hi;
        let s = (hi.d - lo.d) as usize;
        for k in 0..=lo.d as usize {
            r.c[k + s] += lo.c[k];
        }
        r
    }
    fn not(&mut self, a: &Poly<N>) -> Poly<N> {
        let mut r = *a;
        r.c[a.d as usize] += F::ONE;
        r
    }
    fn mul(&mut self, a: &Poly<N>, b: &Poly<N>) -> Poly<N> {
        let mut c = [F::ZERO; N];
        for i in 0..=a.d as usize {
            for j in 0..=b.d as usize {
                c[i + j] += a.c[i] * b.c[j];
            }
        }
        Poly { d: a.d + b.d, c }
    }
    fn input(&mut self, _val: bool) -> Poly<N> { self.fresh() }
    fn commit(&mut self, a: &Poly<N>) -> Poly<N> {
        let n = self.fresh();
        let z = self.xor(&n, a);
        self.assert_zero(&z);
        n
    }
    fn assert_zero(&mut self, a: &Poly<N>) {
        let s = self.dmax - a.d as usize;
        let r = self.r[self.k];
        self.k += 1;
        for m in s..self.dmax {
            self.acc[m] += r * a.c[m - s];
        }
    }
}

/// Verifier wire: (degree, value at Delta).
pub struct VerifierCore<'a> {
    pub q: &'a [F],
    pub next: usize,
    pub dmax: usize,
    pub r: &'a [F],
    pub k: usize,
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
        self.acc += self.r[self.k] * a.1 * self.delta_pow[self.dmax - a.0 as usize];
        self.k += 1;
    }
}
