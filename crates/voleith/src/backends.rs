//! The three backends of the circuit: witness extraction, prover and verifier.
use voleith_gadgets::Core;
use crate::gf::F;

/// Largest supported degree budget. The defaults use 6; 10 gives smaller proofs for the hashes, and the
/// multiplications of the relation on the private key gain up to 24.
pub const DMAX: usize = 24;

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
    fn fail(&mut self) { self.ok = false; }
    fn val(&self, a: &Self::P) -> bool { a.1 }
}

/// Prover wire: a polynomial in the formal variable X (= Delta), homogeneous of degree `d`.
/// Its top coefficient is the wire's value; the verifier sees it evaluated at Delta.
/// `N` is one more than the largest degree, kept small so wires stay cheap to copy.
#[derive(Clone, Copy)]
pub struct Poly<const N: usize> {
    pub d: u8,
    pub c: [F; N],
}

/// One random coefficient per constraint, read from the transcript's output as the constraints come.
pub struct Coeffs {
    xof: blake3::OutputReader,
    buf: [u8; 1024],
    at: usize,
}
impl Coeffs {
    pub fn new(xof: blake3::OutputReader) -> Self {
        Coeffs { xof, buf: [0; 1024], at: 1024 }
    }
    fn next(&mut self) -> F {
        if self.at == self.buf.len() {
            self.xof.fill(&mut self.buf);
            self.at = 0;
        }
        self.at += 16;
        F(u128::from_le_bytes(self.buf[self.at - 16..self.at].try_into().unwrap()))
    }
}

pub struct ProverCore<'a, const N: usize> {
    pub w: &'a [bool],
    /// The VOLE tags of the committed bits.
    pub v: &'a [u128],
    pub next: usize,
    pub dmax: usize,
    /// The constraints are combined as sum r_k * c_k.
    pub r: Coeffs,
    /// QuickSilver coefficients 0 to `dmax - 1`.
    pub acc: [F; N],
}
impl<'a, const N: usize> ProverCore<'a, N> {
    fn fresh(&mut self) -> Poly<N> {
        let j = self.next;
        self.next += 1;
        let mut c = [F::ZERO; N];
        c[0] = F(self.v[j]);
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
        let (da, db) = (a.d as usize, b.d as usize);
        let mut c = [F::ZERO; N];
        for i in 0..da {
            for j in 0..db {
                c[i + j] += a.c[i] * b.c[j];
            }
        }
        // The top coefficients are the wires' values, which are bits.
        if a.c[da] != F::ZERO {
            for j in 0..=db {
                c[da + j] += b.c[j];
            }
        }
        if b.c[db] != F::ZERO {
            for i in 0..da {
                c[i + db] += a.c[i];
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
        let r = self.r.next();
        for m in s..self.dmax {
            self.acc[m] += r * a.c[m - s];
        }
    }
    // The verifier sees the same constants and rejects.
    fn fail(&mut self) {}
    // The top coefficient is the wire's value.
    fn val(&self, a: &Poly<N>) -> bool { a.c[a.d as usize] != F::ZERO }
}

/// Verifier wire: (degree, value at Delta).
pub struct VerifierCore<'a> {
    /// The VOLE keys of the committed bits, before the witness correction `d`.
    pub q: &'a [u128],
    pub d: &'a [u64],
    pub next: usize,
    pub dmax: usize,
    pub r: Coeffs,
    pub delta_pow: [F; DMAX + 1],
    pub acc: F,
    /// A constraint between constants failed.
    pub failed: bool,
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
        let q = F(self.q[j]);
        (1, if (self.d[j / 64] >> (j % 64)) & 1 == 1 { q + self.delta_pow[1] } else { q })
    }
    fn commit(&mut self, a: &Self::P) -> Self::P {
        let n = self.input(false);
        let z = self.xor(&n, a);
        self.assert_zero(&z);
        n
    }
    fn assert_zero(&mut self, a: &Self::P) {
        self.acc += self.r.next() * a.1 * self.delta_pow[self.dmax - a.0 as usize];
    }
    fn fail(&mut self) { self.failed = true; }
    fn val(&self, _: &Self::P) -> bool { false }
}
