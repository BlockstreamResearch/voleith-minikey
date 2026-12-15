//! FAEST v3's CRT tables for multiplying a mask `u` in GF(2^128) by `Delta`.
//!
//! Vector `i` of the commitment works modulo its own irreducible `M_i` of degree `d_i`, and
//! `Delta` is the CRT lift of the residues `Delta'` that the vectors hold. The product
//! `u * Delta` (as binary polynomials, `2*128 - w_grind - 1` coefficients) is fixed by its residues
//! modulo the tree moduli, which the vectors give for free, and modulo a few more places,
//! which cost AND gates `f_e(u) * g_e(Delta')`:
//!
//! `u * Delta = W_tree * res(u, Delta') + W_gate * (F u & G Delta')`.
//!
//! The extra places are the spec's portfolio for lambda = 128 (312 gates). The recombination
//! matrices are found by solving the identity above, so no interpolation code is needed.
use crate::gf::F;
use std::collections::HashMap;
use std::sync::{Arc, Mutex};

const LAMBDA: usize = 128;

/// A bilinear form (row a: the Delta' bits that meet u bit a), the unknowns it combines, its pivot.
type Row = (Box<[u128; LAMBDA]>, Vec<u64>, (usize, usize));

pub struct Crt {
    /// Number of `Delta'` bits, `128 - w_grind`.
    pub n_delta: usize,
    /// Degree of each tree modulus; `Delta'` holds the residue bits of vector 0, then 1, ...
    pub degs: Vec<usize>,
    moduli: Vec<u64>,
    /// The product of the tree moduli, of degree `n_delta`.
    mtree: u128,
    /// Column `j`: the lift of `Delta'` bit `j`.
    wcrt: Vec<u128>,
    /// The lift of each byte value at each byte position of `Delta'`.
    lift_tab: Vec<[u128; 256]>,
    /// Gate `e` multiplies `<f[e], u>` by `<g[e], Delta'>`.
    f: Vec<u128>,
    g: Vec<u128>,
    /// Row `r`: output bit `r` as a sum of tree residue bits and of gate outputs.
    w_tree: Vec<u128>,
    w_gate: Vec<Vec<u64>>,
}

impl Crt {
    /// The tables for `tau` vectors and `w_grind` grinding bits, built once and cached.
    /// `None` when there are not enough irreducibles of the vector degrees (e.g. `tau = 22`).
    pub fn get(tau: usize, w_grind: usize) -> Option<Arc<Crt>> {
        type Cache = HashMap<(usize, usize), Option<Arc<Crt>>>;
        static CACHE: Mutex<Option<Cache>> = Mutex::new(None);
        let mut c = CACHE.lock().unwrap_or_else(|e| e.into_inner());
        c.get_or_insert_with(HashMap::new)
            .entry((tau, w_grind))
            .or_insert_with(|| Crt::new(tau, w_grind).map(Arc::new))
            .clone()
    }

    pub fn new(tau: usize, w_grind: usize) -> Option<Crt> {
        // M_tree, of degree n_delta, must fit in a u128 with room for one shift.
        if !(2..LAMBDA).contains(&w_grind) {
            return None;
        }
        let n_delta = LAMBDA - w_grind;
        let (k, tau1) = (n_delta / tau + 1, n_delta % tau);
        let degs: Vec<usize> = (0..tau).map(|i| if i < tau1 { k } else { k - 1 }).collect();

        // Tree moduli: the smallest distinct irreducibles of each degree.
        let mut taken: Vec<u64> = Vec::new();
        for &d in &degs {
            taken.push(next_irreducible(d, &taken)?);
        }
        let moduli = taken;
        assert!(degs.iter().all(|&d| d <= 63));

        // CRT lift: column (i, b) is E_i * x^b mod M_tree, where E_i is 1 mod M_i and 0 mod the others.
        let mtree = moduli.iter().fold(1u128, |acc, &m| clmul(acc, m as u128));
        let mut wcrt = Vec::with_capacity(n_delta);
        for (i, &m) in moduli.iter().enumerate() {
            let qi = pdiv(mtree, m as u128);
            let inv = inv_mod(pmod(qi, m as u128) as u64, m);
            let ei = pmod(clmul(qi, inv as u128), mtree);
            for b in 0..degs[i] {
                wcrt.push(mulmod(ei, 1 << b, mtree));
            }
        }

        // Extra places and their gates, with forms over the bits of u and of the lifted Delta.
        let mut gates: Vec<(u128, u128)> = Vec::new();
        for place in portfolio(&moduli)? {
            let (ru, rd) = (place.residue(LAMBDA), place.residue(n_delta));
            for (a, b) in place.algorithm() {
                gates.push((compose(a, &ru), compose(b, &rd)));
            }
        }
        // Right forms over Delta' instead of the lifted Delta.
        let f: Vec<u128> = gates.iter().map(|g| g.0).collect();
        let g: Vec<u128> = gates
            .iter()
            .map(|&(_, gh)| (0..n_delta).fold(0, |acc, j| acc | (((gh & wcrt[j]).count_ones() as u128 & 1) << j)))
            .collect();

        let lift_tab = wcrt
            .chunks(8)
            .map(|cols| {
                let mut t = [0u128; 256];
                for (x, e) in t.iter_mut().enumerate() {
                    *e = cols.iter().enumerate().filter(|(b, _)| (x >> b) & 1 == 1).fold(0, |a, (_, c)| a ^ c);
                }
                t
            })
            .collect();
        let mut crt = Crt { n_delta, degs, moduli, mtree, wcrt, lift_tab, f, g, w_tree: vec![], w_gate: vec![] };
        crt.solve();
        Some(crt)
    }

    pub fn nmult(&self) -> usize {
        self.f.len()
    }

    /// `Delta` from its residue bits `Delta'`.
    pub fn lift(&self, dp: u128) -> u128 {
        self.lift_tab.iter().enumerate().fold(0, |r, (i, t)| r ^ t[(dp >> (8 * i)) as usize & 0xff])
    }

    /// Rows per mask block: the largest vector degree.
    pub fn d0(&self) -> usize {
        self.degs[0]
    }

    /// The mask with residues `ulow` (packed like `Delta'`) and top bits `uhi`:
    /// `lift(ulow) + M_tree * uhi`, uniform when both are.
    pub fn mask(&self, ulow: u128, uhi: u128) -> u128 {
        self.lift(ulow) ^ clmul(self.mtree, uhi)
    }

    /// Shares of the tree products of one mask block, from its rows: for each vector,
    /// `sum_t x^t row[t] mod M_i` over that vector's bits of the rows (one bit per `Delta'` bit).
    pub fn tree_shares(&self, rows: &[u128]) -> u128 {
        let (mut out, mut s) = (0u128, 0);
        for (&m, &d) in self.moduli.iter().zip(&self.degs) {
            let acc = (0..d).fold(0u128, |a, t| a ^ (((rows[t] >> s) & ((1 << d) - 1)) << t));
            out |= pmod(acc, m as u128) << s;
            s += d;
        }
        out
    }

    /// Free-XOR labels of the gates: for gate `e`, the sum of the label columns `cols` (one per `Delta'` bit) that
    /// its right form selects. The sums of each byte's worth of columns are tabulated first.
    pub fn labels(&self, cols: &[u128]) -> Vec<u128> {
        let tabs: Vec<[u128; 256]> = cols
            .chunks(8)
            .map(|c| {
                let mut t = [0u128; 256];
                for x in 1..1 << c.len() {
                    t[x] = t[x & (x - 1)] ^ c[x.trailing_zeros() as usize];
                }
                t
            })
            .collect();
        self.g.iter().map(|&g| tabs.iter().enumerate().fold(0, |a, (i, t)| a ^ t[(g >> (8 * i)) as usize & 0xff])).collect()
    }

    /// `f_e(u)`, the left input of gate `e`.
    pub fn left(&self, e: usize, u: u128) -> bool {
        (self.f[e] & u).count_ones() & 1 == 1
    }

    /// `g_e(Delta')`, the right input of gate `e`.
    pub fn right(&self, e: usize, dp: u128) -> bool {
        (self.g[e] & dp).count_ones() & 1 == 1
    }

    /// Products of the residues of `u` and `Delta'` modulo every tree modulus (for the tests).
    #[cfg(test)]
    fn res(&self, u: u128, dp: u128) -> u128 {
        let (mut out, mut s) = (0u128, 0);
        for (&m, &d) in self.moduli.iter().zip(&self.degs) {
            let a = pmod(u, m as u128);
            let b = (dp >> s) & ((1 << d) - 1);
            out |= pmod(clmul(a, b), m as u128) << s;
            s += d;
        }
        out
    }

    /// The gate outputs `f_e(u) & g_e(Delta')`, packed in words (for the tests).
    #[cfg(test)]
    fn gates(&self, u: u128, dp: u128) -> Vec<u64> {
        let mut out = vec![0u64; self.nmult().div_ceil(64)];
        for e in 0..self.nmult() {
            let bit = (self.f[e] & u).count_ones() & (self.g[e] & dp).count_ones() & 1;
            out[e / 64] |= (bit as u64) << (e % 64);
        }
        out
    }

    /// Recombines tree residue bits and gate outputs into a field element.
    pub fn combine(&self, tree: u128, gates: &[u64]) -> u128 {
        let mut r = 0u128;
        for (i, (wt, wg)) in self.w_tree.iter().zip(&self.w_gate).enumerate() {
            let mut p = (wt & tree).count_ones();
            for (a, b) in wg.iter().zip(gates) {
                p += (a & b).count_ones();
            }
            r |= ((p & 1) as u128) << i;
        }
        r
    }

    /// Finds W_tree and W_gate by Gaussian elimination over bilinear forms in (u, Delta').
    fn solve(&mut self) {
        let n = self.n_delta;
        let nunk = n + self.nmult();
        let words = nunk.div_ceil(64);
        let mut basis: Vec<Row> = Vec::new();

        let reduce = |basis: &Vec<Row>, v: &mut [u128; LAMBDA], c: &mut [u64]| {
            for (bv, bc, (a, j)) in basis {
                if (v[*a] >> j) & 1 == 1 {
                    for (x, y) in v.iter_mut().zip(bv.iter()) {
                        *x ^= y;
                    }
                    for (x, y) in c.iter_mut().zip(bc) {
                        *x ^= y;
                    }
                }
            }
        };

        for idx in 0..nunk {
            let mut v = Box::new([0u128; LAMBDA]);
            if idx < n {
                // Tree residue bit `c` of vector `i`.
                let (mut i, mut c, mut s) = (0, idx, 0);
                while c >= self.degs[i] {
                    c -= self.degs[i];
                    s += self.degs[i];
                    i += 1;
                }
                let m = self.moduli[i] as u128;
                for (a, row) in v.iter_mut().enumerate() {
                    let ra = pmod(1u128 << a, m);
                    for b in 0..self.degs[i] {
                        *row |= ((pmod(clmul(ra, 1 << b), m) >> c) & 1) << (s + b);
                    }
                }
            } else {
                let e = idx - n;
                for (a, row) in v.iter_mut().enumerate() {
                    if (self.f[e] >> a) & 1 == 1 {
                        *row = self.g[e];
                    }
                }
            }
            let mut c = vec![0u64; words];
            c[idx / 64] |= 1 << (idx % 64);
            reduce(&basis, &mut v, &mut c);
            if let Some(a) = v.iter().position(|&x| x != 0) {
                let j = v[a].trailing_zeros() as usize;
                basis.push((v, c, (a, j)));
            }
        }

        for r in 0..LAMBDA {
            // Bit r of x^a * lift(Delta').
            let mut v = Box::new([0u128; LAMBDA]);
            for (a, row) in v.iter_mut().enumerate() {
                for (j, &col) in self.wcrt.iter().enumerate() {
                    *row |= (((F(1 << a) * F(col)).0 >> r) & 1) << j;
                }
            }
            let mut c = vec![0u64; words];
            reduce(&basis, &mut v, &mut c);
            assert!(v.iter().all(|&x| x == 0), "CRT places do not determine the product");
            let mut wt = 0u128;
            for j in 0..n {
                wt |= (((c[j / 64] >> (j % 64)) & 1) as u128) << j;
            }
            let mut wg = vec![0u64; self.nmult().div_ceil(64)];
            for e in 0..self.nmult() {
                let j = n + e;
                wg[e / 64] |= ((c[j / 64] >> (j % 64)) & 1) << (e % 64);
            }
            self.w_tree.push(wt);
            self.w_gate.push(wg);
        }
    }
}

// ---- Places ----

enum Place {
    /// The top `m` coefficients of the product.
    Inf(usize),
    /// Modulo x^e.
    X(usize),
    /// Modulo (x + 1)^e.
    X1(usize),
    /// Modulo `q`, with a full product of the residues.
    Full(u64),
    /// Modulo an irreducible of degree 6 or 8, multiplied over GF(4).
    Tower(u64),
}

/// The spec's places for lambda = 128: degrees sum to 127, 312 gates. `None` if the tree
/// moduli leave too few irreducibles.
fn portfolio(tree: &[u64]) -> Option<Vec<Place>> {
    let mut p = vec![Place::Inf(3), Place::X(5), Place::X1(5), Place::Full(0b10101)];
    let mut used = tree.to_vec();
    for (d, n) in [(3, 2), (4, 3), (5, 6), (6, 9), (8, 1)] {
        for _ in 0..n {
            let q = next_irreducible(d, &used)?;
            used.push(q);
            p.push(if d >= 6 { Place::Tower(q) } else { Place::Full(q) });
        }
    }
    Some(p)
}

impl Place {
    /// Linear forms giving the residue coordinates of an input of `w` coefficients.
    fn residue(&self, w: usize) -> Vec<u128> {
        match *self {
            Place::Inf(m) => (0..m).map(|c| 1u128 << (w - 1 - c)).collect(),
            Place::X(e) => (0..e).map(|c| 1u128 << c).collect(),
            // Coefficient of y^c in u(y + 1): binomial(i, c) is odd iff c is a submask of i.
            Place::X1(e) => (0..e).map(|c| (0..w).filter(|&i| i & c == c).fold(0, |a, i| a | 1u128 << i)).collect(),
            Place::Full(q) | Place::Tower(q) => {
                let d = deg(q as u128);
                (0..d).map(|c| (0..w).fold(0, |a, i| a | ((pmod(1u128 << i, q as u128) >> c) & 1) << i)).collect()
            }
        }
    }

    /// Pairs of forms over the residue coordinates.
    fn algorithm(&self) -> Vec<(u32, u32)> {
        match *self {
            Place::Inf(m) | Place::X(m) | Place::X1(m) => short(m),
            Place::Full(q) => full(deg(q as u128)),
            Place::Tower(q) => tower(q),
        }
    }
}

fn compose(a: u32, forms: &[u128]) -> u128 {
    forms.iter().enumerate().filter(|(c, _)| (a >> c) & 1 == 1).fold(0, |acc, (_, f)| acc ^ f)
}

/// Full product of two `n`-coefficient polynomials.
fn full(n: usize) -> Vec<(u32, u32)> {
    let same = |s: &[u32]| s.iter().map(|&a| (a, a)).collect();
    match n {
        1 => vec![(1, 1)],
        2 => same(&[0b01, 0b10, 0b11]),
        3 => same(&[0b001, 0b010, 0b100, 0b011, 0b101, 0b110]),
        // Karatsuba on two blocks of two.
        4 => {
            let k = full(2);
            let mut out = vec![];
            for &(s, _) in &k {
                for &(b, _) in &k {
                    let t = tensor(s, b, 2);
                    out.push((t, t));
                }
            }
            out
        }
        // Montgomery's 13-term formula.
        5 => {
            let sets = ["01234", "0234", "0124", "0134", "023", "124", "34", "01", "04", "4", "3", "1", "0"];
            same(&sets.map(|s| s.bytes().fold(0u32, |a, c| a | 1 << (c - b'0'))))
        }
        _ => unreachable!(),
    }
}

fn tensor(s: u32, b: u32, width: usize) -> u32 {
    let mut t = 0;
    for i in 0..32 {
        if (s >> i) & 1 == 1 {
            t |= b << (i * width);
        }
    }
    t
}

/// Product modulo x^n: A0 B0 + x^m (A0 B1 + A1 B0), keeping the cheapest split.
fn short(n: usize) -> Vec<(u32, u32)> {
    if n <= 2 {
        return full(n);
    }
    let mut best: Option<Vec<(u32, u32)>> = (n <= 5).then(|| full(n));
    for m in n.div_ceil(2)..n {
        if m > 5 {
            continue;
        }
        let low = (1u32 << (n - m)) - 1;
        let mut g = full(m);
        for (a, b) in short(n - m) {
            g.push((a & low, b << m));
            g.push((a << m, b & low));
        }
        if best.as_ref().is_none_or(|x| g.len() < x.len()) {
            best = Some(g);
        }
    }
    best.unwrap()
}

/// Multiplication modulo an irreducible `q` of degree 2m (m = 3 or 4) over GF(4): evaluate at
/// 0, 1, w, w^2 and infinity, plus modulo Y^2 + Y + w when m = 4; each GF(4) product costs 3 gates.
fn tower(q: u64) -> Vec<(u32, u32)> {
    let d = deg(q as u128);
    let m = d / 2;
    let qq = q as u128;
    // w in GF(2)[x]/q with w^2 + w + 1 = 0.
    let w = (2..1u128 << d).find(|&z| pmod(clmul(z, z), qq) ^ z ^ 1 == 0).unwrap();
    // Basis w^a x^b (a = 0, 1) and the inverse of its coordinate matrix.
    let mut cols = vec![0u128; d];
    for b in 0..m {
        cols[2 * b] = pmod(1 << b, qq);
        cols[2 * b + 1] = pmod(clmul(w, 1 << b), qq);
    }
    let inv = invert(&cols, d);
    // GF(4) coefficient b of the input, as two forms (constant, w) over the residue coordinates.
    let coef: Vec<(u32, u32)> = (0..m).map(|b| (inv[2 * b], inv[2 * b + 1])).collect();

    // GF(4)-linear forms: (lo, hi) means lo + hi w.
    let mulw = |(lo, hi): (u32, u32)| (hi, lo ^ hi);
    let scale = |x: (u32, u32), p: usize| (0..p % 3).fold(x, |acc, _| mulw(acc));
    let add = |a: (u32, u32), b: (u32, u32)| (a.0 ^ b.0, a.1 ^ b.1);
    let mut evals: Vec<(u32, u32)> = vec![coef[0], coef.iter().fold((0, 0), |a, &c| add(a, c))];
    for p in [1, 2] {
        // A(w^p) = sum_b c_b w^(p b).
        evals.push(coef.iter().enumerate().fold((0, 0), |a, (b, &c)| add(a, scale(c, p * b))));
    }
    evals.push(coef[m - 1]);
    let mut pairs: Vec<((u32, u32), (u32, u32))> = evals.iter().map(|&e| (e, e)).collect();
    if m == 4 {
        // Y^b mod Y^2 + Y + w is 1, Y, w + Y, w + w^2 Y: powers of w per coefficient, if any.
        let red = [(Some(0), None), (None, Some(0)), (Some(1), Some(0)), (Some(1), Some(2))];
        let (mut r0, mut r1) = ((0, 0), (0, 0));
        for (&c, &(k0, k1)) in coef.iter().zip(&red) {
            if let Some(p) = k0 {
                r0 = add(r0, scale(c, p));
            }
            if let Some(p) = k1 {
                r1 = add(r1, scale(c, p));
            }
        }
        pairs.extend([(r0, r0), (r1, r1), (add(r0, r1), add(r0, r1))]);
    }
    // Each GF(4) product: lo*lo, hi*hi, (lo + hi)(lo + hi).
    let mut out = vec![];
    for (a, b) in pairs {
        out.push((a.0, b.0));
        out.push((a.1, b.1));
        out.push((a.0 ^ a.1, b.0 ^ b.1));
    }
    out
}

/// Rows of the inverse of the matrix with columns `cols` (n x n over GF(2)).
fn invert(cols: &[u128], n: usize) -> Vec<u32> {
    // Row r of the matrix: bit c = bit r of column c. Augment with the identity.
    let mut rows: Vec<(u32, u32)> = (0..n)
        .map(|r| ((0..n).fold(0u32, |a, c| a | ((((cols[c] >> r) & 1) as u32) << c)), 1u32 << r))
        .collect();
    for c in 0..n {
        let p = (c..n).find(|&r| (rows[r].0 >> c) & 1 == 1).unwrap();
        rows.swap(c, p);
        for r in 0..n {
            if r != c && (rows[r].0 >> c) & 1 == 1 {
                rows[r] = (rows[r].0 ^ rows[c].0, rows[r].1 ^ rows[c].1);
            }
        }
    }
    rows.into_iter().map(|r| r.1).collect()
}

// ---- Binary polynomials, bit i = coefficient of x^i ----

fn deg(p: u128) -> usize {
    127 - p.leading_zeros() as usize
}

fn clmul(a: u128, b: u128) -> u128 {
    let mut r = 0;
    for i in 0..128 {
        if (b >> i) & 1 == 1 {
            r ^= a << i;
        }
    }
    r
}

fn pmod(mut a: u128, m: u128) -> u128 {
    let dm = deg(m);
    while a != 0 && deg(a) >= dm {
        a ^= m << (deg(a) - dm);
    }
    a
}

fn pdiv(mut a: u128, m: u128) -> u128 {
    let dm = deg(m);
    let mut q = 0;
    while a != 0 && deg(a) >= dm {
        let s = deg(a) - dm;
        q |= 1 << s;
        a ^= m << s;
    }
    q
}

/// `a * b mod m` for `deg m < 127`.
fn mulmod(a: u128, b: u128, m: u128) -> u128 {
    let (mut r, mut a) = (0, pmod(a, m));
    for i in 0..128 {
        if (b >> i) & 1 == 1 {
            r ^= a;
        }
        a = pmod(a << 1, m);
    }
    r
}

/// Inverse in GF(2)[x]/m for irreducible m: a^(2^d - 2).
fn inv_mod(a: u64, m: u64) -> u64 {
    let d = deg(m as u128);
    let (mut r, mut base) = (1u128, a as u128);
    for i in 0..d {
        if i > 0 {
            r = mulmod(r, base, m as u128);
        }
        base = mulmod(base, base, m as u128);
    }
    r as u64
}

fn irreducible(p: u64) -> bool {
    let d = deg(p as u128);
    (2u64..1 << (d / 2 + 1)).all(|q| deg(q as u128) > d / 2 || pmod(p as u128, q as u128) != 0)
}

/// The smallest irreducible of degree `d` not in `taken`.
fn next_irreducible(d: usize, taken: &[u64]) -> Option<u64> {
    (1u64 << d..1 << (d + 1)).find(|&p| irreducible(p) && !taken.contains(&p))
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::RngExt;

    fn check(tau: usize, w_grind: usize) {
        let c = Crt::new(tau, w_grind).unwrap();
        assert_eq!(c.nmult(), 312, "tau = {tau}");
        // The lift has the prescribed residues.
        let mut s = 0;
        for (&m, &d) in c.moduli.iter().zip(&c.degs) {
            for (j, &col) in c.wcrt.iter().enumerate() {
                let want = if j >= s && j < s + d { 1u128 << (j - s) } else { 0 };
                assert_eq!(pmod(col, m as u128), want);
            }
            s += d;
        }
        // The identity on every basis pair (both sides are bilinear) and on random pairs.
        let id = |u: u128, dp: u128| {
            assert_eq!((F(u) * F(c.lift(dp))).0, c.combine(c.res(u, dp), &c.gates(u, dp)), "tau = {tau}");
        };
        for i in 0..128 {
            for j in 0..c.n_delta {
                id(1 << i, 1 << j);
            }
        }
        let mut rng = rand::rng();
        for _ in 0..100 {
            id(rng.random(), rng.random::<u128>() & ((1 << c.n_delta) - 1));
        }
    }

    #[test]
    fn gate_counts() {
        assert_eq!(full(4).len(), 9);
        assert_eq!(full(5).len(), 13);
        assert_eq!(short(3).len(), 5);
        assert_eq!(short(5).len(), 11);
    }

    /// The tables of every tuned setting that uses CRT, at its own grinding.
    #[test]
    fn crt_tables_multiply() {
        for p in crate::Params::TAUS.iter().filter_map(|&t| crate::Params::with_tau(t)).filter(|p| p.crt) {
            check(p.tau, p.w_grind);
        }
    }

    #[test]
    fn tau_22_has_no_tree_moduli() {
        assert!(Crt::new(22, 8).is_none());
    }
}
