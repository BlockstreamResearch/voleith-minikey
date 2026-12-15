//! The circuit as a tape: one symbolic pass of [`Relation::synthesize`] records every gate on wire indices with
//! its degrees resolved, and the prover and the verifier run the tape. The shape of the circuit depends only on
//! the relation instance and the degree budget, so tapes are cached by them.
use std::sync::{Arc, Mutex};

use crate::gf::{Wide, F};
use crate::Relation;
use voleith_gadgets::{Core, Ctx};

/// Largest supported degree budget. The defaults use 6; 10 gives smaller proofs for the hashes, and the
/// multiplications of the relation on the private key gain up to 24.
pub const DMAX: usize = 24;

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
    #[inline]
    fn next(&mut self) -> F {
        if self.at == self.buf.len() {
            self.xof.fill(&mut self.buf);
            self.at = 0;
        }
        self.at += 16;
        F(u128::from_le_bytes(self.buf[self.at - 16..self.at].try_into().unwrap()))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// `out = a ^ b`, with `da >= db`.
    Xor,
    /// `out = a ^ 1`
    Not,
    /// `out = a * b`
    Mul,
    /// `out` is the next committed bit.
    Input,
    /// `out` is the next committed bit, under the constraint `out ^ a = 0`.
    Commit,
    /// The constraint `a = 0`.
    Assert,
}

/// One gate. While recording, `a`, `b` and `out` are wire indices; on the finished tape they are slots, which
/// wires that are not live at the same time share.
#[derive(Clone, Copy)]
struct Op {
    kind: Kind,
    da: u8,
    db: u8,
    a: u32,
    b: u32,
    out: u32,
}

impl Op {
    /// The degree of the wire the gate makes, if any.
    fn out_deg(&self) -> Option<u8> {
        match self.kind {
            Kind::Xor | Kind::Not => Some(self.da),
            Kind::Mul => Some(self.da + self.db),
            Kind::Input | Kind::Commit => Some(1),
            Kind::Assert => None,
        }
    }
    fn uses_a(&self) -> bool {
        self.kind != Kind::Input
    }
    fn uses_b(&self) -> bool {
        matches!(self.kind, Kind::Xor | Kind::Mul)
    }
}

/// A wire while the circuit is built: its plain value (bit 0), degree (bits 1 to 5) and index (the rest), in
/// 32 bits because the gadgets copy wires a lot.
#[derive(Clone, Copy)]
pub(crate) struct Wire(u32);

impl Wire {
    const NONE: Wire = Wire(0);
    fn new(id: u32, d: u8, v: bool) -> Wire {
        Wire(id << 6 | (d as u32) << 1 | v as u32)
    }
    fn id(self) -> u32 {
        self.0 >> 6
    }
    fn d(self) -> u8 {
        (self.0 >> 1 & 31) as u8
    }
    fn v(self) -> bool {
        self.0 & 1 == 1
    }
}

/// The pass that records the gates, with degrees and plain values.
pub(crate) struct Builder {
    ops: Vec<Op>,
    wires: u32,
    /// The committed bits.
    w: Vec<bool>,
    n_constraints: usize,
    /// Every constraint holds.
    ok: bool,
    /// A constraint between constants fails.
    failed: bool,
}

impl Builder {
    /// Records a gate on `a` and `b` whose wire has degree `d` and value `v`.
    fn push(&mut self, kind: Kind, a: Wire, b: Wire, d: u8, v: bool) -> Wire {
        let id = self.wires;
        self.ops.push(Op { kind, da: a.d(), db: b.d(), a: a.id(), b: b.id(), out: id });
        if kind != Kind::Assert {
            assert!(id < 1 << 26, "too many wires");
            self.wires += 1;
        }
        Wire::new(id, d, v)
    }
}

impl Core for Builder {
    type P = Wire;
    fn deg(&self, p: &Wire) -> usize { p.d() as usize }
    fn xor(&mut self, &a: &Wire, &b: &Wire) -> Wire {
        let (hi, lo) = if a.d() >= b.d() { (a, b) } else { (b, a) };
        self.push(Kind::Xor, hi, lo, hi.d(), a.v() ^ b.v())
    }
    fn not(&mut self, &a: &Wire) -> Wire { self.push(Kind::Not, a, Wire::NONE, a.d(), !a.v()) }
    fn mul(&mut self, &a: &Wire, &b: &Wire) -> Wire { self.push(Kind::Mul, a, b, a.d() + b.d(), a.v() & b.v()) }
    fn input(&mut self, val: bool) -> Wire {
        self.w.push(val);
        self.push(Kind::Input, Wire::NONE, Wire::NONE, 1, val)
    }
    fn commit(&mut self, &a: &Wire) -> Wire {
        self.w.push(a.v());
        self.n_constraints += 1;
        self.push(Kind::Commit, a, Wire::NONE, 1, a.v())
    }
    fn assert_zero(&mut self, &a: &Wire) {
        self.n_constraints += 1;
        self.ok &= !a.v();
        self.push(Kind::Assert, a, Wire::NONE, 0, false);
    }
    fn fail(&mut self) {
        self.ok = false;
        self.failed = true;
    }
    // The values only choose committed bits: the gates recorded do not depend on them.
    fn val(&self, a: &Wire) -> bool { a.v() }
}

/// The pass that only evaluates: degrees and plain values.
pub(crate) struct Values {
    pub w: Vec<bool>,
    pub n_constraints: usize,
    pub ok: bool,
}

impl Core for Values {
    type P = (u8, bool);
    fn deg(&self, p: &Self::P) -> usize { p.0 as usize }
    fn xor(&mut self, a: &Self::P, b: &Self::P) -> Self::P { (a.0.max(b.0), a.1 ^ b.1) }
    fn not(&mut self, a: &Self::P) -> Self::P { (a.0, !a.1) }
    fn mul(&mut self, a: &Self::P, b: &Self::P) -> Self::P { (a.0 + b.0, a.1 & b.1) }
    fn input(&mut self, val: bool) -> Self::P {
        self.w.push(val);
        (1, val)
    }
    fn commit(&mut self, a: &Self::P) -> Self::P {
        self.w.push(a.1);
        self.n_constraints += 1;
        (1, a.1)
    }
    fn assert_zero(&mut self, a: &Self::P) {
        self.n_constraints += 1;
        self.ok &= !a.1;
    }
    fn fail(&mut self) { self.ok = false; }
    fn val(&self, a: &Self::P) -> bool { a.1 }
}

/// The committed bits of `witness`, the number of constraints and whether every constraint holds.
pub(crate) fn values<R: Relation>(rel: &R, dmax: usize, witness: Option<&R::Witness>) -> Values {
    let mut ctx = Ctx::new(Values { w: vec![], n_constraints: 0, ok: true }, dmax);
    rel.synthesize(&mut ctx, witness);
    ctx.core
}

/// A circuit ready to run: its gates on slots, in the order of the commitments and constraints.
pub struct Tape {
    ops: Vec<Op>,
    /// Wires that are live at once.
    slots: usize,
    dmax: usize,
    /// The number of committed bits.
    pub n_bits: usize,
    pub n_constraints: usize,
    /// A constraint between constants fails: no witness satisfies the circuit.
    failed: bool,
}

/// Recently used tapes, by relation type, public inputs and degree budget.
type Key = (&'static str, Vec<u8>, usize);
static CACHE: Mutex<Vec<(Key, Arc<Tape>)>> = Mutex::new(Vec::new());
const CACHED: usize = 4;

impl Tape {
    /// The tape of `rel` at the budget `dmax`, from the cache or built.
    pub fn get<R: Relation>(rel: &R, dmax: usize) -> Arc<Tape> {
        Self::get_with(rel, dmax, None).0
    }

    /// The tape of `rel`, and with a witness the committed bits and whether they satisfy every constraint. One
    /// pass gives both when the tape is not cached yet.
    pub(crate) fn get_with<R: Relation>(rel: &R, dmax: usize, witness: Option<&R::Witness>) -> (Arc<Tape>, Option<(Vec<bool>, bool)>) {
        let key = (std::any::type_name::<R>(), rel.public_inputs(), dmax);
        let hit = {
            let mut cache = CACHE.lock().unwrap();
            cache.iter().position(|(k, _)| *k == key).map(|i| {
                let e = cache.remove(i);
                cache.insert(0, e);
                cache[0].1.clone()
            })
        };
        if let Some(tape) = hit {
            return (tape, witness.map(|_| {
                let v = values(rel, dmax, witness);
                (v.w, v.ok)
            }));
        }
        let (tape, w, ok) = Tape::build(rel, dmax, witness);
        let tape = Arc::new(tape);
        let mut cache = CACHE.lock().unwrap();
        cache.insert(0, (key, tape.clone()));
        cache.truncate(CACHED);
        (tape, witness.map(|_| (w, ok)))
    }

    /// Records the circuit on `witness` and compiles it; also gives the committed bits and whether they satisfy
    /// every constraint.
    pub(crate) fn build<R: Relation>(rel: &R, dmax: usize, witness: Option<&R::Witness>) -> (Tape, Vec<bool>, bool) {
        let b = Builder { ops: vec![], wires: 0, w: vec![], n_constraints: 0, ok: true, failed: false };
        let mut ctx = Ctx::new(b, dmax);
        rel.synthesize(&mut ctx, witness);
        let ok = ctx.core.ok;
        let (tape, w) = Tape::compile(ctx.core, dmax);
        (tape, w, ok)
    }

    /// Gives every wire a slot, reusing the slots of wires that are no longer needed so that the arena stays in
    /// the cache. A gate may write over the slot of an operand that dies there.
    fn compile(b: Builder, dmax: usize) -> (Tape, Vec<bool>) {
        let mut ops = b.ops;
        let n = b.wires as usize;
        const NEVER: u32 = u32::MAX;
        let mut last = vec![NEVER; n];
        for (i, op) in ops.iter().enumerate() {
            if op.uses_a() {
                last[op.a as usize] = i as u32;
            }
            if op.uses_b() {
                last[op.b as usize] = i as u32;
            }
        }
        let mut slot = vec![0u32; n];
        let (mut free, mut slots) = (Vec::new(), 0u32);
        for (i, op) in ops.iter_mut().enumerate() {
            let (a, b) = (op.a as usize, op.b as usize);
            if op.uses_a() {
                op.a = slot[a];
                if last[a] == i as u32 {
                    free.push(op.a);
                }
            }
            if op.uses_b() {
                op.b = slot[b];
                if last[b] == i as u32 && b != a {
                    free.push(op.b);
                }
            }
            if op.out_deg().is_some() {
                let out = op.out as usize;
                slot[out] = free.pop().unwrap_or_else(|| {
                    slots += 1;
                    slots - 1
                });
                op.out = slot[out];
                if last[out] == NEVER {
                    free.push(op.out);
                }
            }
        }
        let tape = Tape { ops, slots: slots as usize, dmax, n_bits: b.w.len(), n_constraints: b.n_constraints, failed: b.failed };
        (tape, b.w)
    }

    /// The prover's side of the constraint check: every wire is a polynomial in `Delta` whose top coefficient
    /// is its value, from the committed bits `w` and their VOLE tags `v`. Returns the `dmax` coefficients of the
    /// random combination `sum r_k c_k` of the constraints, below the top one.
    pub fn prove(&self, w: &[bool], v: &[u128], r: &mut Coeffs) -> Vec<F> {
        #[cfg(target_arch = "x86_64")]
        if crate::gf::has_clmul() {
            // SAFETY: the CPU supports PCLMULQDQ (checked above).
            return unsafe { self.prove_clmul(w, v, r) };
        }
        self.prove_any(w, v, r)
    }

    /// The same, compiled with carry-less multiplication so that the field arithmetic inlines.
    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "pclmulqdq,sse2")]
    unsafe fn prove_clmul(&self, w: &[bool], v: &[u128], r: &mut Coeffs) -> Vec<F> {
        self.prove_any(w, v, r)
    }

    /// Slots of the smallest size that holds the degree budget: copying them is most of the cost.
    #[inline(always)]
    fn prove_any(&self, w: &[bool], v: &[u128], r: &mut Coeffs) -> Vec<F> {
        match self.dmax {
            ..=6 => self.prove_impl::<7>(w, v, r),
            7..=10 => self.prove_impl::<11>(w, v, r),
            11..=16 => self.prove_impl::<17>(w, v, r),
            _ => self.prove_impl::<{ DMAX + 1 }>(w, v, r),
        }
    }

    /// Each wire takes a slot of `S` coefficients, aligned at the top: coefficient `i` of a wire of degree `d`
    /// sits at `S - 1 - d + i`, and the slot is zero below it. Raising the degree, as XOR does to the operand of
    /// lower degree, then moves nothing, so XOR, NOT and the constraints work on whole slots without branches.
    /// Position `p` of a constraint goes to coefficient `p - (S - 1 - dmax)` of the sum.
    #[inline(always)]
    fn prove_impl<const S: usize>(&self, w: &[bool], v: &[u128], r: &mut Coeffs) -> Vec<F> {
        let mut x = vec![[0u128; S]; self.slots];
        // Unreduced, so that every coefficient reduces once.
        let mut acc = [Wide::ZERO; S];
        let mut j = 0;
        for op in &self.ops {
            let (a, b, o, da, db) = (op.a as usize, op.b as usize, op.out as usize, op.da as usize, op.db as usize);
            match op.kind {
                Kind::Xor => x[o] = std::array::from_fn(|p| x[a][p] ^ x[b][p]),
                Kind::Not => {
                    x[o] = x[a];
                    x[o][S - 1] ^= 1;
                }
                Kind::Mul => {
                    let (xa, xb) = (&x[a], &x[b]);
                    // The common degrees with constant loop bounds.
                    x[o] = match (da, db) {
                        (1, 1) => mul_slots(xa, xb, 1, 1),
                        (1, 2) => mul_slots(xa, xb, 1, 2),
                        (2, 1) => mul_slots(xa, xb, 2, 1),
                        (2, 2) => mul_slots(xa, xb, 2, 2),
                        (2, 3) => mul_slots(xa, xb, 2, 3),
                        (2, 4) => mul_slots(xa, xb, 2, 4),
                        _ => mul_slots(xa, xb, da, db),
                    };
                }
                Kind::Input | Kind::Commit => {
                    if op.kind == Kind::Commit {
                        // The constraint `out ^ a`: `a`, plus the tag of `out` just below the top.
                        let r = r.next();
                        for p in S - 1 - da..S - 1 {
                            acc[p] += Wide::mul(r, F(x[a][p]));
                        }
                        acc[S - 2] += Wide::mul(r, F(v[j]));
                    }
                    x[o] = [0; S];
                    x[o][S - 2] = v[j];
                    x[o][S - 1] = w[j] as u128;
                    j += 1;
                }
                Kind::Assert => {
                    let r = r.next();
                    for p in S - 1 - da..S - 1 {
                        acc[p] += Wide::mul(r, F(x[a][p]));
                    }
                }
            }
        }
        acc[S - 1 - self.dmax..S - 1].iter().map(|c| c.reduce()).collect()
    }

    /// The verifier's side: every wire is its value at `Delta`, from the VOLE keys `q` of the committed bits and
    /// the witness correction `d`. Returns `sum r_k c_k(Delta) Delta^(dmax - deg c_k)`, or `None` if a constraint
    /// between constants fails.
    pub fn verify(&self, q: &[u128], d: &[u64], delta_pow: &[F; DMAX + 1], r: &mut Coeffs) -> Option<F> {
        if self.failed {
            return None;
        }
        #[cfg(target_arch = "x86_64")]
        if crate::gf::has_clmul() {
            // SAFETY: the CPU supports PCLMULQDQ (checked above).
            return Some(unsafe { self.verify_clmul(q, d, delta_pow, r) });
        }
        Some(self.verify_impl(q, d, delta_pow, r))
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "pclmulqdq,sse2")]
    unsafe fn verify_clmul(&self, q: &[u128], d: &[u64], dp: &[F; DMAX + 1], r: &mut Coeffs) -> F {
        self.verify_impl(q, d, dp, r)
    }

    #[inline(always)]
    fn verify_impl(&self, q: &[u128], d: &[u64], dp: &[F; DMAX + 1], r: &mut Coeffs) -> F {
        let mut x = vec![F::ZERO; self.slots];
        // The constraints of each degree, unreduced; each sum is then lifted to degree `dmax` at once.
        let mut acc = [Wide::ZERO; DMAX + 1];
        let input = |j: usize| if (d[j / 64] >> (j % 64)) & 1 == 1 { F(q[j]) + dp[1] } else { F(q[j]) };
        let mut j = 0;
        for op in &self.ops {
            let (a, b, o, da, db) = (op.a as usize, op.b as usize, op.out as usize, op.da as usize, op.db as usize);
            match op.kind {
                Kind::Xor => x[o] = if da == db { x[a] + x[b] } else { x[a] + x[b] * dp[da - db] },
                Kind::Not => x[o] = x[a] + dp[da],
                Kind::Mul => x[o] = x[a] * x[b],
                Kind::Input => {
                    x[o] = input(j);
                    j += 1;
                }
                Kind::Commit => {
                    let n = input(j);
                    j += 1;
                    let z = if da == 1 { n + x[a] } else { n * dp[da - 1] + x[a] };
                    acc[da] += Wide::mul(r.next(), z);
                    x[o] = n;
                }
                Kind::Assert => acc[da] += Wide::mul(r.next(), x[a]),
            }
        }
        (1..=self.dmax).fold(F::ZERO, |s, k| s + acc[k].reduce() * dp[self.dmax - k])
    }
}

/// The product of wires of degrees `da` and `db` in top-aligned slots (see [`Tape::prove`]).
#[inline(always)]
fn mul_slots<const S: usize>(xa: &[u128; S], xb: &[u128; S], da: usize, db: usize) -> [u128; S] {
    let (pa, pb, po) = (S - 1 - da, S - 1 - db, S - 1 - da - db);
    let mut c = [Wide::ZERO; S];
    for i in 0..da {
        for k in 0..db {
            c[i + k] += Wide::mul(F(xa[pa + i]), F(xb[pb + k]));
        }
    }
    let mut y = [0u128; S];
    for t in 0..da + db {
        y[po + t] = c[t].reduce().0;
    }
    // The top coefficients are the wires' values, which are bits: each adds the other wire, which sits where
    // its product with that bit goes.
    let (ma, mb) = (xa[S - 1].wrapping_neg(), xb[S - 1].wrapping_neg());
    for k in pb..S - 1 {
        y[k] ^= xb[k] & ma;
    }
    for i in pa..S - 1 {
        y[i] ^= xa[i] & mb;
    }
    y[S - 1] = xa[S - 1] & xb[S - 1];
    y
}
