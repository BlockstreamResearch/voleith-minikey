//! The circuit as a tape: one symbolic pass of [`Relation::synthesize`] records every gate on wire indices with
//! its degrees resolved, and the prover and the verifier run the tape. The shape of the circuit depends only on
//! the relation instance and the degree budget, so tapes are cached by them.
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::sync::{Arc, Mutex, OnceLock};

use rayon::prelude::*;

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
use crate::gf::Pmull;
#[cfg(target_arch = "x86_64")]
use crate::gf::Pclmul;
#[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
use crate::gf::Soft;
use crate::gf::{Clmul, Wide, F};
use crate::Relation;
use voleith_gadgets::{Core, Ctx};

/// Largest supported degree budget. The defaults use 6; 10 gives smaller proofs for the hashes, and the
/// multiplications of the relation on the private key gain up to 24.
pub const DMAX: usize = 24;

/// One random coefficient per constraint, from the transcript's output.
pub fn coeffs(mut xof: blake3::OutputReader, n: usize) -> Vec<F> {
    let mut buf = vec![0u8; 16 * n];
    xof.fill(&mut buf);
    buf.chunks_exact(16).map(|c| F(u128::from_le_bytes(c.try_into().unwrap()))).collect()
}

/// What a gate does. The passes scale their wires so that XOR and AND need no degrees (see [`Tape::prove`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// `out = a ^ b`; NOT is the XOR with [`ONE`].
    Xor,
    /// `out = a ^ b ^ c`: two XORs, the first one read by the second only (see [`fuse`]).
    Xor3,
    /// `out = (a ^ b) * (c ^ d)`: an AND, whose operands may be XORs that nothing else reads (see [`fuse`]).
    Mul,
    /// `out` is a committed bit.
    Input,
    /// `out` is a committed bit, under the constraint `out ^ a = 0`.
    Commit,
    /// The constraint `a = 0`.
    Assert,
}

/// The wires of the constants 1 and 0, which also keep their slots on the tape; gates make the others.
const ONE: u32 = 0;
const ZERO: u32 = 1;

/// One gate as recorded, on wire indices: the wires it reads (see [`Gate::reads`]), and in the other entries of
/// `ins` the indices of the committed bit and coefficient, as on the tape (see [`Op`]).
#[derive(Clone, Copy)]
struct Gate {
    kind: Kind,
    ins: [u32; 4],
    out: u32,
}

impl Gate {
    /// The wires the gate reads.
    fn reads(&self) -> &[u32] {
        let n = match self.kind {
            Kind::Mul => 4,
            Kind::Xor3 => 3,
            Kind::Xor => 2,
            Kind::Commit | Kind::Assert => 1,
            Kind::Input => 0,
        };
        &self.ins[..n]
    }
}

/// One gate on the tape: its operands and its wire are slots, which wires that are not live at the same time
/// share. Its kind is that of its run. Gates may run in any order their operands allow, since each input and
/// constraint knows its committed bit and coefficient: an input has its bit in `ins[0]`, a commitment its
/// operand, coefficient and bit in `ins[0..3]`, a constraint its operand and coefficient in `ins[0..2]`.
#[derive(Clone, Copy)]
struct Op {
    ins: [u32; 4],
    out: u32,
}

/// A wire while the circuit is built: its plain value (bit 0), degree (bits 1 to 5) and index (the rest), in
/// 32 bits because the gadgets copy wires a lot.
#[derive(Clone, Copy)]
pub(crate) struct Wire(u32);

impl Wire {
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
    gates: Vec<Gate>,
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
    fn new() -> Self {
        Builder { gates: vec![], wires: ZERO + 1, w: vec![], n_constraints: 0, ok: true, failed: false }
    }

    /// Records a gate on the wires `ins` whose wire has degree `d` and value `v`.
    fn push(&mut self, kind: Kind, mut ins: [u32; 4], d: u8, v: bool) -> Wire {
        let id = self.wires;
        // Inputs and commitments come after their bit, constraints after their coefficient; other gates have neither.
        let (bit, coeff) = ((self.w.len() as u32).wrapping_sub(1), (self.n_constraints as u32).wrapping_sub(1));
        match kind {
            Kind::Input => ins[0] = bit,
            Kind::Commit => (ins[1], ins[2]) = (coeff, bit),
            Kind::Assert => ins[1] = coeff,
            _ => {}
        }
        self.gates.push(Gate { kind, ins, out: id });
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
        self.push(Kind::Xor, [a.id(), b.id(), ZERO, ZERO], a.d().max(b.d()), a.v() ^ b.v())
    }
    fn not(&mut self, &a: &Wire) -> Wire { self.push(Kind::Xor, [a.id(), ONE, ZERO, ZERO], a.d(), !a.v()) }
    fn mul(&mut self, &a: &Wire, &b: &Wire) -> Wire {
        self.push(Kind::Mul, [a.id(), ZERO, b.id(), ZERO], a.d() + b.d(), a.v() & b.v())
    }
    fn input(&mut self, val: bool) -> Wire {
        self.w.push(val);
        self.push(Kind::Input, [ZERO; 4], 1, val)
    }
    fn commit(&mut self, &a: &Wire) -> Wire {
        self.w.push(a.v());
        self.n_constraints += 1;
        self.push(Kind::Commit, [a.id(), ZERO, ZERO, ZERO], 1, a.v())
    }
    fn assert_zero(&mut self, &a: &Wire) {
        self.n_constraints += 1;
        self.ok &= !a.v();
        self.push(Kind::Assert, [a.id(), ZERO, ZERO, ZERO], 0, false);
    }
    fn fail(&mut self) {
        self.ok = false;
        self.failed = true;
    }    // The values only choose committed bits: the gates recorded do not depend on them.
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

/// A circuit ready to run: its gates on slots, in runs of one kind.
pub struct Tape {
    ops: Vec<Op>,
    /// The gates come in runs of one kind: the kind and the length of each.
    runs: Vec<(Kind, u32)>,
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
/// Most tapes cached, and most gates in all of them unless the latest alone has more: a gate takes 20 bytes,
/// and the relation on a private key has 31M of them.
const CACHED: usize = 4;
const CACHED_GATES: usize = 1 << 23;

impl Tape {
    /// The tape of `rel` at the budget `dmax`, from the cache or built.
    pub fn get<R: Relation>(rel: &R, dmax: usize) -> Arc<Tape> {
        Self::get_with(rel, dmax, None).0
    }

    /// The tape of `rel`. When it is not cached yet, the pass that builds it also gives, for a witness, the
    /// committed bits and whether they satisfy every constraint; for a cached tape that is left to [`values`].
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
            return (tape, None);
        }
        let (tape, w, ok) = Tape::build(rel, dmax, witness);
        let tape = Arc::new(tape);
        let mut cache = CACHE.lock().unwrap();
        cache.insert(0, (key, tape.clone()));
        let mut gates = tape.ops.len();
        let keep = 1 + cache[1..].iter().take_while(|(_, t)| { gates += t.ops.len(); gates <= CACHED_GATES }).count();
        cache.truncate(keep.min(CACHED));
        (tape, witness.map(|_| (w, ok)))
    }

    /// Records the circuit on `witness` and compiles it; also gives the committed bits and whether they satisfy
    /// every constraint.
    pub(crate) fn build<R: Relation>(rel: &R, dmax: usize, witness: Option<&R::Witness>) -> (Tape, Vec<bool>, bool) {
        let mut ctx = Ctx::new(Builder::new(), dmax);
        rel.synthesize(&mut ctx, witness);
        let ok = ctx.core.ok;
        let (tape, w) = Tape::compile(ctx.core, dmax);
        (tape, w, ok)
    }

    /// Orders the gates in runs of one kind (see [`schedule`]) and gives every wire a slot, reusing the slots of
    /// wires that are no longer needed so that the arena stays in the cache. A gate may write over the slot of
    /// an operand that dies there. The constants keep their slots.
    fn compile(b: Builder, dmax: usize) -> (Tape, Vec<bool>) {
        let gates = fuse(b.gates, b.wires as usize);
        let order = schedule(&gates, b.wires as usize);
        let gates = || order.iter().map(|&i| gates[i as usize]);
        const NEVER: u32 = u32::MAX;
        let mut last = vec![NEVER; b.wires as usize];
        for (i, g) in gates().enumerate() {
            for &x in g.reads() {
                last[x as usize] = i as u32;
            }
        }
        last[ONE as usize] = NEVER - 1;
        last[ZERO as usize] = NEVER - 1;
        let mut slot: Vec<u32> = (0..b.wires).collect();
        let (mut free, mut slots) = (Vec::new(), ZERO + 1);
        let (mut ops, mut runs): (Vec<Op>, Vec<(Kind, u32)>) = (Vec::with_capacity(order.len()), vec![]);
        for (i, g) in gates().enumerate() {
            let mut ins = g.ins;
            for (k, &x) in g.reads().iter().enumerate() {
                ins[k] = slot[x as usize];
                if last[x as usize] == i as u32 && !g.ins[..k].contains(&x) {
                    free.push(ins[k]);
                }
            }
            let mut out = ONE;
            if g.kind != Kind::Assert {
                out = free.pop().unwrap_or_else(|| {
                    slots += 1;
                    slots - 1
                });
                slot[g.out as usize] = out;
                if last[g.out as usize] == NEVER {
                    free.push(out);
                }
            }
            ops.push(Op { ins, out });
            match runs.last_mut() {
                Some((k, n)) if *k == g.kind => *n += 1,
                _ => runs.push((g.kind, 1)),
            }
        }
        let tape = Tape { ops, runs, slots: slots as usize, dmax, n_bits: b.w.len(), n_constraints: b.n_constraints, failed: b.failed };
        (tape, b.w)
    }

    /// The prover's side of the constraint check, from the committed bits `w` and their VOLE tags `v`: every
    /// wire is a polynomial in `X` whose top coefficient is its value, and the constraint sum is
    /// `P(X) = sum_k r_k c_k(X) X^(dmax - deg c_k)`. Returns the `dmax` coefficients of `P` below the top one.
    ///
    /// `P` is evaluated at `dmax + 1` points, a few per thread, and interpolated. At each point `x`, a wire of
    /// degree `d` holds its polynomial at `x` divided by `x^d`: then XOR is an addition and AND one
    /// multiplication whatever the degrees, an input `v + w X` is `v / x + w`, and `P(x)` is `x^dmax` times
    /// the sum of the `r_k c_k(x) / x^(deg c_k)`.
    pub fn prove(&self, w: &[bool], v: &[u128], r: &[F]) -> Vec<F> {
        let n = self.dmax + 1;
        let t = interpolation(self.dmax);
        let per = n.div_ceil(rayon::current_num_threads()).min(4);
        let points: Vec<usize> = (0..n).collect();
        let sums: Vec<F> = points
            .par_chunks(per)
            .flat_map_iter(|c| match c.len() {
                1 => self.sums::<1>(|j| w[j], v, std::array::from_fn(|i| t.inv[c[i]]), r).to_vec(),
                2 => self.sums::<2>(|j| w[j], v, std::array::from_fn(|i| t.inv[c[i]]), r).to_vec(),
                3 => self.sums::<3>(|j| w[j], v, std::array::from_fn(|i| t.inv[c[i]]), r).to_vec(),
                _ => self.sums::<4>(|j| w[j], v, std::array::from_fn(|i| t.inv[c[i]]), r).to_vec(),
            })
            .collect();
        t.m.iter().map(|row| row.iter().zip(&sums).fold(F::ZERO, |a, (&m, &s)| a + m * s)).collect()
    }

    /// The verifier's side: wires are polynomials as for the prover, with the VOLE keys `q` of the committed
    /// bits for tags and the witness correction `d` for bits, and the verifier needs `P(Delta)`; `None` if a
    /// constraint between constants fails. `delta_pow` holds the powers of `Delta`.
    pub fn verify(&self, q: &[u128], d: &[u64], delta_pow: &[F; DMAX + 1], r: &[F]) -> Option<F> {
        if self.failed {
            return None;
        }
        let bit = |j: usize| (d[j / 64] >> (j % 64)) & 1 == 1;
        let delta = delta_pow[1];
        if delta == F::ZERO {
            // No point to divide by: P(0) is the constant coefficient.
            let w: Vec<bool> = (0..self.n_bits).map(bit).collect();
            return Some(self.prove(&w, q, r)[0]);
        }
        Some(self.sums::<1>(bit, q, [delta.inv()], r)[0] * delta_pow[self.dmax])
    }

    /// At each of `L` points `x`, given `inv = 1 / x`, the sum of the `r_k c_k(x) / x^(deg c_k)` (see
    /// [`Tape::prove`]), with the hardware multiplier where there is one.
    fn sums<const L: usize>(&self, bit: impl Fn(usize) -> bool, tags: &[u128], inv: [F; L], r: &[F]) -> [F; L] {
        #[cfg(target_arch = "x86_64")]
        {
            #[target_feature(enable = "pclmulqdq,sse2")]
            unsafe fn fast<const L: usize>(t: &Tape, bit: impl Fn(usize) -> bool, tags: &[u128], inv: [F; L], r: &[F]) -> [F; L] {
                t.eval::<Pclmul, L>(bit, tags, inv, r)
            }
            if crate::gf::has_clmul() {
                // SAFETY: the CPU supports PCLMULQDQ (checked above).
                return unsafe { fast(self, bit, tags, inv, r) };
            }
            self.eval::<Soft, L>(bit, tags, inv, r)
        }
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        return self.eval::<Pmull, L>(bit, tags, inv, r);
        #[cfg(not(any(target_arch = "x86_64", all(target_arch = "aarch64", target_feature = "aes"))))]
        return self.eval::<Soft, L>(bit, tags, inv, r);
    }

    #[inline(always)]
    fn eval<M: Clmul, const L: usize>(&self, bit: impl Fn(usize) -> bool, tags: &[u128], inv: [F; L], r: &[F]) -> [F; L] {
        // A power of two of slots, indexed through a mask, so that the indexing needs no bound checks.
        let mask = self.slots.next_power_of_two() - 1;
        let mut x = vec![[F::ZERO; L]; mask + 1];
        let x = &mut x[..mask + 1];
        x[ONE as usize] = [F::ONE; L];
        x[ZERO as usize] = [F::ZERO; L];
        // Unreduced, so that every point reduces once.
        let mut acc = [Wide::ZERO; L];
        // Loops rather than closures, which would not inherit the target features of the caller.
        let mut ops = &self.ops[..];
        for &(kind, n) in &self.runs {
            let run;
            (run, ops) = ops.split_at(n as usize);
            let at = |i: u32| i as usize & mask;
            match kind {
                Kind::Xor => {
                    for op in run {
                        let (a, b) = (x[at(op.ins[0])], x[at(op.ins[1])]);
                        let o = &mut x[at(op.out)];
                        for i in 0..L {
                            o[i] = a[i] + b[i];
                        }
                    }
                }
                Kind::Xor3 => {
                    for op in run {
                        let (a, b, c) = (x[at(op.ins[0])], x[at(op.ins[1])], x[at(op.ins[2])]);
                        let o = &mut x[at(op.out)];
                        for i in 0..L {
                            o[i] = a[i] + b[i] + c[i];
                        }
                    }
                }
                Kind::Mul => {
                    for op in run {
                        let (a, b) = (x[at(op.ins[0])], x[at(op.ins[1])]);
                        let (c, d) = (x[at(op.ins[2])], x[at(op.ins[3])]);
                        let o = &mut x[at(op.out)];
                        for i in 0..L {
                            o[i] = M::mul(a[i] + b[i], c[i] + d[i]);
                        }
                    }
                }
                Kind::Input | Kind::Commit => {
                    for op in run {
                        let j = op.ins[if kind == Kind::Input { 0 } else { 2 }] as usize;
                        let (t, b) = (F(tags[j]), F::from_bit(bit(j)));
                        let mut y = [F::ZERO; L];
                        for i in 0..L {
                            y[i] = M::mul(t, inv[i]) + b;
                        }
                        if kind == Kind::Commit {
                            // The constraint `out ^ a`.
                            let (a, r) = (x[at(op.ins[0])], r[op.ins[1] as usize]);
                            for i in 0..L {
                                acc[i] += M::wide(r, y[i] + a[i]);
                            }
                        }
                        x[at(op.out)] = y;
                    }
                }
                Kind::Assert => {
                    for op in run {
                        let (a, r) = (x[at(op.ins[0])], r[op.ins[1] as usize]);
                        for i in 0..L {
                            acc[i] += M::wide(r, a[i]);
                        }
                    }
                }
            }
        }
        let mut out = [F::ZERO; L];
        for i in 0..L {
            out[i] = acc[i].reduce();
        }
        out
    }
}

/// Merges every XOR of two wires whose wire is read once, by another XOR of two wires or by an AND, into
/// that gate, which then reads its operands: as in sigma functions, the sum bits of full adders and the
/// carries `(x ^ w)(y ^ w) ^ w`. The merged wires are never stored.
fn fuse(mut gates: Vec<Gate>, wires: usize) -> Vec<Gate> {
    let mut reads = vec![0u32; wires];
    for g in &gates {
        for &x in g.reads() {
            reads[x as usize] += 1;
        }
    }
    // The XOR of two wires that makes each wire, if any.
    let mut maker = vec![u32::MAX; wires];
    let mut merged = vec![false; gates.len()];
    for i in 0..gates.len() {
        let g = gates[i];
        // The XOR that makes `x` if `x` can be merged.
        let mergeable = |x: u32| Some(maker[x as usize]).filter(|&h| h != u32::MAX && reads[x as usize] == 1).map(|h| h as usize);
        match g.kind {
            Kind::Xor => match (0..2).find_map(|k| mergeable(g.ins[k]).map(|h| (k, h))) {
                Some((k, h)) => {
                    gates[i].kind = Kind::Xor3;
                    gates[i].ins = [gates[h].ins[0], gates[h].ins[1], g.ins[1 - k], ZERO];
                    merged[h] = true;
                }
                None => maker[g.out as usize] = i as u32,
            },
            Kind::Mul => {
                for k in [0, 2] {
                    if let Some(h) = mergeable(g.ins[k]) {
                        let xor = gates[h].ins;
                        gates[i].ins[k..k + 2].copy_from_slice(&xor[..2]);
                        merged[h] = true;
                    }
                }
            }
            _ => {}
        }
    }
    let mut keep = merged.iter().map(|&m| !m);
    gates.retain(|_| keep.next().unwrap());
    gates.shrink_to_fit();
    gates
}

/// Recorded gates per window of [`schedule`]: the hashes then have 2-7% more runs than on the whole circuit.
const WINDOW: usize = 1 << 14;

/// Reorders the gates so that gates of one kind come in long runs, which the passes run without a branch per
/// gate. Of the gates whose operands are ready, one of the current kind goes first, the earliest recorded;
/// when there is none, the earliest of any kind. Gives the gates by index, in their new order.
///
/// Gates move only within windows of [`WINDOW`] recorded gates, so that wires live about as long as in the
/// recorded order: on the whole circuit at once, a run of one kind takes ready gates from anywhere in a large
/// circuit and keeps millions of wires live (16.6M slots on the private key at degree 24, against 31K).
fn schedule(gates: &[Gate], wires: usize) -> Vec<u32> {
    // The gate that makes each wire, and the gates that read it.
    let mut maker = vec![u32::MAX; wires];
    for (i, g) in gates.iter().enumerate() {
        if g.kind != Kind::Assert {
            maker[g.out as usize] = i as u32;
        }
    }
    let mut start = vec![0u32; gates.len() + 1];
    let mut waits = vec![0u8; gates.len()];
    for (i, g) in gates.iter().enumerate() {
        for &x in g.reads() {
            if x > ZERO {
                start[maker[x as usize] as usize + 1] += 1;
                waits[i] += 1;
            }
        }
    }
    for i in 0..gates.len() {
        start[i + 1] += start[i];
    }
    let mut readers = vec![0u32; start[gates.len()] as usize];
    let mut fill = start.clone();
    for (i, g) in gates.iter().enumerate() {
        for &x in g.reads() {
            if x > ZERO {
                let m = maker[x as usize] as usize;
                readers[fill[m] as usize] = i as u32;
                fill[m] += 1;
            }
        }
    }
    let mut ready: [BinaryHeap<Reverse<u32>>; 6] = Default::default();
    let (mut out, mut cur) = (Vec::with_capacity(gates.len()), 0);
    for s in (0..gates.len()).step_by(WINDOW) {
        let e = (s + WINDOW).min(gates.len());
        for i in s..e {
            if waits[i] == 0 {
                ready[gates[i].kind as usize].push(Reverse(i as u32));
            }
        }
        while out.len() < e {
            if ready[cur].is_empty() {
                cur = (0..6).filter(|&c| !ready[c].is_empty()).min_by_key(|&c| ready[c].peek().unwrap().0).unwrap();
            }
            let Reverse(i) = ready[cur].pop().unwrap();
            out.push(i);
            for &u in &readers[start[i as usize] as usize..start[i as usize + 1] as usize] {
                waits[u as usize] -= 1;
                if waits[u as usize] == 0 && (u as usize) < e {
                    ready[gates[u as usize].kind as usize].push(Reverse(u));
                }
            }
        }
    }
    out
}

/// The points of the prover's pass at budget `dmax` and how to interpolate there.
struct Interpolation {
    /// `1 / x` for the points `x`, which are the field elements 1 to `dmax + 1`.
    inv: Vec<F>,
    /// Row `m` gives coefficient `m` of `P` from the sums at the points (see [`Tape::prove`]).
    m: Vec<Vec<F>>,
}

fn interpolation(dmax: usize) -> &'static Interpolation {
    static TABLES: [OnceLock<Interpolation>; DMAX + 1] = [const { OnceLock::new() }; DMAX + 1];
    TABLES[dmax].get_or_init(|| {
        let x: Vec<F> = (1..=dmax as u128 + 1).map(F).collect();
        let mut m = vec![vec![F::ZERO; x.len()]; dmax];
        for (i, &xi) in x.iter().enumerate() {
            // The Lagrange polynomial of point i, the product of X + x_j over j != i over its value at x_i, times
            // x_i^dmax, which turns the sum at x_i into P(x_i).
            let (mut basis, mut scale) = (vec![F::ONE], (0..dmax).fold(F::ONE, |p, _| p * xi));
            for &xj in x.iter().filter(|&&xj| xj != xi) {
                basis.insert(0, F::ZERO);
                for k in 0..basis.len() - 1 {
                    let c = basis[k + 1];
                    basis[k] += c * xj;
                }
                scale *= (xi + xj).inv();
            }
            for (row, &c) in m.iter_mut().zip(&basis) {
                row[i] = c * scale;
            }
        }
        Interpolation { inv: x.iter().map(|x| x.inv()).collect(), m }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use voleith_gadgets::sha256::{assert_compress, block_words, IV};
    use voleith_gadgets::Bit;

    /// One SHA-256 compression on 240 committed bits, the rest constant.
    struct Compress;
    impl Relation for Compress {
        type Witness = ();
        const DOMAIN: &'static [u8] = b"test";
        fn public_inputs(&self) -> Vec<u8> { vec![] }
        fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, _: Option<&()>) {
            let block: Vec<Bit<C::P>> =
                (0..512).map(|j| if j < 240 { Bit::V(ctx.core.input(j % 5 == 1)) } else { Bit::C(j % 3 == 0) }).collect();
            assert_compress(ctx, &IV, block_words(&block), &[7; 8]);
        }
    }

    /// The verifier's sum is the prover's polynomial at Delta, up to its top coefficient, which is the same at
    /// every Delta (the committed bits satisfy no constraint in particular), and Delta = 0 gives the constant one.
    #[test]
    fn prover_and_verifier_agree() {
        let e = |i: usize| (i as u128 + 1).wrapping_mul(0x9e3779b97f4a7c15f39cc0605cedc835);
        for dmax in 2..=DMAX {
            let tape = Tape::get(&Compress, dmax);
            let n = tape.n_bits;
            let (w, v, u): (Vec<bool>, Vec<u128>, Vec<bool>) = (0..n).map(|j| (j % 3 == 1, e(j), e(j + n) >> 127 == 1)).collect();
            let r: Vec<F> = (0..tape.n_constraints).map(|k| F(e(k + 2 * n))).collect();
            let c = tape.prove(&w, &v, &r);
            assert_eq!(c.len(), dmax);
            let mut d = vec![0u64; n.div_ceil(64)];
            for j in 0..n {
                d[j / 64] |= ((w[j] ^ u[j]) as u64) << (j % 64);
            }
            // The verifier's keys q = v + u Delta, and P(Delta) minus the coefficients below the top.
            let top = |delta: F| {
                let q: Vec<u128> = (0..n).map(|j| if u[j] { (F(v[j]) + delta).0 } else { v[j] }).collect();
                let mut dp = [F::ONE; DMAX + 1];
                for i in 1..=DMAX {
                    dp[i] = dp[i - 1] * delta;
                }
                let low = c.iter().zip(dp).fold(F::ZERO, |s, (&c, p)| s + c * p);
                (tape.verify(&q, &d, &dp, &r).unwrap() + low, dp[dmax])
            };
            let (t0, _) = top(F::ZERO);
            assert_eq!(t0, F::ZERO, "budget {dmax}");
            let (t1, p1) = top(F(0x0123456789abcdef_fedcba9876543210));
            let (t2, p2) = top(F(0xfedcba9876543210_0123456789abcdef));
            assert_ne!(t1, F::ZERO);
            assert_eq!(t1 * p2, t2 * p1, "budget {dmax}");
        }
    }
}
