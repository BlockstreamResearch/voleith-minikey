//! The prover's and the verifier's passes over the circuit. They run [`Relation::synthesize`] directly, on wires
//! that hold field elements; or, for a small circuit that runs again and again, a tape: one symbolic pass records
//! every gate on wire indices with its degrees resolved, and the passes run the tape, several times faster. The
//! shape of the circuit depends only on the relation instance and the degree budget, so circuits are cached by them.
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

use rayon::prelude::*;

use crate::Relation;
#[cfg(target_arch = "x86_64")]
use crate::gf::Pclmul;
#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
use crate::gf::Pmull;
#[cfg(not(all(target_arch = "aarch64", target_feature = "aes")))]
use crate::gf::Soft;
use crate::gf::{Clmul, F, Wide, wide_each};
use voleith_gadgets::{Core, Ctx};

/// Largest supported degree budget. The settings use 10, which commits the fewest bits for the hashes; above it
/// the hashes save almost nothing, and every doubling costs one bit of soundness.
pub const DMAX: usize = 16;

/// One random coefficient per constraint, from the transcript's output.
pub fn coeffs(mut xof: blake3::OutputReader, n: usize) -> Vec<F> {
    let mut buf = vec![0u8; 16 * n];
    xof.fill(&mut buf);
    buf.chunks_exact(16).map(|c| F(u128::from_le_bytes(c.try_into().unwrap()))).collect()
}

/// What a gate does. The passes scale their wires so that XOR and AND need no degrees (see [`Circuit::prove`]).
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
}

impl Builder {
    fn new() -> Self {
        Builder { gates: vec![], wires: ZERO + 1, w: vec![], n_constraints: 0, ok: true }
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
    fn deg(&self, p: &Wire) -> usize {
        p.d() as usize
    }
    fn xor(&mut self, &a: &Wire, &b: &Wire) -> Wire {
        self.push(Kind::Xor, [a.id(), b.id(), ZERO, ZERO], a.d().max(b.d()), a.v() ^ b.v())
    }
    fn not(&mut self, &a: &Wire) -> Wire {
        self.push(Kind::Xor, [a.id(), ONE, ZERO, ZERO], a.d(), !a.v())
    }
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
    }
    // The values only choose committed bits: the gates recorded do not depend on them.
    fn val(&self, a: &Wire) -> bool {
        a.v()
    }
}

/// The pass that only evaluates: degrees and plain values.
pub(crate) struct Values {
    pub w: Vec<bool>,
    pub n_constraints: usize,
    pub ok: bool,
    /// The gates that a tape would record.
    gates: usize,
    /// A constraint between constants fails.
    failed: bool,
}

impl Core for Values {
    type P = (u8, bool);
    fn deg(&self, p: &Self::P) -> usize {
        p.0 as usize
    }
    fn xor(&mut self, a: &Self::P, b: &Self::P) -> Self::P {
        self.gates += 1;
        (a.0.max(b.0), a.1 ^ b.1)
    }
    fn not(&mut self, a: &Self::P) -> Self::P {
        self.gates += 1;
        (a.0, !a.1)
    }
    fn mul(&mut self, a: &Self::P, b: &Self::P) -> Self::P {
        self.gates += 1;
        (a.0 + b.0, a.1 & b.1)
    }
    fn input(&mut self, val: bool) -> Self::P {
        self.gates += 1;
        self.w.push(val);
        (1, val)
    }
    fn commit(&mut self, a: &Self::P) -> Self::P {
        self.gates += 1;
        self.w.push(a.1);
        self.n_constraints += 1;
        (1, a.1)
    }
    fn assert_zero(&mut self, a: &Self::P) {
        self.gates += 1;
        self.n_constraints += 1;
        self.ok &= !a.1;
    }
    fn fail(&mut self) {
        self.ok = false;
        self.failed = true;
    }
    fn val(&self, a: &Self::P) -> bool {
        a.1
    }
}

/// The committed bits of `witness`, the number of constraints and whether every constraint holds.
pub(crate) fn values<R: Relation>(rel: &R, dmax: usize, witness: Option<&R::Witness>) -> Values {
    let mut ctx = Ctx::new(Values { w: vec![], n_constraints: 0, ok: true, gates: 0, failed: false }, dmax);
    rel.synthesize(&mut ctx, witness);
    ctx.core
}

/// A wire of the direct passes: its degree, and its polynomial at each of `L` points `x` divided by `x^d`, as
/// on the tape (see [`Circuit::prove`]).
#[derive(Clone, Copy)]
struct Evals<const L: usize> {
    d: u8,
    e: [F; L],
}

/// The pass that runs the circuit directly at `L` points, with the arithmetic of [`Tape::eval`]: committed bit
/// `j` is `bit(j)` with the tag `tags[j]`, and constraint `k` has the coefficient `r[k]`.
struct Direct<'a, B, const L: usize> {
    bit: B,
    tags: &'a [u128],
    /// `1 / x` at the points.
    inv: [F; L],
    r: &'a [F],
    /// The next committed bit and the next constraint.
    j: usize,
    k: usize,
    acc: [Wide; L],
}

impl<'a, B: Fn(usize) -> bool, const L: usize> Direct<'a, B, L> {
    /// The sums at the points (see [`Tape::sums`]) of the circuit of `rel`.
    fn sums<R: Relation>(rel: &R, dmax: usize, bit: B, tags: &'a [u128], inv: [F; L], r: &'a [F]) -> [F; L] {
        let core = Direct { bit, tags, inv, r, j: 0, k: 0, acc: [Wide::ZERO; L] };
        let mut ctx = Ctx::new(core, dmax);
        rel.synthesize(&mut ctx, None);
        ctx.core.acc.map(Wide::reduce)
    }

    fn fresh(&mut self) -> Evals<L> {
        let (t, b) = (F(self.tags[self.j]), F::from_bit((self.bit)(self.j)));
        self.j += 1;
        Evals { d: 1, e: wide_each([t; L], self.inv).map(|p| p.reduce() + b) }
    }
}

impl<B: Fn(usize) -> bool, const L: usize> Core for Direct<'_, B, L> {
    type P = Evals<L>;
    fn deg(&self, p: &Evals<L>) -> usize {
        p.d as usize
    }
    fn xor(&mut self, a: &Evals<L>, b: &Evals<L>) -> Evals<L> {
        Evals { d: a.d.max(b.d), e: std::array::from_fn(|i| a.e[i] + b.e[i]) }
    }
    fn not(&mut self, a: &Evals<L>) -> Evals<L> {
        Evals { d: a.d, e: a.e.map(|e| e + F::ONE) }
    }
    fn mul(&mut self, a: &Evals<L>, b: &Evals<L>) -> Evals<L> {
        Evals { d: a.d + b.d, e: wide_each(a.e, b.e).map(Wide::reduce) }
    }
    fn input(&mut self, _: bool) -> Evals<L> {
        self.fresh()
    }
    fn commit(&mut self, a: &Evals<L>) -> Evals<L> {
        let y = self.fresh();
        let z = self.xor(&y, a);
        self.assert_zero(&z);
        y
    }
    fn assert_zero(&mut self, a: &Evals<L>) {
        let p = wide_each([self.r[self.k]; L], a.e);
        self.k += 1;
        for (acc, p) in self.acc.iter_mut().zip(p) {
            *acc += p;
        }
    }
    // The counting pass has seen it: a failed circuit does not run.
    fn fail(&mut self) {}
    // Only the witness pass chooses committed bits.
    fn val(&self, _: &Evals<L>) -> bool {
        false
    }
}

/// `$body` with `$x` bound to the points of the slice `$inv` as an array, for the lengths `$n`, as a vector.
macro_rules! at_points {
    ($inv:expr, $x:ident => $body:expr, $($n:literal)+) => {
        match $inv.len() {
            $($n => {
                let $x: [F; $n] = $inv.try_into().unwrap();
                $body.to_vec()
            })+
            n => unreachable!("{n} points"),
        }
    };
}

/// A circuit: its counts and, once it has run `DIRECT_RUNS` times, its tape if it is small.
pub struct Circuit {
    /// The number of committed bits.
    pub n_bits: usize,
    pub n_constraints: usize,
    /// A constraint between constants fails: no witness satisfies the circuit.
    failed: bool,
    /// The gates that a tape records.
    gates: usize,
    dmax: usize,
    /// Prover's and verifier's passes so far.
    runs: AtomicU32,
    tape: OnceLock<Tape>,
}

/// Passes that run [`Relation::synthesize`] directly before the circuit is recorded on a tape. Recording and
/// compiling a tape costs about as much as five direct passes, while a process that makes a proof and checks
/// it runs two, and one that checks a proof one: those never record one. From the third pass on, the passes of
/// the tape are 2-3x as fast (minikey at degree 10: prove 4.6 -> 2.6 ms, verify 2.6 -> 1.1 ms).
const DIRECT_RUNS: u32 = 2;
/// Most gates on a tape (as recorded, before [`fuse`]), so that memory stays within 2x of the direct passes'
/// 13 MiB: recording and compiling a tape takes about 40 bytes a gate at the peak, and the tape keeps about 12.
/// The hashes have up to 400K gates (a peak of up to 22 MiB); the BIP32 hops from a midstate 640-740K (31-35 MiB),
/// the full hops 1.4-1.5M (52-56 MiB) and the relation on a private key 46M (1.8 GiB) run directly.
const TAPE_GATES: usize = 1 << 19;

/// Recently used circuits, by relation type, public inputs and degree budget, at most [`CACHED`].
type Key = (&'static str, Vec<u8>, usize);
static CACHE: Mutex<Vec<(Key, Arc<Circuit>)>> = Mutex::new(Vec::new());
const CACHED: usize = 4;

impl Circuit {
    /// The circuit of `rel` at the budget `dmax`, from the cache or counted; `run` if a pass will run it, which
    /// may record its tape (see [`DIRECT_RUNS`]).
    pub fn get<R: Relation>(rel: &R, dmax: usize, run: bool) -> Arc<Circuit> {
        Self::get_with(rel, dmax, None, run).0
    }

    /// The circuit of `rel`. When it is counted or recorded here, that pass also gives, for a witness, the
    /// committed bits and whether they satisfy every constraint; otherwise that is left to [`values`].
    pub(crate) fn get_with<R: Relation>(
        rel: &R,
        dmax: usize,
        witness: Option<&R::Witness>,
        run: bool,
    ) -> (Arc<Circuit>, Option<(Vec<bool>, bool)>) {
        let key = (std::any::type_name::<R>(), rel.public_inputs(), dmax);
        let hit = {
            let mut cache = CACHE.lock().unwrap();
            cache.iter().position(|(k, _)| *k == key).map(|i| {
                let e = cache.remove(i);
                cache.insert(0, e);
                cache[0].1.clone()
            })
        };
        let Some(c) = hit else {
            let (c, w, ok) = Circuit::count(rel, dmax, witness);
            let c = Arc::new(c);
            c.runs.store(run as u32, Ordering::Relaxed);
            let mut cache = CACHE.lock().unwrap();
            cache.insert(0, (key, c.clone()));
            cache.truncate(CACHED);
            return (c, witness.map(|_| (w, ok)));
        };
        let mut built = None;
        if run && c.runs.fetch_add(1, Ordering::Relaxed) >= DIRECT_RUNS && c.gates <= TAPE_GATES {
            c.tape.get_or_init(|| {
                let (tape, w, ok) = Tape::build(rel, dmax, witness);
                built = witness.map(|_| (w, ok));
                tape
            });
        }
        (c, built)
    }

    /// Counts the circuit of `rel`, without a tape; also gives the committed bits of `witness` and whether they
    /// satisfy every constraint.
    fn count<R: Relation>(rel: &R, dmax: usize, witness: Option<&R::Witness>) -> (Circuit, Vec<bool>, bool) {
        let v = values(rel, dmax, witness);
        let c = Circuit {
            n_bits: v.w.len(),
            n_constraints: v.n_constraints,
            failed: v.failed,
            gates: v.gates,
            dmax,
            runs: AtomicU32::new(0),
            tape: OnceLock::new(),
        };
        (c, v.w, v.ok)
    }

    /// The prover's side of the constraint check, from the committed bits `w` and their VOLE tags `v`: every
    /// wire is a polynomial in `X` whose top coefficient is its value, and the constraint sum is
    /// `P(X) = sum_k r_k c_k(X) X^(dmax - deg c_k)`. Returns the `dmax` coefficients of `P` below the top one.
    ///
    /// `P` is evaluated at `dmax + 1` points, a few per pass and thread, and interpolated. At each point `x`, a
    /// wire of degree `d` holds its polynomial at `x` divided by `x^d`: then XOR is an addition and AND one
    /// multiplication whatever the degrees, an input `v + w X` is `v / x + w`, and `P(x)` is `x^dmax` times
    /// the sum of the `r_k c_k(x) / x^(deg c_k)`. A pass of the tape takes up to 4 points; a direct pass, whose
    /// cost is mostly the gadgets', takes up to 8, one pass per thread at the largest budget on 4 threads.
    pub fn prove<R: Relation>(&self, rel: &R, w: &[bool], v: &[u128], r: &[F]) -> Vec<F> {
        let bit = |j: usize| w[j];
        match self.tape.get() {
            Some(t) => coefficients(self.dmax, 4, |inv| at_points!(inv, x => t.sums(bit, v, x, r), 1 2 3 4)),
            None => coefficients(
                self.dmax,
                8,
                |inv| at_points!(inv, x => Direct::sums(rel, self.dmax, bit, v, x, r), 1 2 3 4 5 6 7 8),
            ),
        }
    }

    /// The verifier's side: wires are polynomials as for the prover, with the VOLE keys `q` of the committed
    /// bits for tags and the witness correction `d` for bits, and the verifier needs `P(Delta)`; `None` if a
    /// constraint between constants fails. `delta_pow` holds the powers of `Delta`.
    pub fn verify<R: Relation>(&self, rel: &R, q: &[u128], d: &[u64], delta_pow: &[F; DMAX + 1], r: &[F]) -> Option<F> {
        if self.failed {
            return None;
        }
        let bit = |j: usize| (d[j / 64] >> (j % 64)) & 1 == 1;
        let delta = delta_pow[1];
        if delta == F::ZERO {
            // No point to divide by: P(0) is the constant coefficient.
            let w: Vec<bool> = (0..self.n_bits).map(bit).collect();
            return Some(self.prove(rel, &w, q, r)[0]);
        }
        let inv = [delta.inv()];
        let [s] = match self.tape.get() {
            Some(t) => t.sums(bit, q, inv, r),
            None => Direct::sums(rel, self.dmax, bit, q, inv, r),
        };
        Some(s * delta_pow[self.dmax])
    }
}

/// The `dmax` coefficients of `P` below the top one (see [`Circuit::prove`]) from passes in parallel, each of
/// which gives the sums at up to `most` of the points from their inverses.
fn coefficients(dmax: usize, most: usize, pass: impl Fn(&[F]) -> Vec<F> + Sync) -> Vec<F> {
    let t = interpolation(dmax);
    let per = t.inv.len().div_ceil(rayon::current_num_threads()).min(most);
    let sums: Vec<F> = t.inv.par_chunks(per).flat_map_iter(&pass).collect();
    t.m.iter().map(|row| row.iter().zip(&sums).fold(F::ZERO, |a, (&m, &s)| a + m * s)).collect()
}

/// A circuit ready to run: its gates on slots, in runs of one kind.
struct Tape {
    ops: Vec<Op>,
    /// The gates come in runs of one kind: the kind and the length of each.
    runs: Vec<(Kind, u32)>,
    /// Wires that are live at once.
    slots: usize,
}

impl Tape {
    /// Records the circuit on `witness` and compiles it; also gives the committed bits and whether they satisfy
    /// every constraint.
    fn build<R: Relation>(rel: &R, dmax: usize, witness: Option<&R::Witness>) -> (Tape, Vec<bool>, bool) {
        let mut ctx = Ctx::new(Builder::new(), dmax);
        rel.synthesize(&mut ctx, witness);
        let ok = ctx.core.ok;
        let w = std::mem::take(&mut ctx.core.w);
        (Tape::compile(ctx.core), w, ok)
    }

    /// Orders the gates in runs of one kind (see [`schedule`]) and gives every wire a slot, reusing the slots of
    /// wires that are no longer needed so that the arena stays in the cache. A gate may write over the slot of
    /// an operand that dies there. The constants keep their slots.
    fn compile(b: Builder) -> Tape {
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
        Tape { ops, runs, slots: slots as usize }
    }

    /// At each of `L` points `x`, given `inv = 1 / x`, the sum of the `r_k c_k(x) / x^(deg c_k)` (see
    /// [`Circuit::prove`]), with the hardware multiplier where there is one.
    fn sums<const L: usize>(&self, bit: impl Fn(usize) -> bool, tags: &[u128], inv: [F; L], r: &[F]) -> [F; L] {
        #[cfg(target_arch = "x86_64")]
        {
            #[target_feature(enable = "pclmulqdq,sse2")]
            unsafe fn fast<const L: usize>(
                t: &Tape,
                bit: impl Fn(usize) -> bool,
                tags: &[u128],
                inv: [F; L],
                r: &[F],
            ) -> [F; L] {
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
    fn eval<M: Clmul, const L: usize>(
        &self,
        bit: impl Fn(usize) -> bool,
        tags: &[u128],
        inv: [F; L],
        r: &[F],
    ) -> [F; L] {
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
        let mergeable =
            |x: u32| Some(maker[x as usize]).filter(|&h| h != u32::MAX && reads[x as usize] == 1).map(|h| h as usize);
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
/// circuit and keeps millions of wires live (16.6M slots on a 300K-bit circuit, against 31K).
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
    /// Row `m` gives coefficient `m` of `P` from the sums at the points (see [`Circuit::prove`]).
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
    use voleith_gadgets::Bit;
    use voleith_gadgets::sha256::{IV, assert_compress, block_words};

    /// One SHA-256 compression on 240 committed bits, the rest constant.
    struct Compress;
    impl Relation for Compress {
        type Witness = ();
        const DOMAIN: &'static [u8] = b"test";
        fn public_inputs(&self) -> Vec<u8> {
            vec![]
        }
        fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, _: Option<&()>) {
            let block: Vec<Bit<C::P>> = (0..512)
                .map(|j| if j < 240 { Bit::V(ctx.core.input(j % 5 == 1)) } else { Bit::C(j % 3 == 0) })
                .collect();
            assert_compress(ctx, &IV, block_words(&block), &[7; 8]);
        }
    }

    /// The circuit of [`Compress`] at the budget `dmax`, run directly or from its tape.
    fn circuit(dmax: usize, tape: bool) -> Circuit {
        let (c, _, _) = Circuit::count(&Compress, dmax, None);
        if tape {
            assert!(c.tape.set(Tape::build(&Compress, dmax, None).0).is_ok());
        }
        c
    }

    /// The prover's coefficients on committed bits that break constraints, and the verifier's sums at Delta = 0
    /// and two other values, with the powers of those.
    fn passes(c: &Circuit) -> (Vec<F>, [(F, [F; DMAX + 1]); 3]) {
        let e = |i: usize| (i as u128 + 1).wrapping_mul(0x9e3779b97f4a7c15f39cc0605cedc835);
        let n = c.n_bits;
        let (w, v, u): (Vec<bool>, Vec<u128>, Vec<bool>) =
            (0..n).map(|j| (j % 3 == 1, e(j), e(j + n) >> 127 == 1)).collect();
        let r: Vec<F> = (0..c.n_constraints).map(|k| F(e(k + 2 * n))).collect();
        let mut d = vec![0u64; n.div_ceil(64)];
        for j in 0..n {
            d[j / 64] |= ((w[j] ^ u[j]) as u64) << (j % 64);
        }
        // The verifier's keys q = v + u Delta.
        let verify = |delta: F| {
            let q: Vec<u128> = (0..n).map(|j| if u[j] { (F(v[j]) + delta).0 } else { v[j] }).collect();
            let mut dp = [F::ONE; DMAX + 1];
            for i in 1..=DMAX {
                dp[i] = dp[i - 1] * delta;
            }
            (c.verify(&Compress, &q, &d, &dp, &r).unwrap(), dp)
        };
        let deltas = [F::ZERO, F(0x0123456789abcdef_fedcba9876543210), F(0xfedcba9876543210_0123456789abcdef)];
        (c.prove(&Compress, &w, &v, &r), deltas.map(verify))
    }

    /// The verifier's sum is the prover's polynomial at Delta, up to its top coefficient, which is the same at
    /// every Delta (the committed bits satisfy no constraint in particular), and Delta = 0 gives the constant
    /// one; directly and from the tape.
    #[test]
    fn prover_and_verifier_agree() {
        for dmax in 2..=DMAX {
            for tape in [false, true] {
                let (c, sums) = passes(&circuit(dmax, tape));
                assert_eq!(c.len(), dmax);
                // P(Delta) minus the coefficients below the top.
                let [t0, t1, t2] =
                    sums.map(|(s, dp)| (s + c.iter().zip(dp).fold(F::ZERO, |s, (&c, p)| s + c * p), dp[dmax]));
                assert_eq!(t0.0, F::ZERO, "budget {dmax}");
                assert_ne!(t1.0, F::ZERO);
                assert_eq!(t1.0 * t2.1, t2.0 * t1.1, "budget {dmax}");
            }
        }
    }

    /// The direct passes give the same field elements as those of the tape.
    #[test]
    fn direct_matches_tape() {
        for dmax in [6, 10, 16] {
            let (direct, taped) = (passes(&circuit(dmax, false)), passes(&circuit(dmax, true)));
            assert_eq!(direct.0, taped.0, "budget {dmax}");
            assert_eq!(direct.1.map(|s| s.0), taped.1.map(|s| s.0), "budget {dmax}");
        }
    }
}
