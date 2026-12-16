//! VOLE-in-the-head: one GGM tree as a batch of tau all-but-one vector commitments, and
//! their conversion into a VOLE correlation q = v + u * Delta over GF(2^128).
use crate::{hash, prg};
use rayon::prelude::*;
use std::sync::Mutex;

pub type Seed = [u8; 16];
pub type Com = [u8; 32];
/// Per-proof initialisation vector of the PRG.
pub type Iv = [u8; 16];

/// Tweak of the leaf expansion of vector `i`: `2^31 + i`, above every GGM node index.
pub fn leaf_tweak(i: usize) -> u32 {
    (1 << 31) + i as u32
}

/// Length-doubling PRG for GGM node `node`: two blocks of the tweakable PRG with tweak `node`.
fn prg2(seed: &Seed, iv: &Iv, node: usize) -> (Seed, Seed) {
    let mut out = [[0u8; 16]; 2];
    prg::prg2(&[*seed], iv, node, &mut out);
    (out[0], out[1])
}

/// Expands a leaf seed into `out` (AES-CTR under the leaf seed, tweak `twk`).
pub fn expand_leaf(seed: &Seed, iv: &Iv, twk: u32, out: &mut [u64]) {
    prg::expand(&[*seed], iv, twk, out.len(), out);
}

/// Commitment to leaf `leaf` of vector `tree`.
pub fn leaf_com(iv: &Iv, tree: usize, leaf: usize, seed: &Seed) -> Com {
    *blake3::hash(&hash::leaf_input(iv, tree, leaf, seed)).as_bytes()
}

/// Defines a function whose body is compiled for the widest vectors the CPU has: the sums of the leaves spend
/// most of their time in such loops over words.
macro_rules! wide_fn {
    ($(#[$m:meta])* fn $name:ident($($arg:ident: $t:ty),*) $body:block) => {
        $(#[$m])*
        fn $name($($arg: $t),*) {
            #[inline(always)]
            fn imp($($arg: $t),*) $body
            #[cfg(target_arch = "x86_64")]
            {
                #[target_feature(enable = "avx512f")]
                fn avx512($($arg: $t),*) { imp($($arg),*) }
                #[target_feature(enable = "avx2")]
                fn avx2($($arg: $t),*) { imp($($arg),*) }
                // SAFETY: the CPU has the feature of the function.
                if is_x86_feature_detected!("avx512f") {
                    return unsafe { avx512($($arg),*) };
                }
                if is_x86_feature_detected!("avx2") {
                    return unsafe { avx2($($arg),*) };
                }
            }
            imp($($arg),*)
        }
    };
}

wide_fn! {
    /// `a ^= b`.
    fn xor(a: &mut [u64], b: &[u64]) {
        for (x, y) in a.iter_mut().zip(b) {
            *x ^= *y;
        }
    }
}

/// Leaves summed at once by [`Stream::push_group`]: `2^GROUP_BITS` of them, aligned.
const GROUP_BITS: usize = 3;
const GROUP: usize = 1 << GROUP_BITS;

wide_fn! {
    /// Sums the rows `r_0..r_7` of `rows` by the bits of their index into `cols`, and all of them into `r_0`.
    fn fold_group(rows: &mut [u64], cols: &mut [Vec<u64>]) {
        let nw = rows.len() / GROUP;
        let (r0, r) = rows.split_at_mut(nw);
        let (r1, r) = r.split_at(nw);
        let (r2, r) = r.split_at(nw);
        let (r3, r) = r.split_at(nw);
        let (r4, r) = r.split_at(nw);
        let (r5, r) = r.split_at(nw);
        let (r6, r7) = r.split_at(nw);
        let [c0, c1, c2] = cols else { unreachable!() };
        let (c0, c1, c2) = (&mut c0[..nw], &mut c1[..nw], &mut c2[..nw]);
        for w in 0..nw {
            let (p01, p23, p45, p67) = (r0[w] ^ r1[w], r2[w] ^ r3[w], r4[w] ^ r5[w], r6[w] ^ r7[w]);
            c0[w] ^= r1[w] ^ r3[w] ^ r5[w] ^ r7[w];
            c1[w] ^= p23 ^ p67;
            c2[w] ^= p45 ^ p67;
            r0[w] = p01 ^ p23 ^ p45 ^ p67;
        }
    }
}

/// XORs `b` into a row that is allocated on first use.
fn xor_lazy(a: &mut Vec<u64>, b: &[u64]) {
    if a.is_empty() {
        a.extend_from_slice(b);
    } else {
        xor(a, b);
    }
}

/// Sums of the leaves `r_j` of one vector by the bits of `j`: `u` is the sum of all of them and `cols[b]` the sum of
/// those with bit `b` of `j` set.
pub struct Sums {
    pub u: Vec<u64>,
    pub cols: Vec<Vec<u64>>,
}

/// Levels of partial sums that a [`Stream`] keeps to itself; complete blocks of `2^LOCAL` leaves go to the shared sums.
const LOCAL: usize = 8;
/// The same for long rows (more than [`LONG_ROW`] words), where each level costs every thread two rows of memory.
const LOCAL_LONG: usize = 4;
const LONG_ROW: usize = 1024;

/// Sums the leaves of one vector, given in runs of consecutive `j`, keeping one partial sum per level up to [`LOCAL`].
/// What a run leaves pending goes to the shared sums when the run ends.
struct Stream {
    k: usize,
    /// Number of levels kept here.
    c: usize,
    /// The index after the last leaf.
    next: usize,
    /// Levels whose `stack` row holds the sum of a left half-block still waiting for its right half.
    pending: u64,
    stack: Vec<Vec<u64>>,
    /// Sums by bit that this run has completed; rows are empty until used.
    cols: Vec<Vec<u64>>,
}

impl Stream {
    fn new() -> Stream {
        Stream { k: 0, c: 0, next: 0, pending: 0, stack: vec![vec![]; LOCAL], cols: vec![vec![]; LOCAL] }
    }

    /// Starts on a vector of depth `k`, keeping at most `local` levels; the stream must be finished.
    fn start(&mut self, k: usize, local: usize) {
        (self.k, self.c, self.next) = (k, k.min(local), 0);
    }

    /// Adds leaf `y`, whose expansion is `cur` (overwritten).
    fn push(&mut self, y: usize, cur: &mut [u64], out: &Mutex<Sums>) {
        self.push_block(y, 0, cur, out);
    }

    /// Adds the [`GROUP`] leaves from `y` on, whose expansions are the rows of `rows` (overwritten).
    fn push_group(&mut self, y: usize, rows: &mut [u64], out: &Mutex<Sums>) {
        debug_assert!(y.is_multiple_of(GROUP) && self.c >= GROUP_BITS);
        let nw = rows.len() / GROUP;
        for c in &mut self.cols[..GROUP_BITS] {
            c.resize(nw, 0);
        }
        fold_group(rows, &mut self.cols[..GROUP_BITS]);
        self.push_block(y + GROUP - 1, GROUP_BITS, &mut rows[..nw], out);
    }

    /// Adds the sum `cur` (overwritten) of the block of `2^level` leaves that ends at `y`, once the sums of the
    /// levels below are done.
    fn push_block(&mut self, y: usize, level: usize, cur: &mut [u64], out: &Mutex<Sums>) {
        if y + 1 - (1 << level) != self.next {
            self.end_run(&mut out.lock().unwrap());
        }
        self.next = y + 1;
        let mut b = level;
        // `cur` is the sum of the block of 2^b leaves that ends at `y`; it is a right half while bit `b` of `y` is set.
        while b < self.c && y >> b & 1 == 1 {
            xor_lazy(&mut self.cols[b], cur);
            if self.pending >> b & 1 == 1 {
                xor(cur, &self.stack[b]);
                self.pending &= !(1 << b);
            }
            b += 1;
        }
        if b < self.c {
            self.stack[b].clear();
            self.stack[b].extend_from_slice(cur);
            self.pending |= 1 << b;
        } else {
            // A whole block of 2^c leaves, or what the run holds of it: it counts for the higher bits of `y`.
            let mut out = out.lock().unwrap();
            xor(&mut out.u, cur);
            for (b, col) in out.cols.iter_mut().enumerate().skip(self.c) {
                if y >> b & 1 == 1 {
                    xor(col, cur);
                }
            }
        }
    }

    /// Ends a run: the pending blocks lie below index `next`, so the one at level `b` counts for every higher bit of `next`.
    fn end_run(&mut self, out: &mut Sums) {
        if self.pending != 0 {
            let mut acc = vec![0u64; out.u.len()];
            for b in 0..self.k {
                if self.next >> b & 1 == 1 {
                    xor(&mut out.cols[b], &acc);
                    if self.pending >> b & 1 == 1 {
                        xor(&mut acc, &self.stack[b]);
                    }
                }
            }
            xor(&mut out.u, &acc);
            self.pending = 0;
        }
    }

    /// Ends the run and moves everything into the shared sums.
    fn finish(&mut self, out: &Mutex<Sums>) {
        let mut out = out.lock().unwrap();
        self.end_run(&mut out);
        for (b, c) in self.cols.iter_mut().enumerate() {
            if !c.is_empty() {
                xor(&mut out.cols[b], c);
                c.clear();
            }
        }
    }
}

/// An opening as the verifier sees it: the nodes above the hidden leaves, and the revealed seeds by node.
pub struct Opening {
    marked: Vec<usize>,
    seeds: Vec<(usize, Seed)>,
}

/// A node of the tree and its seed, if known.
pub type Node = (usize, Option<Seed>);

/// FAEST v2 batch all-but-one vector commitment: one GGM tree whose `L = sum N_i` leaves are interleaved over the `tau` vectors, in heap layout.
/// Paths to hidden leaves that merge share their openings. The tree is never stored whole: it is expanded a subtree at a time.
pub struct Bavc {
    tau: usize,
    /// Depth of the larger vectors (`2^k` leaves); the others have `2^(k-1)`.
    k: usize,
    /// Number of larger vectors; they come first.
    tau1: usize,
    /// Total number of leaves.
    l: usize,
    /// [`Bavc::sums`] expands each subtree of [`Bavc::top`] in pieces of `2^piece` to `2^(piece + 1)` leaves, so
    /// that its memory stays bounded however large the subtrees (2^17 leaves at tau 4). Pieces of 2^13 leaves
    /// take about 1 MiB each; much smaller ones are slower.
    piece: usize,
}

impl Bavc {
    /// Splits `bits` challenge bits over `tau` vectors.
    pub fn new(tau: usize, bits: usize) -> Bavc {
        let (k, tau1) = (bits / tau + 1, bits % tau);
        let l = (tau1 << k) + ((tau - tau1) << (k - 1));
        Bavc { tau, k, tau1, l, piece: 13 }
    }

    /// Number of vectors.
    pub fn tau(&self) -> usize {
        self.tau
    }

    /// Depth of vector `i`: it has `2^depth(i)` leaves.
    pub fn depth(&self, i: usize) -> usize {
        if i < self.tau1 { self.k } else { self.k - 1 }
    }

    /// Heap index of leaf `j` of vector `i` (BAVC.PosInTree).
    pub fn pos(&self, i: usize, j: usize) -> usize {
        let h = 1 << (self.k - 1);
        if j < h { self.l - 1 + self.tau * j + i } else { self.l - 1 + self.tau * h + self.tau1 * (j % h) + i }
    }

    /// Vector and leaf index of the leaf at heap index `a`: the inverse of [`Bavc::pos`].
    fn leaf_at(&self, a: usize) -> (usize, usize) {
        let (p, h) = (a - (self.l - 1), 1 << (self.k - 1));
        if p < self.tau * h {
            (p % self.tau, p / self.tau)
        } else {
            let q = p - self.tau * h;
            (q % self.tau1, h + q / self.tau1)
        }
    }

    /// The leaf at the heap index after that of leaf `j` of vector `i`.
    fn next_leaf(&self, (i, j): (usize, usize)) -> (usize, usize) {
        let width = if j < 1 << (self.k - 1) { self.tau } else { self.tau1 };
        if i + 1 < width { (i + 1, j) } else { (0, j + 1) }
    }

    /// The level whose subtrees are hashed separately: about 1024 leaves each, at most 1024 subtrees.
    fn split_level(&self) -> usize {
        (self.l.ilog2() as usize).saturating_sub(10).min(10)
    }

    /// The level of the roots of the pieces of [`Bavc::sums`]: at or below the split level and above every leaf.
    fn piece_level(&self) -> usize {
        (self.l.ilog2() as usize).saturating_sub(self.piece).max(self.split_level())
    }

    /// The nodes below `start` down to the first ones with index `until` or more, left to right, into `out`.
    /// The tree is expanded a level at a time, so that the PRG runs on many nodes at once.
    /// A node without a seed lies above a hidden leaf: its children come from `open`.
    fn descend(&self, start: Node, until: usize, iv: &Iv, open: Option<&Opening>, out: &mut Vec<Node>) {
        out.clear();
        // The level holds the consecutive nodes from `lo` on; `unknown` are those without a seed.
        let (mut lo, mut level, mut next) = (start.0, vec![start.1.unwrap_or_default()], vec![]);
        let mut unknown: Vec<usize> = start.1.is_none().then_some(start.0).into_iter().collect();
        // Nodes with index `until` or more above the last level are right of everything below it.
        let mut right = vec![];
        loop {
            let inner = until.saturating_sub(lo).min(level.len());
            let nodes = (inner..level.len()).map(|k| (lo + k, (!unknown.contains(&(lo + k))).then_some(level[k])));
            if inner == 0 {
                out.extend(nodes);
                out.extend(right.drain(..).rev().flatten());
                return;
            }
            right.push(nodes.collect::<Vec<_>>());
            next.resize(2 * inner, Seed::default());
            prg::prg2(&level[..inner], iv, lo, &mut next);
            let mut below = vec![];
            for &u in unknown.iter().filter(|&&u| u < lo + inner) {
                let open = open.expect("a node without a seed needs an opening");
                for c in [2 * u + 1, 2 * u + 2] {
                    match open.seed(c) {
                        Some(s) => next[c - (2 * lo + 1)] = s,
                        None => below.push(c),
                    }
                }
            }
            (lo, unknown) = (2 * lo + 1, below);
            std::mem::swap(&mut level, &mut next);
        }
    }

    /// The roots of the subtrees that [`Bavc::sums`] hashes separately, left to right. `root` is `None` for the verifier.
    pub fn top(&self, root: Option<Seed>, iv: &Iv, open: Option<&Opening>) -> Vec<Node> {
        let mut out = Vec::with_capacity(1 << self.split_level());
        self.descend((0, root), (1 << self.split_level()) - 1, iv, open, &mut out);
        out
    }

    /// Walks the tree below `top`: hashes all leaf commitments and sums each vector's expanded leaves (`nw` words each)
    /// by the bits of the leaf index. A leaf without a seed is hidden: its commitment is `hidden_coms[vector]` and it is left out of the sums.
    ///
    /// The hash is the hash of one hash per subtree of `top`, each over its leaf commitments from left to right.
    pub fn sums(
        &self,
        top: &[Node],
        iv: &Iv,
        nw: usize,
        open: Option<&Opening>,
        hidden_coms: &[Com],
    ) -> (Com, Vec<Sums>) {
        let out: Vec<Mutex<Sums>> = (0..self.tau)
            .map(|i| Mutex::new(Sums { u: vec![0; nw], cols: vec![vec![0; nw]; self.depth(i)] }))
            .collect();
        // The leaves of vector `i` in a subtree, by consecutive index `js`: one set of partial sums serves them all.
        let sum = |(stream, cur): &mut (Stream, Vec<u64>), (i, (js, seeds)): (usize, &(Vec<u32>, Vec<Seed>))| {
            stream.start(self.depth(i), if nw > LONG_ROW { LOCAL_LONG } else { LOCAL });
            // Aligned groups of consecutive leaves are summed together, the others leaf by leaf.
            let mut at = 0;
            while at < js.len() {
                let (j, rest) = (js[at] as usize, &js[at..]);
                let group = stream.c >= GROUP_BITS
                    && j.is_multiple_of(GROUP)
                    && rest.len() >= GROUP
                    && rest[GROUP - 1] as usize == j + GROUP - 1;
                let n = if group {
                    GROUP
                } else {
                    1 + rest[1..].iter().take(GROUP - 1).take_while(|&&j| !(j as usize).is_multiple_of(GROUP)).count()
                };
                let cur = &mut cur[..n * nw];
                prg::expand(&seeds[at..at + n], iv, leaf_tweak(i), nw, cur);
                if group {
                    stream.push_group(j, cur, &out[i]);
                } else {
                    for (&j, cur) in rest[..n].iter().zip(cur.chunks_mut(nw)) {
                        stream.push(j as usize, cur, &out[i]);
                    }
                }
                at += n;
            }
            stream.finish(&out[i]);
        };
        // The leaves below one node of the tree: their commitments go to `hasher`, their expansions to the sums.
        let piece = |node: Node, hasher: &mut blake3::Hasher, nodes: &mut Vec<Node>| {
            self.descend(node, self.l - 1, iv, open, nodes);
            let (mut known, mut hidden) = (Vec::with_capacity(nodes.len()), vec![]);
            let mut by_vec = vec![(vec![], vec![]); self.tau];
            let mut prev = (usize::MAX, (0, 0));
            for (n, &(a, seed)) in nodes.iter().enumerate() {
                let (i, j) = if a == prev.0.wrapping_add(1) { self.next_leaf(prev.1) } else { self.leaf_at(a) };
                prev = (a, (i, j));
                match seed {
                    Some(s) => {
                        known.push((i, j, s));
                        by_vec[i].0.push(j as u32);
                        by_vec[i].1.push(s);
                    }
                    None => hidden.push((n, i)),
                }
            }
            // The vectors in parallel, and with the hash: enough pieces of work even when `top` has few subtrees.
            let hash = || {
                let mut coms = vec![Com::default(); known.len()];
                hash::leaf_coms(iv, &known, &mut coms);
                for (n, i) in hidden {
                    coms.insert(n, hidden_coms[i]);
                }
                hasher.update(coms.as_flattened());
            };
            let init = || (Stream::new(), vec![0u64; GROUP * nw]);
            rayon::join(hash, || by_vec.par_iter().enumerate().for_each_init(init, sum));
        };
        let below = (1 << self.piece_level()) - 1;
        let hashes: Vec<Com> = top
            .par_iter()
            .map(|&node| {
                let (mut pieces, mut nodes, mut hasher) = (vec![], vec![], blake3::Hasher::new());
                self.descend(node, below, iv, open, &mut pieces);
                for &p in &pieces {
                    piece(p, &mut hasher, &mut nodes);
                }
                *hasher.finalize().as_bytes()
            })
            .collect();
        (*blake3::hash(hashes.as_flattened()).as_bytes(), out.into_iter().map(|m| m.into_inner().unwrap()).collect())
    }

    /// The hidden leaves (`hidden[i]` in vector `i`) and their ancestors, in increasing order.
    fn marked(&self, hidden: &[usize]) -> Vec<usize> {
        let mut m = Vec::with_capacity(hidden.len() * (self.l.ilog2() as usize + 2));
        for (i, &j) in hidden.iter().enumerate() {
            let mut a = self.pos(i, j);
            m.push(a);
            while a > 0 {
                a = (a - 1) / 2;
                m.push(a);
            }
        }
        m.sort_unstable();
        m.dedup();
        m
    }

    /// Nodes to reveal, bottom-up: the unmarked child of every node with exactly one marked child.
    fn revealed<'a>(&'a self, m: &'a [usize]) -> impl Iterator<Item = usize> + 'a {
        let has = move |a: usize| m.binary_search(&a).is_ok();
        m.iter()
            .rev()
            .filter(move |&&a| a < self.l - 1 && has(2 * a + 1) != has(2 * a + 2))
            .map(move |&a| 2 * a + 1 + has(2 * a + 1) as usize)
    }

    /// Number of seeds that opening all but `hidden` reveals: each marked inner node reveals those of its two
    /// children that are not marked, so `2 (M - tau) - (M - 1)` of them for `M` marked nodes. Grinding asks
    /// this of many Deltas, so the marked nodes are counted a level at a time, without the list of them.
    pub fn open_size(&self, hidden: &[usize]) -> usize {
        let mut level: Vec<usize> = hidden.iter().enumerate().map(|(i, &j)| self.pos(i, j)).collect();
        let mut m = 1;
        loop {
            level.sort_unstable();
            level.dedup();
            let deepest = level[level.len() - 1];
            if deepest == 0 {
                return m + 1 - 2 * self.tau;
            }
            // Replace the nodes of the deepest level by their parents.
            let start = (1 << (deepest + 1).ilog2()) - 1;
            for a in level.iter_mut().filter(|a| **a >= start) {
                m += 1;
                *a = (*a - 1) / 2;
            }
        }
    }

    /// Seed of node `a`, from the root.
    #[cfg(test)]
    pub fn node_seed(&self, root: &Seed, iv: &Iv, a: usize) -> Seed {
        let mut path = vec![a];
        while *path.last().unwrap() > 0 {
            path.push((path.last().unwrap() - 1) / 2);
        }
        let mut s = *root;
        for w in path.windows(2).rev() {
            let (l, r) = prg2(&s, iv, w[1]);
            s = if w[0] == 2 * w[1] + 1 { l } else { r };
        }
        s
    }

    /// The seeds that open all leaves but `hidden`, and the seeds of the hidden leaves.
    /// One walk down the marked nodes: every seed revealed or hidden is a child of one.
    pub fn open(&self, root: &Seed, iv: &Iv, hidden: &[usize]) -> (Vec<Seed>, Vec<Seed>) {
        let m = self.marked(hidden);
        // The children of each marked node, in the order of `m`, where parents come first.
        let mut kids: Vec<(Seed, Seed)> = Vec::with_capacity(m.len());
        let seed = |kids: &[(Seed, Seed)], a: usize| {
            let p = (a - 1) / 2;
            let k = kids[m.binary_search(&p).expect("the parent of a marked node or of a revealed one is marked")];
            if a == 2 * p + 1 { k.0 } else { k.1 }
        };
        for &a in &m {
            let s = if a == 0 { *root } else { seed(&kids, a) };
            kids.push(if a < self.l - 1 { prg2(&s, iv, a) } else { Default::default() });
        }
        let open = self.revealed(&m).map(|a| seed(&kids, a)).collect();
        (open, hidden.iter().enumerate().map(|(i, &j)| seed(&kids, self.pos(i, j))).collect())
    }

    /// Reads an opening of all leaves but `hidden`. `None` if it has the wrong number of seeds.
    pub fn opening(&self, seeds: &[Seed], hidden: &[usize]) -> Option<Opening> {
        let marked = self.marked(hidden);
        let mut at: Vec<(usize, Seed)> = self.revealed(&marked).zip(seeds).map(|(a, s)| (a, *s)).collect();
        if at.len() != seeds.len() || self.revealed(&marked).count() != seeds.len() {
            return None;
        }
        at.sort_unstable_by_key(|x| x.0);
        Some(Opening { marked, seeds: at })
    }
}

impl Opening {
    /// Seed of a child of a marked node: `None` if it is marked too.
    fn seed(&self, a: usize) -> Option<Seed> {
        match self.seeds.binary_search_by_key(&a, |x| x.0) {
            Ok(n) => Some(self.seeds[n].1),
            Err(_) => {
                debug_assert!(self.marked.binary_search(&a).is_ok());
                None
            }
        }
    }
}

/// Bits `from..to` of a bit string (multiples of 128) as 128-bit chunks.
pub fn chunks(words: &[u64], from: usize, to: usize) -> Vec<u128> {
    (from / 128..to / 128).map(|c| words[2 * c] as u128 | (words[2 * c + 1] as u128) << 64).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prg::ctr_block;
    use aes::Aes128;
    use aes::cipher::{Array, BlockCipherEncrypt, KeyInit};

    /// FIPS-197 C.1, whichever AES backend the CPU gets.
    #[test]
    fn aes_known_answer() {
        let c = Aes128::new(&Array(core::array::from_fn(|i| i as u8)));
        let mut b = Array(core::array::from_fn(|i| (i as u8) * 0x11));
        c.encrypt_block(&mut b);
        assert_eq!(
            b.0,
            [0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a]
        );
    }
    #[test]
    fn ctr_block_adds_tweak_and_counter() {
        let mut iv = [0u8; 16];
        iv[0..4].copy_from_slice(&u32::MAX.to_le_bytes());
        iv[12..16].copy_from_slice(&5u32.to_le_bytes());
        let b = ctr_block(&iv, 7, 1);
        assert_eq!(&b[0..4], &0u32.to_le_bytes()); // wraps modulo 2^32, no carry
        assert_eq!(&b[4..12], &[0u8; 8]);
        assert_eq!(&b[12..16], &12u32.to_le_bytes());
    }

    /// Every leaf by brute force: its seed from the root, and its expansion.
    fn leaves(b: &Bavc, root: &Seed, iv: &Iv, nw: usize) -> Vec<Vec<(Seed, Vec<u64>)>> {
        (0..b.tau)
            .map(|i| {
                (0..1 << b.depth(i))
                    .map(|j| {
                        let s = b.node_seed(root, iv, b.pos(i, j));
                        let mut r = vec![0u64; nw];
                        expand_leaf(&s, iv, leaf_tweak(i), &mut r);
                        (s, r)
                    })
                    .collect()
            })
            .collect()
    }

    /// The hash of the leaf commitments by its definition: the hash of one hash per subtree at the split level,
    /// over the commitments of its leaves from left to right.
    fn com_hash(b: &Bavc, root: &Seed, iv: &Iv) -> Com {
        fn coms(b: &Bavc, root: &Seed, iv: &Iv, a: usize, out: &mut Vec<u8>) {
            if a < b.l - 1 {
                coms(b, root, iv, 2 * a + 1, out);
                coms(b, root, iv, 2 * a + 2, out);
            } else {
                let (i, j) = b.leaf_at(a);
                out.extend(leaf_com(iv, i, j, &b.node_seed(root, iv, a)));
            }
        }
        let s = b.split_level();
        let mut hashes = vec![];
        for a in (1 << s) - 1..(2 << s) - 1 {
            let mut c = vec![];
            coms(b, root, iv, a, &mut c);
            hashes.extend(blake3::hash(&c).as_bytes());
        }
        *blake3::hash(&hashes).as_bytes()
    }

    /// The streamed sums match their definition, for the prover and, with hidden leaves, for the verifier;
    /// both get the same hash of the leaf commitments.
    #[test]
    fn bavc_roundtrip() {
        // Also with subtrees expanded in pieces of a few leaves.
        for (tau, bits, piece) in [
            (16, 120, 13),
            (22, 120, 2),
            (11, 116, 13),
            (6, 20, 13),
            (5, 17, 2),
            (4, 44, 13),
            (4, 44, 3),
            (7, 7, 1),
            (3, 37, 2),
        ] {
            let b = Bavc { piece, ..Bavc::new(tau, bits) };
            assert_eq!(b.piece_level() > b.split_level(), piece < 10);
            assert_eq!((0..tau).map(|i| b.depth(i)).sum::<usize>(), bits);
            // Every leaf position is used exactly once.
            let mut seen = vec![false; 2 * b.l - 1];
            for i in 0..tau {
                for j in 0..1 << b.depth(i) {
                    assert!(!std::mem::replace(&mut seen[b.pos(i, j)], true));
                    assert_eq!(b.leaf_at(b.pos(i, j)), (i, j));
                }
            }
            assert!(seen[b.l - 1..].iter().all(|&x| x));
            for a in b.l - 1..2 * b.l - 2 {
                assert_eq!(b.next_leaf(b.leaf_at(a)), b.leaf_at(a + 1));
            }
            let (iv, root, nw) = ([3u8; 16], [7u8; 16], 3);
            let all = leaves(&b, &root, &iv, nw);
            let sum = |i: usize, f: &dyn Fn(usize) -> bool| {
                let mut acc = vec![0u64; nw];
                all[i].iter().enumerate().filter(|(j, _)| f(*j)).for_each(|(_, (_, r))| xor(&mut acc, r));
                acc
            };
            let (h_com, sums) = b.sums(&b.top(Some(root), &iv, None), &iv, nw, None, &[]);
            assert_eq!(h_com, com_hash(&b, &root, &iv));
            for (i, s) in sums.iter().enumerate() {
                assert_eq!(s.u, sum(i, &|_| true));
                for (bit, col) in s.cols.iter().enumerate() {
                    assert_eq!(*col, sum(i, &|j| j >> bit & 1 == 1), "tau {tau} vector {i} bit {bit}");
                }
            }
            for seed in 0..20usize {
                let hidden: Vec<usize> = (0..tau).map(|i| (seed * 2654435761 + i * 97) % (1 << b.depth(i))).collect();
                let (open, hidden_seeds) = b.open(&root, &iv, &hidden);
                assert_eq!(open.len(), b.open_size(&hidden));
                assert!(hidden.iter().enumerate().all(|(i, &j)| hidden_seeds[i] == all[i][j].0));
                assert!(open.len() <= bits);
                let coms: Vec<Com> =
                    hidden.iter().enumerate().map(|(i, &j)| leaf_com(&iv, i, j, &all[i][j].0)).collect();
                let op = b.opening(&open, &hidden).unwrap();
                let (h2, vs) = b.sums(&b.top(None, &iv, Some(&op)), &iv, nw, Some(&op), &coms);
                assert_eq!(h2, h_com);
                for (i, s) in vs.iter().enumerate() {
                    assert_eq!(s.u, sum(i, &|j| j != hidden[i]));
                    for (bit, col) in s.cols.iter().enumerate() {
                        assert_eq!(*col, sum(i, &|j| j != hidden[i] && j >> bit & 1 == 1));
                    }
                }
                assert!(b.opening(&open[1..], &hidden).is_none());
                // Another hidden-leaf commitment or another seed changes the hash.
                let mut bad = coms.clone();
                bad[seed % tau][0] ^= 1;
                assert_ne!(b.sums(&b.top(None, &iv, Some(&op)), &iv, nw, Some(&op), &bad).0, h_com);
                let mut bad = open.clone();
                bad[seed % open.len()][5] ^= 1;
                let op = b.opening(&bad, &hidden).unwrap();
                assert_ne!(b.sums(&b.top(None, &iv, Some(&op)), &iv, nw, Some(&op), &coms).0, h_com);
            }
        }
    }
}
