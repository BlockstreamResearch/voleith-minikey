//! VOLE-in-the-head: one GGM tree as a batch of tau all-but-one vector commitments, and
//! their conversion into a VOLE correlation q = v + u * Delta over GF(2^128).
use aes::cipher::{Array, BlockCipherEncrypt, KeyInit};
use aes::Aes128;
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

/// AES-CTR block `j` under tweak `twk`: the IV with `twk` added to its upper 32-bit word and `j` to its lower one.
#[inline]
fn ctr_block(iv: &Iv, twk: u32, j: u32) -> aes::Block {
    let word = |i: usize| u32::from_le_bytes(iv[4 * i..4 * i + 4].try_into().unwrap());
    let mut b = [0u8; 16];
    b[0..4].copy_from_slice(&word(0).wrapping_add(j).to_le_bytes());
    b[4..12].copy_from_slice(&iv[4..12]);
    b[12..16].copy_from_slice(&word(3).wrapping_add(twk).to_le_bytes());
    Array(b)
}

/// Length-doubling PRG for GGM node `node`: two blocks of the tweakable PRG with tweak `node`.
#[inline]
fn prg2(seed: &Seed, iv: &Iv, node: usize) -> (Seed, Seed) {
    let c = Aes128::new(&Array(*seed));
    let mut b = [ctr_block(iv, node as u32, 0), ctr_block(iv, node as u32, 1)];
    c.encrypt_blocks(&mut b);
    (b[0].into(), b[1].into())
}

/// Expands a leaf seed into `out` (AES-CTR under the leaf seed, tweak `twk`).
pub fn expand_leaf(seed: &Seed, iv: &Iv, twk: u32, out: &mut [u64]) {
    let c = Aes128::new(&Array(*seed));
    // `out` may hold an odd number of words: the last block fills half a pair.
    for (n, words) in out.chunks_mut(16).enumerate() {
        let mut blocks: [aes::Block; 8] = std::array::from_fn(|j| ctr_block(iv, twk, (8 * n + j) as u32));
        let nblk = words.len().div_ceil(2);
        c.encrypt_blocks(&mut blocks[..nblk]);
        for (w, x) in words.iter_mut().zip(blocks.iter().flat_map(|b| b.chunks(8))) {
            *w = u64::from_le_bytes(x.try_into().unwrap());
        }
    }
}

/// Commitment to leaf `leaf` of vector `tree`.
pub fn leaf_com(iv: &Iv, tree: usize, leaf: usize, seed: &Seed) -> Com {
    let mut buf = [0u8; 60];
    buf[..20].copy_from_slice(b"minikey-voleith leaf");
    buf[20..36].copy_from_slice(iv);
    buf[36..40].copy_from_slice(&(tree as u32).to_le_bytes());
    buf[40..44].copy_from_slice(&(leaf as u32).to_le_bytes());
    buf[44..].copy_from_slice(seed);
    *blake3::hash(&buf).as_bytes()
}

fn xor(a: &mut [u64], b: &[u64]) {
    a.iter_mut().zip(b).for_each(|(x, y)| *x ^= y);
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
        if y != self.next {
            self.end_run(&mut out.lock().unwrap());
        }
        self.next = y + 1;
        let mut b = 0;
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
/// Paths to hidden leaves that merge share their openings. The tree is never stored: it is walked depth-first.
pub struct Bavc {
    tau: usize,
    /// Depth of the larger vectors (`2^k` leaves); the others have `2^(k-1)`.
    k: usize,
    /// Number of larger vectors; they come first.
    tau1: usize,
    /// Total number of leaves.
    l: usize,
}

impl Bavc {
    /// Splits `bits` challenge bits over `tau` vectors.
    pub fn new(tau: usize, bits: usize) -> Bavc {
        let (k, tau1) = (bits / tau + 1, bits % tau);
        let l = (tau1 << k) + ((tau - tau1) << (k - 1));
        Bavc { tau, k, tau1, l }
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
        if j < h {
            self.l - 1 + self.tau * j + i
        } else {
            self.l - 1 + self.tau * h + self.tau1 * (j % h) + i
        }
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

    /// The level whose subtrees are walked in parallel: about 1024 leaves each, at most 1024 subtrees.
    fn split_level(&self) -> usize {
        (self.l.ilog2() as usize).saturating_sub(10).min(10)
    }

    /// Depth-first walk, left to right, from node `a` down to the first nodes with index `until` or more, which go to `emit`.
    /// A node without a seed lies above a hidden leaf: its children come from `open`.
    fn walk<E: FnMut(usize, Option<&Seed>)>(&self, start: Node, until: usize, iv: &Iv, open: Option<&Opening>, stack: &mut Vec<Node>, mut emit: E) {
        stack.clear();
        stack.push(start);
        while let Some((a, seed)) = stack.pop() {
            if a >= until {
                emit(a, seed.as_ref());
                continue;
            }
            let (l, r) = (2 * a + 1, 2 * a + 2);
            match seed {
                Some(s) => {
                    let (sl, sr) = prg2(&s, iv, a);
                    stack.push((r, Some(sr)));
                    stack.push((l, Some(sl)));
                }
                None => {
                    let open = open.expect("a node without a seed needs an opening");
                    stack.push((r, open.seed(r)));
                    stack.push((l, open.seed(l)));
                }
            }
        }
    }

    /// The roots of the subtrees that [`Bavc::sums`] walks in parallel, left to right. `root` is `None` for the verifier.
    pub fn top(&self, root: Option<Seed>, iv: &Iv, open: Option<&Opening>) -> Vec<Node> {
        let mut out = Vec::with_capacity(1 << self.split_level());
        self.walk((0, root), (1 << self.split_level()) - 1, iv, open, &mut Vec::new(), |a, s| out.push((a, s.copied())));
        out
    }

    /// Walks the tree below `top`: hashes all leaf commitments and sums each vector's expanded leaves (`nw` words each)
    /// by the bits of the leaf index. A leaf without a seed is hidden: its commitment is `hidden_coms[vector]` and it is left out of the sums.
    ///
    /// The hash is the hash of one hash per subtree of `top`, each over its leaf commitments from left to right.
    pub fn sums(&self, top: &[Node], iv: &Iv, nw: usize, open: Option<&Opening>, hidden_coms: &[Com]) -> (Com, Vec<Sums>) {
        let out: Vec<Mutex<Sums>> =
            (0..self.tau).map(|i| Mutex::new(Sums { u: vec![0; nw], cols: vec![vec![0; nw]; self.depth(i)] })).collect();
        // Leaf seeds are gathered in batches, so that the vectors of a batch can be summed one after the other
        // with a single set of partial sums.
        const BATCH: usize = 2048;
        let sum_batch = |stream: &mut Stream, cur: &mut [u64], leaves: &mut Vec<(u32, u32, Seed)>| {
            for (i, out) in out.iter().enumerate() {
                stream.start(self.depth(i), if nw > LONG_ROW { LOCAL_LONG } else { LOCAL });
                for (_, j, seed) in leaves.iter().filter(|x| x.0 as usize == i) {
                    expand_leaf(seed, iv, leaf_tweak(i), cur);
                    stream.push(*j as usize, cur, out);
                }
                stream.finish(out);
            }
            leaves.clear();
        };
        let init = || (Stream::new(), vec![0u64; nw], Vec::new(), Vec::with_capacity(BATCH));
        let hashes: Vec<Com> = top
            .par_iter()
            .map_init(init, |(stream, cur, stack, leaves), &node| {
                let mut h = blake3::Hasher::new();
                self.walk(node, self.l - 1, iv, open, stack, |a, seed| {
                    let (i, j) = self.leaf_at(a);
                    match seed {
                        Some(seed) => {
                            h.update(&leaf_com(iv, i, j, seed));
                            leaves.push((i as u32, j as u32, *seed));
                            if leaves.len() == BATCH {
                                sum_batch(stream, cur, leaves);
                            }
                        }
                        None => {
                            h.update(&hidden_coms[i]);
                        }
                    }
                });
                sum_batch(stream, cur, leaves);
                *h.finalize().as_bytes()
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
        m.iter().rev().filter(move |&&a| a < self.l - 1 && has(2 * a + 1) != has(2 * a + 2)).map(move |&a| 2 * a + 1 + has(2 * a + 1) as usize)
    }

    /// Number of seeds that opening all but `hidden` reveals.
    pub fn open_size(&self, hidden: &[usize]) -> usize {
        self.revealed(&self.marked(hidden)).count()
    }

    /// Seed of node `a`, from the root.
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

    /// The seeds that open all leaves but `hidden`.
    pub fn open(&self, root: &Seed, iv: &Iv, hidden: &[usize]) -> Vec<Seed> {
        self.revealed(&self.marked(hidden)).map(|a| self.node_seed(root, iv, a)).collect()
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

/// 64x64 bit-matrix transpose in place (row i bit j  <->  row j bit i).
pub fn transpose64(a: &mut [u64; 64]) {
    let mut j = 32;
    let mut m: u64 = 0x0000_0000_FFFF_FFFF;
    while j != 0 {
        let mut k = 0;
        while k < 64 {
            let t = ((a[k] >> j) ^ a[k + j]) & m;
            a[k + j] ^= t;
            a[k] ^= t << j;
            k = (k + j + 1) & !j;
        }
        j >>= 1;
        m ^= m << j;
    }
}

/// Rows 0..nrows (multiple of 64) of the 128 columns: row r is a u128 whose bit b is bit r of column b.
pub fn columns_to_rows(cols: &[Vec<u64>], nrows: usize) -> Vec<u128> {
    assert_eq!(cols.len(), 128);
    let mut rows = vec![0u128; nrows];
    rows.chunks_mut(64).enumerate().for_each(|(w, out)| {
        for half in 0..2 {
            let mut m = [0u64; 64];
            for i in 0..64 {
                m[i] = cols[half * 64 + i][w];
            }
            transpose64(&mut m);
            for r in 0..64 {
                out[r] |= (m[r] as u128) << (64 * half);
            }
        }
    });
    rows
}

#[cfg(test)]
mod tests {
    use super::*;

    /// FIPS-197 C.1, whichever AES backend the CPU gets.
    #[test]
    fn aes_known_answer() {
        let c = Aes128::new(&Array(core::array::from_fn(|i| i as u8)));
        let mut b = Array(core::array::from_fn(|i| (i as u8) * 0x11));
        c.encrypt_block(&mut b);
        assert_eq!(b.0, [0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a]);
    }
    #[test]
    fn transpose_is_correct() {
        let mut a = [0u64; 64];
        for (i, x) in a.iter_mut().enumerate() {
            *x = (i as u64).wrapping_mul(0x9E3779B97F4A7C15) ^ (i as u64) << 7;
        }
        let orig = a;
        transpose64(&mut a);
        for (i, row) in a.iter().enumerate() {
            for (j, o) in orig.iter().enumerate() {
                assert_eq!((row >> j) & 1, (o >> i) & 1);
            }
        }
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

    /// The streamed sums match their definition, for the prover and, with hidden leaves, for the verifier;
    /// both get the same hash of the leaf commitments.
    #[test]
    fn bavc_roundtrip() {
        for (tau, bits) in [(16, 120), (11, 116), (6, 20), (5, 17), (4, 44), (7, 7), (3, 37)] {
            let b = Bavc::new(tau, bits);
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
            let (iv, root, nw) = ([3u8; 16], [7u8; 16], 3);
            let all = leaves(&b, &root, &iv, nw);
            let sum = |i: usize, f: &dyn Fn(usize) -> bool| {
                let mut acc = vec![0u64; nw];
                all[i].iter().enumerate().filter(|(j, _)| f(*j)).for_each(|(_, (_, r))| xor(&mut acc, r));
                acc
            };
            let (h_com, sums) = b.sums(&b.top(Some(root), &iv, None), &iv, nw, None, &[]);
            for (i, s) in sums.iter().enumerate() {
                assert_eq!(s.u, sum(i, &|_| true));
                for (bit, col) in s.cols.iter().enumerate() {
                    assert_eq!(*col, sum(i, &|j| j >> bit & 1 == 1), "tau {tau} vector {i} bit {bit}");
                }
            }
            for seed in 0..20usize {
                let hidden: Vec<usize> = (0..tau).map(|i| (seed * 2654435761 + i * 97) % (1 << b.depth(i))).collect();
                let open = b.open(&root, &iv, &hidden);
                assert_eq!(open.len(), b.open_size(&hidden));
                assert!(open.len() <= bits);
                let coms: Vec<Com> = hidden.iter().enumerate().map(|(i, &j)| leaf_com(&iv, i, j, &all[i][j].0)).collect();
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
