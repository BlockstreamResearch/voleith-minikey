//! VOLE-in-the-head: one GGM tree as a batch of tau all-but-one vector commitments, and
//! their conversion into a VOLE correlation q = v + u * Delta over GF(2^128).
use aes::cipher::{Array, BlockCipherEncrypt, KeyInit};
use aes::Aes128;
use rayon::prelude::*;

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
    let nblk = out.len().div_ceil(2);
    let mut blocks: Vec<aes::Block> =
        (0..nblk).map(|j| ctr_block(iv, twk, j as u32)).collect();
    c.encrypt_blocks(&mut blocks);
    for (w, x) in out.iter_mut().zip(blocks.iter().flat_map(|b| b.chunks(8))) {
        *w = u64::from_le_bytes(x.try_into().unwrap());
    }
}

/// Commitment to leaf `leaf` of vector `tree`.
pub fn leaf_com(iv: &Iv, tree: usize, leaf: usize, seed: &Seed) -> Com {
    let mut h = blake3::Hasher::new();
    h.update(b"minikey-voleith leaf");
    h.update(iv);
    h.update(&(tree as u32).to_le_bytes());
    h.update(&(leaf as u32).to_le_bytes());
    h.update(seed);
    *h.finalize().as_bytes()
}

/// FAEST v2 batch all-but-one vector commitment: one GGM tree whose `L = sum N_i` leaves are interleaved over the `tau` vectors, in heap layout.
/// Paths to hidden leaves that merge share their openings.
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

    /// Expands the whole tree from its root, one level at a time.
    pub fn expand(&self, root: Seed, iv: &Iv) -> Vec<Seed> {
        let mut t = vec![[0u8; 16]; 2 * self.l - 1];
        t[0] = root;
        let mut lo = 0;
        while lo < self.l - 1 {
            let hi = (2 * lo + 1).min(self.l - 1);
            let (head, tail) = t.split_at_mut(2 * lo + 1);
            tail[..2 * (hi - lo)].par_chunks_mut(2).enumerate().for_each(|(x, ch)| {
                (ch[0], ch[1]) = prg2(&head[lo + x], iv, lo + x);
            });
            lo = 2 * lo + 1;
        }
        t
    }

    /// The leaf seeds of vector `i`, from a full tree.
    pub fn leaves(&self, t: &[Seed], i: usize) -> Vec<Seed> {
        (0..1 << self.depth(i)).map(|j| t[self.pos(i, j)]).collect()
    }

    /// Marks the hidden leaves (`hidden[i]` in vector `i`) and their ancestors.
    fn marks(&self, hidden: &[usize]) -> Vec<bool> {
        let mut m = vec![false; 2 * self.l - 1];
        for (i, &j) in hidden.iter().enumerate() {
            m[self.pos(i, j)] = true;
        }
        for a in (0..self.l - 1).rev() {
            m[a] = m[2 * a + 1] || m[2 * a + 2];
        }
        m
    }

    /// Nodes to reveal, bottom-up: the unmarked child of every node with exactly one marked child.
    fn revealed(&self, m: &[bool]) -> impl Iterator<Item = usize> {
        (0..self.l - 1).rev().filter(move |&a| m[2 * a + 1] != m[2 * a + 2]).map(move |a| 2 * a + 1 + m[2 * a + 1] as usize)
    }

    /// Number of seeds that opening all but `hidden` reveals.
    pub fn open_size(&self, hidden: &[usize]) -> usize {
        self.revealed(&self.marks(hidden)).count()
    }

    /// The seeds that open all leaves but `hidden`.
    pub fn open(&self, t: &[Seed], hidden: &[usize]) -> Vec<Seed> {
        self.revealed(&self.marks(hidden)).map(|a| t[a]).collect()
    }

    /// Rebuilds every leaf but the hidden ones from an opening. Returns, per vector, its leaves with the hidden one set to zero,
    /// or `None` if the opening has the wrong number of seeds.
    pub fn reconstruct(&self, opening: &[Seed], hidden: &[usize], iv: &Iv) -> Option<Vec<Vec<Seed>>> {
        let m = self.marks(hidden);
        let mut t: Vec<Option<Seed>> = vec![None; 2 * self.l - 1];
        let mut it = opening.iter();
        for a in self.revealed(&m) {
            t[a] = Some(*it.next()?);
        }
        if it.next().is_some() {
            return None;
        }
        let mut lo = 0;
        while lo < self.l - 1 {
            let hi = (2 * lo + 1).min(self.l - 1);
            let (head, tail) = t.split_at_mut(2 * lo + 1);
            tail[..2 * (hi - lo)].par_chunks_mut(2).enumerate().for_each(|(x, ch)| {
                if let Some(s) = head[lo + x] {
                    let (a, b) = prg2(&s, iv, lo + x);
                    (ch[0], ch[1]) = (Some(a), Some(b));
                }
            });
            lo = 2 * lo + 1;
        }
        Some(
            (0..self.tau)
                .map(|i| (0..1 << self.depth(i)).map(|j| t[self.pos(i, j)].unwrap_or([0; 16])).collect())
                .collect(),
        )
    }
}

/// From leaf vectors r_x (each `nw` words), computes u = sum r_x and the k columns
/// V_b = sum_{x: bit b of x} r_x. Streams the leaves depth-first in parallel chunks, keeping one partial sum per level,
/// so only `k + 1` rows per chunk are live. `get(x, out)` writes r_x into `out`.
pub fn convert<G: Fn(usize, &mut [u64]) + Sync>(k: usize, nw: usize, get: G) -> (Vec<u64>, Vec<Vec<u64>>) {
    // Chunks of 2^c leaves: enough of them to keep every thread busy.
    let c = k.saturating_sub(6).max(k.min(4));
    let xor = |a: &mut [u64], b: &[u64]| a.iter_mut().zip(b).for_each(|(x, y)| *x ^= y);
    let zero = || (vec![0u64; nw], vec![vec![0u64; nw]; k]);
    (0..1usize << (k - c))
        .into_par_iter()
        .map(|ch| {
            let (mut u, mut cols) = zero();
            // stack[b]: sum of the pending left sibling at level b.
            let mut stack = vec![vec![0u64; nw]; c];
            let mut cur = vec![0u64; nw];
            for y in 0..1usize << c {
                get(ch << c | y, &mut cur);
                let mut b = 0;
                while b < c && y >> b & 1 == 1 {
                    xor(&mut cols[b], &cur);
                    xor(&mut cur, &stack[b]);
                    b += 1;
                }
                if b < c {
                    std::mem::swap(&mut stack[b], &mut cur);
                } else {
                    // `cur` is the sum of the whole chunk.
                    for (b, col) in cols.iter_mut().enumerate().skip(c) {
                        if ch >> (b - c) & 1 == 1 {
                            xor(col, &cur);
                        }
                    }
                    u = std::mem::take(&mut cur);
                    cur = vec![0u64; nw];
                }
            }
            (u, cols)
        })
        .reduce(zero, |(mut u, mut cols), (u2, cols2)| {
            xor(&mut u, &u2);
            cols.iter_mut().zip(&cols2).for_each(|(a, b)| xor(a, b));
            (u, cols)
        })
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
    rows.par_chunks_mut(64).enumerate().for_each(|(w, out)| {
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
    /// The streamed sums equal u = sum r_x and V_b = sum of r_x with bit b of x set.
    #[test]
    fn convert_matches_definition() {
        let r = |x: usize, w: usize| (x as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(w as u32);
        for k in [1, 3, 4, 5, 9, 12] {
            let nw = 3;
            let (u, cols) = convert(k, nw, |x, out| out.iter_mut().enumerate().for_each(|(w, o)| *o = r(x, w)));
            let sum = |f: &dyn Fn(usize) -> bool| (0..nw).map(|w| (0..1 << k).filter(|&x| f(x)).fold(0, |a, x| a ^ r(x, w))).collect::<Vec<_>>();
            assert_eq!(u, sum(&|_| true));
            for (b, col) in cols.iter().enumerate() {
                assert_eq!(*col, sum(&|x| x >> b & 1 == 1), "k {k} bit {b}");
            }
        }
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

    #[test]
    fn bavc_roundtrip() {
        for (tau, bits) in [(16, 120), (11, 120), (6, 20), (5, 17)] {
            let b = Bavc::new(tau, bits);
            assert_eq!((0..tau).map(|i| b.depth(i)).sum::<usize>(), bits);
            // Every leaf position is used exactly once.
            let mut seen = vec![false; 2 * b.l - 1];
            for i in 0..tau {
                for j in 0..1 << b.depth(i) {
                    assert!(!std::mem::replace(&mut seen[b.pos(i, j)], true));
                }
            }
            assert!(seen[b.l - 1..].iter().all(|&x| x));
            let iv = [3u8; 16];
            let t = b.expand([7u8; 16], &iv);
            for seed in 0..20usize {
                let hidden: Vec<usize> = (0..tau).map(|i| (seed * 2654435761 + i * 97) % (1 << b.depth(i))).collect();
                let open = b.open(&t, &hidden);
                assert_eq!(open.len(), b.open_size(&hidden));
                assert!(open.len() <= bits);
                let rec = b.reconstruct(&open, &hidden, &iv).unwrap();
                for i in 0..tau {
                    let leaves = b.leaves(&t, i);
                    for (j, l) in leaves.iter().enumerate() {
                        if j == hidden[i] {
                            assert_eq!(rec[i][j], [0; 16]);
                        } else {
                            assert_eq!(rec[i][j], *l);
                        }
                    }
                }
                assert!(b.reconstruct(&open[1..], &hidden, &iv).is_none());
            }
        }
    }
}
