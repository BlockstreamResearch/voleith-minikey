#![allow(deprecated)] // generic-array 0.14, as re-exported by aes 0.8
//! VOLE-in-the-head: tau GGM trees, all-but-one vector commitments, and their
//! conversion into a VOLE correlation q = v + u * Delta over GF(2^128).
use aes::cipher::{generic_array::GenericArray, BlockEncrypt, KeyInit};
use aes::Aes128;
use rayon::prelude::*;

pub type Seed = [u8; 16];
pub type Com = [u8; 32];

/// Split of `bits` Delta bits over tau trees (tree `i` has `2^k[i]` leaves), larger trees first.
pub fn tree_depths(tau: usize, bits: usize) -> Vec<usize> {
    let base = bits / tau;
    let extra = bits % tau;
    (0..tau).map(|i| base + (i < extra) as usize).collect()
}

/// Length-doubling PRG for GGM nodes: AES under the node seed on two constants.
#[inline]
fn prg2(seed: &Seed) -> (Seed, Seed) {
    let c = Aes128::new(GenericArray::from_slice(seed));
    let mut b = [GenericArray::from([0u8; 16]), GenericArray::from([0u8; 16])];
    b[1][0] = 1;
    c.encrypt_blocks(&mut b);
    (b[0].into(), b[1].into())
}

/// Expands a leaf seed into `nw` 64-bit words (AES-CTR under the leaf seed; the counter
/// has its top bit set so it never collides with the GGM constants).
pub fn expand_leaf(seed: &Seed, out: &mut [u64]) {
    let c = Aes128::new(GenericArray::from_slice(seed));
    // `out` may hold an odd number of words: the last block fills half a pair.
    let nblk = out.len().div_ceil(2);
    let mut blocks: Vec<GenericArray<u8, aes::cipher::consts::U16>> = (0..nblk)
        .map(|j| {
            let ctr: u128 = (1u128 << 127) | j as u128;
            GenericArray::from(ctr.to_le_bytes())
        })
        .collect();
    c.encrypt_blocks(&mut blocks);
    for (w, x) in out.iter_mut().zip(blocks.iter().flat_map(|b| b.chunks(8))) {
        *w = u64::from_le_bytes(x.try_into().unwrap());
    }
}

pub fn leaf_com(salt: &[u8; 32], tree: usize, leaf: usize, seed: &Seed) -> Com {
    let mut h = blake3::Hasher::new();
    h.update(b"minikey-voleith leaf");
    h.update(salt);
    h.update(&(tree as u32).to_le_bytes());
    h.update(&(leaf as u32).to_le_bytes());
    h.update(seed);
    *h.finalize().as_bytes()
}

/// Full GGM tree in heap layout (node n has children 2n+1, 2n+2).
pub fn ggm_expand(root: Seed, k: usize) -> Vec<Seed> {
    let n = (1usize << (k + 1)) - 1;
    let mut t = vec![[0u8; 16]; n];
    t[0] = root;
    for i in 0..(1usize << k) - 1 {
        let (l, r) = prg2(&t[i]);
        t[2 * i + 1] = l;
        t[2 * i + 2] = r;
    }
    t
}

/// Co-path of leaf `x`, from the top of the tree down.
pub fn ggm_open(tree: &[Seed], k: usize, x: usize) -> Vec<Seed> {
    let mut node = (1usize << k) - 1 + x;
    let mut path = Vec::with_capacity(k);
    while node > 0 {
        let sib = if node % 2 == 1 { node + 1 } else { node - 1 };
        path.push(tree[sib]);
        node = (node - 1) / 2;
    }
    path.reverse();
    path
}

/// Rebuilds all leaves but `x` from the co-path. Leaf `x` is returned as zeros.
pub fn ggm_reconstruct(path: &[Seed], k: usize, x: usize) -> Vec<Seed> {
    let mut leaves = vec![[0u8; 16]; 1 << k];
    for (lvl, s) in path.iter().enumerate() {
        // The hidden node at depth lvl+1 has prefix x >> (k-lvl-1); its sibling flips the last bit.
        let depth_below = k - lvl - 1;
        let sib_prefix = (x >> depth_below) ^ 1;
        let sub = ggm_expand(*s, depth_below);
        let first_leaf = (1usize << depth_below) - 1;
        for j in 0..(1usize << depth_below) {
            leaves[(sib_prefix << depth_below) + j] = sub[first_leaf + j];
        }
    }
    leaves
}

/// From leaf vectors r_x (each `nw` words), computes u = sum r_x and the k columns
/// V_b = sum_{x: bit b of x} r_x, with the binary sum tree (2 * 2^k row XORs).
/// `get(x, out)` writes r_x into `out`.
pub fn convert<G: Fn(usize, &mut [u64]) + Sync>(k: usize, nw: usize, get: G) -> (Vec<u64>, Vec<Vec<u64>>) {
    let n = 1usize << k;
    let mut buf = vec![0u64; n * nw];
    buf.par_chunks_mut(nw).enumerate().for_each(|(x, out)| get(x, out));
    let mut cols = Vec::with_capacity(k);
    let mut len = n;
    for _b in 0..k {
        let mut col = vec![0u64; nw];
        for j in (1..len).step_by(2) {
            let row = &buf[j * nw..(j + 1) * nw];
            for (c, r) in col.iter_mut().zip(row) {
                *c ^= r;
            }
        }
        cols.push(col);
        let half = len / 2;
        for j in 0..half {
            for w in 0..nw {
                buf[j * nw + w] = buf[2 * j * nw + w] ^ buf[(2 * j + 1) * nw + w];
            }
        }
        len = half;
    }
    (buf[..nw].to_vec(), cols)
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
    #[test]
    fn transpose_is_correct() {
        let mut a = [0u64; 64];
        for i in 0..64 {
            a[i] = (i as u64).wrapping_mul(0x9E3779B97F4A7C15) ^ (i as u64) << 7;
        }
        let orig = a;
        transpose64(&mut a);
        for i in 0..64 {
            for j in 0..64 {
                assert_eq!((a[i] >> j) & 1, (orig[j] >> i) & 1);
            }
        }
    }
    #[test]
    fn ggm_roundtrip() {
        let t = ggm_expand([7u8; 16], 5);
        for x in [0, 1, 13, 31] {
            let p = ggm_open(&t, 5, x);
            let l = ggm_reconstruct(&p, 5, x);
            for y in 0..32 {
                if y != x {
                    assert_eq!(l[y], t[31 + y]);
                }
            }
        }
    }
}
