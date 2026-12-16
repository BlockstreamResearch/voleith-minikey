//! The VOLE rows from the 128 columns: a bit-matrix transposition, fused with a GF(2)-linear map of the rows
//! (the CRT lift). On x86 with AVX-512 and GFNI, 64 rows at a time in vector registers; elsewhere 64x64 bit
//! transposes and byte tables.
use rayon::prelude::*;

/// A GF(2)-linear map of 128-bit rows from the images of their low bits (the others must be zero), as the
/// image of each byte value at each byte position.
pub struct Tables(Vec<[u128; 256]>);

impl Tables {
    /// The map with `img[b]` the image of bit `b`.
    pub fn new(img: &[u128]) -> Tables {
        Tables(
            img.chunks(8)
                .map(|c| {
                    let mut t = [0u128; 256];
                    for x in 1..1 << c.len() {
                        t[x] = t[x & (x - 1)] ^ c[x.trailing_zeros() as usize];
                    }
                    t
                })
                .collect(),
        )
    }

    pub fn apply(&self, x: u128) -> u128 {
        self.0.iter().zip(x.to_le_bytes()).fold(0, |r, (t, b)| r ^ t[b as usize])
    }
}

/// A linear map of the rows for [`columns_to_rows`]: [`Tables`], and for GFNI its 8x8 blocks.
pub struct Lift {
    tab: Tables,
    /// `blocks[j][i]` maps input byte `j` to (its share of) output byte `i`, as an 8x8 bit matrix whose byte `7 - b`
    /// selects the input bits of output bit `b`.
    #[cfg(target_arch = "x86_64")]
    blocks: Vec<[u64; 16]>,
}

impl Lift {
    /// The map with `img[b]` the image of bit `b`.
    pub fn new(img: &[u128]) -> Lift {
        #[cfg(target_arch = "x86_64")]
        let blocks = img
            .chunks(8)
            .map(|c| {
                std::array::from_fn(|i| {
                    let bits = |b: usize| {
                        c.iter().enumerate().fold(0u64, |m, (q, x)| m | ((x >> (8 * i + b)) as u64 & 1) << q)
                    };
                    (0..8).fold(0, |a, b| a | bits(b) << (8 * (7 - b)))
                })
            })
            .collect();
        Lift {
            tab: Tables::new(img),
            #[cfg(target_arch = "x86_64")]
            blocks,
        }
    }

    pub fn apply(&self, x: u128) -> u128 {
        self.tab.apply(x)
    }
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

/// Rows `64 w..64 w + 64` of the columns into `out`, through `lift` if any.
fn rows64(cols: &[Vec<u64>], w: usize, lift: Option<&Lift>, out: &mut [u128]) {
    #[cfg(target_arch = "x86_64")]
    if x86::has_gfni() {
        // SAFETY: the CPU has the features of the function.
        return unsafe { x86::rows64(cols, w, lift.map(|l| &l.blocks[..]), out) };
    }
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
    if let Some(l) = lift {
        out.iter_mut().for_each(|x| *x = l.apply(*x));
    }
}

/// Rows 0..nrows (multiple of 64) of the 128 columns: row r is a u128 whose bit b is bit r of column b.
/// With `lift = Some((map, n))`, rows below `n` go through `map`. Without GFNI, blocks of rows run in parallel; with
/// it, the whole transposition costs less than waking the other threads.
pub fn columns_to_rows(cols: &[Vec<u64>], nrows: usize, lift: Option<(&Lift, usize)>) -> Vec<u128> {
    assert_eq!(cols.len(), 128);
    let mut rows = vec![0u128; nrows];
    let block = |(k, block): (usize, &mut [u128])| {
        for (w, out) in block.chunks_mut(64).enumerate() {
            let w = 8 * k + w;
            match lift {
                Some((l, n)) if 64 * w + 64 <= n => rows64(cols, w, Some(l), out),
                _ => {
                    rows64(cols, w, None, out);
                    if let Some((l, n)) = lift {
                        let n = n.saturating_sub(64 * w).min(64);
                        out[..n].iter_mut().for_each(|x| *x = l.apply(*x));
                    }
                }
            }
        }
    };
    #[cfg(target_arch = "x86_64")]
    if x86::has_gfni() {
        rows.chunks_mut(512).enumerate().for_each(block);
        return rows;
    }
    rows.par_chunks_mut(512).enumerate().for_each(block);
    rows
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use std::arch::x86_64::*;

    pub(super) fn has_gfni() -> bool {
        use std::sync::LazyLock;
        static HAS: LazyLock<bool> = LazyLock::new(|| {
            is_x86_feature_detected!("avx512f")
                && is_x86_feature_detected!("avx512bw")
                && is_x86_feature_detected!("avx512vbmi")
                && is_x86_feature_detected!("gfni")
        });
        *HAS
    }

    /// [`super::rows64`] in byte slices: vector `j` holds byte `j` of the 64 rows, one row per byte, so that a linear
    /// map is one 8x8 bit matrix (`GF2P8AFFINEQB`) per pair of input and output bytes.
    #[target_feature(enable = "avx512f,avx512bw,avx512vbmi,gfni")]
    pub(super) fn rows64(cols: &[Vec<u64>], w: usize, blocks: Option<&[[u64; 16]]>, out: &mut [u128]) {
        // Qword q of the gathered words is column 8j + q, a byte per 8 rows. Byte r of qword q goes to byte 7 - q of
        // qword r, and the 8x8 transposes of the qwords then give byte j of rows 8r..8r + 8 in qword r.
        let idx = _mm512_set_epi8(
            7, 15, 23, 31, 39, 47, 55, 63, 6, 14, 22, 30, 38, 46, 54, 62, 5, 13, 21, 29, 37, 45, 53, 61, 4, 12, 20, 28,
            36, 44, 52, 60, 3, 11, 19, 27, 35, 43, 51, 59, 2, 10, 18, 26, 34, 42, 50, 58, 1, 9, 17, 25, 33, 41, 49, 57,
            0, 8, 16, 24, 32, 40, 48, 56,
        );
        let unit = _mm512_set1_epi64(0x8040_2010_0804_0201u64 as i64);
        let q: [__m512i; 16] = std::array::from_fn(|j| {
            let words: [u64; 8] = std::array::from_fn(|c| cols[8 * j + c][w]);
            // SAFETY: `words` is 64 bytes.
            let x = unsafe { _mm512_loadu_si512(words.as_ptr().cast()) };
            _mm512_gf2p8affine_epi64_epi8::<0>(unit, _mm512_permutexvar_epi8(idx, x))
        });
        let a: [__m512i; 16] = match blocks {
            None => q,
            Some(b) => std::array::from_fn(|i| {
                b.iter().zip(&q).fold(_mm512_setzero_si512(), |acc, (m, &x)| {
                    _mm512_xor_si512(acc, _mm512_gf2p8affine_epi64_epi8::<0>(x, _mm512_set1_epi64(m[i] as i64)))
                })
            }),
        };
        // Back to rows: a 16x16 byte transpose in each 128-bit lane, by unpacking bytes, then pairs, quads and
        // octets. Lane l of v4[h][g][f][z] is row 16 l + 8 h + 4 g + 2 f + z.
        let v1: [[__m512i; 2]; 8] = std::array::from_fn(|p| {
            let (x, y) = (a[2 * p], a[2 * p + 1]);
            [_mm512_unpacklo_epi8(x, y), _mm512_unpackhi_epi8(x, y)]
        });
        let v2: [[[__m512i; 2]; 2]; 4] = std::array::from_fn(|c| {
            std::array::from_fn(|h| {
                let (x, y) = (v1[2 * c][h], v1[2 * c + 1][h]);
                [_mm512_unpacklo_epi16(x, y), _mm512_unpackhi_epi16(x, y)]
            })
        });
        let v3: [[[[__m512i; 2]; 2]; 2]; 2] = std::array::from_fn(|e| {
            std::array::from_fn(|h| {
                std::array::from_fn(|g| {
                    let (x, y) = (v2[2 * e][h][g], v2[2 * e + 1][h][g]);
                    [_mm512_unpacklo_epi32(x, y), _mm512_unpackhi_epi32(x, y)]
                })
            })
        });
        for h in 0..2 {
            for g in 0..2 {
                for f in 0..2 {
                    let (x, y) = (v3[0][h][g][f], v3[1][h][g][f]);
                    for (z, v) in [_mm512_unpacklo_epi64(x, y), _mm512_unpackhi_epi64(x, y)].into_iter().enumerate() {
                        let mut lanes = [0u128; 4];
                        // SAFETY: `lanes` is 64 bytes.
                        unsafe { _mm512_storeu_si512(lanes.as_mut_ptr().cast(), v) };
                        for (l, x) in lanes.into_iter().enumerate() {
                            out[16 * l + 8 * h + 4 * g + 2 * f + z] = x;
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::RngExt;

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

    /// Rows bit by bit, and their images bit by bit, whichever backend the CPU gets.
    #[test]
    fn rows_are_lifted_columns() {
        let mut rng = rand::rng();
        let nw = 21;
        let mut cols: Vec<Vec<u64>> = (0..120).map(|_| (0..nw).map(|_| rng.random()).collect()).collect();
        cols.resize(128, vec![0; nw]);
        let img: Vec<u128> = (0..120).map(|_| rng.random()).collect();
        let lift = Lift::new(&img);
        for n in [0, 64 * 5 + 17, 64 * nw] {
            let rows = columns_to_rows(&cols, 64 * nw, Some((&lift, n)));
            for (r, &row) in rows.iter().enumerate() {
                let bits = (0..120).filter(|&b| (cols[b][r / 64] >> (r % 64)) & 1 == 1);
                let want = if r < n { bits.fold(0, |a, b| a ^ img[b]) } else { bits.fold(0, |a, b| a | 1u128 << b) };
                assert_eq!(row, want, "row {r}, n {n}");
            }
        }
    }
}
