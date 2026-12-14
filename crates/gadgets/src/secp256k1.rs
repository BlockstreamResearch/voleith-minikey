//! The public key of a secret scalar, `x * G` on secp256k1, as a boolean circuit.
//!
//! The proof field has characteristic 2, so arithmetic modulo the curve's prime `p = 2^256 - 2^32 - 977` is done
//! on bits. Three ideas keep the count of committed bits down.
//!
//! * **Fixed-base windows.** The scalar is cut into windows of [`WINDOW`] bits. Window `k` selects the point
//!   `(v 2^(12k) + c_k) G` from a public table; the offsets `c_k` sum to zero modulo the group order. Since the
//!   tables are constants, a coordinate bit of the selected point is a linear function of the one-hot encoding
//!   of the window. The points are then added: 21 additions and no doubling.
//! * **Affine additions with a committed slope.** For `P3 = P1 + P2` the prover commits `lambda`, `x3`, `y3` and
//!   the circuit checks `lambda (x2 - x1) = y2 - y1`, `lambda^2 = x1 + x2 + x3` and
//!   `lambda (x1 - x3) = y1 + y3` modulo `p`: three multiplications that share the factor `lambda`.
//! * **A multiplication is one integer identity.** `a b + t = c (mod p)` holds iff `a b + t + q K = c + q 2^256`
//!   for some `q >= 0`, where `K = 2^32 + 977`. The right side is the concatenation of `c` and `q`, so the sum
//!   on the left is compared with committed bits and nothing is reduced. The product is 64 rows, one per 4-bit
//!   digit of `b`: the row is the multiple `digit * a`, selected from committed multiples of `a` by the digit's
//!   one-hot encoding (degree 2). The rows are added in carry-save trees; a partial sum is committed whenever
//!   one more row would exceed the degree budget.
//!
//! The addition formula is wrong when `P1 = P2`. The offsets are chosen so that no scalar reaches that case in
//! the first 20 additions, and in the last one only the scalar `2^256 - 2` does; the circuit rejects every
//! scalar whose top 127 bits are all ones, which also makes the scalar smaller than the group order.

use crate::{Bit, Core, Ctx};
use num_bigint::BigUint;
use std::sync::OnceLock;

/// Bits of the scalar that one table lookup consumes.
pub const WINDOW: usize = 12;
/// Number of windows: 21 of 12 bits and one of 4.
pub const WINDOWS: usize = 256usize.div_ceil(WINDOW);
/// `2^256 - p`.
const K_FOLD: u64 = (1 << 32) + 977;
/// The set bits of `K_FOLD`.
const K_BITS: [usize; 7] = [0, 4, 6, 7, 8, 9, 32];
/// Bits of a multiple `v * a` for `v < 16`.
const MULT_BITS: usize = 260;

type Num<P> = Vec<Bit<P>>;

fn prime() -> BigUint {
    (BigUint::from(1u8) << 256) - K_FOLD
}

pub fn order() -> BigUint {
    BigUint::parse_bytes(b"FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap()
}

/// The table offsets `c_k`, as scalars. They sum to zero, and they are such that
///
/// * no table entry and no partial sum of selected entries is the point at infinity, except for the scalars 0
///   and the group order, which have no public key;
/// * in additions 1 to 20 the two points never have the same x coordinate with the same y;
/// * in the last addition they do only for the scalar `2^256 - 2`.
fn offsets() -> Vec<BigUint> {
    let n = order();
    let one = BigUint::from(1u8);
    let last = WINDOWS - 1;
    let top = 256 - WINDOW * last;
    // The last addition doubles iff L - v 2^252 = c_last - C_last (mod n), where L is the scalar below the last
    // window, v the last window and C_last the sum of the earlier offsets. With c_last = -C_last this is
    // -2 C_last; it is set to (2^252 - 2) - 15 2^252, whose only solution is L = 2^252 - 2, v = 15. (An even
    // value, so that -C_last, the scalar at which addition 20 would give infinity, is not below 2^252.)
    let d_last = (&n - ((BigUint::from((1u32 << top) - 2) << (WINDOW * last)) + 2u8) % &n) % &n;
    let inv2 = (&n + &one) >> 1;
    let c_sum = (&n - &d_last) * &inv2 % &n;
    'seed: for ctr in 0u32.. {
        let mut c: Vec<BigUint> = (0..last - 1)
            .map(|k| {
                let mut h = blake3::Hasher::new();
                h.update(b"pq-recovery-voleith secp256k1 table offset");
                h.update(&ctr.to_le_bytes());
                h.update(&(k as u32).to_le_bytes());
                let mut out = [0u8; 64];
                h.finalize_xof().fill(&mut out);
                BigUint::from_bytes_le(&out) % &n
            })
            .collect();
        let s = c.iter().sum::<BigUint>() % &n;
        c.push((&c_sum + &n - s) % &n);
        c.push((&n - &c_sum) % &n);
        let mut before = BigUint::ZERO;
        for (k, ck) in c.iter().enumerate() {
            let span = &one << (WINDOW * k);
            let values = if k == last { 1u32 << top } else { 1 << WINDOW };
            // An entry at infinity: v 2^(12k) = -c_k.
            let neg = (&n - ck) % &n;
            if (&neg % &span) == BigUint::ZERO && &neg / &span < BigUint::from(values) {
                continue 'seed;
            }
            let after = (&before + ck) % &n;
            if k > 0 && k < last {
                // Same point: L - v span = c_k - C_k for some L < span, v < values.
                let d = (ck + &n - &before) % &n;
                if d < span || d >= &n - BigUint::from(values - 1) * &span {
                    continue 'seed;
                }
                // Opposite points: the scalar so far is -C_(k+1).
                if (&n - &after) % &n < &span << WINDOW {
                    continue 'seed;
                }
            }
            if k == last {
                assert_eq!((ck + &n - &before) % &n, d_last);
                assert_eq!(after, BigUint::ZERO);
            }
            before = after;
        }
        return c;
    }
    unreachable!()
}

/// The public tables, in the form the circuit reads them.
pub struct Tables {
    /// Per window, per coordinate bit (256 of x then 256 of y, least significant first) and per value `hi` of
    /// the window's upper half: bit `lo` says whether entry `hi << h | lo` has that coordinate bit set.
    masks: Vec<Vec<u64>>,
}

/// How a window of `w` bits is split: bits of the lower part, at most 6 so that a mask fits a word, and of the upper.
fn halves(w: usize) -> (usize, usize) {
    let h = (w / 2).min(6);
    (h, w - h)
}

fn window_bits(k: usize) -> usize {
    if k == WINDOWS - 1 { 256 - WINDOW * k } else { WINDOW }
}

impl Tables {
    fn build() -> Tables {
        use k256::elliptic_curve::sec1::ToEncodedPoint;
        use k256::elliptic_curve::{BatchNormalize, PrimeField};
        use k256::{ProjectivePoint, Scalar};
        let scalar = |v: &BigUint| {
            let b = v.to_bytes_be();
            let mut be = [0u8; 32];
            be[32 - b.len()..].copy_from_slice(&b);
            Scalar::from_repr(be.into()).unwrap()
        };
        let offs = offsets();
        let mut step = ProjectivePoint::GENERATOR;
        let mut masks = Vec::with_capacity(WINDOWS);
        for (k, off) in offs.iter().enumerate() {
            let w = window_bits(k);
            let mut pts = Vec::with_capacity(1 << w);
            let mut at = ProjectivePoint::GENERATOR * scalar(off);
            for _ in 0..1usize << w {
                pts.push(at);
                at += step;
            }
            for _ in 0..WINDOW {
                step = step.double();
            }
            let (h, hh) = halves(w);
            let mut m = vec![0u64; 512 << hh];
            for (v, pt) in ProjectivePoint::batch_normalize(pts.as_slice()).iter().enumerate() {
                let enc = pt.to_encoded_point(false);
                let (x, y) = (enc.x().expect("a table entry is the point at infinity"), enc.y().unwrap());
                let (hi, lo) = (v >> h, v & ((1 << h) - 1));
                for (c, bytes) in [x, y].iter().enumerate() {
                    for b in 0..256 {
                        if (bytes[31 - b / 8] >> (b % 8)) & 1 == 1 {
                            m[((256 * c + b) << hh) | hi] |= 1 << lo;
                        }
                    }
                }
            }
            masks.push(m);
        }
        Tables { masks }
    }
}

/// The tables, built on first use (about 6 MiB).
pub fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(Tables::build)
}

/// The serialized public key of the private key `sk` (big-endian), or `None` if the circuit has no witness for
/// it: zero, the group order or more, or one of the `2^129` or so scalars just below the order whose top 127
/// bits are all ones.
pub fn public_key(sk: &[u8; 32], compressed: bool) -> Option<Vec<u8>> {
    use k256::elliptic_curve::PrimeField;
    use k256::elliptic_curve::sec1::ToEncodedPoint;
    if sk[..15].iter().all(|b| *b == 0xff) && sk[15] >= 0xfe {
        return None;
    }
    let s = Option::<k256::Scalar>::from(k256::Scalar::from_repr((*sk).into()))?;
    if s == k256::Scalar::ZERO {
        return None;
    }
    Some((k256::ProjectivePoint::GENERATOR * s).to_affine().to_encoded_point(compressed).as_bytes().to_vec())
}

fn value<C: Core>(ctx: &Ctx<C>, n: &[Bit<C::P>]) -> BigUint {
    let mut bytes = vec![0u8; n.len().div_ceil(8)];
    for (i, b) in n.iter().enumerate() {
        bytes[i / 8] |= (ctx.val(b) as u8) << (i % 8);
    }
    BigUint::from_bytes_le(&bytes)
}

/// `len` fresh committed bits holding `v` (truncated), under no constraint yet.
fn input<C: Core>(ctx: &mut Ctx<C>, v: &BigUint, len: usize) -> Num<C::P> {
    (0..len).map(|i| Bit::V(ctx.core.input(v.bit(i as u64)))).collect()
}

fn constant<P>(v: &BigUint, len: usize) -> Num<P> {
    (0..len).map(|i| Bit::C(v.bit(i as u64))).collect()
}

fn max_deg<C: Core>(ctx: &Ctx<C>, n: &[Bit<C::P>]) -> usize {
    n.iter().map(|b| ctx.deg(b)).max().unwrap_or(0)
}

/// The majority of three bits, `x` being the one of lowest degree: `(y ^ x)(z ^ x) ^ x`.
fn maj<C: Core>(ctx: &mut Ctx<C>, x: &Bit<C::P>, y: &Bit<C::P>, z: &Bit<C::P>) -> Bit<C::P> {
    let yx = ctx.xor(y, x);
    let zx = ctx.xor(z, x);
    let m = ctx.and(&yx, &zx);
    ctx.xor(&m, x)
}

fn assert_eq<C: Core>(ctx: &mut Ctx<C>, a: &Bit<C::P>, b: &Bit<C::P>) {
    let z = ctx.xor(a, b);
    ctx.assert_eq_const(&z, false);
}

/// The degree of the constraints of [`wide_sum`] for operands of these degrees, in a column that every operand
/// reaches: full adders on the three bits of lowest degree until two are left, then the output adder.
fn tree_degree(degs: &[usize]) -> usize {
    let mut d = degs.to_vec();
    while d.len() > 2 {
        d.sort_unstable();
        let (y, z) = (d[1], d[2]);
        d.drain(..3);
        d.push(z);
        d.push(y + z);
    }
    d.iter().map(|x| (*x).max(1)).sum::<usize>().max(2)
}

/// Constrains the integer sum of the operands, each shifted left by its offset, to equal `out` shifted left by
/// `lo`. No operand starts below `lo`; a sum that does not fit `out` breaks a constraint.
///
/// Every column is reduced to two bits `a`, `b` by full adders. The last adder commits nothing: its carry into
/// column `i` can only be `e_i = out_i ^ a_i ^ b_i`, so the constraints are `e_0 = 0` and
/// `maj(a_i, b_i, e_i) = e_(i+1)`, of degree `deg a + deg b`.
pub fn wide_sum<C: Core>(ctx: &mut Ctx<C>, ops: &[(usize, &[Bit<C::P>])], lo: usize, out: &[Bit<C::P>]) {
    let w = out.len();
    let mut cols: Vec<Vec<Bit<C::P>>> = vec![Vec::new(); w + 1];
    for (s, bits) in ops {
        for (i, b) in bits.iter().enumerate() {
            if matches!(b, Bit::C(false)) {
                continue;
            }
            let at = (s + i - lo).min(w);
            cols[at].push(b.clone());
        }
    }
    let mut carry = Bit::C(false);
    for i in 0..w {
        let mut col = std::mem::take(&mut cols[i]);
        while col.len() > 2 {
            col.sort_by_key(|b| ctx.deg(b));
            let rest = col.split_off(3);
            let s = ctx.xor(&col[0], &col[1]);
            let s = ctx.xor(&s, &col[2]);
            let c = maj(ctx, &col[0], &col[1], &col[2]);
            col = rest;
            col.push(s);
            if !matches!(c, Bit::C(false)) {
                cols[i + 1].push(c);
            }
        }
        let a = col.pop().unwrap_or(Bit::C(false));
        let b = col.pop().unwrap_or(Bit::C(false));
        let e = ctx.xor(&out[i], &a);
        let e = ctx.xor(&e, &b);
        assert_eq(ctx, &e, &carry);
        // (a ^ e)(b ^ e) ^ e, with a ^ e = out ^ b and b ^ e = out ^ a.
        let ob = ctx.xor(&out[i], &b);
        let oa = ctx.xor(&out[i], &a);
        let m = ctx.and(&ob, &oa);
        carry = ctx.xor(&m, &e);
    }
    ctx.assert_eq_const(&carry, false);
    for b in std::mem::take(&mut cols[w]) {
        ctx.assert_eq_const(&b, false);
    }
}

/// The bits `lo..lo + n` of the sum of the operands, from the witness.
fn sum_vals<C: Core>(ctx: &Ctx<C>, ops: &[(usize, &[Bit<C::P>])], lo: usize, n: usize) -> Vec<bool> {
    let mut cnt = vec![0u32; n];
    for (s, bits) in ops {
        for (i, b) in bits.iter().enumerate() {
            if s + i - lo < n && ctx.val(b) {
                cnt[s + i - lo] += 1;
            }
        }
    }
    let mut c = 0;
    cnt.iter()
        .map(|x| {
            let t = x + c;
            c = t >> 1;
            t & 1 == 1
        })
        .collect()
}

/// Constrains the sum of any number of shifted operands to equal `out` (from bit 0). Operands are taken from
/// the lowest offset up, as many per carry-save tree as the degree budget allows; each tree's sum is committed
/// from the next operand's offset on (the bits below it are final, so they are `out`'s) and carried into the
/// next tree.
fn big_sum<C: Core>(ctx: &mut Ctx<C>, mut ops: Vec<(usize, Num<C::P>)>, out: &[Bit<C::P>]) {
    ops.sort_by_key(|o| o.0);
    let total = out.len();
    let mut acc: Option<(usize, Num<C::P>)> = None;
    let mut i = 0;
    while i < ops.len() {
        let mut degs: Vec<usize> = acc.iter().map(|a| max_deg(ctx, &a.1)).collect();
        let first = i;
        while i < ops.len() {
            degs.push(max_deg(ctx, &ops[i].1));
            if i > first && degs.len() > 2 && tree_degree(&degs) > ctx.dmax {
                break;
            }
            i += 1;
        }
        let group: Vec<(usize, &[Bit<C::P>])> =
            acc.iter().chain(&ops[first..i]).map(|o| (o.0, o.1.as_slice())).collect();
        let lo = group[0].0;
        let last = i == ops.len();
        let next_lo = if last { total } else { ops[i].0 };
        let end = group.iter().map(|g| g.0 + g.1.len()).max().unwrap();
        let hi = if last { total } else { (end + group.len().ilog2() as usize + 1).min(total).max(next_lo) };
        let vals = sum_vals(ctx, &group, lo, hi - lo);
        let sum: Num<C::P> = (lo..hi)
            .map(|t| if t < next_lo { out[t].clone() } else { Bit::V(ctx.core.input(vals[t - lo])) })
            .collect();
        wide_sum(ctx, &group, lo, &sum);
        acc = (hi > next_lo).then(|| (next_lo, sum[next_lo - lo..].to_vec()));
    }
}

/// The products of the literals of `bits`: entry `v` is 1 iff the bits spell `v`. Degree `bits.len()`.
fn minterms<C: Core>(ctx: &mut Ctx<C>, bits: &[Bit<C::P>]) -> Vec<Bit<C::P>> {
    let mut m = vec![Bit::C(true)];
    for (k, b) in bits.iter().enumerate() {
        let nb = ctx.not(b);
        let mut next = Vec::with_capacity(2 << k);
        for x in &m {
            next.push(ctx.and(x, &nb));
        }
        for x in &m {
            next.push(ctx.and(x, b));
        }
        m = next;
    }
    m
}

/// The committed one-hot encoding of each 4-bit digit of `b`; entry 0 is not used and left constant.
fn digits<C: Core>(ctx: &mut Ctx<C>, b: &[Bit<C::P>]) -> Vec<Vec<Bit<C::P>>> {
    b.chunks(4)
        .map(|d| {
            let lo = minterms(ctx, &d[..2]);
            let hi = minterms(ctx, &d[2..]);
            (0..16)
                .map(|v| {
                    if v == 0 {
                        return Bit::C(false);
                    }
                    let m = ctx.and(&lo[v & 3], &hi[v >> 2]);
                    ctx.commit(&m)
                })
                .collect()
        })
        .collect()
}

/// The multiples `v * a` for `v < 16`, each of [`MULT_BITS`] bits. The odd ones from 3 on are committed and
/// checked as `(v - 2) a + 2a`; the even ones are shifts.
fn multiples<C: Core>(ctx: &mut Ctx<C>, a: &[Bit<C::P>]) -> Vec<Num<C::P>> {
    let pad = |n: &[Bit<C::P>], s: usize| -> Num<C::P> {
        (0..MULT_BITS).map(|i| if i >= s && i - s < n.len() { n[i - s].clone() } else { Bit::C(false) }).collect()
    };
    let mut m: Vec<Num<C::P>> = vec![Vec::new(); 16];
    m[1] = pad(a, 0);
    for v in (3..16).step_by(2) {
        let ops = [(0, m[v - 2].as_slice()), (1, a)];
        let vals = sum_vals(ctx, &ops, 0, MULT_BITS);
        let s: Num<C::P> = vals.iter().map(|b| Bit::V(ctx.core.input(*b))).collect();
        wide_sum(ctx, &ops, 0, &s);
        m[v] = s;
    }
    for v in (2..16).step_by(2) {
        m[v] = pad(&m[v / 2][..MULT_BITS - 1], 1);
    }
    m
}

/// Constrains `a * b + sum(adds) = c (mod p)`, where `m` are the multiples of `a` and `oh` the digits of `b`.
/// `c` has 256 bits; the quotient is committed here.
fn mul_check<C: Core>(
    ctx: &mut Ctx<C>,
    m: &[Num<C::P>],
    oh: &[Vec<Bit<C::P>>],
    b: &[Bit<C::P>],
    adds: Vec<Num<C::P>>,
    c: &[Bit<C::P>],
) {
    let lhs = value(ctx, &m[1]) * value(ctx, b) + adds.iter().map(|x| value(ctx, x)).sum::<BigUint>();
    let cv = value(ctx, c);
    let q = if lhs >= cv { (lhs - cv) / prime() } else { BigUint::ZERO };
    let q = input(ctx, &q, 256);
    let mut ops: Vec<(usize, Num<C::P>)> = Vec::with_capacity(oh.len() + adds.len() + K_BITS.len());
    for (j, d) in oh.iter().enumerate() {
        let row = (0..MULT_BITS)
            .map(|i| {
                let mut r = Bit::C(false);
                for v in 1..16 {
                    let t = ctx.and(&d[v], &m[v][i]);
                    r = ctx.xor(&r, &t);
                }
                r
            })
            .collect();
        ops.push((4 * j, row));
    }
    ops.extend(adds.into_iter().map(|x| (0, x)));
    ops.extend(K_BITS.iter().map(|s| (*s, q.clone())));
    let out: Num<C::P> = c.iter().chain(&q).cloned().collect();
    big_sum(ctx, ops, &out);
}

/// Constrains `d = a - b (mod p)` for a committed `d`: `d + b + beta K = a + beta 2^256` with a committed bit
/// `beta`.
fn diff<C: Core>(ctx: &mut Ctx<C>, a: &[Bit<C::P>], b: &[Bit<C::P>]) -> Num<C::P> {
    let p = prime();
    let (av, bv) = (value(ctx, a) % &p, value(ctx, b) % &p);
    let borrow = av < bv;
    let dv = if borrow { av + &p - bv } else { av - bv };
    let d = input(ctx, &dv, 256);
    let beta = Bit::V(ctx.core.input(borrow));
    let fold: Num<C::P> = (0..33).map(|i| if K_BITS.contains(&i) { beta.clone() } else { Bit::C(false) }).collect();
    let out: Num<C::P> = a.iter().cloned().chain([beta]).collect();
    wide_sum(ctx, &[(0, d.as_slice()), (0, b), (0, fold.as_slice())], 0, &out);
    d
}

/// Selects entry `bits` of the table of window `k`: the committed coordinates of the point.
fn lookup<C: Core>(ctx: &mut Ctx<C>, k: usize, bits: &[Bit<C::P>]) -> (Num<C::P>, Num<C::P>) {
    let (h, hh) = halves(bits.len());
    let masks = &tables().masks[k];
    let commit_all = |ctx: &mut Ctx<C>, m: Vec<Bit<C::P>>| -> Vec<Bit<C::P>> { m.iter().map(|x| ctx.commit(x)).collect() };
    let lo = minterms(ctx, &bits[..h]);
    let lo = commit_all(ctx, lo);
    let hi = minterms(ctx, &bits[h..]);
    let hi = commit_all(ctx, hi);
    // XORs of every subset of each group of up to 8 of the lower one-hot bits.
    let subsets: Vec<Vec<Bit<C::P>>> = lo
        .chunks(8)
        .map(|g| {
            let mut s = vec![Bit::C(false)];
            for m in 1usize..1 << g.len() {
                let x = ctx.xor(&s[m & (m - 1)], &g[m.trailing_zeros() as usize]);
                s.push(x);
            }
            s
        })
        .collect();
    let mut coords: Vec<Bit<C::P>> = (0..512)
        .map(|b| {
            let mut r = Bit::C(false);
            for (v, sel) in hi.iter().enumerate() {
                let mask = masks[(b << hh) | v];
                let mut inner = Bit::C(false);
                for (g, s) in subsets.iter().enumerate() {
                    inner = ctx.xor(&inner, &s[(mask >> (8 * g)) as usize & (s.len() - 1)]);
                }
                let t = ctx.and(sel, &inner);
                r = ctx.xor(&r, &t);
            }
            ctx.commit(&r)
        })
        .collect();
    let y = coords.split_off(256);
    (coords, y)
}

/// Constrains `(x3, y3) = (x1, y1) + (x2, y2)` for committed `x3`, `y3`, assuming `x1 != x2 (mod p)`; if the x
/// coordinates are equal and the y coordinates are not, no witness satisfies it. Coordinates are any 256-bit
/// representatives modulo `p`.
fn add_points<C: Core>(ctx: &mut Ctx<C>, p1: &(Num<C::P>, Num<C::P>), p2: &(Num<C::P>, Num<C::P>)) -> (Num<C::P>, Num<C::P>) {
    let p = prime();
    let ((x1, y1), (x2, y2)) = (p1, p2);
    let [x1v, y1v, x2v, y2v] = [x1, y1, x2, y2].map(|n| value(ctx, n) % &p);
    let dxv = (&x2v + &p - &x1v) % &p;
    let lv = (&y2v + &p - &y1v) % &p * dxv.modpow(&(&p - 2u8), &p) % &p;
    let x3v = (&lv * &lv + &p * 2u8 - &x1v - &x2v) % &p;
    let y3v = (&lv * ((&x1v + &p - &x3v) % &p) + &p - &y1v) % &p;
    let not = |ctx: &mut Ctx<C>, n: &[Bit<C::P>]| -> Num<C::P> { n.iter().map(|b| ctx.not(b)).collect() };

    let lambda = input(ctx, &lv, 256);
    let m = multiples(ctx, &lambda);
    // lambda (x2 - x1) + y1 = y2
    let dx = diff(ctx, x2, x1);
    let oh = digits(ctx, &dx);
    mul_check(ctx, &m, &oh, &dx, vec![y1.clone()], y2);
    // lambda^2 - x1 - x2 = x3, with -x = ~x - (2^256 - 1) = ~x + 1 - K (mod p)
    let x3 = input(ctx, &x3v, 256);
    let oh = digits(ctx, &lambda);
    let (nx1, nx2) = (not(ctx, x1), not(ctx, x2));
    let k2 = constant(&(&p + 2u8 - 2 * K_FOLD), 256);
    mul_check(ctx, &m, &oh, &lambda, vec![nx1, nx2, k2], &x3);
    // lambda (x1 - x3) - y1 = y3
    let y3 = input(ctx, &y3v, 256);
    let e = diff(ctx, x1, &x3);
    let oh = digits(ctx, &e);
    let ny1 = not(ctx, y1);
    let k1 = constant(&(&p + 1u8 - K_FOLD), 256);
    mul_check(ctx, &m, &oh, &e, vec![ny1, k1], &y3);
    (x3, y3)
}

/// Constrains the bits not to be all ones.
fn not_all_ones<C: Core>(ctx: &mut Ctx<C>, bits: &[Bit<C::P>]) {
    let mut all = Bit::C(true);
    for b in bits {
        all = ctx.and(&all, b);
    }
    ctx.assert_eq_const(&all, false);
}

/// Commits the private key `sk` (32 bytes, big-endian; the verifier passes nothing) and returns the bits of its
/// serialized public key of `len` bytes, most significant bit of each byte first.
pub fn public_key_bits<C: Core>(ctx: &mut Ctx<C>, sk: &[u8], len: usize) -> Vec<Bit<C::P>> {
    let s: Num<C::P> = (0..256)
        .map(|i| Bit::V(ctx.core.input(sk.get(31 - i / 8).is_some_and(|b| (b >> (i % 8)) & 1 == 1))))
        .collect();
    // Below 2^256 - 2^129, so below the group order and never the one scalar that makes the last addition a doubling.
    not_all_ones(ctx, &s[129..]);
    let mut acc = lookup(ctx, 0, &s[..WINDOW]);
    for k in 1..WINDOWS {
        let pt = lookup(ctx, k, &s[WINDOW * k..(WINDOW * (k + 1)).min(256)]);
        acc = add_points(ctx, &acc, &pt);
    }
    // Canonical coordinates: below 2^256 - 2^33, so below p.
    let (x, y) = acc;
    not_all_ones(ctx, &x[33..]);
    not_all_ones(ctx, &y[33..]);
    let prefix: u8 = if len == 33 { 2 } else { 4 };
    let mut bits: Vec<Bit<C::P>> = (0..8).rev().map(|i| Bit::C((prefix >> i) & 1 == 1)).collect();
    if len == 33 {
        bits[7] = y[0].clone();
    }
    bits.extend(x.iter().rev().cloned());
    if len == 65 {
        bits.extend(y.iter().rev().cloned());
    }
    bits
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tree_degrees() {
        assert_eq!(tree_degree(&[1, 1]), 2);
        assert_eq!(tree_degree(&[1, 2, 2]), 6);
        assert_eq!(tree_degree(&[1, 2, 2, 2]), 10);
        assert_eq!(tree_degree(&[1, 2, 2, 2, 2]), 12);
    }

    /// The circuit computes the public key that k256 does, for both serializations, and counts its bits.
    #[test]
    fn public_key_matches_reference() {
        use crate::tests::Plain;
        for (dmax, seed) in [(6usize, 1u8), (10, 2)] {
            let sk: [u8; 32] = *blake3::hash(&[seed]).as_bytes();
            for len in [33usize, 65] {
                let pk = public_key(&sk, len == 33).unwrap();
                let t = std::time::Instant::now();
                let mut ctx = Plain::new(dmax);
                let bits = public_key_bits(&mut ctx, &sk, len);
                let got: Vec<u8> = bits.chunks(8).map(|c| c.iter().fold(0, |a, b| a << 1 | ctx.val(b) as u8)).collect();
                assert_eq!(got, pk);
                assert!(ctx.core.ok);
                eprintln!("dmax {dmax} len {len}: {} committed bits, {} constraints, {:?}", ctx.core.inputs + ctx.core.commits, ctx.core.commits, t.elapsed());
            }
        }
    }

    #[test]
    fn offsets_sum_to_zero() {
        let c = offsets();
        assert_eq!(c.len(), WINDOWS);
        assert_eq!(c.iter().sum::<BigUint>() % order(), BigUint::ZERO);
    }
}
