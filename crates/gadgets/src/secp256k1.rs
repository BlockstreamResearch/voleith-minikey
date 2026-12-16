//! Integer sums modulo the secp256k1 group order, for the BIP32 relations: `child = I_L + parent (mod n)`.
//!
//! The proof field has characteristic 2, so the arithmetic is done on bits: [`wide_sum`] constrains the integer
//! sum of shifted operands to a committed output with carry-save trees, and the caller adds the multiple of
//! [`order`] that the reduction takes.

use crate::{Bit, Core, Ctx};
use num_bigint::BigUint;

/// The order `n` of the secp256k1 group.
pub fn order() -> BigUint {
    BigUint::parse_bytes(b"FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16).unwrap()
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
