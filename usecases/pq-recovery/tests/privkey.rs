//! The relation on the private key: `RIPEMD160(SHA256(x * G)) = h` with the scalar multiplication in the circuit.

use rayon::prelude::*;
use voleith_gadgets::{Core, Ctx};
use voleith_pq_recovery::secp256k1::public_key;
use voleith_pq_recovery::pubkey::{hash160, GENERATOR, GENERATOR_UNCOMPRESSED};
use voleith_pq_recovery::{layout, prove, prove_privkey, prove_with_witness, synthesize, verify, witness, Error, Kind, Params, Proof, Statement, Target};

/// The group order of secp256k1.
const ORDER: [u8; 32] = [
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
    0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x41,
];

fn key(seed: u32) -> [u8; 32] {
    *blake3::hash(&seed.to_le_bytes()).as_bytes()
}

fn scalar(v: u64) -> [u8; 32] {
    let mut sk = [0u8; 32];
    sk[24..].copy_from_slice(&v.to_be_bytes());
    sk
}

/// `a + b` as 256-bit big-endian integers, wrapping.
fn add(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut c = 0u16;
    for i in (0..32).rev() {
        let t = a[i] as u16 + b[i] as u16 + c;
        out[i] = t as u8;
        c = t >> 8;
    }
    out
}

fn target_of(sk: &[u8; 32], compressed: bool) -> (Target, usize) {
    let pk = public_key(sk, compressed).unwrap();
    (Target::PrivKey(hash160(&pk)), pk.len())
}

/// Whether the circuit, run in the clear on `sk`, accepts the target.
fn accepts(p: &Params, sk: &[u8; 32], len: usize, target: &Target) -> bool {
    witness(p, sk, len, target).2
}

#[test]
fn public_key_is_the_reference_one() {
    assert_eq!(public_key(&scalar(1), true).unwrap(), GENERATOR);
    assert_eq!(public_key(&scalar(1), false).unwrap(), GENERATOR_UNCOMPRESSED);
}

/// The circuit accepts the HASH160 of the real public key, for random and for special keys, and no other hash.
#[test]
fn circuit_matches_reference() {
    let mut keys: Vec<[u8; 32]> = (0..24).map(key).collect();
    // Small scalars, single windows, and the largest scalar the circuit takes: 2^256 - 2^129 - 1.
    keys.extend([1, 2, 3, 4095, 4096, 0xffff_ffff_ffff_ffff].map(scalar));
    let mut top = [0xffu8; 32];
    top[15] = 0xfd;
    keys.push(top);
    let mut one_window = [0u8; 32];
    one_window[0] = 0x70;
    keys.push(one_window);
    keys.par_iter().enumerate().for_each(|(i, sk)| {
        let p = Params { dmax: [6, 24, 10, 16, 2][i % 5], ..Params::FAST };
        for compressed in [true, false] {
            let (target, len) = target_of(sk, compressed);
            assert!(accepts(&p, sk, len, &target), "circuit rejects key {i}");
            let Target::PrivKey(mut h) = target else { unreachable!() };
            h[i % 20] ^= 1 << (i % 8);
            assert!(!accepts(&p, sk, len, &Target::PrivKey(h)), "circuit accepts a wrong hash");
            // The other serialization of the same key has another hash.
            assert!(!accepts(&p, sk, 98 - len, &target));
        }
        // Another key does not give this hash.
        let (target, len) = target_of(sk, true);
        assert!(!accepts(&p, &key(1000 + i as u32), len, &target));
    });
}

/// A scalar has one representative: `x + n`, which is the same point, is not a witness. Neither is the scalar
/// at which the last point addition would add a point to itself, nor zero.
#[test]
fn scalars_out_of_range_have_no_witness() {
    let p = Params::FAST;
    for v in [1u64, 5, 1 << 40] {
        let (target, len) = target_of(&scalar(v), true);
        assert!(accepts(&p, &scalar(v), len, &target));
        assert!(!accepts(&p, &add(&scalar(v), &ORDER), len, &target), "x + n accepted");
    }
    let (target, len) = target_of(&scalar(7), true);
    assert!(!accepts(&p, &[0u8; 32], len, &target));
    assert!(!accepts(&p, &ORDER, len, &target));
    let mut doubling = [0xffu8; 32];
    doubling[31] = 0xfe;
    assert!(!accepts(&p, &doubling, len, &target));
    assert!(!accepts(&p, &[0xffu8; 32], len, &target));
}

#[test]
fn prover_refuses_bad_keys() {
    let p = Params::FAST;
    let mut top = [0xffu8; 32];
    top[15] = 0xfe;
    top[16..].fill(0);
    for sk in [[0u8; 32], ORDER, add(&ORDER, &scalar(1)), [0xff; 32], top] {
        assert_eq!(prove_privkey(&p, &sk, true, &[0; 32]).unwrap_err(), Error::BadPrivateKey);
    }
}

#[test]
#[should_panic(expected = "prove_privkey")]
fn prove_does_not_take_the_relation() {
    let _ = prove(&Params::FAST, Kind::PrivKey, &GENERATOR, &[0; 32]);
}

#[test]
fn honest_proofs_verify_and_are_bound() {
    let msg = [0x42u8; 32];
    let settings = [Params::FAST, Params { dmax: 24, ..Params::SMALL }, Params { crt: false, dmax: 16, ..Params::FAST }, Params { dmax: 10, ..Params::FAST }];
    for (i, p) in settings.into_iter().enumerate() {
        let sk = key(i as u32);
        let compressed = i != 1;
        let (st, pf) = prove_privkey(&p, &sk, compressed, &msg).unwrap();
        let pk = public_key(&sk, compressed).unwrap();
        assert_eq!(st, Statement { target: Target::PrivKey(hash160(&pk)), msg, pk_len: pk.len() });
        assert_eq!(st.target.hash160(), hash160(&pk));
        assert!(verify(&p, &st, &pf), "{p:?}");
        let back = Proof::from_bytes(&p, &st, &pf.to_bytes()).unwrap();
        assert_eq!(back.to_bytes(), pf.to_bytes());
        assert!(verify(&p, &st, &back));
        assert!(layout(&p, st.pk_len, &st.target).l.div_ceil(8) < pf.to_bytes().len());

        let mut s = st;
        s.msg[5] ^= 1;
        assert!(!verify(&p, &s, &pf), "accepted for another msg");
        let Target::PrivKey(mut h) = st.target else { unreachable!() };
        h[3] ^= 0x10;
        assert!(!verify(&p, &Statement { target: Target::PrivKey(h), ..st }, &pf), "accepted for another hash");
        assert!(!verify(&p, &Statement { pk_len: 98 - st.pk_len, ..st }, &pf), "accepted for the other key form");
        // The same hash under the relation on the public key is another statement.
        assert!(!verify(&p, &Statement { target: Target::Hash160(st.target.hash160()), ..st }, &pf));
        if i == 0 {
            let (_, other) = prove_privkey(&p, &key(77), compressed, &msg).unwrap();
            assert!(!verify(&p, &st, &other), "accepted a proof for another key");
            let mut bytes = pf.to_bytes();
            let n = bytes.len();
            bytes[n / 2] ^= 4;
            let bad = Proof::from_bytes(&p, &st, &bytes);
            assert!(bad.is_none_or(|b| !verify(&p, &st, &b)), "accepted a tampered proof");
        }
    }
}

/// Evaluates the constraints on a given assignment of the committed bits.
struct Check<'a> {
    w: &'a [bool],
    next: usize,
    violated: usize,
}
impl Core for Check<'_> {
    type P = (u8, bool);
    fn deg(&self, p: &Self::P) -> usize { p.0 as usize }
    fn xor(&mut self, a: &Self::P, b: &Self::P) -> Self::P { (a.0.max(b.0), a.1 ^ b.1) }
    fn not(&mut self, a: &Self::P) -> Self::P { (a.0, !a.1) }
    fn mul(&mut self, a: &Self::P, b: &Self::P) -> Self::P { (a.0 + b.0, a.1 & b.1) }
    fn input(&mut self, _: bool) -> Self::P {
        self.next += 1;
        (1, self.w[self.next - 1])
    }
    fn commit(&mut self, a: &Self::P) -> Self::P {
        let n = self.input(false);
        if n.1 != a.1 { self.violated += 1; }
        n
    }
    fn assert_zero(&mut self, a: &Self::P) {
        if a.1 { self.violated += 1; }
    }
    fn fail(&mut self) { self.violated += 1; }
    fn val(&self, a: &Self::P) -> bool { a.1 }
}

fn violations(p: &Params, w: &[bool], len: usize, target: &Target) -> usize {
    let mut ctx = Ctx::new(Check { w, next: 0, violated: 0 }, p.dmax);
    synthesize(&mut ctx, &[], len, target);
    assert_eq!(ctx.core.next, w.len());
    ctx.core.violated
}

/// Flipping a committed bit breaks a constraint: every bit of the scalar and of the first lookups, every
/// eleventh bit of the first point addition, and a sample of the rest (the circuit has more than half a million committed bits).
#[test]
fn committed_bits_are_constrained() {
    for (n, p) in [Params::FAST, Params { dmax: 24, ..Params::FAST }, Params { dmax: 16, ..Params::FAST }].into_iter().enumerate() {
        let sk = key(40 + n as u32);
        let (target, len) = target_of(&sk, n == 0);
        let (w, _, ok) = witness(&p, &sk, len, &target);
        assert!(ok);
        assert_eq!(violations(&p, &w, len, &target), 0);
        let mut picks: Vec<usize> = (0..if n == 0 { 3000 } else { 256 }).collect();
        if n == 0 {
            picks.extend((3000..40_000).step_by(11));
        }
        let mut state = 0x9e37_79b9_7f4a_7c15u64 + n as u64;
        for _ in 0..1500 {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            picks.push((state >> 33) as usize % w.len());
        }
        picks.extend(w.len() - 300..w.len());
        picks.into_par_iter().for_each(|j| {
            let mut bad = w.clone();
            bad[j] ^= true;
            assert!(violations(&p, &bad, len, &target) > 0, "bit {j} of {} is unconstrained ({p:?})", w.len());
        });
    }
}

/// The verifier rejects proofs made from unsatisfying assignments (sampled bits).
#[test]
fn cheating_witness_is_rejected() {
    let p = Params::FAST;
    let msg = [3u8; 32];
    let sk = key(9);
    let (target, len) = target_of(&sk, true);
    let (w, _, _) = witness(&p, &sk, len, &target);
    let st = Statement { target, msg, pk_len: len };
    assert!(verify(&p, &st, &prove_with_witness(&p, len, &target, &msg, w.clone())));
    let n = w.len();
    [0, 255, 256, 1000, n / 3, n / 2, n - 1].into_par_iter().for_each(|j| {
        let mut bad = w.clone();
        bad[j] ^= true;
        let pf = prove_with_witness(&p, len, &target, &msg, bad);
        assert!(!verify(&p, &st, &pf), "flipped bit {j} accepted");
    });
}
