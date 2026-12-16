//! Completeness, binding and soundness checks of the VOLE-in-the-head prover, for the three relations on the public
//! key and both key lengths.

use voleith_gadgets::{Core, Ctx};
use voleith_pq_recovery::pubkey::{GENERATOR, GENERATOR_UNCOMPRESSED, hash160, sha256, test_pubkey};
use voleith_pq_recovery::{
    Error, Kind, Params, Proof, Statement, Target, layout, prove, prove_with_witness, synthesize, verify, witness,
    witness_of,
};

const PK: &[u8] = &GENERATOR;
const PARAMS: [Params; 4] =
    [Params::FAST, Params::SMALL, Params { crt: false, ..Params::FAST }, Params { dmax: 6, ..Params::FAST }];
const RELATIONS: [Kind; 3] = [Kind::Hash160, Kind::Sha256, Kind::Ripemd160];

/// A statement with one bit of its hash flipped.
fn flip(st: &Statement, j: usize) -> Statement {
    let mut s = *st;
    match &mut s.target {
        Target::Hash160(h) | Target::Ripemd160(h) => h[j / 8 % 20] ^= 1 << (j % 8),
        Target::Sha256(h) | Target::MasterDigest(h) => h[j / 8 % 32] ^= 1 << (j % 8),
        Target::Bip32(k) | Target::Bip32Midstate(k) => k[j / 8 % 68] ^= 1 << (j % 8),
        Target::Bip32Hardened(k) | Target::Bip32HardenedMidstate(k) => k[j / 8 % 36] ^= 1 << (j % 8),
    }
    s
}

#[test]
fn circuit_matches_reference() {
    for relation in RELATIONS {
        for dmax in [2, 6, 10] {
            let p = Params { dmax, ..Params::FAST };
            for len in [33, 65] {
                for seed in 0..10 {
                    let pk = test_pubkey(len, seed);
                    let target = Target::of(relation, &pk);
                    let (wit, len) = witness_of(relation, &pk);
                    assert!(witness(&p, &wit, len, &target).2, "circuit rejects an honest key");
                    let bad = flip(&Statement { target, msg: [0; 32], pk_len: len }, 13 * seed as usize + 5).target;
                    assert!(!witness(&p, &wit, len, &bad).2, "circuit accepts a wrong hash");
                    // Another key does not hash to this target.
                    let other = witness_of(relation, &test_pubkey(pk.len(), seed + 100)).0;
                    assert!(!witness(&p, &other, len, &target).2);
                }
            }
        }
    }
}

#[test]
fn honest_proofs_verify() {
    for p in PARAMS {
        for relation in RELATIONS {
            for pk in [PK.to_vec(), GENERATOR_UNCOMPRESSED.to_vec(), test_pubkey(33, 3)] {
                let msg = [0x42u8; 32];
                let (st, pf) = prove(&p, relation, &pk, &msg).unwrap();
                assert_eq!(
                    st,
                    Statement { target: Target::of(relation, &pk), msg, pk_len: witness_of(relation, &pk).1 }
                );
                assert_eq!(st.target.hash160(), hash160(&pk));
                assert!(verify(&p, &st, &pf), "{p:?}, {relation:?}, length {}", pk.len());
            }
        }
    }
}

#[test]
fn proof_is_bound_to_statement() {
    for p in PARAMS {
        for relation in RELATIONS {
            let msg = [0x42u8; 32];
            let (st, pf) = prove(&p, relation, PK, &msg).unwrap();
            for i in [0, 17, 31] {
                let mut s = st;
                s.msg[i] ^= 0x01;
                assert!(!verify(&p, &s, &pf), "accepted for another msg");
                assert!(!verify(&p, &flip(&st, 8 * i + 7), &pf), "accepted for another hash");
            }
            assert!(!verify(&p, &Statement { pk_len: 65, ..st }, &pf), "accepted for another length");
            assert!(
                !verify(&p, &Statement { pk_len: if st.pk_len == 0 { 33 } else { 0 }, ..st }, &pf),
                "accepted with or without a length"
            );
            assert!(!verify(&p, &Statement { pk_len: 34, ..st }, &pf), "accepted for an invalid length");
            // A different key proves its own hash, not this one.
            let (_, pf2) = prove(&p, relation, &test_pubkey(33, 9), &msg).unwrap();
            assert!(!verify(&p, &st, &pf2));
            // Another parameter set does not accept it.
            let q = if p.tau == 16 { Params::SMALL } else { Params::FAST };
            assert!(!verify(&q, &st, &pf));
        }
    }
}

/// A proof for one relation says nothing under another, even where the bytes of the hash agree.
#[test]
fn proof_is_bound_to_relation() {
    let p = Params::FAST;
    let (st, pf) = prove(&p, Kind::Sha256, PK, &[1; 32]).unwrap();
    let mut h = [0u8; 20];
    h.copy_from_slice(&sha256(PK)[..20]);
    assert!(!verify(&p, &Statement { target: Target::Hash160(h), ..st }, &pf));
    assert!(!verify(&p, &Statement { target: Target::Hash160(hash160(PK)), ..st }, &pf));
    assert!(Proof::from_bytes(&p, &Statement { target: Target::Hash160(hash160(PK)), ..st }, &pf.to_bytes()).is_none());
    // The two relations with the same 20-byte hash do not accept each other's proofs.
    let (st, pf) = prove(&p, Kind::Ripemd160, PK, &[1; 32]).unwrap();
    assert!(verify(&p, &st, &pf));
    assert!(!verify(&p, &Statement { target: Target::Hash160(hash160(PK)), pk_len: 33, ..st }, &pf));
    let (st, pf) = prove(&p, Kind::Hash160, PK, &[1; 32]).unwrap();
    assert!(!verify(&p, &Statement { target: Target::Ripemd160(hash160(PK)), pk_len: 0, ..st }, &pf));
}

/// The RIPEMD-160 relation takes any 32-byte preimage: it is the digest that is secret, not the key.
#[test]
fn ripemd160_relation_is_about_the_digest() {
    let p = Params::FAST;
    let target = Target::Ripemd160(hash160(PK));
    assert!(witness(&p, &sha256(PK), 0, &target).2);
    assert!(!witness(&p, &sha256(&GENERATOR_UNCOMPRESSED), 0, &target).2);
    // The statement is the same for both forms of a key only if the hash is: nothing of the key shows.
    let (a, _) = prove(&p, Kind::Ripemd160, PK, &[0; 32]).unwrap();
    let (b, _) = prove(&p, Kind::Ripemd160, &GENERATOR_UNCOMPRESSED, &[0; 32]).unwrap();
    assert_eq!((a.pk_len, b.pk_len), (0, 0));
    assert_eq!(layout(&p, 0, &a.target).l, layout(&p, 0, &b.target).l);
    // 32 bytes that are the hash of no key at all still make a proof that verifies.
    use ripemd::Digest;
    let d = [0xa5u8; 32];
    let target = Target::Ripemd160(ripemd::Ripemd160::digest(d).into());
    let (w, _, ok) = witness(&p, &d, 0, &target);
    assert!(ok);
    let msg = [4u8; 32];
    let pf = prove_with_witness(&p, 0, &target, &msg, w);
    assert!(verify(&p, &Statement { target, msg, pk_len: 0 }, &pf));
}

/// Any other hash is rejected rather than panicking: every bit of it is checked.
#[test]
fn every_hash_bit_is_checked() {
    let p = Params::FAST;
    for (relation, bits) in [(Kind::Hash160, 160), (Kind::Sha256, 256), (Kind::Ripemd160, 160)] {
        for pk in [PK, &GENERATOR_UNCOMPRESSED[..]] {
            let (st, pf) = prove(&p, relation, pk, &[2; 32]).unwrap();
            for j in 0..bits {
                assert!(!verify(&p, &flip(&st, j), &pf), "{relation:?} bit {j}");
            }
        }
    }
}

/// Every tuned setting down to `tau = 6` proves and verifies: grinding at 16 and 20 bits, and the CRT tables for them.
#[test]
fn tuned_settings_prove_and_verify() {
    for tau in Params::TAUS.into_iter().filter(|&t| t >= 6) {
        let p = Params::with_tau(tau).unwrap();
        for relation in RELATIONS {
            let (st, pf) = prove(&p, relation, PK, &[1; 32]).unwrap();
            assert!(verify(&p, &st, &pf), "{p:?}");
            let back = Proof::from_bytes(&p, &st, &pf.to_bytes()).unwrap();
            assert!(verify(&p, &st, &back), "{p:?}");
        }
    }
}

#[test]
fn prover_refuses_bad_inputs() {
    for relation in RELATIONS {
        assert_eq!(prove(&Params::FAST, relation, &[2; 32], &[0; 32]).unwrap_err(), Error::BadLength(32));
        assert_eq!(prove(&Params::FAST, relation, &[4; 33], &[0; 32]).unwrap_err(), Error::BadPrefix(4));
        assert_eq!(prove(&Params::FAST, relation, &[3; 65], &[0; 32]).unwrap_err(), Error::BadPrefix(3));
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
    fn deg(&self, p: &Self::P) -> usize {
        p.0 as usize
    }
    fn xor(&mut self, a: &Self::P, b: &Self::P) -> Self::P {
        (a.0.max(b.0), a.1 ^ b.1)
    }
    fn not(&mut self, a: &Self::P) -> Self::P {
        (a.0, !a.1)
    }
    fn mul(&mut self, a: &Self::P, b: &Self::P) -> Self::P {
        (a.0 + b.0, a.1 & b.1)
    }
    fn input(&mut self, _: bool) -> Self::P {
        self.next += 1;
        (1, self.w[self.next - 1])
    }
    fn commit(&mut self, a: &Self::P) -> Self::P {
        let n = self.input(false);
        if n.1 != a.1 {
            self.violated += 1;
        }
        n
    }
    fn assert_zero(&mut self, a: &Self::P) {
        if a.1 {
            self.violated += 1;
        }
    }
    fn fail(&mut self) {
        self.violated += 1;
    }
    fn val(&self, a: &Self::P) -> bool {
        a.1
    }
}

fn violations(p: &Params, w: &[bool], len: usize, target: &Target) -> usize {
    let mut ctx = Ctx::new(Check { w, next: 0, violated: 0 }, p.dmax);
    synthesize(&mut ctx, &[], len, target);
    assert_eq!(ctx.core.next, w.len());
    ctx.core.violated
}

/// The relations, key lengths and keys that the constraint tests run over.
/// Each is the secret of the circuit, the length in the statement and the target.
fn cases() -> Vec<(Vec<u8>, usize, Target)> {
    let mut out = vec![];
    for relation in RELATIONS {
        for pk in [PK.to_vec(), GENERATOR_UNCOMPRESSED.to_vec()] {
            let (wit, len) = witness_of(relation, &pk);
            out.push((wit, len, Target::of(relation, &pk)));
        }
    }
    out
}

/// Every committed bit is constrained: flipping any one of them breaks a constraint
/// (for a key bit, the output constraints). This covers the free bits of the RIPEMD-160 steps.
/// All bits at the default degree; every fifth one, from a different start, at the other degrees.
#[test]
fn every_committed_bit_is_constrained() {
    use rayon::prelude::*;
    for (n, p) in
        [Params::FAST, Params { dmax: 6, ..Params::FAST }, Params { dmax: 2, ..Params::FAST }].into_iter().enumerate()
    {
        for (pk, len, target) in cases() {
            let (w, _, ok) = witness(&p, &pk, len, &target);
            assert!(ok);
            assert_eq!(violations(&p, &w, len, &target), 0);
            let step = if n == 0 { 1 } else { 5 };
            (0..w.len()).into_par_iter().filter(|j| j % step == n % step).for_each(|j| {
                let mut bad = w.clone();
                bad[j] ^= true;
                assert!(
                    violations(&p, &bad, len, &target) > 0,
                    "bit {j} of {} is unconstrained ({p:?}, {target:?})",
                    w.len()
                );
            });
        }
    }
}

/// The prefix byte is part of the relation: a preimage with another prefix has no satisfying assignment,
/// because the fixed prefix bits are constants of the circuit and not committed bits.
#[test]
fn prefix_is_fixed() {
    let p = Params::FAST;
    for relation in [Kind::Hash160, Kind::Sha256] {
        let mut pk = test_pubkey(33, 4);
        pk[0] = 0x06;
        let target = Target::of(relation, &pk);
        assert!(!witness(&p, &pk, 33, &target).2);
        let mut pk = test_pubkey(65, 4);
        pk[0] = 0x05;
        let target = Target::of(relation, &pk);
        assert!(!witness(&p, &pk, 65, &target).2);
        // 7 of the 8 prefix bits of a compressed key are constants, all 8 of an uncompressed one.
        let l33 = layout(&p, 33, &Target::of(relation, PK)).l;
        let l65 = layout(&p, 65, &Target::of(relation, &GENERATOR_UNCOMPRESSED)).l;
        assert!(l33 < l65);
    }
}

/// The verifier rejects proofs made from unsatisfying assignments (sampled bits).
#[test]
fn cheating_witness_is_rejected() {
    let msg = [3u8; 32];
    for p in PARAMS {
        for (pk, len, target) in cases() {
            let (w, _, _) = witness(&p, &pk, len, &target);
            let n = w.len();
            let mut picks = vec![0, 1, 255, 256, 257, n / 2, n - 2, n - 1];
            let mut state = 12345u64;
            for _ in 0..12 {
                state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                picks.push((state >> 33) as usize % n);
            }
            let st = Statement { target, msg, pk_len: len };
            let honest = prove_with_witness(&p, len, &target, &msg, w.clone());
            assert!(verify(&p, &st, &honest));
            for j in picks {
                let mut bad = w.clone();
                bad[j] ^= true;
                let pf = prove_with_witness(&p, len, &target, &msg, bad);
                assert!(!verify(&p, &st, &pf), "flipped bit {j} accepted");
            }
        }
    }
}

#[test]
fn tampered_proofs_are_rejected() {
    let p = Params::FAST;
    let msg = [7u8; 32];
    let (st, pf) = prove(&p, Kind::Hash160, PK, &msg).unwrap();
    type Tamper = Box<dyn Fn(&mut Proof)>;
    let tamper: Vec<(&str, Tamper)> = vec![
        ("IV", Box::new(|q| q.iv_pre[0] ^= 1)),
        ("correction", Box::new(|q| q.corrections[3][7] ^= 1 << 9)),
        ("gate correction, QuickSilver mask", Box::new(|q| q.cmult[0][1] ^= 1 << 5)),
        ("gate correction, VOLE check mask", Box::new(|q| q.cmult[8][4] ^= 1 << 50)),
        (
            "missing gate correction row",
            Box::new(|q| {
                q.cmult.pop();
            }),
        ),
        ("VOLE check u", Box::new(|q| q.u_tilde[0] ^= 1 << 77)),
        ("VOLE check u, last word", Box::new(|q| q.u_tilde[3] ^= 1)),
        ("masked witness", Box::new(|q| q.d[10] ^= 1 << 3)),
        ("QuickSilver coefficient", Box::new(|q| q.a_tilde[2].0 ^= 1)),
        ("Delta", Box::new(|q| q.delta ^= 1 << 40)),
        ("Delta, grinding bits", Box::new(|q| q.delta ^= 1 << 127)),
        ("grinding counter", Box::new(|q| q.ctr ^= 1)),
        ("opening seed", Box::new(|q| q.nodes[4][2] ^= 1)),
        ("last opening seed", Box::new(|q| q.nodes.last_mut().unwrap()[0] ^= 1)),
        ("hidden leaf commitment", Box::new(|q| q.hidden_coms[8][0] ^= 1)),
        (
            "missing hidden leaf commitment",
            Box::new(|q| {
                q.hidden_coms.pop();
            }),
        ),
        (
            "missing opening seed",
            Box::new(|q| {
                q.nodes.pop();
            }),
        ),
        ("extra opening seed", Box::new(|q| q.nodes.push([0; 16]))),
    ];
    for (what, f) in tamper {
        let mut q = pf.clone();
        f(&mut q);
        assert!(!verify(&p, &st, &q), "tampered {what} accepted");
    }
}

#[test]
fn serialisation_round_trip() {
    for p in PARAMS {
        let msg = [9u8; 32];
        let (st, pf) = prove(&p, Kind::Hash160, PK, &msg).unwrap();
        let bytes = pf.to_bytes();
        assert_eq!(bytes.len(), pf.size());
        let back = Proof::from_bytes(&p, &st, &bytes).unwrap();
        assert!(verify(&p, &st, &back));
        assert!(Proof::from_bytes(&p, &st, &bytes[..bytes.len() - 1]).is_none());
        let mut longer = bytes.clone();
        longer.push(0);
        assert!(Proof::from_bytes(&p, &st, &longer).is_none());
    }
}

#[test]
fn parameter_selection() {
    assert_eq!(Params::with_tau(16), Some(Params::FAST));
    assert_eq!(Params::with_tau(11), Some(Params::SMALL));
    for tau in Params::TAUS {
        assert!(Params::with_tau(tau).is_some());
    }
    assert_eq!(Params::with_tau(3), None);
    assert_eq!(Params::FAST.max_tree_depth(), 8);
    assert_eq!(Params::SMALL.max_tree_depth(), 11);
    // Invalid parameters never verify.
    let (st, pf) = prove(&Params::FAST, Kind::Sha256, PK, &[0; 32]).unwrap();
    assert!(!verify(&Params { dmax: 7, ..Params::FAST }, &st, &pf));
    assert!(Params { dmax: 16, ..Params::FAST }.is_valid());
    assert!(!Params { dmax: 17, ..Params::FAST }.is_valid());
    assert!(Proof::from_bytes(&Params { tau: 1, ..Params::FAST }, &st, &pf.to_bytes()).is_none());
    assert!(!verify(&Params { w_grind: 7, ..Params::FAST }, &st, &pf), "accepted under other grinding");
    assert!(!Params { w_grind: Params::MAX_W_GRIND + 1, ..Params::with_tau(4).unwrap() }.is_valid());
    assert!(!Params { tau: 121, w_grind: 8, ..Params::FAST }.is_valid());
    // tau = 22 has no CRT moduli and falls back to plain bits.
    assert!(!Params::with_tau(22).unwrap().crt);
    assert!(!Params { tau: 22, ..Params::FAST }.is_valid());
    assert!(!verify(&Params { crt: false, ..Params::FAST }, &st, &pf), "accepted without CRT");
}

/// Both ways of forming Delta prove and verify.
#[test]
fn crt_and_plain() {
    for p in [Params::FAST, Params { crt: false, ..Params::FAST }, Params::with_tau(22).unwrap()] {
        let (st, pf) = prove(&p, Kind::Hash160, PK, &[3; 32]).unwrap();
        assert!(verify(&p, &st, &pf), "{p:?}");
    }
}

/// Grinding.
#[test]
fn grinding() {
    let msg = [5u8; 32];
    for w in [0, 8, 12] {
        let p = Params { w_grind: w, t_open: 128 - w, crt: Params::crt_supported(16, w), ..Params::FAST };
        let (st, pf) = prove(&p, Kind::Hash160, PK, &msg).unwrap();
        assert!(verify(&p, &st, &pf), "w_grind = {w}");
        let back = Proof::from_bytes(&p, &st, &pf.to_bytes()).unwrap();
        assert!(verify(&p, &st, &back));
    }
}

/// Every word of the VOLE check is masked by random committed values, so none is constant
/// (with CRT, four field masks; without, the last 16 bits too).
#[test]
fn vole_check_is_fully_masked() {
    for p in [Params::FAST, Params { crt: false, ..Params::FAST }] {
        let ut: Vec<Vec<u128>> = (0..4).map(|_| prove(&p, Kind::Hash160, PK, &[1; 32]).unwrap().1.u_tilde).collect();
        for k in 0..ut[0].len() {
            let col: Vec<u128> = ut.iter().map(|u| u[k]).collect();
            assert!(col.iter().any(|&t| t != 0), "{col:?}");
            assert!(col.windows(2).any(|w| w[0] != w[1]), "{col:?}");
        }
    }
}

/// The label rows are covered by the VOLE check.
#[test]
fn tampered_label_rows_are_rejected() {
    let p = Params::FAST;
    let (st, pf) = prove(&p, Kind::Hash160, PK, &[7; 32]).unwrap();
    let lab = layout(&p, 33, &st.target).lab;
    for j in [lab, lab + 77, lab + 127] {
        let mut q = pf.clone();
        q.corrections[3][j / 64] ^= 1 << (j % 64);
        assert!(!verify(&p, &st, &q), "tampered label row {j} accepted");
    }
}

#[test]
fn tampered_vole_check_without_crt_is_rejected() {
    let p = Params { crt: false, ..Params::FAST };
    let (st, pf) = prove(&p, Kind::Hash160, PK, &[7; 32]).unwrap();
    for (k, x) in [(0, 1u128 << 77), (1, 1), (1, 1 << 16)] {
        let mut q = pf.clone();
        q.u_tilde[k] ^= x;
        assert!(!verify(&p, &st, &q), "tampered u_tilde[{k}] ^ {x:#x} accepted");
    }
}

/// Flipping several committed bits at once never cancels out: some constraint still breaks.
#[test]
fn several_flipped_bits_are_caught() {
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut rnd = move || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (state >> 33) as usize
    };
    for p in [Params::FAST, Params { dmax: 6, ..Params::FAST }, Params { dmax: 2, ..Params::FAST }] {
        for (pk, len, target) in cases() {
            let (w, _, _) = witness(&p, &pk, len, &target);
            for _ in 0..1000 {
                let mut bad = w.clone();
                // Two to five flips, half of the time next to each other, where carries could cancel.
                let (n, at) = (2 + rnd() % 4, rnd() % w.len());
                let near = rnd() % 2 == 0;
                let mut flipped = Vec::new();
                for _ in 0..n {
                    let j = if near { (at + rnd() % 40) % w.len() } else { rnd() % w.len() };
                    if !flipped.contains(&j) {
                        flipped.push(j);
                        bad[j] ^= true;
                    }
                }
                assert!(violations(&p, &bad, len, &target) > 0, "flips {flipped:?} pass at degree {}", p.dmax);
            }
        }
    }
}

/// Committed bits of each relation on a hashed key, and a satisfied circuit at every degree budget up to 10.
#[test]
fn committed_bits() {
    let count = |dmax: usize, len: usize, kind: Kind| {
        let p = Params { dmax, ..Params::FAST };
        let pk = test_pubkey(len, 1);
        let (wit, len) = witness_of(kind, &pk);
        let (w, _, ok) = witness(&p, &wit, len, &Target::of(kind, &pk));
        assert!(ok, "{kind:?} at degree {dmax}");
        w.len()
    };
    for dmax in 2..=10 {
        for len in [33, 65] {
            for kind in RELATIONS {
                count(dmax, len, kind);
            }
        }
    }
    // One SHA-256 block costs the key, plus per round: the schedule word, the two new state words and,
    // below degree 10, one partial sum.
    assert!(count(6, 33, Kind::Sha256) <= 7400);
    assert!(count(10, 33, Kind::Sha256) <= 5650);
    // A RIPEMD-160 step costs its output word and a few carries.
    assert!(count(6, 33, Kind::Hash160) <= 15900);
    assert!(count(10, 33, Kind::Hash160) <= 12600);
    // RIPEMD-160 alone: the 256 bits of the digest and one block, the same for both key lengths.
    assert!(count(6, 33, Kind::Ripemd160) <= 7200);
    assert!(count(10, 33, Kind::Ripemd160) <= 6100);
    assert_eq!(count(6, 33, Kind::Ripemd160), count(6, 65, Kind::Ripemd160));
}
