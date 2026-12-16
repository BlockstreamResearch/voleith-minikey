//! The relations on a derived key: the last hop of BIP32 with the parent's chain code, or the HMAC midstates, as the secret.

use rayon::prelude::*;
use voleith_gadgets::{Core, Ctx};
use voleith_pq_recovery::bip32::{
    ChildKey, HARDENED, HardenedKey, ckd_priv, hardened_witness_of, hmac_sha512, master_digest, master_from_digest,
    public_key, witness_of,
};
use voleith_pq_recovery::pubkey::hash160;
use voleith_pq_recovery::{
    Error, Kind, Params, Proof, Statement, Target, layout, prove, prove_bip32, prove_master, prove_with_witness,
    synthesize, verify, witness,
};

const RELATIONS: [Kind; 2] = [Kind::Bip32, Kind::Bip32Midstate];
const ORDER: [u8; 32] = [
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe, 0xba, 0xae, 0xdc,
    0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x41,
];

/// A parent key and its chain code.
fn wallet(seed: u32) -> ([u8; 32], [u8; 32]) {
    let i = hmac_sha512(b"Bitcoin seed", &seed.to_le_bytes());
    (i[..32].try_into().unwrap(), i[32..].try_into().unwrap())
}

fn child_of(seed: u32, index: u32) -> (ChildKey, [u8; 32]) {
    let (parent, chain) = wallet(seed);
    let (child, _) = ckd_priv(&parent, &chain, index).unwrap();
    (ChildKey { child, parent, index }, chain)
}

fn accepts(p: &Params, relation: Kind, chain: &[u8; 32], key: &ChildKey) -> bool {
    witness(p, &witness_of(relation == Kind::Bip32Midstate, chain), 0, &Target::bip32(relation, key)).2
}

/// The circuit accepts the chain code that derived the key and nothing else: another chain code, another
/// parent, another index or another child all fail.
#[test]
fn circuit_matches_reference() {
    let cases: Vec<(u32, u32)> = (0..12).flat_map(|s| [(s, s), (s, HARDENED + 7 * s)]).collect();
    cases.par_iter().for_each(|&(seed, index)| {
        let (key, chain) = child_of(seed, index);
        for relation in RELATIONS {
            let p = Params { dmax: [6, 10, 2, 16][seed as usize % 4], ..Params::FAST };
            assert!(accepts(&p, relation, &chain, &key), "circuit rejects an honest derivation");
            assert!(!accepts(&p, relation, &wallet(seed + 100).1, &key), "another chain code accepted");
            assert!(!accepts(&p, relation, &chain, &ChildKey { index: index ^ 1, ..key }), "another index accepted");
            assert!(
                !accepts(&p, relation, &chain, &ChildKey { index: index ^ HARDENED, ..key }),
                "the other kind of index accepted"
            );
            let mut other = key;
            other.child[31] ^= 1;
            assert!(!accepts(&p, relation, &chain, &other), "another child accepted");
            // A thief who knows the child key and picks a parent and a chain code of his own.
            let (parent, chain2) = wallet(seed + 200);
            assert!(!accepts(&p, relation, &chain2, &ChildKey { parent, ..key }), "a made-up parent accepted");
        }
    });
}

#[test]
fn honest_proofs_verify_and_are_bound() {
    let msg = [0x42u8; 32];
    let settings = [Params::FAST, Params { dmax: 6, ..Params::SMALL }, Params { crt: false, ..Params::FAST }];
    for (n, p) in settings.into_iter().enumerate() {
        for relation in RELATIONS {
            for index in [3, HARDENED + 3] {
                let (parent, chain) = wallet(n as u32);
                let (st, pf) = prove_bip32(&p, relation, &parent, &chain, index, &msg).unwrap();
                let key = st.target.child_key().unwrap();
                assert_eq!(key, child_of(n as u32, index).0);
                assert_eq!(st, Statement { target: Target::bip32(relation, &key), msg, pk_len: 0 });
                // What a node compares with the output.
                assert_eq!(st.target.hash160(), hash160(&public_key(&key.child, true).unwrap()));
                assert_eq!(key.public_key(false).unwrap().len(), 65);
                assert!(verify(&p, &st, &pf), "{p:?}, {relation:?}, index {index}");
                let back = Proof::from_bytes(&p, &st, &pf.to_bytes()).unwrap();
                assert!(verify(&p, &st, &back));

                let with = |k: ChildKey| Statement { target: Target::bip32(relation, &k), ..st };
                let mut s = st;
                s.msg[9] ^= 2;
                assert!(!verify(&p, &s, &pf), "accepted for another msg");
                let mut k = key;
                k.child[20] ^= 4;
                assert!(!verify(&p, &with(k), &pf), "accepted for another child key");
                let mut k = key;
                k.parent[31] ^= 1;
                assert!(!verify(&p, &with(k), &pf), "accepted for another parent key");
                assert!(!verify(&p, &with(ChildKey { index: index + 1, ..key }), &pf), "accepted for another index");
                assert!(!verify(&p, &with(ChildKey { index: index ^ HARDENED, ..key }), &pf));
                let swapped = if relation == Kind::Bip32 { Kind::Bip32Midstate } else { Kind::Bip32 };
                assert!(
                    !verify(&p, &Statement { target: Target::bip32(swapped, &key), ..st }, &pf),
                    "accepted for the other relation"
                );
                assert!(!verify(&p, &Statement { pk_len: 33, ..st }, &pf));
            }
        }
    }
}

/// A proof made with another chain code is for another child key.
#[test]
fn another_chain_code_gives_another_statement() {
    let p = Params::FAST;
    let (parent, chain) = wallet(1);
    let (st, _) = prove_bip32(&p, Kind::Bip32, &parent, &chain, 0, &[0; 32]).unwrap();
    let (st2, pf2) = prove_bip32(&p, Kind::Bip32, &parent, &wallet(2).1, 0, &[0; 32]).unwrap();
    assert_ne!(st.target.child_key().unwrap().child, st2.target.child_key().unwrap().child);
    assert!(verify(&p, &st2, &pf2));
    assert!(!verify(&p, &st, &pf2));
}

/// Statements with keys that are not valid never verify and never panic.
#[test]
fn invalid_statements_are_rejected() {
    let p = Params::FAST;
    let (parent, chain) = wallet(5);
    let (st, pf) = prove_bip32(&p, Kind::Bip32Midstate, &parent, &chain, 1, &[0; 32]).unwrap();
    let key = st.target.child_key().unwrap();
    for bad in [
        ChildKey { child: [0; 32], ..key },
        ChildKey { child: ORDER, ..key },
        ChildKey { parent: [0; 32], ..key },
        ChildKey { parent: [0xff; 32], ..key },
        ChildKey { parent: key.child, ..key },
    ] {
        assert!(bad.hmac_inputs().is_none());
        let s = Statement { target: Target::bip32(Kind::Bip32Midstate, &bad), ..st };
        assert!(!verify(&p, &s, &pf));
        assert!(Proof::from_bytes(&p, &s, &pf.to_bytes()).is_none());
        assert_eq!(s.target.hash160() == st.target.hash160(), bad.child == key.child);
    }
    assert_eq!(prove_bip32(&p, Kind::Bip32, &[0; 32], &chain, 0, &[0; 32]).unwrap_err(), Error::BadPrivateKey);
    assert_eq!(prove_bip32(&p, Kind::Bip32, &ORDER, &chain, 0, &[0; 32]).unwrap_err(), Error::BadPrivateKey);
}

#[test]
#[should_panic(expected = "prove_bip32")]
fn prove_does_not_take_the_relation() {
    let _ = prove(&Params::FAST, Kind::Bip32, &voleith_pq_recovery::pubkey::GENERATOR, &[0; 32]);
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

fn violations(p: &Params, w: &[bool], target: &Target) -> usize {
    let mut ctx = Ctx::new(Check { w, next: 0, violated: 0 }, p.dmax);
    synthesize(&mut ctx, &[], 0, target);
    assert_eq!(ctx.core.next, w.len());
    ctx.core.violated
}

/// Every committed bit is constrained: flipping any one of them breaks a constraint. All bits of the midstate
/// relation at the default degree; every fifth one of the others.
#[test]
fn every_committed_bit_is_constrained() {
    for (n, (relation, p)) in [
        (Kind::Bip32Midstate, Params::FAST),
        (Kind::Bip32, Params::FAST),
        (Kind::Bip32, Params { dmax: 6, ..Params::FAST }),
        (Kind::Bip32Midstate, Params { dmax: 16, ..Params::FAST }),
    ]
    .into_iter()
    .enumerate()
    {
        let (key, chain) = child_of(30 + n as u32, if n % 2 == 0 { 2 } else { HARDENED });
        let target = Target::bip32(relation, &key);
        let (w, _, ok) = witness(&p, &witness_of(relation == Kind::Bip32Midstate, &chain), 0, &target);
        assert!(ok);
        assert_eq!(violations(&p, &w, &target), 0);
        let step = if n == 0 { 1 } else { 5 };
        (0..w.len()).into_par_iter().filter(|j| j % step == n % step).for_each(|j| {
            let mut bad = w.clone();
            bad[j] ^= true;
            assert!(violations(&p, &bad, &target) > 0, "bit {j} of {} is unconstrained ({relation:?}, {p:?})", w.len());
        });
    }
}

/// The verifier rejects proofs made from unsatisfying assignments (sampled bits).
#[test]
fn cheating_witness_is_rejected() {
    let msg = [3u8; 32];
    for (relation, p) in [(Kind::Bip32, Params::FAST), (Kind::Bip32Midstate, Params { dmax: 6, ..Params::SMALL })] {
        let (key, chain) = child_of(8, 4);
        let target = Target::bip32(relation, &key);
        let wit = witness_of(relation == Kind::Bip32Midstate, &chain);
        let (w, _, _) = witness(&p, &wit, 0, &target);
        let st = Statement { target, msg, pk_len: 0 };
        assert!(verify(&p, &st, &prove_with_witness(&p, 0, &target, &msg, w.clone())));
        let n = w.len();
        [0, 1, 255, 256, 1023, 1024, n / 3, n / 2, n - 65, n - 1].into_par_iter().for_each(|j| {
            let mut bad = w.clone();
            bad[j] ^= true;
            let pf = prove_with_witness(&p, 0, &target, &msg, bad);
            assert!(!verify(&p, &st, &pf), "flipped bit {j} accepted ({relation:?})");
        });
    }
}

// The hardened relations: the parent's private key is a secret of the proof.

const HARDENED_RELATIONS: [Kind; 2] = [Kind::Bip32Hardened, Kind::Bip32HardenedMidstate];

fn hardened_accepts(p: &Params, relation: Kind, parent: &[u8; 32], chain: &[u8; 32], key: &HardenedKey) -> bool {
    witness(
        p,
        &hardened_witness_of(relation == Kind::Bip32HardenedMidstate, parent, chain),
        0,
        &Target::bip32_hardened(relation, key),
    )
    .2
}

/// The circuit accepts the parent and chain code that derived the key and nothing else. The seeds cover parents
/// above and below the child, the two cases of the addition modulo the group order.
#[test]
fn hardened_circuit_matches_reference() {
    let borrows: Vec<bool> = (0..16u32)
        .into_par_iter()
        .map(|seed| {
            let index = HARDENED + 11 * seed;
            let (parent, chain) = wallet(seed);
            let (child, _) = ckd_priv(&parent, &chain, index).unwrap();
            let key = HardenedKey { child, index };
            for relation in HARDENED_RELATIONS {
                let p = Params { dmax: [6, 10, 2, 16][seed as usize % 4], ..Params::FAST };
                assert!(hardened_accepts(&p, relation, &parent, &chain, &key), "circuit rejects an honest derivation");
                let (parent2, chain2) = wallet(seed + 100);
                assert!(!hardened_accepts(&p, relation, &parent, &chain2, &key), "another chain code accepted");
                assert!(!hardened_accepts(&p, relation, &parent2, &chain, &key), "another parent accepted");
                assert!(!hardened_accepts(&p, relation, &parent2, &chain2, &key), "another wallet accepted");
                assert!(
                    !hardened_accepts(&p, relation, &parent, &chain, &HardenedKey { index: index + 1, ..key }),
                    "another index accepted"
                );
                let mut other = key;
                other.child[31] ^= 1;
                assert!(!hardened_accepts(&p, relation, &parent, &chain, &other), "another child accepted");
            }
            parent > child
        })
        .collect();
    assert!(borrows.contains(&true) && borrows.contains(&false));
}

#[test]
fn hardened_proofs_verify_and_are_bound() {
    let msg = [0x42u8; 32];
    for (n, p) in [Params::FAST, Params { dmax: 6, ..Params::SMALL }, Params { crt: false, ..Params::FAST }]
        .into_iter()
        .enumerate()
    {
        for relation in HARDENED_RELATIONS {
            let index = HARDENED + 5;
            let (parent, chain) = wallet(50 + n as u32);
            let (st, pf) = prove_bip32(&p, relation, &parent, &chain, index, &msg).unwrap();
            let key = st.target.hardened_key().unwrap();
            assert_eq!(key, HardenedKey { child: ckd_priv(&parent, &chain, index).unwrap().0, index });
            assert_eq!(st, Statement { target: Target::bip32_hardened(relation, &key), msg, pk_len: 0 });
            // The statement holds the child's key and the index and nothing of the parent.
            assert_eq!(st.target.bytes(), key.to_bytes());
            assert_eq!(st.target.hash160(), hash160(&public_key(&key.child, true).unwrap()));
            assert!(verify(&p, &st, &pf), "{p:?}, {relation:?}");
            assert!(verify(&p, &st, &Proof::from_bytes(&p, &st, &pf.to_bytes()).unwrap()));

            let mut s = st;
            s.msg[0] ^= 1;
            assert!(!verify(&p, &s, &pf), "accepted for another msg");
            let mut k = key;
            k.child[7] ^= 8;
            assert!(
                !verify(&p, &Statement { target: Target::bip32_hardened(relation, &k), ..st }, &pf),
                "accepted for another child key"
            );
            assert!(!verify(
                &p,
                &Statement { target: Target::bip32_hardened(relation, &HardenedKey { index: index + 1, ..key }), ..st },
                &pf
            ));
            let swapped =
                if relation == Kind::Bip32Hardened { Kind::Bip32HardenedMidstate } else { Kind::Bip32Hardened };
            assert!(
                !verify(&p, &Statement { target: Target::bip32_hardened(swapped, &key), ..st }, &pf),
                "accepted for the other relation"
            );
            // Statements that are not valid never verify: an index that is not hardened, a key out of range.
            for bad in [
                HardenedKey { index: 5, ..key },
                HardenedKey { child: [0; 32], ..key },
                HardenedKey { child: ORDER, ..key },
            ] {
                let s = Statement { target: Target::bip32_hardened(relation, &bad), ..st };
                assert!(!verify(&p, &s, &pf));
                assert!(Proof::from_bytes(&p, &s, &pf.to_bytes()).is_none());
            }
        }
    }
    let (parent, chain) = wallet(1);
    assert_eq!(
        prove_bip32(&Params::FAST, Kind::Bip32Hardened, &parent, &chain, 7, &msg).unwrap_err(),
        Error::NotHardened
    );
    assert_eq!(
        prove_bip32(&Params::FAST, Kind::Bip32Hardened, &[0; 32], &chain, HARDENED, &msg).unwrap_err(),
        Error::BadPrivateKey
    );
}

/// Every committed bit of the hardened relations is constrained, and the verifier rejects a proof made from an
/// assignment with one bit flipped.
#[test]
fn hardened_committed_bits_are_constrained() {
    for (n, (relation, p)) in [
        (Kind::Bip32HardenedMidstate, Params::FAST),
        (Kind::Bip32Hardened, Params::FAST),
        (Kind::Bip32HardenedMidstate, Params { dmax: 6, ..Params::FAST }),
    ]
    .into_iter()
    .enumerate()
    {
        let index = HARDENED + n as u32;
        let (parent, chain) = wallet(70 + n as u32);
        let key = HardenedKey { child: ckd_priv(&parent, &chain, index).unwrap().0, index };
        let target = Target::bip32_hardened(relation, &key);
        let wit = hardened_witness_of(relation == Kind::Bip32HardenedMidstate, &parent, &chain);
        let (w, _, ok) = witness(&p, &wit, 0, &target);
        assert!(ok);
        assert_eq!(violations(&p, &w, &target), 0);
        let step = if n == 0 { 1 } else { 5 };
        (0..w.len()).into_par_iter().filter(|j| j % step == n % step).for_each(|j| {
            let mut bad = w.clone();
            bad[j] ^= true;
            assert!(violations(&p, &bad, &target) > 0, "bit {j} of {} is unconstrained ({relation:?}, {p:?})", w.len());
        });
        if n < 2 {
            let msg = [5u8; 32];
            let st = Statement { target, msg, pk_len: 0 };
            assert!(verify(&p, &st, &prove_with_witness(&p, 0, &target, &msg, w.clone())));
            let l = w.len();
            // The secret key, the parent key, the difference and its borrow bit, and bits of the hashes.
            [0, 255, 256, 511, 1024, 1280, 1536, 1537, l / 2, l - 1].into_par_iter().filter(|j| *j < l).for_each(|j| {
                let mut bad = w.clone();
                bad[j] ^= true;
                assert!(
                    !verify(&p, &st, &prove_with_witness(&p, 0, &target, &msg, bad)),
                    "flipped bit {j} accepted ({relation:?})"
                );
            });
        }
    }
}

// The experiment on the master key: the inner digest of HMAC-SHA512("Bitcoin seed", seed) is the secret and one
// compression is the circuit.

/// The circuit accepts the inner digest of the seed and no other 64 bytes, at every degree; proofs verify, are
/// bound to the master key and the message, and survive serialization.
#[test]
fn master_digest_experiment() {
    (0u8..8).into_par_iter().for_each(|s| {
        let seed = vec![s; [16, 32, 64][s as usize % 3]];
        let d = master_digest(&seed);
        let (master, _) = master_from_digest(&d);
        assert_eq!(master.to_vec(), hmac_sha512(b"Bitcoin seed", &seed)[..32].to_vec());
        let target = Target::MasterDigest(master);
        let p = Params { dmax: [6, 10, 2, 16][s as usize % 4], ..Params::FAST };
        assert!(witness(&p, &d, 0, &target).2, "circuit rejects the honest digest");
        for j in [0usize, 7, 255, 256, 511] {
            let mut bad = d;
            bad[j / 8] ^= 1 << (j % 8);
            assert!(!witness(&p, &bad, 0, &target).2, "circuit accepts another digest");
        }
        let mut other = master;
        other[31] ^= 1;
        assert!(!witness(&p, &d, 0, &Target::MasterDigest(other)).2, "circuit accepts another master key");
    });
    let msg = [9u8; 32];
    for p in [Params::FAST, Params::SMALL, Params { dmax: 6, ..Params::FAST }] {
        let (st, pf) = prove_master(&p, &[3u8; 64], &msg).unwrap();
        assert!(verify(&p, &st, &pf));
        assert_eq!(st.target.hash160(), hash160(&public_key(st.target.bytes().try_into().unwrap(), true).unwrap()));
        let pf2 = Proof::from_bytes(&p, &st, &pf.to_bytes()).unwrap();
        assert!(verify(&p, &st, &pf2));
        assert!(!verify(&p, &Statement { msg: [8; 32], ..st }, &pf));
        let (other, _) = prove_master(&p, &[4u8; 64], &msg).unwrap();
        assert!(!verify(&p, &other, &pf));
        // An invalid master key is no statement.
        assert!(!verify(&p, &Statement { target: Target::MasterDigest([0; 32]), ..st }, &pf));
        assert!(!verify(&p, &Statement { target: Target::MasterDigest(ORDER), ..st }, &pf));
    }
}

/// The experiment takes the free-XOR labels of the CRT masks from 128 committed bits in the middle of its
/// circuit; a hop keeps dedicated label rows.
#[test]
fn master_digest_labels_are_witness_rows() {
    let d = master_digest(&[5u8; 32]);
    let target = Target::MasterDigest(master_from_digest(&d).0);
    let lay = layout(&Params::FAST, 0, &target);
    assert_eq!((lay.w0, lay.nc), (0, lay.l));
    assert!(lay.lab + 128 > lay.l / 2 && lay.lab + 128 <= lay.l);
    let (child, _) = ckd_priv(&[1; 32], &[2; 32], 0).unwrap();
    let hop = Target::bip32(Kind::Bip32, &ChildKey { child, parent: [1; 32], index: 0 });
    let lay = layout(&Params::FAST, 0, &hop);
    assert_eq!((lay.w0, lay.lab, lay.nc), (128, 0, lay.l + 128));
}

/// Every committed bit of the experiment's circuit is constrained, and a proof from a flipped assignment fails.
#[test]
fn master_digest_committed_bits_are_constrained() {
    let d = master_digest(&[5u8; 32]);
    let target = Target::MasterDigest(master_from_digest(&d).0);
    for p in [Params::FAST, Params { dmax: 6, ..Params::FAST }] {
        let (w, _, ok) = witness(&p, &d, 0, &target);
        assert!(ok);
        assert_eq!(violations(&p, &w, &target), 0);
        (0..w.len()).into_par_iter().for_each(|j| {
            let mut bad = w.clone();
            bad[j] ^= true;
            assert!(violations(&p, &bad, &target) > 0, "bit {j} is not constrained");
        });
        let mut bad = w.clone();
        bad[100] ^= true;
        let st = Statement { target, msg: [1; 32], pk_len: 0 };
        let pf = prove_with_witness(&p, 0, &target, &st.msg, bad);
        assert!(!verify(&p, &st, &pf));
    }
}
