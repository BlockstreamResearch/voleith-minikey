//! Completeness, binding and soundness checks of the VOLE-in-the-head prover.

use voleith::Relation;
use voleith_gadgets::{Core, Ctx};
use voleith_minikey::minikey::{derive_sk, test_minikey};
use voleith_minikey::{Error, Params, Proof, Statement, layout, prove, prove_with_witness, verify, witness};
use voleith_relations::Sha256Preimage;

const WIKI: &[u8] = b"S6c56bnXQiBjk9mqSYE7ykVQ7NzrRy";
const PARAMS: [Params; 4] =
    [Params::FAST, Params::SMALL, Params { crt: false, ..Params::FAST }, Params { dmax: 6, ..Params::FAST }];

fn sk_of(m: &[u8]) -> [u8; 32] {
    derive_sk(m).unwrap()
}

#[test]
fn circuit_matches_reference() {
    for len in [30, 22] {
        for seed in 0..20 {
            let mk = test_minikey(len, seed);
            let (_, _, ok) = witness(&Params::FAST, &mk, len, &sk_of(&mk));
            assert!(ok, "circuit rejects an honest minikey");
            let mut sk = sk_of(&mk);
            sk[seed as usize % 32] ^= 1 << (seed % 8);
            assert!(!witness(&Params::FAST, &mk, len, &sk).2, "circuit accepts a wrong sk");
        }
    }
}

#[test]
fn honest_proofs_verify() {
    for p in PARAMS {
        for mk in [WIKI.to_vec(), test_minikey(22, 3)] {
            let msg = [0x42u8; 32];
            let (st, pf) = prove(&p, &mk, &msg).unwrap();
            assert_eq!(st, Statement { sk: sk_of(&mk), msg, minikey_len: mk.len() });
            assert!(verify(&p, &st, &pf), "{p:?}, length {}", mk.len());
        }
    }
}

#[test]
fn proof_is_bound_to_statement() {
    for p in PARAMS {
        let msg = [0x42u8; 32];
        let (st, pf) = prove(&p, WIKI, &msg).unwrap();
        for i in [0, 17, 31] {
            let mut s = st;
            s.msg[i] ^= 0x01;
            assert!(!verify(&p, &s, &pf), "accepted for another msg");
            let mut s = st;
            s.sk[i] ^= 0x80;
            assert!(!verify(&p, &s, &pf), "accepted for another sk");
        }
        assert!(!verify(&p, &Statement { minikey_len: 22, ..st }, &pf), "accepted for another length");
        assert!(!verify(&p, &Statement { minikey_len: 31, ..st }, &pf), "accepted for an invalid length");
        // A different minikey proves its own sk, not this one.
        let other = test_minikey(30, 9);
        let (_, pf2) = prove(&p, &other, &msg).unwrap();
        assert!(!verify(&p, &st, &pf2));
        // Another parameter set does not accept it.
        let q = if p.tau == 16 { Params::SMALL } else { Params::FAST };
        assert!(!verify(&q, &st, &pf));
    }
}

/// Any other sk is rejected rather than panicking: no checked output bit of the circuit is a constant.
#[test]
fn every_sk_bit_is_checked() {
    let p = Params::FAST;
    let (st, pf) = prove(&p, WIKI, &[2; 32]).unwrap();
    for j in 0..256 {
        let mut s = st;
        s.sk[j / 8] ^= 1 << (j % 8);
        assert!(!verify(&p, &s, &pf), "sk bit {j}");
    }
}

/// Every tuned setting down to `tau = 5` proves and verifies: grinding at 16, 20 and 24 bits, and the CRT tables for them.
#[test]
fn tuned_settings_prove_and_verify() {
    for tau in Params::TAUS.into_iter().filter(|&t| t >= 5) {
        let p = Params::with_tau(tau).unwrap();
        let (st, pf) = prove(&p, WIKI, &[1; 32]).unwrap();
        assert!(verify(&p, &st, &pf), "{p:?}");
        let back = Proof::from_bytes(&p, &st, &pf.to_bytes()).unwrap();
        assert!(verify(&p, &st, &back), "{p:?}");
    }
}

#[test]
fn prover_refuses_bad_inputs() {
    assert_eq!(prove(&Params::FAST, b"S123", &[0; 32]).unwrap_err(), Error::BadLength(4));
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

fn violations(p: &Params, w: &[bool], sk: &[u8; 32]) -> usize {
    let mut ctx = Ctx::new(Check { w, next: 0, violated: 0 }, p.dmax);
    Sha256Preimage { len: 30, digest: *sk }.synthesize(&mut ctx, None);
    assert_eq!(ctx.core.next, w.len());
    ctx.core.violated
}

/// Every committed bit is constrained: flipping any one of them breaks a constraint
/// (for a minikey bit, the output constraints).
#[test]
fn every_committed_bit_is_constrained() {
    for p in PARAMS {
        let sk = sk_of(WIKI);
        let (w, _, ok) = witness(&p, WIKI, 30, &sk);
        assert!(ok);
        assert_eq!(violations(&p, &w, &sk), 0);
        for j in 0..w.len() {
            let mut bad = w.clone();
            bad[j] ^= true;
            assert!(violations(&p, &bad, &sk) > 0, "bit {j} of {} is unconstrained ({p:?})", w.len());
        }
    }
}

/// The verifier rejects proofs made from unsatisfying assignments (sampled bits).
#[test]
fn cheating_witness_is_rejected() {
    let msg = [3u8; 32];
    for p in PARAMS {
        let sk = sk_of(WIKI);
        let (w, _, _) = witness(&p, WIKI, 30, &sk);
        let n = w.len();
        let mut picks = vec![0, 1, 239, 240, n / 2, n - 2, n - 1];
        let mut state = 12345u64;
        for _ in 0..25 {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            picks.push((state >> 33) as usize % n);
        }
        let st = Statement { sk, msg, minikey_len: 30 };
        let honest = prove_with_witness(&p, WIKI, &sk, &msg, w.clone());
        assert!(verify(&p, &st, &honest));
        for j in picks {
            let mut bad = w.clone();
            bad[j] ^= true;
            let pf = prove_with_witness(&p, WIKI, &sk, &msg, bad);
            assert!(!verify(&p, &st, &pf), "flipped bit {j} accepted");
        }
    }
}

#[test]
fn tampered_proofs_are_rejected() {
    let p = Params::FAST;
    let msg = [7u8; 32];
    let (st, pf) = prove(&p, WIKI, &msg).unwrap();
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
        ("grinding counter beyond its bits", Box::new(move |q| q.ctr += 1 << p.ctr_bits())),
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
        let (st, pf) = prove(&p, WIKI, &msg).unwrap();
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

/// Flipping any sampled bit of the encoding, padding bits included, gives a proof that fails to decode or to verify.
#[test]
fn tampered_encodings_are_rejected() {
    for p in [Params::FAST, Params::with_tau(6).unwrap(), Params { crt: false, ..Params::FAST }] {
        let (st, pf) = prove(&p, WIKI, &[8; 32]).unwrap();
        let bytes = pf.to_bytes();
        let n = 8 * bytes.len();
        let mut picks: Vec<usize> = (0..n).step_by(997).collect();
        picks.extend(n - 8..n);
        for j in picks {
            let mut b = bytes.clone();
            b[j / 8] ^= 1 << (j % 8);
            assert!(!Proof::from_bytes(&p, &st, &b).is_some_and(|q| verify(&p, &st, &q)), "bit {j} of {n} ({p:?})");
        }
    }
}

/// Delta travels as its covered bits alone: the grinding bits are left out of the encoding, and a proof that
/// sets any of them is rejected, so a proof has one encoding.
#[test]
fn packed_delta_is_canonical() {
    for p in [Params::FAST, Params::with_tau(6).unwrap(), Params { crt: false, ..Params::FAST }] {
        let (st, pf) = prove(&p, WIKI, &[5; 32]).unwrap();
        let covered = 128 - p.w_grind;
        assert_eq!(pf.delta >> covered, 0);
        let back = Proof::from_bytes(&p, &st, &pf.to_bytes()).unwrap();
        assert_eq!((back.delta, back.ctr), (pf.delta, pf.ctr));
        for b in [covered, 127 - p.w_grind / 2, 127] {
            let mut q = pf.clone();
            q.delta |= 1 << b;
            assert!(!verify(&p, &st, &q), "Delta bit {b} accepted ({p:?})");
        }
    }
}

/// The counter takes `w_grind + 16` bits up to the 32 that the transcript hashes, and a proof at the largest
/// `w_grind` keeps all of them.
#[test]
fn grinding_counter_width() {
    let widths: Vec<usize> = Params::TAUS.iter().map(|&t| Params::with_tau(t).unwrap().ctr_bits()).collect();
    assert_eq!(widths, [24, 24, 28, 29, 32, 32, 32, 32, 32]);
    // 2^28 hashes, but short vectors and every opening allowed.
    let p = Params { tau: 16, w_grind: Params::MAX_W_GRIND, t_open: 100, crt: false, ..Params::FAST };
    let (st, pf) = prove(&p, WIKI, &[6; 32]).unwrap();
    assert!(verify(&p, &st, &pf));
    let back = Proof::from_bytes(&p, &st, &pf.to_bytes()).unwrap();
    assert_eq!(back.ctr, pf.ctr);
    assert!(verify(&p, &st, &back));
    let mut q = pf.clone();
    q.ctr ^= 1 << 31;
    assert!(!verify(&p, &st, &q));
}

/// A `t_open` out of reach exhausts the counter, and the prover gives up after a few fresh starts.
#[test]
#[should_panic(expected = "grinding keeps exhausting the counter")]
fn unreachable_opening_gives_up() {
    let _ = prove(&Params { w_grind: 0, t_open: 20, crt: false, ..Params::FAST }, WIKI, &[1; 32]);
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
    let (st, pf) = prove(&Params::FAST, WIKI, &[0; 32]).unwrap();
    assert!(!verify(&Params { dmax: 7, ..Params::FAST }, &st, &pf));
    assert!(Params { dmax: 16, ..Params::FAST }.is_valid());
    assert!(!Params { dmax: 17, ..Params::FAST }.is_valid());
    assert!(Proof::from_bytes(&Params { tau: 1, ..Params::FAST }, &st, &pf.to_bytes()).is_none());
    assert!(!verify(&Params { w_grind: 7, ..Params::FAST }, &st, &pf), "accepted under other grinding");
    assert!(!Params { tau: 121, w_grind: 8, ..Params::FAST }.is_valid());
    assert!(!Params { w_grind: Params::MAX_W_GRIND + 1, ..Params::with_tau(4).unwrap() }.is_valid());
    // tau = 22 has no CRT moduli and falls back to plain bits.
    assert!(!Params::with_tau(22).unwrap().crt);
    assert!(!Params { tau: 22, ..Params::FAST }.is_valid());
    assert!(!verify(&Params { crt: false, ..Params::FAST }, &st, &pf), "accepted without CRT");
}

/// Both ways of forming Delta prove and verify.
#[test]
fn crt_and_plain() {
    for p in [Params::FAST, Params { crt: false, ..Params::FAST }, Params::with_tau(22).unwrap()] {
        let (st, pf) = prove(&p, WIKI, &[3; 32]).unwrap();
        assert!(verify(&p, &st, &pf), "{p:?}");
    }
}

/// Grinding.
#[test]
fn grinding() {
    let msg = [5u8; 32];
    for w in [0, 8, 12] {
        let p = Params { w_grind: w, t_open: 128 - w, crt: Params::crt_supported(16, w), ..Params::FAST };
        let (st, pf) = prove(&p, WIKI, &msg).unwrap();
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
        let ut: Vec<Vec<u128>> = (0..4).map(|_| prove(&p, WIKI, &[1; 32]).unwrap().1.u_tilde).collect();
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
    let (st, pf) = prove(&p, WIKI, &[7; 32]).unwrap();
    let lab = layout(&p, 30, &st.sk).lab;
    for j in [lab, lab + 77, lab + 127] {
        let mut q = pf.clone();
        q.corrections[3][j / 64] ^= 1 << (j % 64);
        assert!(!verify(&p, &st, &q), "tampered label row {j} accepted");
    }
}

/// The minikey relation with 128 dedicated label rows instead of witness rows.
struct Dedicated(Sha256Preimage);
impl Relation for Dedicated {
    type Witness = [u8];
    const DOMAIN: &'static [u8] = Sha256Preimage::DOMAIN;
    fn public_inputs(&self) -> Vec<u8> {
        self.0.public_inputs()
    }
    fn synthesize<C: Core>(&self, ctx: &mut Ctx<C>, w: Option<&[u8]>) {
        self.0.synthesize(ctx, w)
    }
}

/// With CRT, the labels are 128 witness rows from the middle of the circuit, which saves 128 corrected rows;
/// a relation that does not allow it gets dedicated rows before the witness, and both prove and verify.
#[test]
fn witness_and_dedicated_labels() {
    let rel = Sha256Preimage { len: 30, digest: sk_of(WIKI) };
    for p in [Params::FAST, Params::with_tau(6).unwrap(), Params { dmax: 6, ..Params::FAST }] {
        let (own, ded) = (voleith::layout(&p, &rel), voleith::layout(&p, &Dedicated(rel)));
        assert_eq!((own.w0, own.nc), (0, own.l));
        assert!(own.lab + 128 > own.l / 2 && own.lab + 128 <= own.l && own.lab % 128 == 0);
        assert_eq!((ded.w0, ded.lab, ded.nc), (128, 0, own.nc + 128));
        let msg = [4u8; 32];
        let pf = voleith::prove(&p, &Dedicated(rel), WIKI, &msg);
        assert!(voleith::verify(&p, &Dedicated(rel), &msg, &pf));
        let mut q = pf.clone();
        q.corrections[2][1] ^= 1 << 3;
        assert!(!voleith::verify(&p, &Dedicated(rel), &msg, &q), "tampered dedicated label row accepted");
        // The two layouts are different proofs.
        assert!(!voleith::verify(&p, &rel, &msg, &pf));
    }
    // Without CRT there are no labels.
    let p = Params { crt: false, ..Params::FAST };
    assert_eq!(voleith::layout(&p, &rel).nc, voleith::layout(&p, &Dedicated(rel)).nc);
}

#[test]
fn tampered_vole_check_without_crt_is_rejected() {
    let p = Params { crt: false, ..Params::FAST };
    let (st, pf) = prove(&p, WIKI, &[7; 32]).unwrap();
    for (k, x) in [(0, 1u128 << 77), (1, 1), (1, 1 << 16)] {
        let mut q = pf.clone();
        q.u_tilde[k] ^= x;
        assert!(!verify(&p, &st, &q), "tampered u_tilde[{k}] ^ {x:#x} accepted");
    }
}

/// Flipping several committed bits at once never cancels out: some constraint still breaks.
#[test]
fn several_flipped_bits_are_caught() {
    let sk = sk_of(WIKI);
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut rnd = move || {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (state >> 33) as usize
    };
    for p in [Params::FAST, Params { dmax: 6, ..Params::FAST }, Params { dmax: 2, ..Params::FAST }] {
        let (w, _, _) = witness(&p, WIKI, 30, &sk);
        for _ in 0..3000 {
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
            assert!(violations(&p, &bad, &sk) > 0, "flips {flipped:?} pass at degree {}", p.dmax);
        }
    }
}
