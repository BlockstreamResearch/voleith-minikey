//! Benchmark of the VOLE-in-the-head prover.
//!
//! Usage: `bench [relation] [runs] [tau,dmax[,w_grind[,t_open]] ...]`
//! Relations: `minikey` (the default: a 30-character Casascius minikey), and those of the pq-recovery usecase:
//! `hash160`, `sha256`, `ripemd160`, `privkey` (`hash160`, `sha256` and `privkey` also with `-uncompressed`, for a 65-byte key),
//! `bip32`, `bip32-midstate`, `bip32-hardened`, `bip32-hardened-midstate`, `master-digest`.
//! With no configuration: tau in {22, 16, 11, 10, 8, 7, 6} at degree 10, plus the degree-2
//! circuit at tau 16 for reference. Missing `w_grind` and `t_open` come from [`Params::with_tau`].
//! tau = 5 takes about half a second a proof and tau = 4 about 9 s: ask for them with `bench 3 5,6` and `bench 1 4,6`.

use std::time::{Duration, Instant};

use voleith::{layout, prove, verify, Params, Relation};
use voleith_minikey::minikey::{derive_sk, test_minikey};
use voleith_minikey::Statement;
use voleith_pq_recovery as pq;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn median(mut v: Vec<Duration>) -> Duration {
    v.sort();
    v[v.len() / 2]
}

fn main() {
    let mut args: Vec<String> = std::env::args().collect();
    // The relation is optional and comes first, so `bench [runs] [configs]` still works.
    let relation = match args.get(1) {
        Some(a) if a.parse::<usize>().is_err() => args.remove(1),
        _ => "minikey".to_string(),
    };
    let runs: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(11);
    let mut cfgs: Vec<Params> = args
        .iter()
        .skip(2)
        .filter_map(|s| {
            let v: Vec<usize> = s.split(',').filter_map(|x| x.parse().ok()).collect();
            let tuned = Params::with_tau(*v.first()?);
            let w_grind = v.get(2).copied().unwrap_or(tuned.map_or(Params::W_GRIND, |q| q.w_grind));
            let tuned = tuned.filter(|q| q.w_grind == w_grind);
            let t_open = v.get(3).copied().unwrap_or(tuned.map_or(128 - w_grind.min(128), |q| q.t_open));
            let p = (2..=4)
                .contains(&v.len())
                .then(|| Params { tau: v[0], w_grind, t_open, dmax: v[1], crt: Params::crt_supported(v[0], w_grind) });
            match p {
                Some(p) if p.is_valid() => Some(p),
                _ => {
                    eprintln!("ignoring unsupported configuration {s}");
                    None
                }
            }
        })
        .collect();
    if cfgs.is_empty() {
        cfgs = Params::TAUS.iter().filter(|&&t| t >= 6).filter_map(|&t| Params::with_tau(t)).collect();
        cfgs.push(Params { tau: 16, dmax: 2, ..Params::FAST });
    }
    let msg = [0x42u8; 32];
    match relation.as_str() {
        "minikey" => {
            let minikey = test_minikey(30, 1);
            let sk = derive_sk(&minikey).unwrap();
            let st = Statement { sk, msg, minikey_len: minikey.len() };
            run(&cfgs, runs, &st, &minikey[..], &msg);
            println!();
            println!("statement: private key {} bound to digest {}", hex(&sk), hex(&msg));
        }
        name => match pq_instance(name, &msg) {
            Some((st, wit)) => {
                if name.starts_with("privkey") {
                    let t = Instant::now();
                    pq::secp256k1::tables();
                    println!("secp256k1 tables built in {:.0?}", t.elapsed());
                }
                run(&cfgs, runs, &st, &wit[..], &msg);
                println!();
                println!("statement: {:?} {} bound to digest {}", st.target.kind(), hex(st.target.bytes()), hex(&msg));
            }
            None => {
                eprintln!("unknown relation {relation}; known: minikey, hash160, sha256, ripemd160, privkey, bip32, bip32-midstate, bip32-hardened, bip32-hardened-midstate, master-digest; hash160, sha256 and privkey also with -uncompressed");
                std::process::exit(2);
            }
        },
    }
}

/// A statement of the pq-recovery usecase and its witness, by name. The public key is the generator, the
/// private key and the chain code are hashes of fixed strings.
fn pq_instance(name: &str, msg: &[u8; 32]) -> Option<(pq::Statement, Vec<u8>)> {
    use pq::{bip32, pubkey, Kind, Target};
    let sk: [u8; 32] = *blake3::hash(b"voleith-pq-recovery bench key").as_bytes();
    let chain: [u8; 32] = *blake3::hash(b"voleith-pq-recovery bench chain code").as_bytes();
    let (base, compressed) = match name.strip_suffix("-uncompressed") {
        Some(b) => (b, false),
        None => (name, true),
    };
    let pk: &[u8] = if compressed { &pubkey::GENERATOR } else { &pubkey::GENERATOR_UNCOMPRESSED };
    let hashed = |kind: Kind| {
        let (wit, len) = pq::witness_of(kind, pk);
        (pq::Statement { target: Target::of(kind, pk), msg: *msg, pk_len: len }, wit)
    };
    let hop = |kind: Kind, index: u32| {
        let (child, _) = bip32::ckd_priv(&sk, &chain, index).unwrap();
        let midstate = matches!(kind, Kind::Bip32Midstate | Kind::Bip32HardenedMidstate);
        let (target, wit) = if index >= bip32::HARDENED {
            (Target::bip32_hardened(kind, &bip32::HardenedKey { child, index }), bip32::hardened_witness_of(midstate, &sk, &chain))
        } else {
            (Target::bip32(kind, &bip32::ChildKey { child, parent: sk, index }), bip32::witness_of(midstate, &chain))
        };
        (pq::Statement { target, msg: *msg, pk_len: 0 }, wit)
    };
    Some(match (base, compressed) {
        ("hash160", _) => hashed(Kind::Hash160),
        ("sha256", _) => hashed(Kind::Sha256),
        ("ripemd160", true) => hashed(Kind::Ripemd160),
        ("privkey", _) => {
            let pk = pq::secp256k1::public_key(&sk, compressed).unwrap();
            (pq::Statement { target: Target::PrivKey(pubkey::hash160(&pk)), msg: *msg, pk_len: pk.len() }, sk.to_vec())
        }
        ("bip32", true) => hop(Kind::Bip32, 0),
        ("bip32-midstate", true) => hop(Kind::Bip32Midstate, 0),
        ("bip32-hardened", true) => hop(Kind::Bip32Hardened, bip32::HARDENED),
        ("bip32-hardened-midstate", true) => hop(Kind::Bip32HardenedMidstate, bip32::HARDENED),
        ("master-digest", true) => {
            let wit = bip32::master_digest(&[sk, chain].concat());
            (pq::Statement { target: Target::MasterDigest(bip32::master_from_digest(&wit).0), msg: *msg, pk_len: 0 }, wit.to_vec())
        }
        _ => return None,
    })
}

/// Proves and verifies `rel` under every configuration and prints one table row each.
fn run<R: Relation>(cfgs: &[Params], runs: usize, rel: &R, witness: &R::Witness, msg: &[u8; 32]) {
    println!("threads: {}", rayon::current_num_threads());
    println!("times are medians of {runs} runs after one warm-up; FAEST-128-style parameters, about 125-bit soundness");
    println!();
    println!("| vectors | leaves per vector | degree | committed bits | constraints | prove | verify | proof size |");
    println!("|---|---|---|---|---|---|---|---|");
    for p in cfgs {
        let (mut pt, mut vt, mut size) = (vec![], vec![], 0);
        for _ in 0..=runs {
            let t = Instant::now();
            let pf = prove(p, rel, witness, msg);
            pt.push(t.elapsed());
            size = pf.to_bytes().len();
            let t = Instant::now();
            assert!(verify(p, rel, msg, &pf));
            vt.push(t.elapsed());
        }
        let lay = layout(p, rel);
        let k = p.max_tree_depth();
        println!(
            "| {} | 2^{k} | {} | {} | {} | {:.1?} | {:.1?} | {:.1} KiB |",
            p.tau, p.dmax, lay.l, lay.n_constraints,
            median(pt[1..].to_vec()), median(vt[1..].to_vec()), size as f64 / 1024.0
        );
    }
}
