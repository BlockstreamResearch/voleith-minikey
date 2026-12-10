//! Benchmark of the VOLE-in-the-head minikey prover.
//!
//! Usage: `bench [runs] [tau,dmax,carry_cap[,w_grind[,t_open]] ...]`
//! With no configuration: tau in {22, 16, 11, 10, 8} at degree 6, plus the degree-3
//! circuit at tau 16 for reference. Missing `w_grind` and `t_open` come from [`Params::with_tau`].
//! Smaller tau take longer: `bench 3 6,6,3` takes a quarter of a second per proof, `bench 1 4,6,3` half a minute and 8.5 GiB.

use std::time::{Duration, Instant};

use voleith_minikey::minikey::test_minikey;
use voleith_minikey::{layout, prove, verify, Params};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn median(mut v: Vec<Duration>) -> Duration {
    v.sort();
    v[v.len() / 2]
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let runs: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(11);
    let mut cfgs: Vec<Params> = args
        .iter()
        .skip(2)
        .filter_map(|s| {
            let v: Vec<usize> = s.split(',').filter_map(|x| x.parse().ok()).collect();
            let tuned = Params::with_tau(*v.first()?);
            let w_grind = v.get(3).copied().unwrap_or(tuned.map_or(Params::W_GRIND, |q| q.w_grind));
            let tuned = tuned.filter(|q| q.w_grind == w_grind);
            let t_open = v.get(4).copied().unwrap_or(tuned.map_or(128 - w_grind.min(128), |q| q.t_open));
            let p = (3..=5)
                .contains(&v.len())
                .then(|| Params { tau: v[0], w_grind, t_open, dmax: v[1], carry_cap: v[2], crt: Params::crt_supported(v[0], w_grind) });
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
        cfgs = Params::TAUS.iter().filter(|&&t| t >= 8).filter_map(|&t| Params::with_tau(t)).collect();
        cfgs.push(Params { tau: 16, dmax: 3, carry_cap: 2, ..Params::FAST });
    }
    let minikey = test_minikey(30, 1);
    let msg = [0x42u8; 32];
    println!("threads: {}", rayon::current_num_threads());
    println!("times are medians of {runs} runs after one warm-up; FAEST-128-style parameters, about 125-bit soundness");
    println!();
    println!("| vectors | leaves per vector | degree | committed bits | constraints | prove | verify | proof size |");
    println!("|---|---|---|---|---|---|---|---|");
    let mut sk = [0u8; 32];
    for p in cfgs {
        let (mut pt, mut vt, mut size) = (vec![], vec![], 0);
        for _ in 0..=runs {
            let t = Instant::now();
            let (st, pf) = prove(&p, &minikey, &msg).unwrap();
            pt.push(t.elapsed());
            sk = st.sk;
            size = pf.to_bytes().len();
            let t = Instant::now();
            assert!(verify(&p, &st, &pf));
            vt.push(t.elapsed());
        }
        let lay = layout(&p, minikey.len(), &sk);
        let k = p.max_tree_depth();
        println!(
            "| {} | 2^{k} | {} | {} | {} | {:.1?} | {:.1?} | {:.1} KiB |",
            p.tau, p.dmax, lay.l, lay.n_constraints,
            median(pt[1..].to_vec()), median(vt[1..].to_vec()), size as f64 / 1024.0
        );
    }
    println!();
    println!("statement: private key {} bound to digest {}", hex(&sk), hex(&msg));
}
