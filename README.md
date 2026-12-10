# voleith-minikey

An experimental VOLE-in-the-head prover for Casascius minikeys.

The prover shows that it knows a minikey with `sk = SHA256(minikey)`, for a public `sk`, and binds the proof to a 32-byte message `msg` (e.g. transaction digest). It follows FAEST: VOLE-in-the-head with QuickSilver-style constraints.

**⚠️ Research prototype. Don't use it for production**

## Usage

```toml
[dependencies]
voleith-minikey = { git = "https://github.com/BlockstreamResearch/voleith-minikey" }
```

```rust
use voleith_minikey::{prove, verify, Params, Proof};

let minikey = b"S6c56bnXQiBjk9mqSYE7ykVQ7NzrRy";
let msg = [0x42; 32];
let p = Params::FAST;

// The statement holds sk = SHA256(minikey), msg and the minikey length.
let (statement, proof) = prove(&p, minikey, &msg)?;
assert!(verify(&p, &statement, &proof));

// Proofs serialise to a fixed length set by the parameters and the statement.
let bytes = proof.to_bytes();
let proof = Proof::from_bytes(&p, &statement, &bytes).expect("well-formed");
assert!(verify(&p, &statement, &proof));
```

## How it works

1. **Commit.** The prover builds one GGM tree whose leaves are interleaved over `tau` vectors of `2^(120/tau)` leaves each. It commits to every leaf with BLAKE3 and expands every leaf with AES-CTR under a per-proof IV and a per-use tweak. The vectors give one VOLE over GF(2^128): for each committed bit `u_j` the prover holds `v_j`, and the verifier will hold `q_j = v_j + u_j * Delta`.
2. **Masks.** The checks below need random field elements `u` with VOLE tags. As in FAEST v3, vector `i` works modulo its own irreducible polynomial `M_i` and `Delta` is the CRT lift of the vectors' challenges, so the vectors give `u * Delta` modulo every `M_i` for free. The rest of the product comes from 312 AND gates, each evaluated free-XOR style on 128 random label rows with one correction bit per mask.
3. **Consistency.** FAEST v3's VOLEHash, a 4 x 128-bit universal hash over GF(2^128) hidden by four masks, shows that all vectors carry the same committed bits, labels and masks.
4. **Witness.** The prover sends `witness XOR u`.
5. **Constraints.** The SHA-256 constraints have degree at most `dmax`. A random challenge batches them into one polynomial identity in `Delta`, hidden by `dmax - 1` masks.
6. **Open.** `Delta` comes from the transcript. The parameters, `sk`, `msg` and the minikey length go into the transcript first. The prover grinds: it retries a counter until the top `w_grind` bits of `Delta` are zero and opening every leaf except leaf `Delta_i` of each vector takes at most `t_open` seeds. The proof carries `Delta`; the verifier rebuilds the transcript from the opening and accepts if it leads back to `Delta`.

The circuit commits a new bit only when a product would exceed the degree budget. At `dmax = 6` it commits 11.5 K bits for one SHA-256 block, and at `dmax = 10` (with `carry_cap = 5`) 9.5 K. A plain degree-2 circuit commits 22.4 K bits. The public `sk` also fixes the last rounds, so they cost almost nothing.

## Parameters

Every setting gives a 128-bit `Delta` with FAEST-128-style seeds and commitments. As in FAEST v2, the prover grinds: the top `w_grind` bits of `Delta` must be zero, which costs about 2^w_grind hashes, and the vectors only cover the other `128 - w_grind` bits. Each extra bit halves the leaves, so smaller `tau` grind more: `w_grind` is the one of 8, 12, 16, 20 and 24 with the fastest prover.

| Setting | Vectors `tau` | `w_grind` | Leaves per vector | `t_open` | Degree | CRT masks |
|---|---|---|---|---|---|---|
| `Params::with_tau(22)` | 22 | 8 | 2^5 to 2^6 | 104 | 6 | no |
| `Params::FAST` | 16 | 8 | 2^7 to 2^8 | 110 | 6 | yes |
| `Params::SMALL` | 11 | 12 | 2^10 to 2^11 | 108 | 6 | yes |
| `Params::with_tau(10)` | 10 | 12 | 2^11 to 2^12 | 109 | 6 | yes |
| `Params::with_tau(8)` | 8 | 16 | 2^14 | 106 | 6 | yes |
| `Params::with_tau(7)` | 7 | 16 | 2^16 | 107 | 6 | yes |
| `Params::with_tau(6)` | 6 | 20 | 2^18 | 104 | 6 | yes |
| `Params::with_tau(5)` | 5 | 24 | 2^20 to 2^21 | 101 | 6 | yes |
| `Params::with_tau(4)` | 4 | 24 | 2^26 | 101 | 6 | yes |

`t_open` caps the seeds an opening reveals. 110 at 16 vectors is FAEST-128f's value; the others were picked by simulation: the median opening, which every other `Delta` meets, so grinding costs about 2^(w_grind + 1) hashes. Grinding runs in parallel batches and keeps the first counter that works.

`Params::crt` switches the CRT masks on. They need a distinct irreducible for every vector, and 22 vectors would need 12 of degree 5 where only 6 exist, so `with_tau(22)` keeps FAEST v2's masks: each of them takes 128 committed bits, and the VOLE check is v2's 144-bit VOLEHash. `Params::crt_supported` tells which settings allow CRT.

`tau` trades time for size. The prover expands about `tau * 2^((128 - w_grind)/tau)` leaves, so time falls fast as `tau` grows, while the proof grows linearly with `tau`. `Params::TAUS` lists these settings.

## Benchmarks

Apple M4 Pro, 30-character minikey:

| Vectors | Leaves per vector | Degree | Committed bits | Prove | Verify | Proof | Peak RSS |
|---|---|---|---|---|---|---|---|
| 22 (no CRT) | 2^5 to 2^6 | 6 | 11 498 | 4.2 ms | 1.9 ms | 35.4 KB | 8.3 MiB |
| 16 (`FAST`) | 2^7 to 2^8 | 6 | 11 498 | 4.9 ms | 2.5 ms | 25.5 KB | 8.3 MiB |
| 11 (`SMALL`) | 2^10 to 2^11 | 6 | 11 498 | 7.3 ms | 4.6 ms | 18.2 KB | 11.7 MiB |
| 10 | 2^11 to 2^12 | 6 | 11 498 | 9.2 ms | 6.2 ms | 16.7 KB | 11.3 MiB |
| 8 | 2^14 | 6 | 11 498 | 22.5 ms | 17.0 ms | 13.8 KB | 14.8 MiB |
| 7 | 2^16 | 6 | 11 498 | 59.0 ms | 52.5 ms | 12.3 KB | 28.4 MiB |
| 6 | 2^18 | 6 | 11 498 | 0.24 s | 0.16 s | 10.8 KB | 62.7 MiB |
| 5 | 2^20 to 2^21 | 6 | 11 498 | 1.2 s | 0.98 s | 9.3 KB | 319 MiB |
| 4 | 2^26 | 6 | 11 498 | 35 s | 29 s | 7.9 KB | 8.5 GiB |
| 16, degree 3 | 2^7 to 2^8 | 3 | 22 431 | 5.3 ms | 3.1 ms | 46.8 KB | 10.8 MiB |

With `dmax = 10, carry_cap = 5` (`Params { dmax: 10, carry_cap: 5, ..p }`) the circuit commits 9 544 bits and every proof is 9 to 14% smaller, at about the same time: up to 1 ms slower at `tau >= 16`, slightly faster at `tau <= 8`.

| Vectors | 22 | 16 | 11 | 10 | 8 | 7 | 6 | 5 | 4 |
|---|---|---|---|---|---|---|---|---|---|
| Proof, degree 10 | 31.6 KB | 21.9 KB | 15.8 KB | 14.6 KB | 12.1 KB | 10.9 KB | 9.6 KB | 8.4 KB | 7.2 KB |
| Prove, degree 10 | 5.2 ms | 5.8 ms | 8.6 ms | 10.4 ms | 22.9 ms | 56.1 ms | 0.18 s | 1.3 s | 30 s |

Prove times at `tau <= 8` vary from run to run, because the number of grinding hashes does: `tau = 6` grinds about 2^21 of them, some 50 ms on average. 24 bits is the most `Params` allows, so below `tau = 5` the vectors grow fast: `tau = 4` expands 2^28 leaves.

AES runs on the CPU's AES instructions (ARMv8 or AES-NI), which `aes` 0.9 picks at run time. Leaf expansion is most of the work at low `tau`, so this matters most there: with a software AES, `SMALL` takes about 20 ms and `tau = 6` about 5 s. The VOLE column sums are streamed over the leaves rather than stored, so memory stays small: at `tau = 6` most of it is the 2^21-seed tree.

```sh
cargo test --release
cargo run --release --bin bench -- 11              # all settings above with tau >= 8
cargo run --release --bin bench -- 11 16,6,3       # tau,dmax,carry_cap[,w_grind[,t_open]]
cargo run --release --bin bench -- 11 7,10,5       # tau = 7 at degree 10
cargo run --release --bin bench -- 3 6,6,3         # tau = 6
cargo run --release --bin bench -- 1 4,6,3         # tau = 4: half a minute, 8.5 GiB
RAYON_NUM_THREADS=1 cargo run --release --bin bench -- 11
```

## Caveats

- **Not audited.** The code has no constant-time care. The tests are not a soundness proof.
- **No formal security proof for this variant.** The parameters follow FAEST-128 and aim at NIST category 1, and the commitment, masks and VOLE check follow FAEST v3. Four departures have no proof here:
  - the constraint check goes up to degree 6, or 10 as an option. That costs `log2(dmax)` bits in the Schwartz-Zippel term: 2^-125.4 at degree 6, 2^-124.7 at degree 10. The constraints are combined with one independent random coefficient each, so batching adds about 2^-128; powers of one challenge would add `n / 2^128`, about 2^-114.5;
  - the VOLE check hashes about 11.5 K elements, while FAEST v3 proves its bound up to 2^12. The same argument gives a hash error near 2^-508 instead of 2^-512, and a consistency error near 2^-150 instead of 2^-154;
  - grinding goes up to 24 bits, against 7 to 8 in FAEST-128. A cheating prover still needs about 2^(128 - w_grind) tries at 2^w_grind hashes each, so 2^128 hash calls, but at `tau <= 5` only 104 bits of that come from the challenge and the rest is BLAKE3 work;
  - the free-XOR labels are 128 dedicated random rows rather than witness bits, and H5 is built on BLAKE3. The CRT gate set is FAEST v3's lambda = 128 set, with the recombination solved by linear algebra rather than taken from the spec's tables.
- **About 125-bit soundness.** Counting hash calls with grinding included, a forgery costs about 2^125.4 at degree 6 and 2^124.7 at degree 10, for every `tau`; Grover halves that to about 2^62 against a quantum adversary. This is a few bits short of NIST category 1.
- **Linear in the circuit.** Proof size and verifier time grow with the circuit. That suits one SHA-256 block. A bigger relation, such as the full P2PKH path with secp256k1 and RIPEMD-160, would favour a succinct proof system.
- **The minikey length is public.** It is 22 or 30 and is part of the statement.

## License

MIT. See [LICENSE](LICENSE).
