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

1. **Commit.** The prover builds `tau` GGM trees with `2^(128/tau)` leaves each. It commits to every leaf with BLAKE3 and expands every leaf with AES-CTR. The trees give one VOLE over GF(2^128): for each committed bit `u_j` the prover holds `v_j`, and the verifier will hold `q_j = v_j + u_j * Delta`.
2. **Consistency.** FAEST v2's VOLEHash, a masked 144-bit universal hash, shows that all trees carry the same random string.
3. **Witness.** The prover sends `witness XOR u`.
4. **Constraints.** The SHA-256 constraints have degree at most `dmax`. A random challenge batches them into one polynomial identity in `Delta`.
5. **Open.** `Delta` comes from the transcript. The parameters, `sk`, `msg` and the minikey length go into the transcript first. The prover opens every leaf except leaf `Delta_i` of each tree, and the verifier checks the identity.

The circuit commits a new bit only when a product would exceed the degree budget. At `dmax = 6` it commits 11.5 K bits for one SHA-256 block. A plain degree-2 circuit commits 22.4 K bits. The public `sk` also fixes the last rounds, so they cost almost nothing.

## Parameters

Every setting gives a 128-bit `Delta` with FAEST-128-style seeds and commitments. As in FAEST v2, the prover grinds: the top `w_grind = 8` bits of `Delta` must be zero, which costs about 2^8 hashes, and the trees only cover the other 120 bits.

| Setting | Trees `tau` | Leaves per tree | Degree |
|---|---|---|---|
| `Params::with_tau(22)` | 22 | 2^5 to 2^6 | 6 |
| `Params::FAST` | 16 | 2^7 to 2^8 | 6 |
| `Params::SMALL` | 11 | 2^10 to 2^11 | 6 |
| `Params::with_tau(10)` | 10 | 2^12 | 6 |
| `Params::with_tau(8)` | 8 | 2^15 | 6 |
| `Params::with_tau(6)` | 6 | 2^20 | 6 |

`tau` trades time for size. The prover expands about `tau * 2^(120/tau)` leaves, so time falls fast as `tau` grows, while the proof grows linearly with `tau`. `Params::TAUS` lists these settings.

## Benchmarks

Apple M4 Pro, 30-character minikey:

| Trees | Leaves per tree | Degree | Committed bits | Prove | Verify | Proof | Peak RSS |
|---|---|---|---|---|---|---|---|
| 22 | 2^6 | 6 | 11 498 | 4.6 ms | 2.4 ms | 36.1 KB | 6.4 MiB |
| 16 (`FAST`) | 2^8 | 6 | 11 498 | 6.6 ms | 4.4 ms | 26.9 KB | 9.4 MiB |
| 11 (`SMALL`) | 2^12 | 6 | 11 498 | 30.5 ms | 28.1 ms | 19.1 KB | 64.5 MiB |
| 10 | 2^13 | 6 | 11 498 | 58.4 ms | 56.2 ms | 17.6 KB | 124 MiB |
| 8 | 2^16 | 6 | 11 498 | 419 ms | 441 ms | 14.5 KB | 856 MiB |
| 6 | 2^22 | 6 | 11 498 | 18.2 s | 19.5 s | 11.4 KB | 24.7 GiB |
| 16, degree 3 | 2^8 | 3 | 22 431 | 9.8 ms | 7.6 ms | 47.6 KB | 18.5 MiB |

```sh
cargo test --release
cargo run --release --bin bench -- 11              # all settings above except tau = 6
cargo run --release --bin bench -- 11 16,6,3       # tau,dmax,carry_cap
cargo run --release --bin bench -- 3 6,6,3         # tau = 6
RAYON_NUM_THREADS=1 cargo run --release --bin bench -- 11
```

## Caveats

- **Not audited.** The code has no constant-time care. The tests are not a soundness proof.
- **No formal security proof for this variant.** The parameters follow FAEST-128 and aim at NIST category 1. The VOLE check is FAEST v2's VOLEHash. One departure from FAEST has no proof here: the constraint check goes up to degree 6. That costs `log2(6)` bits in the Schwartz-Zippel term, which stays near 2^-125.
- **No FAEST v3 optimisations.** The commitment follows FAEST v2: one GGM tree for all vectors, openings capped at `t_open` seeds, and grinding. FAEST v3's CRT-based VOLE masks are not here; they would shrink the five degree-6 masks.
- **Linear in the circuit.** Proof size and verifier time grow with the circuit. That suits one SHA-256 block. A bigger relation, such as the full P2PKH path with secp256k1 and RIPEMD-160, would favour a succinct proof system.
- **The minikey length is public.** It is 22 or 30 and is part of the statement.

## License

MIT. See [LICENSE](LICENSE).
