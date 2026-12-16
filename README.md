# voleith-minikey

An experimental VOLE-in-the-head prover for Casascius minikeys.

The prover shows that it knows a minikey with `sk = SHA256(minikey)`, for a public `sk`, and binds the proof to a 32-byte message `msg` (e.g. transaction digest). It follows FAEST: VOLE-in-the-head with QuickSilver-style constraints.

**⚠️ Research prototype. Don't use it for production**

The repository is a workspace. The proof system (`crates/voleith`) is generic over a relation; the circuits are built from gadgets (`crates/gadgets`) into relations (`crates/relations`), and a use case adds its formats and its statement on top:

| Use case | What it proves | Proof at `tau = 7`, degree 6 |
|---|---|---|
| [`usecases/minikey`](usecases/minikey) (this README) | knowledge of a minikey with `sk = SHA256(minikey)` | 8.8 KiB |
| [`usecases/pq-recovery`](usecases/pq-recovery/README.md) | for a hash-protected output: knowledge of the public key behind `RIPEMD160(SHA256(pk))`, behind `SHA256(pk)`, of `SHA256(pk)` itself, or of the private key; for an output whose key is public: knowledge of the chain code that derived it with BIP32 | 8.6 to 15.2 KiB for the hashes of a compressed key, 265 KiB from the private key (degree 24), 33 to 70 KiB for BIP32 |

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

1. **Commit.** The prover builds one GGM tree whose leaves are interleaved over `tau` vectors of about `2^((128 - w_grind)/tau)` leaves each. It commits to every leaf with BLAKE3 and expands every leaf with AES-CTR under a per-proof IV and a per-use tweak. The tree is walked depth-first and never stored. The vectors give one VOLE over GF(2^128): for each committed bit `u_j` the prover holds `v_j`, and the verifier will hold `q_j = v_j + u_j * Delta`.
2. **Masks.** The checks below need random field elements `u` with VOLE tags. As in FAEST v3, vector `i` works modulo its own irreducible polynomial `M_i` and `Delta` is the CRT lift of the vectors' challenges, so the vectors give `u * Delta` modulo every `M_i` for free. The rest of the product comes from 312 AND gates, each evaluated free-XOR style with one correction bit per mask. As FAEST v3 takes its labels from the first 128 rows of the AES key, the labels here are the VOLE's random bits on 128 committed rows from the middle of the circuit (about round 30 of SHA-256, round 40 of SHA-512), so they cost no proof bits. A relation opts in with `Relation::witness_labels` (minikey and the BIP32 master digest do; the other pq-recovery relations do not); otherwise the labels are 128 dedicated random rows, which cost `128 (tau - 1)` bits of corrections.
3. **Consistency.** FAEST v3's VOLEHash, a 4 x 128-bit universal hash over GF(2^128) hidden by four masks, shows that all vectors carry the same committed bits, dedicated labels (if any) and masks.
4. **Witness.** The prover sends `witness XOR u`.
5. **Constraints.** The SHA-256 constraints have degree at most `dmax`. One random coefficient per constraint, drawn from the transcript, batches them into one polynomial identity in `Delta`, hidden by `dmax - 1` masks.
6. **Open.** `Delta` comes from the transcript. The parameters, `sk`, `msg` and the minikey length go into the transcript first. The prover grinds: it retries a counter until the top `w_grind` bits of `Delta` are zero and opening every leaf except leaf `Delta_i` of each vector takes at most `t_open` seeds. The proof carries `Delta`; the verifier rebuilds the transcript from the opening and accepts if it leads back to `Delta`.

The encoding packs every field at its bit length, back to back, with no length prefixes. `Delta` goes as the `128 - w_grind` bits that the vectors cover: its grinding bits are zero, so the verifier rejects a `Delta` with any other bit set and a proof has a single encoding. The counter takes `w_grind + 16` bits, at most 32 (it is hashed as a `u32`): a counter passes with probability 2^-w_grind times the share of openings within `t_open`, at least 2^-6.4 in the tuned settings, so the prover runs out of counters with probability below e^-140 up to `w_grind = 24` and about e^-10 at 28; it then starts over with fresh randomness.

The circuit commits a new bit only when a product would exceed the degree budget, and almost all of them go to the additions. Each sum mod 2^32 is one carry-save tree over all its operands, and only its output word is committed. The output also makes the last carry of each column cheap: once `z = x ^ y ^ w` is a constraint, that carry is `(x ^ y)(z ^ x) ^ y`, which leaves out the operand of highest degree. A round then costs 32 bits each for the schedule word and the new `a` and `e`. The six-operand sum behind `e` needs degree 10, so at `dmax = 6` it takes one more committed partial sum.

One SHA-256 block commits 7.3 K bits at `dmax = 6` and 5.6 K at `dmax = 10`, which is the least this layout allows: the message and three words per round. A plain degree-2 circuit commits 22.4 K bits. The public `sk` also fixes the last rounds, so they cost almost nothing.

## Code map

| File | What it holds |
|---|---|
| `crates/voleith/src/lib.rs` | `Params`, the row layout, `prove` and `verify`, generic over a relation |
| `crates/voleith/src/relation.rs` | The `Relation` trait: public inputs, witness and circuit |
| `crates/voleith/src/backends.rs` | The circuit run by the prover (at `dmax + 1` points, interpolated) and the verifier (at `Delta`): directly through the gadgets, or for a small circuit that runs again and again from a tape of gates in runs of one kind |
| `crates/voleith/src/vole.rs` | The GGM tree and vector commitment, leaf expansion with AES, the streamed VOLE conversion |
| `crates/voleith/src/crt.rs` | FAEST v3's CRT tables: the moduli, the lift of `Delta` and the 312 gates of the masks |
| `crates/voleith/src/vole_check.rs` | The VOLE consistency hashes of FAEST v2 and v3 |
| `crates/voleith/src/transcript.rs` | The Fiat-Shamir transcript |
| `crates/voleith/src/proof.rs` | The proof and its packed encoding |
| `crates/voleith/src/gf.rs` | GF(2^128) and GF(2^64) with carry-less multiplication |
| `crates/gadgets/src/lib.rs` | The abstract constraint backend, the degree budget and the carry-save adders for 32- and 64-bit words |
| `crates/gadgets/src/sha256.rs` | SHA-256: one compression with a known output, and the hash of a message of any length |
| `crates/gadgets/src/ripemd160.rs` | RIPEMD-160 of a SHA-256 digest |
| `crates/gadgets/src/sha512.rs` | SHA-512: the compression function in the circuit and in the clear |
| `crates/gadgets/src/secp256k1.rs` | `x * G` on secp256k1 for a secret scalar |
| `crates/relations/src/sha256_preimage.rs` | `SHA256(m) = digest` for a secret one-block message |
| `crates/relations/src/pubkey.rs` | Hashes of a secret public key, and of the public key of a secret private key |
| `crates/relations/src/bip32.rs` | One step of a BIP32 derivation: HMAC-SHA512 under a secret chain code |
| `usecases/minikey/src/lib.rs` | The minikey statement, `prove` and `verify` |
| `usecases/minikey/src/minikey.rs` | The minikey format and `sk = SHA256(minikey)` outside the circuit |
| `usecases/pq-recovery/` | The statements for hash-protected and BIP32-derived outputs; see its [README](usecases/pq-recovery/README.md) |
| `bench/src/main.rs` | The benchmark |

## Parameters

Every setting gives a 128-bit `Delta` with FAEST-128-style seeds and commitments. As in FAEST v2, the prover grinds: the top `w_grind` bits of `Delta` must be zero, which costs about 2^w_grind hashes, and the vectors only cover the other `128 - w_grind` bits. Each extra bit halves the leaves, so smaller `tau` grind more.

| Setting | Vectors `tau` | `w_grind` | Leaves per vector | `t_open` | Degree | CRT masks |
|---|---|---|---|---|---|---|
| `Params::with_tau(22)` | 22 | 8 | 2^5 to 2^6 | 90 | 10 | no |
| `Params::FAST` | 16 | 8 | 2^7 to 2^8 | 95 | 10 | yes |
| `Params::SMALL` | 11 | 12 | 2^10 to 2^11 | 103 | 10 | yes |
| `Params::with_tau(10)` | 10 | 13 | 2^11 to 2^12 | 104 | 10 | yes |
| `Params::with_tau(8)` | 8 | 16 | 2^14 | 104 | 10 | yes |
| `Params::with_tau(7)` | 7 | 18 | 2^15 to 2^16 | 105 | 10 | yes |
| `Params::with_tau(6)` | 6 | 20 | 2^18 | 103 | 10 | yes |
| `Params::with_tau(5)` | 5 | 24 | 2^20 to 2^21 | 101 | 10 | yes |
| `Params::with_tau(4)` | 4 | 28 | 2^25 | 98 | 10 | yes |

`t_open` caps the seeds an opening reveals; the prover also grinds until the opening of `Delta` fits, and the proof carries only the seeds that its `Delta` needs, which `Delta` (sent before them) fixes. Each seed less saves 16 bytes and each grinding bit more about one seed, so both trade prover time for size. The table takes, for each `tau`, the smallest proof whose prover stays within about 10% of the fastest pair, in a cost model of the prover (leaves, grinding hashes and the fixed cost of the circuit) and the simulated distribution of the opening sizes. On a 4-core AVX-512 Xeon a leaf costs about 9 grinding hashes for SHA-256 and 13 for SHA-512; on an Apple M4, whose BLAKE3 is 4 lanes wide against 16, it is assumed to cost about 6 to 8. The model was run at 8 and 12 and the table takes pairs that are good at both. A seed below the median opening costs only 0.6 to 0.8 bits of grinding, against one bit for a grinding bit, so `t_open` sits below the median, deep in the tail at `tau >= 16` where grinding is nearly free next to the rest of the proof (FAEST-128f's 110 becomes 95 at `tau = 16`). Grinding runs in parallel batches and keeps the first counter that works.

`w_grind` goes up to 28. The grinding counter then has 32 bits; in the rare case that all of them fail, the prover starts over with fresh randomness.

`Params::crt` switches the CRT masks on. They need a distinct irreducible for every vector, and 22 vectors would need 12 of degree 5 where only 6 exist, so `with_tau(22)` keeps FAEST v2's masks: each of them takes 128 committed bits, and the VOLE check is v2's 144-bit VOLEHash. `Params::crt_supported` tells which settings allow CRT.

`tau` trades time for size. The prover expands about `tau * 2^((128 - w_grind)/tau)` leaves, so time falls fast as `tau` grows, while the proof grows linearly with `tau`. `Params::TAUS` lists these settings.

## Benchmarks

Sizes in bytes, then prove / verify. A proof carries as many opening seeds as its `Delta` needs, so the sizes are means: the fixed part of a proof plus 16 bytes times the mean opening over 200 000 simulated challenges that grinding accepts (the largest proof has `t_open` seeds). All columns use the current encoding (fields packed at their bit lengths, openings without padding, free-XOR labels from witness rows), 80 to 320 bytes below the earlier encoding; the times were measured before those format changes, which leave them within noise. Times are medians on a shared 4-core Xeon (AVX-512, VAES; 4 threads): 21 runs, twice, for `tau >= 6` (both medians where they differ), 5 runs at `tau = 5` and 3 at `tau = 4`. Old: the settings before this tuning (degree 6, `t_open` at the median, `w_grind <= 24`), on the same engine. New: `Params::with_tau`.

One SHA-256 compression (`minikey`, 30 characters):

| `tau` | Old, 125.4 bits | New, 124.7 bits |
|---|---|---|
| 16 | 17 384 B, 1.5-1.8 ms / 0.85-0.89 ms | 13 873 B, 1.9-2.2 ms / 0.77 ms |
| 11 | 12 632 B, 2.6 ms / 1.6 ms | 10 358 B, 2.6-3.0 ms / 1.3-1.4 ms |
| 8 | 9 764 B, 7.3-7.7 ms / 5.4-6.0 ms | 8 191 B, 6.8-7.7 ms / 5.0-5.6 ms |
| 6 | 7 841 B, 67-78 ms / 61-64 ms | 6 724 B, 76 ms / 58-69 ms |
| 5 | 6 850 B, 0.40 s / 0.28 s | 5 966 B, 0.36 s / 0.27 s |
| 4 | 5 908 B, 9.2 s / 8.9 s | 5 191 B, 5.0 s / 3.8 s |

One SHA-512 compression (`master-digest`):

| `tau` | Old, 125.4 bits | New, 124.7 bits |
|---|---|---|
| 16 | 41 858 B, 3.3-3.5 ms / 1.7-1.9 ms | 32 305 B, 4.0-4.2 ms / 1.4-1.7 ms |
| 11 | 29 458 B, 4.6-5.7 ms / 2.6-3.2 ms | 23 030 B, 5.0-5.7 ms / 2.4-2.6 ms |
| 8 | 22 001 B, 12-14 ms / 9.6-11 ms | 17 407 B, 12-13 ms / 8.7-8.8 ms |
| 6 | 17 019 B, 110-122 ms / 99-113 ms | 13 636 B, 99-101 ms / 86-91 ms |
| 5 | 14 499 B, 0.69 s / 0.50 s | 11 726 B, 0.50 s / 0.42 s |
| 4 | 12 027 B, 15.3 s / 15.4 s | 9 799 B, 9.4 s / 6.5 s |

Degree 10 makes every proof 11 to 22% smaller (the circuits commit 5 561 and 14 777 bits instead of 7 328 and 19 565; degree 8 would save almost nothing, 7 080 and 19 061) at about the same time. The new `t_open` and `w_grind` take another 16 to 240 bytes, at up to 20% more prover time at `tau = 16`, where grinding is a larger share, and less time at `tau = 4`, which grinds 28 bits instead of 24 and expands half the leaves.

Earlier measurement, Apple M4 Pro, 30-character minikey, medians of 11 runs, with an earlier engine and the old settings (degree 6):

| Vectors | Leaves per vector | Degree | Committed bits | Prove | Verify | Proof | Peak RSS |
|---|---|---|---|---|---|---|---|
| 22 (no CRT) | 2^5 to 2^6 | 6 | 7 328 | 3.7 ms | 2.1 ms | 24.4 KiB | 4.4 MiB |
| 16 (`FAST`) | 2^7 to 2^8 | 6 | 7 328 | 3.4 ms | 2.0 ms | 17.3 KiB | 5.1 MiB |
| 11 (`SMALL`) | 2^10 to 2^11 | 6 | 7 328 | 3.7 ms | 2.1 ms | 12.5 KiB | 5.8 MiB |
| 10 | 2^11 to 2^12 | 6 | 7 328 | 4.5 ms | 2.6 ms | 11.6 KiB | 6.1 MiB |
| 8 | 2^14 | 6 | 7 328 | 8.2 ms | 5.9 ms | 9.7 KiB | 6.3 MiB |
| 7 | 2^16 | 6 | 7 328 | 19 ms | 17 ms | 8.8 KiB | 6.7 MiB |
| **6** | **2^18** | **6** | **7 328** | **69 ms** | **54 ms** | **7.8 KiB** | **6.8 MiB** |
| 5 | 2^20 to 2^21 | 6 | 7 328 | 0.53 s | 0.31 s | 6.8 KiB | 7.1 MiB |
| 4 | 2^26 | 6 | 7 328 | 9.5 s | 9.4 s | 5.8 KiB | 7.3 MiB |
| 16, degree 2 | 2^7 to 2^8 | 2 | 22 418 | 5.5 ms | 3.6 ms | 46.6 KiB | 5.8 MiB |

With `dmax = 10`, now the default, the circuit commits 5 561 bits and every proof is 13 to 19% smaller (21 to 24% for the SHA-512 relation, 19.6 K -> 14.8 K bits), at about the same time: degree 8 saves almost nothing (7 080 bits), and with the faster engine degree 10 proves and verifies as fast as degree 6 within noise on a 4-core Xeon. `Params { dmax: 6, ..p }` gives back the old setting and 0.7 more bits of soundness.

| Vectors | 22 | 16 | 11 | 10 | 8 | 7 | 6 | 5 | 4 |
|---|---|---|---|---|---|---|---|---|---|
| Proof, degree 10 | 20.9 KiB | 14.1 KiB | 10.4 KiB | 9.7 KiB | 8.2 KiB | 7.5 KiB | 6.7 KiB | 5.9 KiB | 5.2 KiB |
| Prove, degree 10 | 3.7 ms | 4.0 ms | 4.5 ms | 4.9 ms | 8.6 ms | 20 ms | 63 ms | 0.42 s | 8.6 s |

Prove times at `tau <= 6` vary from run to run, because the number of grinding hashes does: `tau = 5` grinds about 2^25 of them, and takes about half a second in all. `tau = 4` grinds 28 bits and expands 2^27 leaves.

Memory does not grow with the vectors. The tree is walked depth-first, in up to 1024 subtrees in parallel; each thread keeps a path of seeds, a batch of 2048 leaf seeds and eight partial sums of the vector it is expanding, and the leaf commitments are hashed as they come. About 4 MiB of every figure is the idle process with its thread pool; with one thread (`RAYON_NUM_THREADS=1`) every setting stays near 5 MiB. The prover's and the verifier's passes run the gadgets directly, a few field elements a wire. A circuit of at most 2^19 gates (the hashes) that runs a third time in one process is then recorded as a tape of 20 bytes a gate, a few MiB, whose passes are 2-3x as fast; the BIP32 hops and the relation on a private key (46M gates, which would take 1.8 GiB to record) always run directly, the latter within about 50 MiB.

AES runs on the CPU's AES instructions (ARMv8 or AES-NI), which `aes` 0.9 picks at run time. Leaf expansion is most of the work at low `tau`, so this matters most there.

```sh
cargo test --release
cargo run --release --bin bench -- 11              # all settings above with tau >= 6
cargo run --release --bin bench -- minikey 11      # the same
cargo run --release --bin bench -- 11 16,6         # tau,dmax[,w_grind[,t_open]]
cargo run --release --bin bench -- 11 6,10         # tau = 6 at degree 10
cargo run --release --bin bench -- 5 5,6           # tau = 5
cargo run --release --bin bench -- 1 4,6           # tau = 4: about 9 s a proof
RAYON_NUM_THREADS=1 cargo run --release --bin bench -- 11
cargo run --release --bin bench -- hash160 11      # a relation of the pq-recovery use case; its README lists them
```

## Caveats

- **Not audited.** The code has no constant-time care. The tests are not a soundness proof.
- **No formal security proof for this variant.** The parameters follow FAEST-128 and aim at NIST category 1, and the commitment, masks and VOLE check follow FAEST v3. Four departures have no proof here:
  - the constraint check goes up to degree 10, or 6 as an option, and up to 24 for the relation on a private key. That costs `log2(dmax)` bits in the Schwartz-Zippel term: 2^-125.4 at degree 6, 2^-124.7 at degree 10, 2^-123.4 at degree 24. The constraints are combined with one independent random coefficient each, so batching adds about 2^-128; powers of one challenge would add `n / 2^128`, about 2^-115;
  - the VOLE check hashes about 7.5 K elements, while FAEST v3 proves its bound up to 2^12. The same argument gives a hash error near 2^-508 instead of 2^-512, and a consistency error near 2^-150 instead of 2^-154;
  - grinding goes up to 28 bits, against 7 to 8 in FAEST-128. A cheating prover still needs about 2^(128 - w_grind) tries at 2^w_grind hashes each, so 2^128 hash calls, but at `tau = 4` only 100 bits of that come from the challenge and the rest is BLAKE3 work;
  - the free-XOR labels are mid-circuit committed bits rather than the key of a block cipher, and H5 is built on BLAKE3. The proof reveals those 128 bits XOR the labels, so a verifier who guesses them learns the masks and with them a hash of the witness. They depend on all of the witness and the public digest does not give them, so guessing them is as hard as guessing the witness (up to 128 bits), and a verifier who can guess the witness can already check the guess against the statement. The CRT gate set is FAEST v3's lambda = 128 set, with the recombination solved by linear algebra rather than taken from the spec's tables.
- **About 125-bit soundness.** Counting hash calls with grinding included, a forgery costs about 2^124.7 at degree 10 (the default), 2^125.4 at degree 6 and 2^123.4 at degree 24, for every `tau`. This is a few bits short of 128.
- **Linear in the circuit.** Proof size and verifier time grow with the circuit. That suits one SHA-256 block. A bigger relation, such as the full P2PKH path with secp256k1 and RIPEMD-160, would favour a succinct proof system.
- **The minikey length is public.** It is 22 or 30 and is part of the statement.

## License

MIT. See [LICENSE](LICENSE).
