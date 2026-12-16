# pq-recovery

An experimental VOLE-in-the-head prover for Bitcoin outputs after elliptic-curve signatures are broken: a proof of knowledge of the public key behind a P2PKH or P2WPKH hash, and for keys that are already public a proof of how the wallet derived them.

Once elliptic-curve signatures are broken, a public key that was never published is the last secret of such an output. Whoever knows `pk` with `RIPEMD160(SHA256(pk)) = h` can spend it without showing `pk`, by proving that knowledge in zero knowledge and binding the proof to a 32-byte message `msg` (e.g. the transaction digest). The proofs use hashes only. This crate has three such proofs:

| Relation | Public | The proof covers | Whoever checks it also |
|---|---|---|---|
| `Kind::Hash160` | `h = RIPEMD160(SHA256(pk))` | SHA-256 and RIPEMD-160 | does nothing more: `h` is in the output |
| `Kind::Sha256` | `d = SHA256(pk)` | SHA-256 | computes `RIPEMD160(d)` and compares it with the output |
| `Kind::Ripemd160` | `h = RIPEMD160(d)` | RIPEMD-160 | does nothing more: `h` is in the output |

The second one reveals the intermediate digest `d` and leaves RIPEMD-160 to the nodes, so its proof is about 40% smaller. The third one keeps `d` as the secret and proves RIPEMD-160 only: its proof is as small as the second, reveals nothing and does not depend on the form of the key. It proves less, though: knowledge of a 32-byte preimage of `h`, not of a key. **The second and the third must not both be accepted for the same outputs**: a spend with the second publishes `d`, which is all the third asks for. See the caveats.

**When the public key is already known**, none of the three helps: its private key is then everyone's. What an attacker still lacks is the wallet's secret above the key. BIP32 derives a key from its parent as `child = parent + I_L mod n` with `I = HMAC-SHA512(chain code, data)`, where `data` holds the parent's public key (or, hardened, its private key) and the index. The fourth proof is of that last hop:

| Relation | Public | Secret | The proof covers | Whoever checks it also |
|---|---|---|---|---|
| `Kind::Bip32` | the private keys `child` and `parent`, the index | the parent's chain code | HMAC-SHA512, four compressions | computes `child * G` and compares it with the output; computes `data` and `I_L = child - parent` |
| `Kind::Bip32Midstate` | the same | the two SHA-512 chaining values after HMAC's key blocks | the other two compressions | the same |
| `Kind::Bip32Hardened` | the private key `child`, the hardened index | the parent's chain code and private key | HMAC-SHA512 and `I_L + parent = child` | computes `child * G` and compares it with the output |
| `Kind::Bip32HardenedMidstate` | the same | the two chaining values and the parent's private key | two compressions and the addition | the same |

The curve arithmetic is all on public values, so the nodes do it and the circuit is HMAC-SHA512 alone: 25 to 53 KiB at `tau = 7`. The statement shows two private keys. In this threat model that gives away nothing: `child` follows from the public key of the output, and `parent` from its public key, which must be shown because it is hashed. The chain code never appears, and other keys of the same parent stay as safe as they were. For a hardened index the parent's key is itself what is hashed, so the last two relations keep it secret. **[BIP32.md](BIP32.md) says what each of the six shows, what it assumes about the wallet, and why none of them may be used while such keys still spend by signature.**

All of them follow FAEST: VOLE-in-the-head with QuickSilver-style constraints. The prover is the `voleith` crate of this workspace; this use case adds the relations and the key formats.

**⚠️ Research prototype. Don't use it for production**

## Usage

```rust
use voleith_pq_recovery::{prove, verify, Kind, Params, Proof};

let pk = voleith_pq_recovery::pubkey::GENERATOR; // 33 or 65 bytes
let msg = [0x42; 32];
let p = Params::FAST;

// The statement holds the hash of pk, msg and the length of pk.
let (statement, proof) = prove(&p, Kind::Hash160, &pk, &msg)?;
assert!(verify(&p, &statement, &proof));

// With Kind::Sha256 the statement holds SHA256(pk); this is the hash to compare with the output.
let (statement, proof) = prove(&p, Kind::Sha256, &pk, &msg)?;
assert!(verify(&p, &statement, &proof));
let h160: [u8; 20] = statement.target.hash160();

// With Kind::Ripemd160 the prover hashes pk itself and proves knowledge of the digest.
let (statement, proof) = prove(&p, Kind::Ripemd160, &pk, &msg)?;
assert!(verify(&p, &statement, &proof));

// For a key that is already public: the last hop of its BIP32 derivation.
// The secret is the parent's chain code; the statement shows the child's and the parent's private keys.
let (parent, chain_code) = ([0x22; 32], [0x33; 32]);
let (statement, proof) = voleith_pq_recovery::prove_bip32(&p, Kind::Bip32Midstate, &parent, &chain_code, 0, &msg)?;
assert!(verify(&p, &statement, &proof));
// A node takes the child's private key from the statement and compares its public key with the output.
let key = statement.target.child_key().unwrap();
let pk = key.public_key(true).unwrap();

// Proofs serialise to a fixed length set by the parameters and the statement.
let bytes = proof.to_bytes();
let proof = Proof::from_bytes(&p, &statement, &bytes).expect("well-formed");
assert!(verify(&p, &statement, &proof));
```

## The statement

- **The key.** `pk` is a serialized secp256k1 public key: 33 bytes with prefix `02` or `03`, or 65 bytes with prefix `04`. The length is public. The prefix is part of the relation: its fixed bits are constants of the circuit, so a preimage of another form proves nothing. The circuit does not check that the bytes are a point of the curve.
- **The digest as the secret.** With `Kind::Ripemd160` the witness is the 32 bytes of `SHA256(pk)`, with no constraint on them. The statement shows neither the length nor the prefix of the key (`pk_len` is zero).
- **A hardened derived key.** With `Kind::Bip32Hardened` and `Kind::Bip32HardenedMidstate` the statement is the private key of the output and the index, which must be hardened. The witness is the chain code or the chaining values, followed by the parent's private key.
- **A derived key.** With `Kind::Bip32` and `Kind::Bip32Midstate` the statement is the private key of the output, the private key of its parent and the index (`pk_len` is zero). From them the verifier computes the 37-byte HMAC input and `I_L = child - parent mod n`; a statement whose keys are zero, not below the group order or equal is rejected. The witness is the 32-byte chain code, or the 128 bytes of the two chaining values.
- **One or two blocks.** A 33-byte key fills one SHA-256 block and a 65-byte key two. The 32-byte digest fills one RIPEMD-160 block.
- **Binding.** The parameters, the relation, the hash, `msg` and the key length go into the Fiat-Shamir transcript, so a proof verifies for nothing else.

## How it works

The proof system is the `voleith` crate; see the [README of the workspace](../../README.md) for the commitment, the CRT masks, the VOLE check and the grinding. In short: one GGM tree gives `tau` small VOLEs and with them a commitment to every witness bit, the constraints of degree up to `dmax` are batched into one polynomial identity in the challenge `Delta`, and the proof opens every leaf of the tree but one per vector.

The cost of a proof is the number of committed bits: each one takes about `tau` bits of proof. The circuit commits a new bit only when a product would exceed the degree budget `dmax`, and almost all of them go to the additions mod 2^32.

**SHA-256.** Each sum is one carry-save tree over all its operands, and only its output word is committed. A round costs 32 bits each for the schedule word and the new `a` and `e`, plus one partial sum below degree 10. With `Kind::Sha256` and a 33-byte key the public digest fixes the last rounds, as in voleith-minikey. Otherwise the digest words and, for 65 bytes, the chaining value between the blocks are committed: 256 bits each.

**RIPEMD-160.** A step is `t = rol(a + f(b, c, d) + x + k, s) + e`: two sums with a rotation between them, 160 times. Committing both outputs would cost 64 bits a step. Here only `t` is committed, as 32 free bits, and the circuit checks the inner sum against `ror(t - e, s)` instead:

- the difference `u = t - e` needs no committed word. Its bit is `t ^ e ^ c` and its carry is `(e ^ c)(t ^ e) ^ c`, one degree more per bit;
- the carry is committed only when it reaches the degree `g` that the inner sum can take as its output within the budget, about every `g` bits;
- the inner sum `a + f + x + k` is then one carry-save tree whose output is checked against the bits of `ror(u, s)`, which have degree up to `g`.

A step costs `32 + 31 / g` bits: 43 on average at `dmax = 6` and 36 at `dmax = 10`. Nothing is known before the last step, since the output adds the two lines, so all 160 steps are paid.

| Committed bits | `dmax = 6` | `dmax = 10` | `dmax = 2` (one bit per AND) |
|---|---|---|---|
| `SHA256(pk)`, 33 bytes | 7 335 | 5 568 | 22 490 to 22 493 |
| `SHA256(pk)`, 65 bytes | 15 475 | 11 631 | 46 976 |
| `RIPEMD160(SHA256(pk))`, 33 bytes | 14 819 | 11 843 | 43 685 |
| `RIPEMD160(SHA256(pk))`, 65 bytes | 22 622 | 17 662 | 67 518 |
| `RIPEMD160(d)`, any key | 7 155 | 6 039 | 20 550 |

The count depends on the statement, never on the secret: at degree 2 the constants of a public `SHA256(pk)` fold a few products in the last rounds. The counts are those of the key `GENERATOR`.

One RIPEMD-160 block costs about as much as one SHA-256 block: 160 steps at 43 bits against 64 rounds at 96 to 128, less the last SHA-256 rounds that a public digest fixes. At degree 10 SHA-256 is the cheaper of the two, since its sums then need no partial sum.

### HMAC-SHA512 (`Kind::Bip32`, `Kind::Bip32Midstate`)

SHA-512 is SHA-256 on 64-bit words with 80 rounds, and the circuit is the same one: every sum is a carry-save tree with a committed output, and a round commits the new `a` and `e` and, below degree 10, one partial sum. HMAC runs four compressions:

```
h1 = C(IV, key ^ ipad)      h2 = C(h1, data || padding)       inner hash
g1 = C(IV, key ^ opad)      I  = C(g1, h2 || padding)         outer hash
```

- The block of `data` is public, so its message schedule is constants and commits nothing. The chaining value is secret, so the rounds cost as usual.
- Only `I_L`, the first four words of `I`, is checked. `I_R` is the chain code of the child and is not computed.
- With `Kind::Bip32Midstate` the prover commits `h1` and `g1` as free words and the two key blocks are left out. Nothing then says that `h1` and `g1` come from one key; the relation is "some pair of chaining values takes `data` to `I_L`".

| Committed bits | `dmax = 6` | `dmax = 10` | `dmax = 2` |
|---|---|---|---|
| Chain code as the secret | 74 433 | 54 777 | 226 954 |
| Midstates as the secret | 36 120 | 26 040 | 107 516 |

**Why the parent's key is shown, and why the outer hash alone is not enough.** A thief knows `child`. If `parent` were a free secret outside the hash, any chain code would do: compute `I_L` and set `parent = child - I_L`. The parent must therefore be tied to the HMAC input. For a hardened index it is the input. Otherwise the input is `parent * G`, and tying the two in the circuit would take the scalar multiplication `x * G`, which costs about ten times the HMAC (see below). Showing `parent` moves that multiplication to the nodes. A thief must then fix `parent` first, which fixes both `data` and the target `child - parent`, and find a chain code (or two chaining values) that hits it: a preimage. For the same reason the circuit cannot start at the outer compression: the inner digest would be a free secret, `data` would not enter, and the thief's choice of `parent` would be free again.

## Code map

| File | What it holds |
|---|---|
| `usecases/pq-recovery/src/lib.rs` | `prove`, `prove_bip32`, `prove_master` and `verify` |
| `usecases/pq-recovery/src/statement.rs` | `Kind`, `Target` and the `Statement`, which picks the relation and carries the message |
| `usecases/pq-recovery/src/pubkey.rs` | The key format and the hashes outside the circuit |
| `crates/relations/src/pubkey.rs` | The relations on a hashed key: `PubkeyHash160`, `PubkeySha256`, `Ripemd160Preimage` |
| `crates/relations/src/bip32.rs` | The relations on a derived key: `Bip32Hop`, `Bip32HardenedHop`, the reference derivation and HMAC-SHA512 in the circuit; [BIP32.md](BIP32.md) compares them. Also the experiment `Bip32MasterDigest` |
| `crates/gadgets/src/lib.rs` | The abstract constraint backend, the degree budget and the carry-save adders for 32- and 64-bit words |
| `crates/gadgets/src/sha256.rs` | SHA-256: one compression with a known output, and the hash of a message of any length |
| `crates/gadgets/src/ripemd160.rs` | RIPEMD-160 of a SHA-256 digest |
| `crates/gadgets/src/sha512.rs` | SHA-512: the compression function in the circuit and in the clear |
| `crates/gadgets/src/secp256k1.rs` | Sums modulo the secp256k1 group order, for the hardened BIP32 hop |
| `crates/voleith/` | The proof system, generic over the relation: see the README of the workspace |

## Parameters

The settings are those of the `voleith` crate. Every one gives a 128-bit `Delta`; the top `w_grind` bits of it are ground to zero and the vectors cover the rest.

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

`tau` trades time for size: the prover expands about `tau * 2^((128 - w_grind)/tau)` leaves, while the proof grows linearly with `tau`. The settings use degree 10; `Params { dmax: 6, ..p }`, the budget of most benchmarks below (taken before the settings moved to 10), commits more bits for 0.7 bits more soundness. Budgets up to 24 are supported; only the relation on the private key gains from them, and 24 costs 1.3 bits against degree 10.

## Benchmarks

`cargo run --release --bin bench -- all` on an Apple M4 Pro (14 threads, 48 GiB, macOS): medians of 11 runs after one warm-up (5 at `tau = 5`, one at `tau = 4`), each setting in its own process, so the peak RSS is that setting's. "Vectors" is the parameter `tau`: the number of small VOLEs that `Delta` is split over. Degree 10 is the default, at 124.7 bits of soundness; the row at degree 2 is the plain circuit for reference. Sizes are those of one serialized proof; they vary by a few dozen bytes with `Delta`.

All approaches at 7 vectors:

| Approach | Key | Committed bits | Prove | Verify | Proof | Peak RSS |
|---|---|---|---|---|---|---|
| 1. `RIPEMD160(SHA256(pk))` | 33 bytes | 11 843 | 12.7 ms | 8.4 ms | 12.8 KiB | 29.7 MiB |
| 2. `SHA256(pk)` | 33 bytes | 5 568 | 10.1 ms | 5.9 ms | 7.4 KiB | 25.0 MiB |
| 3. `RIPEMD160(d)` | any | 6 039 | 9.5 ms | 6.0 ms | 7.7 KiB | 20.6 MiB |
| 4. BIP32 hop, chain code secret | published | 54 777 | 35.8 ms | 28.1 ms | 49.4 KiB | 21.2 MiB |
| 4. BIP32 hop, midstates secret | published | 26 040 | 20.2 ms | 15.2 ms | 24.9 KiB | 17.8 MiB |
| 4. BIP32 hardened hop, chain code and parent secret | published | 59 246 | 37.9 ms | 30.4 ms | 53.3 KiB | 23.3 MiB |
| 4. BIP32 hardened hop, midstates and parent secret | published | 30 509 | 22.7 ms | 17.2 ms | 28.8 KiB | 20.5 MiB |
| Experiment: master key from the inner digest | - | 14 777 | 15.4 ms | 10.1 ms | 15.2 KiB | 26.9 MiB |

### Approach 1: `RIPEMD160(SHA256(pk))` (`Kind::Hash160`)

Both hashes in the circuit. Compressed key (33 bytes):

| Vectors | Leaves per vector | Degree | Committed bits | Prove | Verify | Proof | Peak RSS |
|---|---|---|---|---|---|---|---|
| 22 (no CRT) | 2^5 to 2^6 | 10 | 11 843 | 1.6 ms | 0.78 ms | 37.5 KiB | 22.2 MiB |
| 16 (`FAST`) | 2^7 to 2^8 | 10 | 11 843 | 1.7 ms | 0.80 ms | 26.1 KiB | 24.3 MiB |
| 16, degree 2 | 2^7 to 2^8 | 2 | 43 685 | 2.3 ms | 1.6 ms | 87.8 KiB | 25.9 MiB |
| 11 (`SMALL`) | 2^10 to 2^11 | 10 | 11 843 | 1.9 ms | 1.1 ms | 18.7 KiB | 26.4 MiB |
| 10 | 2^11 to 2^12 | 10 | 11 843 | 2.1 ms | 1.3 ms | 17.2 KiB | 26.8 MiB |
| 8 | 2^14 | 10 | 11 843 | 5.0 ms | 3.3 ms | 14.2 KiB | 26.7 MiB |
| **7** | **2^15 to 2^16** | **10** | **11 843** | **12.7 ms** | **8.4 ms** | **12.8 KiB** | **29.7 MiB** |
| 6 | 2^18 | 10 | 11 843 | 44.6 ms | 31.3 ms | 11.3 KiB | 30.8 MiB |
| 5 | 2^20 to 2^21 | 10 | 11 843 | 315 ms | 160 ms | 9.8 KiB | 62.2 MiB |
| 4 | 2^25 | 10 | 11 843 | 3.3 s | 2.6 s | 8.2 KiB | 50.0 MiB |

An uncompressed key (65 bytes) adds a second SHA-256 block: 17 662 committed bits instead of 11 843 (`bench hash160-uncompressed`).

### Approach 2: `SHA256(pk)` (`Kind::Sha256`)

SHA-256 in the circuit; the digest is public and whoever checks the proof applies RIPEMD-160 to it. Compressed key (33 bytes):

| Vectors | Leaves per vector | Degree | Committed bits | Prove | Verify | Proof | Peak RSS |
|---|---|---|---|---|---|---|---|
| 22 (no CRT) | 2^5 to 2^6 | 10 | 5 568 | 1.2 ms | 0.52 ms | 20.7 KiB | 17.0 MiB |
| 16 (`FAST`) | 2^7 to 2^8 | 10 | 5 568 | 1.1 ms | 0.51 ms | 13.7 KiB | 17.7 MiB |
| 16, degree 2 | 2^7 to 2^8 | 2 | 22 490 | 1.4 ms | 1.0 ms | 46.4 KiB | 14.4 MiB |
| 11 (`SMALL`) | 2^10 to 2^11 | 10 | 5 568 | 1.6 ms | 0.71 ms | 10.2 KiB | 19.5 MiB |
| 10 | 2^11 to 2^12 | 10 | 5 568 | 1.7 ms | 0.88 ms | 9.6 KiB | 20.2 MiB |
| 8 | 2^14 | 10 | 5 568 | 4.0 ms | 2.3 ms | 8.1 KiB | 20.6 MiB |
| **7** | **2^15 to 2^16** | **10** | **5 568** | **10.1 ms** | **5.9 ms** | **7.4 KiB** | **25.0 MiB** |
| 6 | 2^18 | 10 | 5 568 | 34.1 ms | 23.1 ms | 6.6 KiB | 26.7 MiB |
| 5 | 2^20 to 2^21 | 10 | 5 568 | 197 ms | 116 ms | 5.9 KiB | 63.4 MiB |
| 4 | 2^25 | 10 | 5 568 | 3.9 s | 1.7 s | 5.1 KiB | 45.5 MiB |

An uncompressed key commits 11 631 bits instead of 5 568 (`bench sha256-uncompressed`).

### Approach 3: `RIPEMD160(d)` (`Kind::Ripemd160`)

RIPEMD-160 in the circuit; the digest `d = SHA256(pk)` is the secret. The circuit is the same for every key:

| Vectors | Leaves per vector | Degree | Committed bits | Prove | Verify | Proof | Peak RSS |
|---|---|---|---|---|---|---|---|
| 22 (no CRT) | 2^5 to 2^6 | 10 | 6 039 | 1.2 ms | 0.46 ms | 22.1 KiB | 14.5 MiB |
| 16 (`FAST`) | 2^7 to 2^8 | 10 | 6 039 | 1.4 ms | 0.52 ms | 14.7 KiB | 15.5 MiB |
| 16, degree 2 | 2^7 to 2^8 | 2 | 20 550 | 1.3 ms | 0.94 ms | 42.7 KiB | 13.5 MiB |
| 11 (`SMALL`) | 2^10 to 2^11 | 10 | 6 039 | 1.4 ms | 0.74 ms | 10.8 KiB | 17.5 MiB |
| 10 | 2^11 to 2^12 | 10 | 6 039 | 1.8 ms | 1.0 ms | 10.2 KiB | 18.0 MiB |
| 8 | 2^14 | 10 | 6 039 | 4.1 ms | 2.4 ms | 8.6 KiB | 18.3 MiB |
| **7** | **2^15 to 2^16** | **10** | **6 039** | **9.5 ms** | **6.0 ms** | **7.7 KiB** | **20.6 MiB** |
| 6 | 2^18 | 10 | 6 039 | 39.0 ms | 23.0 ms | 7.0 KiB | 24.4 MiB |
| 5 | 2^20 to 2^21 | 10 | 6 039 | 238 ms | 118 ms | 6.2 KiB | 49.4 MiB |
| 4 | 2^25 | 10 | 6 039 | 1.7 s | 1.6 s | 5.4 KiB | 38.8 MiB |

### Approach 4: the last hop of BIP32 (`Kind::Bip32`, `Kind::Bip32Midstate`)

For an output whose public key is known. HMAC-SHA512 in the circuit; the statement shows the private keys of the output and of its parent, and the secret is the parent's chain code. Index 0. The verify times include rebuilding the HMAC input from the two private keys, a curve multiplication.

The chain code as the secret, four compressions of SHA-512 (`Kind::Bip32`):

| Vectors | Leaves per vector | Degree | Committed bits | Prove | Verify | Proof | Peak RSS |
|---|---|---|---|---|---|---|---|
| 22 (no CRT) | 2^5 to 2^6 | 10 | 54 777 | 10.7 ms | 5.9 ms | 152.7 KiB | 16.5 MiB |
| 16 (`FAST`) | 2^7 to 2^8 | 10 | 54 777 | 10.6 ms | 5.9 ms | 109.9 KiB | 16.7 MiB |
| 16, degree 2 | 2^7 to 2^8 | 2 | 226 954 | 14.9 ms | 11.1 ms | 445.8 KiB | 31.4 MiB |
| 11 (`SMALL`) | 2^10 to 2^11 | 10 | 54 777 | 11.2 ms | 6.8 ms | 76.4 KiB | 18.8 MiB |
| 10 | 2^11 to 2^12 | 10 | 54 777 | 10.7 ms | 7.5 ms | 69.6 KiB | 20.6 MiB |
| 8 | 2^14 | 10 | 54 777 | 18.2 ms | 13.6 ms | 56.1 KiB | 19.3 MiB |
| **7** | **2^15 to 2^16** | **10** | **54 777** | **35.8 ms** | **28.1 ms** | **49.4 KiB** | **21.2 MiB** |
| 6 | 2^18 | 10 | 54 777 | 120 ms | 96.8 ms | 42.6 KiB | 24.3 MiB |
| 5 | 2^20 to 2^21 | 10 | 54 777 | 676 ms | 546 ms | 35.9 KiB | 49.8 MiB |
| 4 | 2^25 | 10 | 54 777 | 8.4 s | 7.9 s | 29.2 KiB | 46.1 MiB |

The two chaining values after the key blocks as the secret, two compressions (`Kind::Bip32Midstate`):

| Vectors | Leaves per vector | Degree | Committed bits | Prove | Verify | Proof | Peak RSS |
|---|---|---|---|---|---|---|---|
| 22 (no CRT) | 2^5 to 2^6 | 10 | 26 040 | 5.6 ms | 2.9 ms | 75.7 KiB | 12.5 MiB |
| 16 (`FAST`) | 2^7 to 2^8 | 10 | 26 040 | 5.7 ms | 3.0 ms | 53.8 KiB | 13.4 MiB |
| 16, degree 2 | 2^7 to 2^8 | 2 | 107 516 | 7.0 ms | 5.4 ms | 212.5 KiB | 20.2 MiB |
| 11 (`SMALL`) | 2^10 to 2^11 | 10 | 26 040 | 5.6 ms | 3.4 ms | 37.8 KiB | 16.0 MiB |
| 10 | 2^11 to 2^12 | 10 | 26 040 | 6.0 ms | 3.8 ms | 34.6 KiB | 15.5 MiB |
| 8 | 2^14 | 10 | 26 040 | 10.3 ms | 7.0 ms | 28.1 KiB | 16.9 MiB |
| **7** | **2^15 to 2^16** | **10** | **26 040** | **20.2 ms** | **15.2 ms** | **24.9 KiB** | **17.8 MiB** |
| 6 | 2^18 | 10 | 26 040 | 71.1 ms | 52.4 ms | 21.7 KiB | 23.4 MiB |
| 5 | 2^20 to 2^21 | 10 | 26 040 | 468 ms | 275 ms | 18.4 KiB | 49.1 MiB |
| 4 | 2^25 | 10 | 26 040 | 5.8 s | 4.0 s | 15.1 KiB | 43.5 MiB |

With a hardened index the parent's private key can be a secret of the proof instead (`Kind::Bip32Hardened`, `Kind::Bip32HardenedMidstate`). The message of the inner hash is then secret and the circuit adds `I_L + parent = child` modulo the group order: about 4 500 more committed bits.

The chain code and the parent's key as the secret (`Kind::Bip32Hardened`):

| Vectors | Leaves per vector | Degree | Committed bits | Prove | Verify | Proof | Peak RSS |
|---|---|---|---|---|---|---|---|
| 22 (no CRT) | 2^5 to 2^6 | 10 | 59 246 | 11.9 ms | 6.3 ms | 164.7 KiB | 18.6 MiB |
| 16 (`FAST`) | 2^7 to 2^8 | 10 | 59 246 | 12.2 ms | 6.3 ms | 118.7 KiB | 18.2 MiB |
| 16, degree 2 | 2^7 to 2^8 | 2 | 242 385 | 15.9 ms | 11.7 ms | 475.9 KiB | 33.9 MiB |
| 11 (`SMALL`) | 2^10 to 2^11 | 10 | 59 246 | 12.1 ms | 7.2 ms | 82.4 KiB | 20.9 MiB |
| 10 | 2^11 to 2^12 | 10 | 59 246 | 11.8 ms | 7.8 ms | 75.1 KiB | 22.6 MiB |
| 8 | 2^14 | 10 | 59 246 | 18.4 ms | 14.0 ms | 60.4 KiB | 23.1 MiB |
| **7** | **2^15 to 2^16** | **10** | **59 246** | **37.9 ms** | **30.4 ms** | **53.3 KiB** | **23.3 MiB** |
| 6 | 2^18 | 10 | 59 246 | 120 ms | 102 ms | 46.0 KiB | 25.5 MiB |
| 5 | 2^20 to 2^21 | 10 | 59 246 | 837 ms | 552 ms | 38.7 KiB | 52.0 MiB |
| 4 | 2^25 | 10 | 59 246 | 9.2 s | 8.5 s | 31.4 KiB | 44.6 MiB |

The midstates and the parent's key as the secret (`Kind::Bip32HardenedMidstate`):

| Vectors | Leaves per vector | Degree | Committed bits | Prove | Verify | Proof | Peak RSS |
|---|---|---|---|---|---|---|---|
| 22 (no CRT) | 2^5 to 2^6 | 10 | 30 509 | 6.5 ms | 3.3 ms | 87.7 KiB | 15.1 MiB |
| 16 (`FAST`) | 2^7 to 2^8 | 10 | 30 509 | 6.4 ms | 3.3 ms | 62.5 KiB | 16.3 MiB |
| 16, degree 2 | 2^7 to 2^8 | 2 | 122 947 | 8.0 ms | 6.6 ms | 242.6 KiB | 23.3 MiB |
| 11 (`SMALL`) | 2^10 to 2^11 | 10 | 30 509 | 6.5 ms | 3.9 ms | 43.8 KiB | 17.7 MiB |
| 10 | 2^11 to 2^12 | 10 | 30 509 | 6.7 ms | 4.2 ms | 40.0 KiB | 18.1 MiB |
| 8 | 2^14 | 10 | 30 509 | 11.2 ms | 7.9 ms | 32.4 KiB | 19.4 MiB |
| **7** | **2^15 to 2^16** | **10** | **30 509** | **22.7 ms** | **17.2 ms** | **28.8 KiB** | **20.5 MiB** |
| 6 | 2^18 | 10 | 30 509 | 81.0 ms | 58.9 ms | 24.9 KiB | 23.4 MiB |
| 5 | 2^20 to 2^21 | 10 | 30 509 | 407 ms | 322 ms | 21.1 KiB | 48.5 MiB |
| 4 | 2^25 | 10 | 30 509 | 6.5 s | 4.5 s | 17.3 KiB | 44.7 MiB |

### Experiment: the master key from the inner digest (`Kind::MasterDigest`)

Not an approach, only a measurement of one compression of SHA-512. The first step of BIP32 is `I = HMAC-SHA512(key = "Bitcoin seed", seed)` with the master private key `I_L`. The key is a constant, so both key blocks of the HMAC are constants and anyone computes the chaining values after them. If the secret is the inner digest `D = SHA512(key ^ ipad || seed)` rather than the seed, the circuit is the outer compression alone, on the block of `D`, checked against `I_L`. The statement shows the master private key (`prove_master` takes the seed and computes `D`).

| Vectors | Leaves per vector | Degree | Committed bits | Prove | Verify | Proof | Peak RSS |
|---|---|---|---|---|---|---|---|
| 22 (no CRT) | 2^5 to 2^6 | 10 | 14 777 | 2.2 ms | 0.91 ms | 45.4 KiB | 20.8 MiB |
| 16 (`FAST`) | 2^7 to 2^8 | 10 | 14 777 | 1.8 ms | 0.96 ms | 31.6 KiB | 21.9 MiB |
| 16, degree 2 | 2^7 to 2^8 | 2 | 60 132 | 2.8 ms | 2.0 ms | 119.7 KiB | 32.0 MiB |
| 11 (`SMALL`) | 2^10 to 2^11 | 10 | 14 777 | 2.3 ms | 1.3 ms | 22.4 KiB | 23.9 MiB |
| 10 | 2^11 to 2^12 | 10 | 14 777 | 2.6 ms | 1.5 ms | 20.7 KiB | 24.7 MiB |
| 8 | 2^14 | 10 | 14 777 | 6.4 ms | 4.2 ms | 17.0 KiB | 25.6 MiB |
| **7** | **2^15 to 2^16** | **10** | **14 777** | **15.4 ms** | **10.1 ms** | **15.2 KiB** | **26.9 MiB** |
| 6 | 2^18 | 10 | 14 777 | 58.6 ms | 36.0 ms | 13.3 KiB | 27.9 MiB |
| 5 | 2^20 to 2^21 | 10 | 14 777 | 334 ms | 184 ms | 11.4 KiB | 55.2 MiB |
| 4 | 2^25 | 10 | 14 777 | 4.7 s | 2.7 s | 9.6 KiB | 46.4 MiB |

One compression with a secret block is more than half of the two of `Kind::Bip32Midstate` (14 777 against 26 040 bits), because there one of the two blocks is public and its message schedule is free.

What it is and is not:

- It proves knowledge of 64 bytes that the outer hash takes to the master key: a preimage of SHA-512 from a fixed chaining value, truncated to 256 bits. It does not prove knowledge of the seed.
- `D` gives the whole of `I`, so it is as secret as the master chain code. Nothing may publish it.
- Unlike the last hop, the outer compression alone is sound here: the chaining value is a constant and the target is fixed, so nothing is left for a forger to choose.
- No output is paid to the master key. This is the top step of a proof over several hops, from the seed down to an account, which is not in this crate; there it would save one compression.

### What the numbers say

- **Leaving RIPEMD-160 to the nodes** (approach 2 against 1) saves 38 to 48% of the proof for a compressed key. The price is the 32-byte digest in the statement and a hash that the verifier computes itself.
- **Proving RIPEMD-160 alone** (approach 3) costs about the same as proving SHA-256 alone for a compressed key (7.7 against 7.4 KiB at `tau = 7`), and unlike it publishes nothing and costs no more for an uncompressed key.
- **An uncompressed key** costs a second SHA-256 block: about 1.5 times the committed bits in approach 1 and twice in approach 2.
- **Degree 10** helps the approaches with SHA-256 most. A RIPEMD-160 step already commits little more than its output at degree 6.
- **A published key** (approach 4) is still covered, for 25 to 53 KiB at `tau = 7`. One HMAC-SHA512 is 26 000 to 59 000 committed bits, against 5 600 for a block of SHA-256: SHA-512 has 80 rounds on 64-bit words and HMAC runs its compression four times. Taking the midstates as the secret halves it.
- **Memory** stays at 12 to 35 MiB down to `tau = 6` and up to 63 MiB at `tau = 5` and 4: the tree is walked depth-first and never stored.
- Times at `tau <= 6` vary from run to run, because the number of grinding hashes does. Below `tau = 5` the vectors grow fast: `tau = 4` grinds 28 bits and expands 2^27 leaves.

```sh
cargo test --release -p voleith-pq-recovery
cargo run --release --bin bench -- all                         # every relation and setting below, peak RSS per setting
cargo run --release --bin bench -- hash160 11                  # one relation: tau >= 6 at degree 10, and degree 2 at tau 16
cargo run --release --bin bench -- hash160-uncompressed 11     # a 65-byte key; also sha256-uncompressed
cargo run --release --bin bench -- sha256 11 16,6 7,10         # tau,dmax[,w_grind[,t_open]]
cargo run --release --bin bench -- ripemd160 11                # the digest as the secret
cargo run --release --bin bench -- bip32 11                    # a derived key; also bip32-midstate
cargo run --release --bin bench -- bip32-hardened 11           # hardened, parent key secret; also bip32-hardened-midstate
cargo run --release --bin bench -- master-digest 11            # the experiment on the master key
cargo run --release --bin bench -- sha256 5 5,10               # tau = 5
cargo run --release --bin bench -- sha256 1 4,10               # tau = 4: a few seconds a proof, up to ten for a derived key
RAYON_NUM_THREADS=1 cargo run --release --bin bench -- hash160 11
```

## Caveats

- **Not audited.** The code has no constant-time care. The tests are not a soundness proof.
- **No formal security proof for this variant.** Everything said in the README of the workspace applies: the constraint check of degree 6 or 10, grinding up to 28 bits, and the free-XOR labels and H5 of the CRT masks have no proof here. Two things differ:
  - the RIPEMD-160 step commits its output as free bits and constrains it afterwards, where every other word is committed as the value of a polynomial. The tests flip every committed bit and check that a constraint breaks, but the argument that the constraints fix `t` is the one above, not a proof;
  - the VOLE check hashes up to 22.6 K elements, against 7.5 K for a minikey and 2^12 in FAEST v3's proof. By the same scaling the consistency error loses about ten bits against FAEST v3's bound. That estimate was not rederived here.
- **About 125-bit soundness.** Counting hash calls with grinding included, a forgery costs about 2^125.4 at degree 6 and 2^124.7 at degree 10, for every `tau`. The loss is the logarithm of the degree, so degree 16 would give about 2^124.0. The hash behind the statement gives less against a quantum attacker anyway: 160 bits of RIPEMD-160.
- **`Kind::Ripemd160` proves less, and excludes `Kind::Sha256`.** Its secret is `d = SHA256(pk)`, and any 32 bytes with `RIPEMD160(d) = h` satisfy it, whether or not they are the hash of a key. Three consequences:
  - whoever learns `d` can spend. A spend with `Kind::Sha256` publishes `d`, so if both relations are valid for an output, the first one seen in the mempool, or any earlier spend from the same address, hands the output to everyone. A deployment has to pick one of the two;
  - the output rests on the preimage resistance of RIPEMD-160 alone, where the other two also put SHA-256 in the attacker's way. The generic cost is the same, 2^160 classically and about 2^80 with Grover, but a weakness of RIPEMD-160 would no longer be covered;
  - `SHA256(pk)` must be as secret as `pk`. It is not known to be published anywhere today, but nothing has treated it as a secret so far.
- **Only a key that was never published is protected.** The first three proofs show knowledge of `pk`, nothing about the private key. An output whose key is already on chain, through address reuse or a spend that was seen and not confirmed, is open to anyone.
- **The point is not checked** by the first three relations. Their circuit fixes the length and the prefix byte of `pk`, not that it lies on secp256k1.
- **The key length is public.** It is 33 or 65 and is part of the statement.
- **The relations on a derived key publish the private key of the output.** They are for a time when a signature with that key no longer spends. Before that, such a statement gives the coins away, and with a public parent key it can give away the whole branch to whoever holds an xpub above it. See [BIP32.md](BIP32.md).
- **The relations on a derived key assume things about the wallet and about SHA-512.**
  - The secret is the parent's chain code. Anyone who has the parent's extended public key has it. Wallets hand extended public keys to watch-only software, hardware-wallet companions and servers; an output derived below such a key is not protected by this proof. A proof that starts one or more hops higher, above the exported key, is not implemented.
  - With `Kind::Bip32` and `Kind::Bip32Midstate` the statement shows `parent`. Every spend from the same parent shows the same value, so they can be linked, and `child - parent` is public for each. This does not help to derive the other children, which needs the chain code.
  - A child derived with BIP32 from a known `parent` under a chain code of the attacker's choice is a different key: forging means finding a chain code with `HMAC(c, data)_L = child - parent`, a preimage of 256 bits of HMAC-SHA512. Against Grover that is about 2^128.
  - `Kind::Bip32Midstate` rests on more than HMAC. The two chaining values are free, so the attacker's problem is to find a chaining value `g` with `C(g, m)_L = t` for a block `m` it partly controls: preimage resistance of the SHA-512 compression function with a chaining value of the attacker's choice, truncated to 256 bits. No attack is known, but it is not the assumption that HMAC is built on. `Kind::Bip32` needs only that HMAC-SHA512 is hard to invert in its key.
  - The proof says nothing about where `parent` and the chain code come from. A wallet that does not use BIP32, or a key imported from elsewhere, has no such proof.
  - Like the others it is new and unreviewed; the reference is test vector 1 of BIP32 and the `sha2` crate.
- **Linear in the circuit.** Proof size and verifier time grow with the circuit. Two hash functions over one to three blocks fit well. A curve multiplication fits badly (the relation on a private key that this crate had took 265 KiB at its best); that is where a succinct proof system would be a better match.

## License

MIT. See [LICENSE](LICENSE).
