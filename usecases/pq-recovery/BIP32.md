# Proofs for a key that is already public: the BIP32 relations

This note describes the four kinds of statement on a derived key (the relations `Bip32Hop` and `Bip32HardenedHop` of `crates/relations/src/bip32.rs`, each with the chain code or the midstates as the secret): what each one shows, what it keeps secret, what it assumes, and how the open-parent and the hardened variants differ. Sizes and times are in the README.

## When these proofs make sense

The other relations of this crate protect an output whose public key was never published. These four are for the opposite case: the public key is on chain, discrete logarithms are easy, and so everyone knows the private key of the output.

**Every statement here contains the private key of the output.** That is safe only where a signature with that key no longer spends: after elliptic-curve spends have been disabled by consensus. Before that, publishing such a statement gives the coins away. For the two open-parent relations it also gives away more, see "Before discrete logarithms are broken" below.

What still separates the owner from a thief is the wallet's secret above the key.

## The derivation

A BIP32 node is a private key `k` and a chain code `c`, 32 bytes each. A child is derived as

```
I = HMAC-SHA512(key = c_parent, data)        I_L, I_R = the two halves of I
k_child = k_parent + I_L  (mod n)            c_child = I_R

data = ser_P(k_parent * G) || index          normal index (below 2^31)
data = 0x00 || k_parent || index             hardened index (2^31 and above)
```

The chain code is never on chain. The extended public key (xpub) of a node is its public key together with its chain code.

A proof of the last hop says: this `k_child` came out of HMAC-SHA512 under a chain code that I know.

## The four relations

| | `Bip32` | `Bip32Midstate` | `Bip32Hardened` | `Bip32HardenedMidstate` |
|---|---|---|---|---|
| Index | any | any | hardened only | hardened only |
| Public: private key of the output | yes | yes | yes | yes |
| Public: private key of the parent | **yes** | **yes** | no | no |
| Public: index | yes | yes | yes | yes |
| Secret: chain code of the parent | yes | no, see next row | yes | no, see next row |
| Secret: the two HMAC chaining values | no | yes | no | yes |
| Secret: private key of the parent | no | no | yes | yes |
| Never shown or computed: `I_R`, the child's chain code | yes | yes | yes | yes |
| Compressions of SHA-512 in the circuit | 4 | 2 | 4 | 2 |
| Other arithmetic in the circuit | none | none | one addition modulo `n` | one addition modulo `n` |
| Committed bits, degree 6 | 74 433 | 36 120 | 78 915 | 40 602 |
| Proof at `tau = 7`, degree 6 / degree 10 | 66.1 / 49.5 KiB | 33.4 / 25.0 KiB | 69.9 / 53.3 KiB | 37.2 / 28.8 KiB |

"The two HMAC chaining values" are the SHA-512 states after the blocks `c ^ ipad` and `c ^ opad`. They are computed from the chain code and are as secret as it is.

### What whoever checks the proof does

For all four:

1. Take the output's private key `child` from the statement, compute `child * G`, serialize it and compare it (or its hash) with the output being spent.
2. Verify the proof for the statement and the transaction digest.

For `Bip32` and `Bip32Midstate` the verifier also rebuilds the public inputs of the circuit from the statement, which `verify` does internally: `data` from `parent` and the index (one more multiplication by `G` for a normal index), and `I_L = child - parent mod n`. A statement whose keys are zero, not below `n`, or equal is rejected.

For the hardened relations there is nothing to rebuild: `data` and `I_L` are inside the proof. A statement whose index is not hardened is rejected.

## Why the parent is public in two of them

A thief knows `child`. Suppose the proof were "I know `c` and `parent` with `parent + HMAC(c, data)_L = child`", with `parent` a free secret. Then any `c` and any `data` work: compute `I_L` and set `parent = child - I_L`. The parent key must be tied to what is hashed.

- **Hardened index.** `data` contains `parent` itself. Hashing the secret `parent` in the circuit ties it at no extra cost, so it can stay secret. This is `Bip32Hardened`.
- **Normal index.** `data` contains `parent * G`. Tying `parent` to it inside the circuit is a scalar multiplication on secp256k1, about ten times the cost of the HMAC. Showing `parent` instead lets the verifier do that multiplication. This is `Bip32`.

With `parent` shown, a thief has to fix it first. That fixes `data` and the target `child - parent`, and what is left is to find a chain code that hits the target: a preimage of half the output of HMAC-SHA512.

`Bip32` also accepts a hardened index. It then shows `parent` although it would not have to; `Bip32Hardened` is the same proof without that, for about 4 KiB more.

Starting the circuit at the outer hash alone does not work in any variant: the inner digest would be a free secret, `data` would not enter the proof, and the parent would be free again.

## What a public parent key costs

In the model of these proofs, showing the parent's private key gives no more than showing its public key, since one follows from the other. And the public key would have to be shown for a normal index anyway, because it is hashed.

It still has consequences:

- **Linking.** Every spend from the same parent shows the same `parent`. All of them are visibly one wallet branch. `child - parent`, which is `I_L`, is public for each.
- **Nothing more about the siblings.** Another child of the same parent is `parent + I_L'`, and `I_L'` needs the chain code. Siblings whose public key is not on chain keep the protection of the hash-based relations.
- **Nothing about the levels above.** `parent = grandparent + I_L''` with an unknown `I_L''`, as long as the grandparent's chain code is secret.

The hardened relations have none of this: two spends from the same parent share nothing visible.

### Before discrete logarithms are broken

The statements are dangerous today for a second reason, beyond showing `child`. BIP32 has a known property: a child's private key together with the parent's xpub gives the parent's private key, for a normal hop. So if `parent` is published and anyone holds the xpub of the node above it, that party gets the private key of that node and of everything below it, with no quantum computer. The open-parent relations must not be used while such keys still spend by signature.

## What each variant assumes

| If this is known to the attacker | `Bip32`, `Bip32Midstate` | `Bip32Hardened`, `Bip32HardenedMidstate` |
|---|---|---|
| The public key of the output (the starting point) | safe | safe |
| The parent's chain code alone | **broken**: it is the whole secret | safe: the parent's private key is still needed |
| The parent's public key alone | safe (it is shown anyway) | safe: the chain code is still needed |
| The parent's xpub (public key and chain code) | **broken** | **broken**: the private key follows from the public key |
| An xpub further up, with only normal hops down to the parent | **broken**: it derives the parent's xpub | **broken** for the same reason |
| An xpub further up, with a hardened hop below it | safe | safe |

The row that matters in practice is the xpub. Wallets export extended public keys to watch-only software, to hardware-wallet companion apps and to servers. Whoever holds the xpub of the parent, or of an ancestor connected by normal hops, can make these proofs once discrete logarithms are easy. In the usual path `m / purpose' / coin' / account' / change / index` the exported key is the account's, and both hops below it are normal: an address of such a wallet is covered by these proofs only if the account xpub never left the wallet.

A proof that starts above the exported key, with a hardened hop and then normal ones, would not depend on that. It is not implemented.

### The midstate variants

`Bip32Midstate` and `Bip32HardenedMidstate` leave out the two key blocks of HMAC and take the chaining values after them as free secrets. Nothing ties the two values to one key. The relation becomes: some pair of chaining values takes `data` to `I_L`. Forging then means finding a chaining value `g` with `C(g, m)_L = t` for the SHA-512 compression function `C`, a block `m` that the attacker partly controls and 256 bits of target. That is preimage resistance of the compression function for a chaining value of the attacker's choice. No attack on it is known, but it is a stronger assumption than HMAC-SHA512 being hard to invert in its key, which is all the other two need.

### What the hardened circuit does not check

It does not reduce the parent key or `I_L` modulo `n`. The constraint is `t + k = child + beta n` over the integers for a committed bit `beta`, with `t` checked against the first half of the HMAC. A prover may therefore use a `k` that is not below `n`; it is hashed as it is, so this is one more candidate in the same preimage search and no shortcut. BIP32 itself rejects an `I_L` not below `n`; the circuit does not, which matters for a share of 2^-127 of the derivations.

## Which one to use

- **A normal last hop**, which is what standard wallets have: `Bip32` or `Bip32Midstate`. There is no cheap alternative; hiding the parent would need the scalar multiplication in the circuit.
- **A hardened last hop**: `Bip32Hardened` or `Bip32HardenedMidstate`. Same assumptions about the xpub, no linking, a leaked chain code alone is not enough, about 4 KiB more.
- **Chain code or midstates**: the midstate variants are about half the size and rest on the extra assumption above.
- **None of them** if the parent's xpub, or an ancestor's with normal hops in between, has been given to anyone.

## What is not here

- A proof over more than one hop. Its top step alone, from the seed to the master key, is in the crate as an experiment (`Kind::MasterDigest`, one compression of SHA-512 with the inner HMAC digest as the secret); the README has its numbers.
- A normal hop with a secret parent (HMAC and the scalar multiplication in one circuit).
- Any check of where the parent key and the chain code come from: a key that was not derived with BIP32 has no such proof.
- A security proof. The relations are new; the references are test vector 1 of BIP32 and the `sha2` crate, and the tests flip every committed bit of one circuit of each kind (open parent, hardened) and every fifth of the others.
