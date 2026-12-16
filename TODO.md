# TODO

## Report

- [x]G relation was dropped:
  - it is not efficient in the circuit;
  - it makes no sense in the quantum setting.

## Relations

- [ ] Consider simplifying all the BIP32 relations to a single SHA-512 compression plus context.
- [ ] Security of a single-compression proof at depth >= 1 (`S_out` and `h` as free witnesses): does forging reduce to a free-start preimage of the SHA-512 (Davies-Meyer) compression? Check the known reduced-round free-start attacks and the quantum (Grover) bound on a 256-bit `I_L` target.
- [ ] Compare with the 2-compression relation (`S_in`, `S_out` as witnesses, bound to `P_par || i`): is dropping the
  link from `S_in`/`S_out` to the same `c_par` safe?
- [ ] Hardened vs non-hardened last step: what disclosing `P_par` / `I_L` means for sibling addresses.
