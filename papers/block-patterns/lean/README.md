# Lean proof of paper 32

This directory proves Theorems 1.1 and 1.2 of [Graphs of girth five that split into few blocks](../block-patterns.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

All names are in the namespace `GirthCap`.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1, 2ρ³ ≤ ρ + τ + ε | `block_tri` | `Main.lean` |
| Theorem 1.1, pattern without closed walks of length 3 | `block_theorem` | `Main.lean` |
| Theorem 1.2 | `abelian_sum` | `Abelian.lean` |
| Cleaning | `bad_sum`, `keep_sum` | `Main.lean` |
| Inequality (2) | `block_regular`, `weight_pairs` | `Block.lean` |
| Inequality (3) | `large_energy` | `Core.lean` |
| End of the proof of Theorem 1.1 | `core_tri` | `Block.lean` |
| Triples in the proof of Theorem 1.2 | `no_triple` | `Abelian.lean` |

"No 4-cycle" is stated as: two distinct vertices have at most one common neighbour. The sum of the degrees stands for 2e(G). In `block_tri` the number τ bounds the trace of (PAP)³ divided by n^(3/2), which is the weighted count in the paper. To trust the result, read the statements of the first three theorems and the definitions of `avg` and `sumGraph`. Lean checks the rest.

Not in Lean: the remarks, the version with several orbits, the direct proof with a rate, and the example that shows Theorem 1.2 is sharp. `Basic.lean` also holds three other bounds that the paper does not use.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
