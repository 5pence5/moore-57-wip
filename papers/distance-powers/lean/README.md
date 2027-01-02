# Lean proof of the results of paper 55

This directory proves the theorems of [Powers of the distance in graphs with classical parameters](../distance-powers.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `Gibbs` |
|---|---|---|
| Theorem 1.1 | `main_pos` | `Main.lean` |
| Theorem 1.2 | `main_zero` | `Main.lean` |
| Corollary 1.3 | `coin_tosses` | `Main.lean` |
| Proposition 2.1 | `psd_iff`, `ev_Fc`, `rec_Fc` | `Graph.lean`, `Factor.lean` |
| Theorem 3.2, one induction step | `good_step` | `Zeros.lean` |

To trust the result, read the statements of the theorems and the definitions of `IsClassical` and the matrix in `Graph.lean`. `IsClassical` says that the graph is connected, has diameter d, and has the two neighbour counts of the paper at every pair of vertices. `Example.lean` checks that complete graphs satisfy it. That the Johnson graphs and the other named families satisfy it is not proved here.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
