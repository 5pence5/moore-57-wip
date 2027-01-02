# Lean proof of the main theorem of paper 64

This directory proves Theorem 1.1 of [Random walks on graphs and coin tosses](../random-walks.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `Gibbs` |
|---|---|---|
| Theorem 1.1 for b = 1 | `walk_coins` | `Walk.lean` |
| Theorem 1.1 for b > 1 | `walk_coins_q` | `WalkQ.lean` |
| Proposition 2.2 for b > 1 | `two_sign` | `WalkQ.lean` |
| Lemma 3.1 | `Ratios.sq_bound`, `Ratios.inv_bound`, `Ratios.lin_bound`, `Ratios.inv_sharp` | `WalkQ.lean` |

To trust the result, read the two theorems and the definition of `IsClassical` in `Graph.lean`. `IsClassical` says that the graph is connected, has diameter d, and has the two neighbour counts of the paper at every pair of vertices. `Example.lean` checks that complete graphs satisfy it. That the Johnson graphs and the other named families satisfy it is not proved here. Theorem 1.2 on Hamming graphs is not in Lean.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
