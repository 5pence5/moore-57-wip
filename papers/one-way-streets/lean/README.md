# Lean proof of paper 52

This directory proves Theorems 1.1, 1.2 and 1.3 of [Cops on one-way streets](../one-way-streets.pdf), assuming nothing beyond Mathlib. Corollary 1.4 also uses a published theorem of Mohar, which is not in Lean.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. The argument in the first four files is that of [Siebertz and Wesolek](https://zenodo.org/records/25604552), written for general moves. There is no `sorry` and no added axiom. `Check.lean` prints the axioms used, which are Lean's three standard ones, and the statements.

| Paper | Lean name | File |
|---|---|---|
| Rules of the game | `Chase.Win`, `Chase.CopsWin` | `Game.lean` |
| Theorem 1.1, directed graphs | `Chase.digraph_copsWin` | `Final.lean` |
| Theorem 1.2, nobody may stay put | `Chase.active_copsWin`, `Chase.active_bipartite_copsWin` | `Final.lean` |
| Theorem 1.3, roads | `Chase.roads_copsWin` | `Roads.lean` |
| Lemmas 2.1 and 2.2 | `Chase.exchange`, `Chase.product` | `Vectors.lean` |
| Lemma 2.3, many cops | `Chase.response`, `Chase.pursue` | `Team.lean` |
| Proposition 2.4 and Lemma 2.5, destinations | `Chase.batch`, `Chase.step` | `Group.lean` |
| Theorem 2.6, general moves | `Chase.winE_of_card` | `Main.lean` |
| Several teams | `Chase.copsWin_periodic` | `Game.lean` |

To trust the result, read the rules of the game and the statements of the theorems, with `StronglyConnected` in `Final.lean` and `Arrive`, `TwoNbrs` and `RoadsLe` in `Roads.lean`. Lean checks the rest. In `roads_copsWin` the cops are `Option I`, so there is one more than in the set `I`.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
