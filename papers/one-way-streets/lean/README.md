# Lean proof of paper 52

This directory proves all theorems of [Cops on one-way streets](../one-way-streets.pdf), assuming nothing beyond Mathlib. Corollary 1.4 and the bounds for metric graphs in Section 5 also use a published theorem of Mohar, which is not in Lean.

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
| Theorem 5.1, distances at most twice the shortest road | `Chase.near_copsWin_sqrt` | `Near.lean` |
| Theorem 5.2, distances at most 2^J times the shortest road | `Chase.stages_copsWin` | `Stages.lean` |
| Theorem 5.3, roads of any lengths | `Chase.every_copsWin_asymp`, `Chase.every_copsWin` | `Every.lean` |
| Lemma 5.4, standing guards | `Chase.exists_guards` | `Guards.lean` |
| Lemma 5.5 and Corollary 5.6, squads | `Chase.exists_places`, `Chase.exists_squad` | `Squads.lean` |
| Proposition 5.7 | `Chase.all_copsWin` | `All.lean` |
| Lemma 5.8, path guards | `Chase.avoid` | `Paths.lean` |
| Whole moves | `Chase.machine` | `Machine.lean` |
| Several teams | `Chase.copsWin_periodic` | `Game.lean` |

To trust the result, read the rules of the game and the statements of the theorems, with `StronglyConnected` in `Final.lean` and `Arrive`, `TwoNbrs` and `RoadsLe` in `Roads.lean`. Lean checks the rest. In `roads_copsWin` the cops are `Option I`, so there is one more than in the set `I`. In the theorems of Section 5 the graph is `H`, the junctions are `B`, and `RoadsLe H B W` in Theorems 5.1 and 5.2 only says that some number `W` bounds the lengths. It does not occur in the number of cops.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
