# Lean proof of paper 60

This directory proves the upper bounds of [Cops who only need to get close](../close-enough.pdf), assuming nothing beyond Mathlib. Proposition 4.1, the remark on random subsets in Section 4 and the lower bounds quoted from other papers are not in Lean.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. The files `Vectors`, `Team`, `Group`, `Main`, `Game` and `Final` are those of [paper 52](../../one-way-streets/lean/), and the argument in the first four is that of [Siebertz and Wesolek](https://zenodo.org/records/25604552). There is no `sorry` and no added axiom. `Check.lean` prints the axioms used, which are Lean's three standard ones, and the statements.

| Paper | Lean name | File |
|---|---|---|
| Rules of the game | `Chase.WinK`, `Chase.CopsNear`, `Chase.Lz` | `Reach.lean`, `Coarse.lean` |
| Theorem 1.1 | `Chase.distance_conjecture_log` | `Coarse.lean` |
| Theorem 1.2, cops against the clock | `Chase.throttling` | `Throttle.lean` |
| Theorem 2.1, the method with classes at the end | `Chase.winE_classes` | `Reach.lean` |
| Lemma 2.2, centres | `Chase.centres` | `Reach.lean` |
| Bound (2) | `Chase.distance_copsWin` | `Reach.lean` |
| Standing cops | `Chase.standing` | `Coarse.lean` |
| Proposition 3.1 | `Chase.coarse_copsWin` | `Coarse.lean` |
| Theorem 5.1, trade-off | `Chase.tradeoff` | `Throttle.lean` |
| Lemma 5.2, cells | `Chase.cut` | `Throttle.lean` |

To trust the result, read the rules of the game and the statements of Theorems 1.1 and 1.2. Lean checks the rest. In Theorem 1.2 the game is `Chase.Win` from `Game.lean`, where the number `t` counts the rounds. `Chase.winK_eq` says that the game is the usual one if the cops must land on the robber.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
