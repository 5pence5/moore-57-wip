# Lean proof of paper 38

This directory proves both parts of Theorem 1.1 of [Fewer cops on graphs of diameter two](../fewer-cops.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Rules of the game | `Cops.Step`, `Cops.Win`, `Cops.CopsWin` | `Game.lean` |
| Plans | `Cops.Plan` | `Game.lean` |
| Theorem 1.1(a), diameter two | `Cops.Two.copsWin_diam_two` | `LimitTwo.lean` |
| Theorem 1.1(b), bipartite of diameter three | `Cops.copsWin_bipartite` | `Limit.lean` |

To trust the result, read the rules of the game and the statements of the two theorems. Lean checks the rest. `Two.lean` has the chasers and the count of walks for diameter two. `Count.lean` has the count for bipartite graphs.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
