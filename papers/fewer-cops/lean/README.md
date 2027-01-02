# Lean proof of paper 38

This directory proves Theorems 1.1 to 1.4 of [Fewer cops on graphs of diameter two](../fewer-cops.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Rules of the game | `Cops.Step`, `Cops.Win`, `Cops.CopsWin` | `Cops/Game.lean` |
| Plans | `Cops.Plan` | `Cops/Game.lean` |
| Theorem 1.1(a), diameter two | `Cops.Two.copsWin_diam_two` | `Cops/LimitTwo.lean` |
| Theorem 1.1(b), bipartite of diameter three | `Cops.copsWin_bipartite` | `Cops/Limit.lean` |
| Theorem 1.2(a), diameter two | `Root.copsWin_sqrt` | `Root/DiamLimit.lean` |
| Theorem 1.2(b), bipartite of diameter three | `Root.copsWin_bipartite_sqrt` | `Root/BipLimit.lean` |
| Theorem 1.3, regular graphs | `Root.copsWin_regular` | `Root/RegLimit.lean` |
| Theorem 1.4, strongly regular graphs | `Root.copsWin_srg` | `Root/SrgLimit.lean` |
| A form of Lemma 2.1, nearly disjoint edges | `Nib.exists_matching` | `Root/Cover.lean` |

To trust the result, read the rules of the game and the statements of the six theorems. Lean checks the rest. `Cops/Two.lean` has the chasers and the count of walks for diameter two. `Cops/Count.lean` has the count for bipartite graphs. `Root/Step.lean`, `Root/Grow.lean` and `Root/Cover.lean` prove the covering lemma. `Root/Turn.lean`, `Root/Place.lean`, `Root/Diam.lean` and `Root/Bip.lean` use it for the cops. `Root/Places.lean`, `Root/RegTurn.lean` and `Root/RegNear.lean` do the same for regular graphs. `Root/Pick.lean`, `Root/Srg.lean` and `Root/SrgNear.lean` deal with strongly regular graphs.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
