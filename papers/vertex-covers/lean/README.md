# Lean proof of paper 69

This directory proves Theorem 1.1 and Proposition 4.1 of [Cops and vertex covers](../vertex-covers.pdf), assuming nothing beyond Mathlib. The step from Proposition 4.1 to Theorem 1.2 (tree decompositions), Corollary 1.3 and the remarks on treedepth and projective planes are by hand and are not in Lean.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. The files `Vectors`, `Team`, `Group`, `Main`, `Game`, `Final` and `Reach` are those of [paper 60](../../close-enough/lean/), and the argument in the first four is that of [Siebertz and Wesolek](https://zenodo.org/records/25604552). There is no `sorry` and no added axiom. `Check.lean` prints the axioms used, which are Lean's three standard ones, and the statements.

| Paper | Lean name | File |
|---|---|---|
| Rules of the game | `Chase.Win`, `Chase.CopsWin`, `Chase.Mv` | `Game.lean`, `Rules.lean` |
| Theorem 1.1, vertex covers | `Chase.VC.cover_copsWin` | `Cover.lean` |
| Theorem 2.1, the method with listed positions | `Chase.winR_of_card` (moves may change from round to round) | `Few.lean` |
| Theorem 2.1 as used for vertex covers | `Chase.VC.engine` | `Cover.lean` |
| Theorem 2.1 when all positions are listed | `Chase.winE_classes` | `Reach.lean` |
| Search plans | `Chase.TW.Free`, `Chase.TW.Plan` | `Tree.lean` |
| Proposition 4.1 | `Chase.TW.plan_copsWin` | `Tree.lean` |

To trust the result, read the rules of the game, the definition of a search plan and the two statements. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
