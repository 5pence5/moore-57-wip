# Lean proof of paper 43

This directory proves Theorem 1.1 of [Cops on graphs of small diameter](../small-diameter.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Rules of the game | `Cops.Step`, `Cops.Win`, `Cops.CopsWin` | `Game.lean` |
| Theorem 1.1 | `Cops.copsWin_diam` | `Main.lean` |
| Corollary 1.2, fixed diameter | `Cops.copsWin_bounded_diam` | `Main.lean` |

To trust the result, read the rules of the game and the statements of the two theorems. Lean checks the rest. The proof counts walks where the paper uses entropies. `Info.lean` has the inequalities, `Kernel.lean`, `Policy.lean` and `Attempt.lean` have one attempt, `Average.lean` chooses how far to look ahead, and `Final.lean` puts many attempts together. The remark on expanders in Corollary 1.2 is not in Lean.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
