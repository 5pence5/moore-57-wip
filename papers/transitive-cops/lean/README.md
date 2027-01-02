# Lean proof of paper 48

This directory proves Theorem 1.1 of [Cops on vertex-transitive graphs](../transitive-cops.pdf), assuming one published theorem.

**The assumption.** `Cops.TesseraTointon` in `Structure.lean` states parts (i), (ii) and (iii) of Corollary 2.5 of R. Tessera and M. C. H. Tointon, [A finitary structure theorem for vertex-transitive graphs of polynomial growth](https://arxiv.org/abs/1908.06044), for the full automorphism group. It is a hypothesis of the main theorem. It is not proved here, and we have not checked its proof.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom. `Check.lean` prints the axioms used, which are Lean's three standard ones, and the assumed statement.

| Paper | Lean name | File |
|---|---|---|
| Rules of the game | `Cops.Step`, `Cops.Win`, `Cops.CopsWin` | `Game.lean` of paper 43 |
| Theorem 3.1, assumed | `Cops.TesseraTointon` | `Structure.lean` |
| Theorem 1.1 | `Cops.copsWin_transitive` | `Main.lean` |
| Lemma 1.2, volume | `Cops.volume` | `Ladder.lean` |
| Lemma 2.2, first step | `Cops.first_step`, `Cops.first_closed` | `First.lean`, `Closed.lean` |
| Lemma 2.3, general step | `Cops.general_step`, `Cops.step_closed` | `Step.lean`, `Closed.lean` |
| Lemma 3.2, getting ahead | `Cops.ahead` | `Ahead.lean` |
| Lemma 4.1, reserves | `Cops.reserves` | `Teams.lean` |
| Lemmas 4.2 and 4.3, scales | `Cops.exists_scale`, `Cops.ladder` | `Ladder.lean` |
| Proposition 4.4, one reduction | `Cops.last_stretch`, `Cops.reduce` | `Stretch.lean`, `Reduce.lean` |

To trust the result, read the rules of the game, the assumption and the main theorem. Lean checks the rest. The Lean proof uses a large constant where the paper has a multiple of ln n, and lets each scale lose a small power of n. It uses the [Lean files of paper 43](../../small-diameter/lean/), so keep the two directories where they are.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
