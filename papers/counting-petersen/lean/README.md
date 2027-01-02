# Lean proof of paper 42

This directory proves the theorems of [The Petersen graph is not countable](../counting-petersen.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Definition 1.1 | `Countable.IsCountable` | `Definition.lean` |
| A single edge is countable | `Countable.line_countable` | `Definition.lean` |
| Lemmas 2.1 and 2.2 | `Countable.sheared_noFour`, `Countable.sheared_close` | `Example.lean` |
| Theorem 1.3 | `Countable.often_not_countable`, `Countable.forced_not_countable` | `Forced.lean` |
| Lemma 3.1 | `Countable.closing` | `Petersen.lean` |
| Theorem 1.2 | `Countable.petersen_not_countable`, `Countable.not_countable` | `Petersen.lean` |
| Theorem 1.4 | `Countable.pappus_not_countable`, `Countable.desargues_not_countable`, `Countable.heawood_not_countable` | `Pappus.lean`, `Desargues.lean`, `Fano.lean` |
| Theorem 1.5 | `Countable.tiles_not_countable` | `Tiles.lean` |
| The torus graph with 48 vertices | `Countable.torusGraph_not_countable` | `Torus.lean` |
| Theorem 1.6 | `Countable.mobiusKantor_not_countable` | `MobiusKantor.lean` |

Theorems 1.2, 1.3 and 1.5 are proved for larger graphs without 4-cycles. The paper quotes the case with a 4-cycle from Conlon, Fox, Sudakov and Zhao. The remark on the removal lemma, the statement about surfaces and the computer search in Section 5 are not in Lean.

To trust the result, read the definition, the lists of edges of the graphs and the statements of the theorems. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
