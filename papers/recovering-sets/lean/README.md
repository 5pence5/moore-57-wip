# Lean proof of paper 26

This directory proves Theorems 1.1, 4.1 and 5.1, Proposition 1.2 and Corollaries 3.1 and 4.2 of [Sets determined by their pair counts](../recovering-sets.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `PairCounts` |
|---|---|---|
| Theorem 1.1 | `unique_free` | `Free.lean` |
| Theorem 1.1 for two lists of the same length | `unique` | `Unique.lean` |
| Proposition 1.2 | `sharp` | `Unique.lean` |
| Proposition 2.1 | `two_mul_le` | `Core.lean` |
| Corollary 3.1 | `restore_design` | `Unique.lean` |
| Theorem 4.1 | `unique_partial` | `Partial.lean` |
| Corollary 4.2 | `words_unique` | `Partial.lean` |
| Theorem 5.1 | `restore_srg` | `Graphs.lean` |

Proposition 5.2 and the examples are not in Lean.

To trust the result, read the statements of the theorems and these definitions. Lean checks the rest.

- `T` and `SamePairs` in `Core.lean`: the sets that contain a point, and equal pair counts. The case x = y counts the sets on one point.
- `grid` in `Unique.lean`: the example that shows the limit is exact.
- `SRG` and `Agree` in `Graphs.lean`: strongly regular graphs by their numbers of common neighbours, and graphs with the same edges outside S.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
