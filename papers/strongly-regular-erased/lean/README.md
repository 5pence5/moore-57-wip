# Lean proof of paper 40

This directory proves Theorems 1.1, 1.3 and 1.4 and Corollary 1.5 of [Erased vertices of strongly regular graphs](../strongly-regular-erased.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `PairCounts` |
|---|---|---|
| Theorem 1.1 | `restore_all` | `One.lean` |
| 111 vertices at degree 57 | `restore_57` | `One.lean` |
| Theorem 1.3 | `restore_sparse`, `restore_57_sparse` | `Thin.lean` |
| Theorem 1.4 | `restore_thin` | `Thin.lean` |
| Corollary 1.5 | `restore_branches`, `restore_seven` | `Branches.lean` |
| Lemma 2.1 | `dichotomy` | `Classes.lean` |
| Lemma 3.1, Lemma 3.2 | `count`, `no_common` | `Whole.lean` |
| Section 3.2 | `inside_whole` | `Whole.lean` |

Propositions 1.2 and 6.1 are not in Lean. In Lean the inequality (1) is multiplied by two, `D` stands for δ, and subtraction stops at zero.
`ErasedVertices` is the proof of paper 27. `HSUnique` proves that no Moore graph has degree 4, 5 or 6.

To trust the result, read the statements of the theorems and these definitions. Lean checks the rest.

- `SRG` and `Agree` in `Graphs.lean`: strongly regular graphs, and two graphs with the same edges outside S. The number of vertices plays no part.
- `out` in `Graphs.lean`: the neighbours outside S. `walks` in `Thin.lean`: the walks in Theorem 1.4.
- `Whole` in `Branches.lean`: S consists of whole branches at r.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
