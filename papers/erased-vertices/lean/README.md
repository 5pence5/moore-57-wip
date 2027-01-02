# Lean proof of paper 27

This directory proves Theorem 1.1 and the first part of Corollary 1.2 of [Restoring erased vertices of a Moore graph](../erased-vertices.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `ErasedVertices` |
|---|---|---|
| Theorem 1.1 (i) | `restore_unique` | `Main.lean` |
| Theorem 1.1 (ii) | `restore_two_iff` | `Main.lean` |
| Corollary 1.2, first part | `extend` | `Main.lean` |
| 111 vertices at degree 57 | `restore_57` | `Main.lean` |
| Section 2 | `restore_two` | `Main.lean` |
| Lemma 3.1 | `longest` and what follows it | `Basic.lean` |
| Section 4 | `traces` | `Traces.lean` |
| Section 5 | `eq_of_traces` | `Main.lean` |

The number 3,139, Proposition 3.2 and the examples are not in Lean.

To trust the result, read the statements of the theorems and these definitions. Lean checks the rest.

- `Moore` in `Basic.lean`: a Moore graph of diameter two and degree k.
- `Agree` in `Basic.lean`: two graphs with the same edges outside S.
- `pairSet` in `Main.lean`: the vertices adjacent to exactly one of p and q, apart from p and q.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
