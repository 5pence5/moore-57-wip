# Lean proof of part of paper 7

This directory proves the algebraic results of [Why it is hard to rule out the missing Moore graph](../ruling-out.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 2.1, the two matrices | `standIn₁`, `standIn₂` | `Explicit.lean` |
| Theorem 2.1, modulo every m | `exists_good_zmod` | `Modular.lean` |
| Theorem 2.1, over the rationals | `exists_good_rat` | `Modular.lean` |
| Proposition 2.2, for every degree | `graph_of_integers` | `Integers.lean` |
| Its version with no negative entry, over any ordered field | `graph_of_nonneg` | `Integers.lean` |
| Theorem 4.1, the normal form over any principal ideal domain | `normal_form` | `NormalForm.lean` |
| Theorem 4.1, when every number is a unit or a multiple of the difference of the eigenvalues | `normal_form_local` | `NormalForm.lean` |
| Theorem 7.1, for every odd degree | `signs`, `pentagon` | `Signs.lean` |

`normal_form_local` covers the p-adic integers with p = 3 or 5 and the eigenvalues 7 and -8. The translation to the notation of the paper, where the
number of ones is called gamma_p, is by hand.

The rest of the paper is not in Lean. Theorem 3.1, Theorem 5.1, Proposition 5.4, Theorem 6.3 and Proposition 8.1 are proved by hand in the paper.
Theorems 5.3 and 6.4 use published theorems. Proposition 6.2 and the counts up to 14 vertices rest on computation.

`Good` and `StandIn`, in `Modular.lean` and `Explicit.lean`, list the conditions on the matrices. Moore graphs are Mathlib's strongly regular graphs with
parameters (k^2 + 1, k, 0, 1). To trust the result, read these definitions and the statements of the theorems. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
