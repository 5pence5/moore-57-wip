# Lean proof of paper 24

This directory proves Theorems 1.1 and 1.3 of [When close graphs, designs and quadrangles are the same](../close-families.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `close_quadrangles` | `Rigid.lean` |
| Theorem 1.3 (1), strongly regular graphs | `close_srg` | `General.lean` |
| Theorem 1.3 (2), symmetric designs | `close_designs` | `General.lean` |
| Section 2, one exchange | `exchange` | `Rigid.lean` |
| Lemma 3.1 | `Few.flow` | `Few.lean` |
| The two counts of common neighbours | `Few.first`, `Few.second` | `Few.lean` |
| Section 3, the stable case | `Few.far` | `General.lean` |
| Lemma 4.1 | `Quad.flow` | `Flow.lean` |
| The two sums of Φ and the eigenvalue bound | `ring1`, `ring2`, `spectral` | `Sums.lean` |
| Pairs that no longer meet, and their cost | `Quad.U_first`, `Quad.U_second`, `Quad.cost` | `Pairs.lean` |
| Section 4, the stable case | `Quad.far` | `Main.lean` |

To trust the result, read the statements of the three theorems and these definitions. Lean checks the rest.

- `Quad` in `Basic.lean`: the incidence graph of a generalised quadrangle of order (q,q). `s` tells points from lines.
- `Design` in `General.lean`: the incidence graph of a symmetric design.
- Strongly regular graphs are Mathlib's own `SimpleGraph.IsSRGWith n k l mu`, with `l` for λ and `mu` for μ.
- `lost` in `Rigid.lean`: the number L of the paper.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
