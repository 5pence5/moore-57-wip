# Lean proof of paper 24

This directory proves Theorems 1.1 and 1.5 of [When close graphs, designs and quadrangles are the same](../close-families.pdf), and Theorem 1.2(2) for even q. That W(q) has only regular pairs for even q is a classical fact. It is quoted in the paper and not proved here. The hexagon theorem (Theorem 1.4) is not in Lean.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `close_quadrangles` | `Rigid.lean` |
| Theorem 1.2 (2), for a quadrangle whose pairs of points and of lines are all regular | `sharp_quadrangles` | `Sharp.lean` |
| Theorem 1.5 (1), strongly regular graphs | `close_srg` | `General.lean` |
| Theorem 1.5 (2), symmetric designs | `close_designs` | `General.lean` |
| Section 2, one exchange | `exchange` | `Rigid.lean` |
| Lemma 3.1 | `Few.flow` | `Few.lean` |
| The two counts of common neighbours | `Few.first`, `Few.second` | `Few.lean` |
| Section 3, the stable case | `Few.far` | `General.lean` |
| Lemma 4.1 | `Quad.flow` | `Flow.lean` |
| The two sums of Φ and the eigenvalue bound | `ring1`, `ring2`, `spectral` | `Sums.lean` |
| Pairs that no longer meet, and their cost | `Quad.U_first`, `Quad.U_second`, `cost3` | `Pairs.lean`, `Cost2.lean` |
| Section 4, the stable case | `Quad.far` | `Main.lean` |
| Section 6, mixing | `mix1`, `mix2` | `Mix.lean` |
| Section 6.1, many heavy vertices | `cost2` and the average over heavy vertices | `HeavyParts.lean` to `Heavy.lean` |
| Section 6.2, the exact count | `total`, `miss_le` | `Count.lean`, `Count2.lean` |
| Section 6.3, few heavy vertices are impossible | `regular_not_few` | `Classical.lean`, `NotFew.lean` |

To trust the result, read the statements of the four theorems and these definitions. Lean checks the rest.

- `Quad` in `Basic.lean`: the incidence graph of a generalised quadrangle of order (q,q). `s` tells points from lines.
- `Design` in `General.lean`: the incidence graph of a symmetric design.
- Strongly regular graphs are Mathlib's own `SimpleGraph.IsSRGWith n k l mu`, with `l` for λ and `mu` for μ.
- `Regular` in `Regular.lean`: all pairs of points and all pairs of lines are regular.
- `lost` in `Rigid.lean`: the number L of the paper.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
