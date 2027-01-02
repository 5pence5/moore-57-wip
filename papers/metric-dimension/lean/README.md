# Lean proof of paper 36

This directory proves all the theorems of [Telling vertices apart by distance](../metric-dimension.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

All names are in the namespace `Covers`, except those of Section 5 and Theorem 1.4.

| Paper | Lean name | File |
|---|---|---|
| Definitions of distance-regular and resolving | `IsDistanceRegular`, `Resolves` | `Main.lean` |
| Definition of primitive | `IsPrimitive` | `Babai.lean` |
| Theorem 1.1 | `metric_dimension_diameter` | `Growth.lean` |
| Theorem 1.2 | `metric_dimension_cube_root` | `Four.lean` |
| Theorem 1.3 | `lower` | `Babai.lean` |
| Theorem 1.4 | `Half.metric_dimension_three` | `HalfH.lean` |
| Babai's bound, inequality (2) | `babai` | `Babai.lean` |
| The inequality k₂² ≤ 216 L³ for diameter four | `second_class` | `Four.lean` |
| Theorem 5.2 | `Three.family`, `Three.power`, `Three.no_cube_root` | `Three.lean` |
| Proposition 5.4 | `Lines.exists_line`, `Lines.line_unique` | `Lines.lean` |
| Theorem 5.3 | `Lines.no_graph` | `Exclude.lean` |
| Proposition 5.5 | `Half.beats_root` | `HalfG.lean` |
| Inequality (9), k ≤ 2⁶⁰ X²⁵ | `Half.degree_le` | `HalfG.lean` |

The definitions use the graph distance of Mathlib. To trust the result, read them and the statements of the theorems. Lean checks the rest. `Scheme.lean` shows that the numbers of vertices at given distances from two vertices depend only on the distance between the two. `Basic.lean`, `Hit.lean` and `Main.lean` are shared with [paper 37](../../antipodal/lean/README.md).

Not in Lean: the remark on Johnson graphs, Proposition 5.6 and the tables in Section 5. `HalfA.lean` to `HalfD.lean` hold the five cases of Section 5.2. `HalfC.lean` takes about three minutes to check.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
