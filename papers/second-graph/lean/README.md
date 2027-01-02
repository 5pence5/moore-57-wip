# Lean proof of the results of paper 68

This directory proves the results of [Points, planes and a second Moore graph](../second-graph.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `SpaceSets` |
|---|---|---|
| Proposition 1.1 | `Exch.srg` | `Exchange.lean` |
| Theorem 1.2 | `space_unique` | `Polar.lean` |
| Theorem 1.3 | `Exch.not_iso`, `two_graphs` | `TwoGraphs.lean` |
| Theorem 1.4 | `space_of_383`, `two_graphs_383` | `Many.lean` |
| Proposition 6.1 | `General.exchange` | `General.lean` |

These are statements about a graph that may not exist. In Lean a projective set is not named by coordinates. `Space G C Ds` in `Main.lean` says that the independent set `C` of 400 vertices has 400 planes, 57 through each vertex and 8 through each two. By the last paragraph of the proof of Theorem 1.4, which is by hand, this is the same as being projective.
To trust the result, read the statements of the theorems and the definitions `Space` in `Main.lean`, `Exch` in `Exchange.lean` and `planes` in `Many.lean`. Lean checks the rest.

The proofs differ from the paper in places. They use no classification of polarities and no quoted theorem on generalised quadrangles.

The build uses the modules of papers 15 and 17 from their own directories, so keep the whole repository. To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
