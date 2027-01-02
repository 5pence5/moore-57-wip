# Lean proofs for paper 9

This directory proves the main theorem of [Cycles in a Moore graph of degree 57, before and after deleting vertices](../cycle-lengths.pdf) and some of its other results.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, most of it by the agent Astra, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom. Every theorem below depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Result | Lean name | File |
|---|---|---|
| A cycle of length n exists exactly when n is from 5 to 3250 | `spectrum` | `Cycles.lean` |
| The same, as a list of distinct vertices | `allPolygons` | `Cycles.lean` |
| A Hamilton cycle after any one vertex is deleted | `vertexDeleted` | `ShortHamilton.lean` |
| A Hamilton cycle after both ends of an edge are deleted | `edgeDeleted` | `HamiltonAfterDeletion.lean` |
| A Hamilton cycle after a vertex and all its neighbours are deleted | `ballDeleted` | `HamiltonAfterDeletion.lean` |
| At least 17 · 56!/1000 Hamilton cycles | `manyHamilton` | `ShortHamilton.lean` |

**Not formalised:** deleting any 18 vertices, deleting any 20 edges, the larger count 56!/3, and the section on other strongly regular graphs.

The structure `Moore` in `ShortDegrees.lean` describes the graph: 3250 vertices, 57 neighbours each, no triangles and no 4-cycles. Nobody knows whether such a graph exists. All the theorems assume one is given.

To check the proofs, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
