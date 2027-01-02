# Lean proofs for paper 9

This directory proves the five theorems about degree 57 in [Cycles in a Moore graph of degree 57, before and after deleting vertices](../cycle-lengths.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, much of it by the agent Astra, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom. Every theorem below depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Result | Lean name | File |
|---|---|---|
| A cycle of length n exists exactly when n is from 5 to 3250 | `spectrum` | `Cycles.lean` |
| The same, as a list of distinct vertices | `allPolygons` | `Cycles.lean` |
| A Hamilton cycle after any one vertex is deleted | `vertexDeleted` | `ShortHamilton.lean` |
| A Hamilton cycle after both ends of an edge are deleted | `edgeDeleted` | `HamiltonAfterDeletion.lean` |
| A Hamilton cycle after a vertex and all its neighbours are deleted | `ballDeleted` | `HamiltonAfterDeletion.lean` |
| A Hamilton cycle after any 26 vertices are deleted | `deleteVertices` | `Deletions.lean` |
| A Hamilton cycle after any 55 edges are deleted | `deleteEdges` | `Deletions.lean` |
| 56 deleted edges at one vertex leave no Hamilton cycle, so 55 is best possible | `no_hamilton_delete_star` | `EdgeDeletion.lean` |
| At least 57!/2 Hamilton cycles, counted as sets of undirected edges | `halfFactorial` | `Deletions.lean` |
| After e ≤ 28 deleted edges at least (57!/2)·(56−e)(55−e)/(56·55) Hamilton cycles remain | `countFewEdges` | `Deletions.lean` |
| After e deleted edges, 1 ≤ e ≤ 55, at least 54!·(57−e)(56−e)/2 remain | `countEdges` | `Deletions.lean` |
| After s ≤ 26 deleted vertices at least (55−s)!/18 remain | `countVertices` | `Deletions.lean` |
| After s ≤ 18 deleted vertices at least 2·(55−s)!/5 remain | `countFewVertices` | `Deletions.lean` |
| In a random order of at least 28 branches, a walk ends next to a given leaf with probability at most 0.0471 | `cap28` | `FewReturns.lean` |
| At least a fraction (56−b)(55−b)/(56·55) of the orders of 57 objects keep b ≤ 54 given pairs apart | `many_avoid` | `OrderCount.lean` |
| An earlier, smaller count: at least 17 · 56!/1000 | `manyHamilton` | `ShortHamilton.lean` |

**Not formalised:** the section on other strongly regular graphs.

The proof for 26 vertices follows the paper. `RootChoice.lean` chooses the root. `StrandPlan.lean` and `ThreeLeaves.lean` pass one branch with deleted vertices, and `Detour.lean` passes them all. `FewReturns.lean` bounds the returns, using `TwoWalks.lean` and `Spread.lean`. `Circuit.lean` and `VertexDeletion.lean` close the paths up through the other branches. The results on edges and on the number of cycles also follow it: `Ring.lean` shows that every cyclic order of the 57 branches gives a Hamilton cycle, and `OrderAvoid.lean` chooses the order. `EdgeCount.lean` and `VertexCount.lean` count the Hamilton cycles that remain after deletions.

The structure `Moore` in `ShortDegrees.lean` describes the graph: 3250 vertices, 57 neighbours each, no triangles and no 4-cycles. Nobody knows whether such a graph exists. All the theorems assume one is given.

To check the proofs, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
