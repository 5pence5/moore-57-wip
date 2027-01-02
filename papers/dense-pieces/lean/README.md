# Lean proof of paper 23

This directory proves the eight theorems of Section 1 (1.1 to 1.6, 1.8 and 1.9) of [Small dense pieces in graphs near the Moore bound](../dense-pieces.pdf). Corollary 1.7 is proved only in the paper.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `order_bound` | `Crowding.lean` |
| Theorem 1.2, and at degree 57 | `dense_piece`, `dense_piece_57` | `Crowding.lean` |
| Theorem 1.3, and at degree 57 | `five_graphs`, `five_graphs_57` | `FiveGraphs.lean` |
| Theorem 1.4 | `edge_three` | `OddCount.lean` |
| Theorem 3.1, for the completions at one edge | `edge_count` | `OddCount.lean` |
| Proposition 3.2, for regular graphs | `petersen_overlap` | `OddCount.lean` |
| Proposition 3.3, for regular graphs | `petersen_U_overlap`, `petersen_U₁_overlap`, `petersen_U₂_overlap`, `U_overlap` | `Overlap.lean` |
| The Petersen graph or `U`, at every edge and in the whole graph, also at degree 57 | `edge_petersen_or_U`, `petersen_or_U`, `petersen_or_U_57` | `OddRow.lean` |
| Theorem 1.5 | `dense_sixteen` | `Sixteen.lean` |
| Theorem 1.6, and with real constants | `UniversalCores.thirty`, `UniversalCores.thirty'` | `UniversalCores.lean` |
| Theorem 1.8 | `HookedCycles.exists_small_core` | `HookedCycles.lean` |
| Theorem 1.9 for odd D, even D and D = 2 | `HookedCycles.bipartite_odd`, `HookedCycles.bipartite_even`, `HookedCycles.bipartite_two` | `BipartiteCores.lean` |
| First two rows of the table | `HookedCycles.girth_five`, `HookedCycles.girth_seven` | `HookedCycles.lean` |

To trust the result, read these statements and the definitions `HasDense`, `FiveGraphs.HasListed` with the edge lists `petersen` and `W₁` to `W₄`, `OddRow.U` with `OddRow.edges`, `OddRow.U₁` and `OddRow.U₂` (one and two further edges), `OddCount.SharePentagon`, `OddCount.comps`, `closed`, `pairs` and `openPairs`, and `HookedCycles.IsCore`. Lean checks the rest.

## Where the Lean proof differs from the paper

- Theorem 1.3 does not use the computer list. It follows the proof of Theorem 1.2 and keeps track of the further edges.
- Theorem 1.5 removes every pair of pentagons that share a vertex by one count, without separate cases for one, two or three shared vertices.
- Theorem 1.9 counts the closed walks that start on the larger side.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
