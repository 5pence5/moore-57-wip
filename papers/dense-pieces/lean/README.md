# Lean proof of paper 23

This directory proves Theorems 1.1 to 1.6 of [Small dense pieces in graphs near the Moore bound](../dense-pieces.pdf), with Theorem 1.3 from degree 16 on. That covers degree 57.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `order_bound` | `Crowding.lean` |
| Theorem 1.2, and at degree 57 | `dense_piece`, `dense_piece_57` | `Crowding.lean` |
| Theorem 1.3 for k ≥ 16, and at degree 57 | `five_graphs`, `five_graphs_57` | `FiveGraphs.lean` |
| Theorem 1.4 | `dense_sixteen` | `Sixteen.lean` |
| Theorem 1.5 | `HookedCycles.exists_small_core` | `HookedCycles.lean` |
| Theorem 1.6 for odd D, even D and D = 2 | `HookedCycles.bipartite_odd`, `HookedCycles.bipartite_even`, `HookedCycles.bipartite_two` | `BipartiteCores.lean` |
| First two rows of the table | `HookedCycles.girth_five`, `HookedCycles.girth_seven` | `HookedCycles.lean` |

To trust the result, read these statements and the definitions `HasDense`, `FiveGraphs.HasListed` with the edge lists `petersen` and `W₁` to `W₄`, and `HookedCycles.IsCore`. Lean checks the rest.

## Where the Lean proof differs from the paper

- Theorem 1.3 does not use the computer list. It follows the proof of Theorem 1.2 and keeps track of the further edges, which is why it needs k ≥ 16.
- Theorem 1.4 removes every pair of pentagons that share a vertex by one count, without separate cases for one, two or three shared vertices.
- Theorem 1.6 counts the closed walks that start on the larger side.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
