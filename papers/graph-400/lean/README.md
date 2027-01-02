# Lean proof of paper 29

This directory proves Theorem 1.1 and Corollary 1.2 of [No symmetry of order two in a strongly regular graph on 400 vertices](../graph-400.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved
hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

All names are in the namespace `MuOneGraph`, in `Graph400/Involution.lean`.

| Paper | Lean name |
|---|---|
| Theorem 1.1 | `no_involution` |
| Corollary 1.2, odd order | `aut_card_odd` |
| Corollary 1.2, not vertex-transitive | `not_vertex_transitive` |
| Lemma 2.1, the grid | `sum_grid`, `grid_card` |
| Lemma 3.1 | `grid_moved`, `grid_fixed`, `line_full` |
| Lemma 3.2 | `dF_eq`, `fix_sq`, `regular_or_star` |
| Lemma 3.3 | `not_adj` |
| Lemma 3.4, the count of moved vertices | `moved_count` |
| The last step, with signs | `eight_dvd` |

The graph is Mathlib's `G.IsSRGWith 400 21 2 1`. To trust the result, read the statements of the first three theorems. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
