# Lean proof of paper 29

This directory proves Theorem 1.1, Corollary 1.2 and Theorem 1.3 of [No symmetry of order two in a strongly regular graph on 400 vertices](../graph-400.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved
hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

All names are in the namespace `MuOneGraph`, except where another one is given. The proof for 400 vertices is in `Graph400/Involution.lean`.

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

Theorem 1.3 is in `Graph400/FixedPoints.lean` and `Graph400/General.lean`.

| Paper | Lean name |
|---|---|
| Theorem 1.3, no automorphism of order two | `no_order_two` |
| Theorem 1.3, odd order | `aut_odd` |
| Theorem 1.3, *n* is even and the graph is not vertex-transitive | `not_transitive` |
| Lemma 4.1, integer eigenvalues | `int_eigen` |
| Facts (a), (b), (c) | `gGrid_moved`, `gGrid_fixed`, `oF_eq` |
| Lemma 4.2 | `gline_full` |
| Lemma 4.3 | `Gen.not_adj`, `Gen.shape`; the second form is completed in `regular_case` |
| Lemma 4.4 | `Graph400.fixed_count`, `self_count` |
| Cases (i) and (ii) | `star_case`, `regular_case` |

The remaining files (`Graph`, `InvolutionMatrix`, `FreeCount`, `FreeInvolution`, `FixedCount`) come from the Lean proof of
[paper 17](../../order-two/lean/README.md) and lead to `fixed_count`. In the last step of cases (i) and (ii) Lean expands polynomials
where the paper has a shorter estimate.

The graphs are Mathlib's `G.IsSRGWith 400 21 2 1` and `G.IsSRGWith n k l 1`. To trust the results, read the statements of the six theorems named for Theorem 1.1, Corollary 1.2 and Theorem 1.3. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
