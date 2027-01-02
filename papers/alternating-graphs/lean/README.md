# Lean proofs for paper 16

This directory proves every hand-proved result of [Graphs that take turns at the Moore condition](../alternating-graphs.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no `native_decide`. Every theorem below depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `GenMoore/Axioms.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Proposition 2.1, the number of vertices | `iterate_delta_eq_iff` | `Count.lean` |
| Theorem 1.1(a) | `degree_of_period_two` | `Degree.lean` |
| Theorem 1.1(b) | `degree_of_period_three` | `Degree.lean` |
| The known solutions with k = 4 and k = 3 are proper solutions | `solution_17`, `solution_10` | `Degree.lean` |
| Theorem 1.2, the spectrum of each graph | `spectrum_even`, `spectrum_even_theta` | `Main.lean` |
| Theorem 1.2, triangles and common edges | `counts_even` | `Main.lean` |
| An edge is in a triangle exactly when the other graph lacks it | `in_triangle_iff` | `Main.lean` |
| Theorem 1.3, the same number of triangles at every vertex | `same_triangles` | `Same.lean` |
| Theorem 1.3 for vertex-transitive graphs | `transitive` | `Same.lean` |
| The descriptions of the degree 4 solution as a grid and inside PG(2,4) | `grid_pair`, `herm_plane`, `grid_in_plane`, `grid_deleted` | `Example.lean` |
| Seib's bound on absolute points | `PolarPlane.seib` | `Plane.lean` |
| Theorem 4.1, induced subgraphs of polarity graphs | `plane_bound` | `Plane.lean` |
| Proposition 5.1, lengths of orbits | `orbits_dvd` | `Transitive.lean` |
| Proposition 5.2, symmetries of prime order | `symmetry_odd`, `symmetry_two`, `odd_fixed` | `Cyclotomic.lean` |
| Lemma 6.1, number of far vertices and edges between them | `sum_far`, `far_edges_le` | `Even.lean` |
| Lemma 6.1 when Θ(M) = N | `far_independent`, `far_matched` | `Even.lean` |

`PolarPlane.of_projectivePlane` shows that Mathlib's projective planes with a polarity satisfy the description of a plane used in `Plane.lean`. Multiplicity means the dimension of the eigenspace over the reals. To trust the result, read the statements of the theorems. Lean checks the rest.

Two Lean proofs differ from the paper. For Proposition 2.1, Lean uses only the first two steps of the sequence: if it is not constant, the first two terms add up to 2. For Theorem 1.1, Lean avoids eigenvalues by splitting the space into the kernel and the range of f² + f − c, one of which has odd dimension.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean GenMoore/Axioms.lean
```

The computer searches in degrees 5 and 6 are not formalised.
