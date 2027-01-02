# Lean proofs for paper 16

This directory proves the results of [Graphs that take turns at the Moore condition](../alternating-graphs.pdf) that are listed below. Two things are not here. One is the last part of Theorem 1.4, which uses the classification of finite simple groups (Lemma 5.4 and the proof after it). The other is the computer search of Theorem 1.5.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no `native_decide`. Every theorem below depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `GenMoore/Axioms.lean` and `LargeDiameter/Axioms.lean` print.

| Paper | Lean name | File |
|---|---|---|
| Proposition 2.1, the number of vertices | `iterate_delta_eq_iff` | `Count.lean` |
| Theorem 1.1(a) | `degree_of_period_two` | `Degree.lean` |
| Theorem 1.1(b) | `degree_of_period_three` | `Degree.lean` |
| The known solutions with k = 4 and k = 3 are proper solutions | `solution_17`, `solution_10` | `Degree.lean` |
| Theorem 1.2, the spectrum of each graph | `spectrum_even`, `spectrum_even_theta` | `Main.lean` |
| Theorem 1.2, triangles and common edges | `counts_even` | `Main.lean` |
| An edge is in a triangle exactly when the other graph lacks it | `in_triangle_iff` | `Main.lean` |
| Theorem 1.3, a whole average number of triangles | `average_triangles` | `Same.lean` |
| Theorem 1.3, the same number of triangles at every vertex | `same_triangles` | `Same.lean` |
| Section 5, the bound for an average with denominator r | `average_bound` | `Same.lean` |
| Theorem 1.3 for vertex-transitive graphs | `transitive` | `Same.lean` |
| Proposition 5.2, solvable groups in degree 993 | `no_solvable` | `Solvable993.lean` |
| Proposition 5.2, Cayley graphs, with the Feit–Thompson theorem as a hypothesis | `no_cayley` | `Cayley993.lean` |
| Lemma 5.1, the multiplicity rule | `free_mult` | `Free.lean` |
| No symmetry of degree 993 has all its cycles of length 37 · 41 | `no_free` | `NoFree.lean` |
| Normal subgroups act faithfully on their orbits | `faithful_orbit` | `Solvable993.lean` |
| Lemma 5.3, the fixed vertices of a stabiliser form a smaller solution | `fixed_pair`, `fixed_isBlock` | `Block.lean` |
| Lemma 5.3 in degree 993 | `fixed_dvd` | `Block.lean` |
| The descriptions of the degree 4 solution as a grid and inside PG(2,4) | `grid_pair`, `herm_plane`, `grid_in_plane`, `grid_deleted` | `Example.lean` |
| Seib's bound on absolute points | `PolarPlane.seib` | `Plane.lean` |
| Theorem 4.1, induced subgraphs of polarity graphs | `plane_bound` | `Plane.lean` |
| Proposition 5.5, lengths of orbits | `orbits_dvd` | `Transitive.lean` |
| Proposition 5.6, symmetries of prime order | `symmetry_odd`, `symmetry_two`, `odd_fixed` | `Cyclotomic.lean` |
| Lemma 6.1, number of far vertices and edges between them | `sum_far`, `far_edges_le` | `Even.lean` |
| Lemma 6.1 when Θ(M) = N | `far_independent`, `far_matched` | `Even.lean` |

Section 7, on larger diameters, is in the folder `LargeDiameter`. Its theorems are in the namespace `LargeDiameter`.

| Paper | Lean name | File |
|---|---|---|
| Theorem 7.1, all graphs are equal from some point on, and the last is a tree or a cycle | `taking_turns` | `TakingTurns.lean` |
| Theorem 7.1, a repeating sequence is constant | `cycle_constant` | `TakingTurns.lean` |
| Theorem 7.1, no graph has all degrees at least 3 | `no_taking_turns` | `TakingTurns.lean` |
| Remark 7.2, a repeating sequence without triangles at diameter two | `cycle_constant` | `TakingTurns.lean` |
| The theorem of Bannai and Ito and of Damerell | `moore_diameter_le_two` | `Graph.lean` |

`Turn d M N` is the rule (4) for two consecutive graphs, and `nw M i u v` counts the walks of length `i` from `u` to `v` that never turn back. In `cycle_constant`, `Ok d M` means that d is at least 3, or that d = 2 and M has no triangles. The count of far vertices in Remark 7.2 is not in Lean.

`PolarPlane.of_projectivePlane` shows that Mathlib's projective planes with a polarity satisfy the description of a plane used in `Plane.lean`. Multiplicity means the dimension of the eigenspace over the reals. To trust the result, read the statements of the theorems. Lean checks the rest.

Two Lean proofs differ from the paper. For Proposition 2.1, Lean uses only the first two steps of the sequence: if it is not constant, the first two terms add up to 2. For Theorem 1.1, Lean avoids eigenvalues by splitting the space into the kernel and the range of f² + f − c, one of which has odd dimension.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean GenMoore/Axioms.lean
lake env lean LargeDiameter/Axioms.lean
```

The computer searches in degrees 5 and 6 and the list of degrees for small denominators are not formalised. Mathlib does not have the Feit–Thompson theorem, so `no_cayley` has its statement (`FeitThompson`) as a hypothesis. `no_solvable` does not need it.
