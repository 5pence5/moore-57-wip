# Lean proofs for paper 4

This directory proves Theorem 1 of [Rank bounds in characteristics three and five for the missing Moore graph](../rank-bounds.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it. There is no `sorry`, no added axiom and no unproved
hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

Every main statement starts from a 57-regular graph on 57² + 1 vertices of girth at least 5. In Lean, q₃ and q₅ are written
`1730 - rank`.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1 (1), r₃ is odd | `q3_odd` | `Girth.lean` |
| Theorem 1 (1), q₃ ≤ 1299 | `q3_le` | `Girth.lean` |
| Theorem 1 (2), r₅ is odd | `q5_odd` | `Girth.lean` |
| Theorem 1 (2), q₅ ≤ 1289 | `q5_le` | `Girth.lean` |
| Theorem 1 (3), q₃ + q₅ ≤ 2318 | `q3_add_q5_le` | `Joint/Main.lean` |
| Theorem 1 (3), min(q₃, q₅) ≤ 1131 | `min_q3_q5_le` | `Joint/Main.lean` |
| Lemma 3, in a form with sums of ranks along rows | `Good.bound` | `BlockRank.lean` |
| Section 3, r₃ ≥ 430 | `rank_ge` | `Bound.lean` |
| Section 4, r₅ ≥ 440 | `Five.rank_ge` | `Five/Main.lean` |
| Section 5, formula for the determinant, and Theorem 5 | `lattice` | `Sign/Odd.lean` |
| Lemma 4 | `det_eight` | `Sign/Det8.lean` |
| Section 6, the count of closed walks | `e2_even` | `Sign/Count.lean` |
| Section 8, removing a vertex | `det_remove`, `log_det_le` | `Joint/Chain.lean` |
| Section 8, a set with many edges | `cauchy_binet`, `pick` | `Joint/Pick.lean` |
| Section 8, the 57 inequalities and the lower bound | `phi_table`, `det_large` | `Joint/Limit.lean` |

To trust the result, read the six statements in `Girth.lean` and `Joint/Main.lean`. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

## Not covered

Theorem 2, which uses a computer calculation, is not formalised. Nor are the identification of q₃ and q₅ as dimensions of
quotients, and the consequence for the critical group.

## Where the Lean proof differs from the paper

- In Section 3 Lean uses slightly different counts, which also exclude d = 428.
- In Section 5 it finds the powers of three and five from a lemma on integer matrices.
- In Section 8 it takes one set with at least the average number of edges, instead of an expectation.
