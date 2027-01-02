# Lean proof of paper 11

This directory proves the main results of [Planar graphs recognise the Desarguesian planes](../planar-planes.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.2, the count for the chamfered cube | `homs_cube_add`, `cube_add_failures` | `Recognise.lean`, `Desargues.lean` |
| No failures means Desargues' theorem | `failures_eq_zero` | `Desargues.lean` |
| Theorem 1.3, five graphs are enough | `recognise_five`, `five_counts` | `Five.lean` |
| Theorem 1.4, one graph for each order | `recognise_one`, `single_count` | `Five.lean` |
| The path and the triangle follow from the five graphs | `path_eq`, `no_triangle`, `no_friends`, `SameFive.sameCounts` | `Five.lean` |
| The same recognition from seven graphs, used for five | `recognise`, `recognise_desarguesian`, `recognise_field` | `Recognise.lean` |
| Lemma 2.1, the three reductions | `count_l1`, `count_l2`, `count_c4` | `Count.lean` |
| Lemma 3.1, five conditions are enough | `nondegenerate` | `Desargues.lean` |
| Proposition 3.2, the blind graphs | `Data.tree_ok`, `exchange` | `Verify.lean`, `Exchange.lean` |
| The sums in the proof of Theorem 1.3 | `PlaneLike`, `PlaneLike.transfer` | `Small.lean` |
| Theorem 1.3, last sentence: isomorphic to the graph of PG(2,q) | `five_counts`, from `seven_counts` | `Five.lean`, `Classical.lean` |
| A finite Desarguesian plane is the plane over a finite field | `exists_iso`, `exists_field` | `Classical.lean`, using `Affine.lean` and `Maps.lean` |
| Desargues' theorem holds in the plane over any field | `desarguesian_field` | `Field.lean` |
| Theorem 1.6, first statement: a count that is not a polynomial, even for primes q only | `not_polynomial` | `NotPoly.lean` |
| The graph in Theorem 1.6 counts Möbius–Kantor configurations, up to a polynomial | `mob_count` | `NotPoly.lean` |
| A Möbius–Kantor configuration over a field gives a root of t² + t + 1 | `root_of_mk` | `NotPoly.lean` |
| A plane and its dual have equally many failures | `failures_dual` | `Desargues.lean` |

`code/make_tree.py` writes the list of 4,426 graphs in `Data.lean` and the files `Verify.lean` and `Verify0.lean` to `Verify3.lean`. With the argument `moebius` it writes the 5,597 graphs for Theorem 1.6 in `DataM.lean` and the files `VerifyM.lean` and `VerifyM0.lean` to `VerifyM3.lean`. Lean checks both lists, so the program need not be trusted.

Not in Lean: the theorem of Mančinska and
Roberson on quantum isomorphism; Theorem 1.5 on affine planes; the exact formula in Theorem 1.6 and the list of four graphs in Table 2; the planarity of the test graphs; and the counts for planes of order 9 and 16. The theorem of Section 6, on all projective planes, has its Lean proof with [paper 45](../../planes-and-spaces/lean/).

To trust the result, read the statements of the theorems and the definitions of `Perspective`, `failures`, `inc`, `cubeG`, `homs`, `SameFive`, `oneG`, `patG` and `mobP`.
Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space. The build of these files takes a few minutes.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
