# Lean proof of paper 11

This directory proves the main results of [Planar graphs recognise the Desarguesian planes](../planar-planes.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.2, the count for the chamfered cube | `homs_cube_add`, `cube_add_failures` | `Recognise.lean`, `Desargues.lean` |
| No failures means Desargues' theorem | `failures_eq_zero` | `Desargues.lean` |
| Theorem 1.3, seven graphs are enough | `recognise`, `recognise_desarguesian`, `recognise_field` | `Recognise.lean` |
| Lemma 2.1, the three reductions | `count_l1`, `count_l2`, `count_c4` | `Count.lean` |
| Lemma 3.1, five conditions are enough | `nondegenerate` | `Desargues.lean` |
| Proposition 3.2, the blind graphs | `Data.tree_ok`, `exchange` | `Verify.lean`, `Exchange.lean` |
| The four sums in the proof of Theorem 1.3 | `PlaneLike`, `PlaneLike.transfer` | `Small.lean` |
| Theorem 1.3, last sentence: isomorphic to the graph of PG(2,q) | `seven_counts` | `Classical.lean` |
| A finite Desarguesian plane is the plane over a finite field | `exists_iso`, `exists_field` | `Classical.lean`, using `Affine.lean` and `Maps.lean` |
| Desargues' theorem holds in the plane over any field | `desarguesian_field` | `Field.lean` |
| A plane and its dual have equally many failures | `failures_dual` | `Desargues.lean` |

`code/make_tree.py` writes the list of 4,426 graphs in `Data.lean` and the `Verify` files. Lean checks the list, so the program need not be trusted.

Not in Lean: the theorem of Mančinska and
Roberson on quantum isomorphism; the planarity of the seven graphs; and the counts for planes of order 9 and 16. The conjectures in the paper are open.

To trust the result, read the statements of the theorems and the definitions of `Perspective`, `failures`, `inc`, `cubeG`, `homs` and `SameCounts`.
Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space. The build of these files takes a few minutes.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
