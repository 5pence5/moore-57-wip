# Lean proof of paper 36

This directory proves the theorems of [Distances, cuts and matchings](../antipodal.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom. `Check.lean` and `CheckMatchings.lean` print the axioms used, which are Lean's three standard ones. Only the two theorems on strongly regular graphs take an outside result as a hypothesis, the theorem of Zhang and Li ([arXiv 2612.07164](https://arxiv.org/abs/2612.07164)).

There are two libraries, `Covers` and `MatchingsDRG`, each with its own namespace.

| Paper | Lean name | File |
|---|---|---|
| Definitions | `IsDistanceRegular`, `IsAntipodalThree`, `Resolves` | `Covers/Main.lean` |
| Definition of an edge cut set | `IsEdgeCut` | `Covers/Cut.lean` |
| Theorem 1.1, telling vertices apart | `metric_dimension_lt` | `Covers/Main.lean` |
| Theorem 1.2, edge cut sets | `edge_cut_antipodal` | `Covers/MainCut.lean` |
| Theorem 1.3, strongly regular graphs, given the theorem of Zhang and Li (`ZhangLi`) | `srg_bound`, `srg_fails_iff` | `Covers/Srg.lean` |
| Theorem 1.4, matchings | `matching_extension` | `MatchingsDRG/Main.lean` |
| Theorem 1.5, cuts and deleted vertices | `cut_large`, `delete_few` | `MatchingsDRG/Main.lean` |
| Theorem 3.1, the test | `edge_cut` | `Covers/Cut.lean` |

Theorem 1.1 is proved in the form 3√v ln v + 1. Theorem 1.4 includes the bipartite graphs, for which the paper cites Cioabă, Koolen and Li. The definitions use the graph distance of Mathlib. `MatchingsDRG/Dist.lean` repeats them, so a file cannot import both libraries. To trust the results, read the definitions and the statements of the theorems. Lean checks the rest.

Not in Lean: the remark after Theorem 1.1's proof, and the counts of graphs in the section on strongly regular graphs.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
lake env lean CheckMatchings.lean
```
