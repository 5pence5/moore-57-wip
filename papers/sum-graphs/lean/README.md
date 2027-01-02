# Lean proof of paper 50

This directory proves the two main theorems of [Graphs forced in large sum graphs](../sum-graphs.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| The sum graph | `SumGraphs.sumGraph` | `Basic.lean` |
| Theorem 1.2, odd graphs | `SumGraphs.odd_graphs` | `Odd.lean` |
| The condition of Theorem 1.1 for one g | `SumGraphs.Fits` | `Exact.lean` |
| Lemma 3.1 | `SumGraphs.fitsInt_of_fits` | `Exact.lean` |
| Theorem 1.1 | `SumGraphs.forced_iff` | `Exact.lean` |

`SumGraphs.forced` also counts copies of any graph with suitable integer vectors. The corollary on polarity graphs and the examples in Section 4 are not in Lean.

To trust the result, read the definitions `sumGraph`, `Fits`, `ForcedFrom` and `oddGraph` and the statements of the theorems. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
