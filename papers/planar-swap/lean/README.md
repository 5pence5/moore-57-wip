# Lean proofs for paper 5

This directory proves the formulas of [An explicit planar formula for swapping two vertices of a Moore graph](../planar-swap.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no `native_decide`. The theorems below depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name |
|---|---|
| Lemma 2.1, the crossing of adjacent strands | `crossing` |
| Theorem 3.1, the 27 patterns | `pentagon_formula` |
| Theorem 3.1, the value k − 1 in a Moore graph | `pent_moore` |
| Theorem 4.1, the swap from 20 patterns | `swap_formula` |

All of them are in `PlanarSwap/Swap.lean`. The values of the patterns are written out as sums over the vertices of the graph. In `swap_formula`, the three terms with A are written out, `small` is the sum of the other 13 short patterns, and `big₁` to `big₄` are W₁ to W₄. To trust the result, compare these definitions with the paper. Lean checks the rest.

That the patterns are planar is not formalised. `check_swap.py` tests it. The corollaries about homomorphism counts and quantum symmetry are not formalised either.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
