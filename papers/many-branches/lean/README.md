# Lean proof of paper 21

This directory proves the theorem of [Partial Moore graphs with many branches](../many-branches.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. The theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

```lean
theorem power_branches (a e t : ℕ) (ha : 2 ≤ a) (he : 16 ≤ e) (ht : t ≤ 2 ^ a) :
    HasBranches t ((2 ^ a) ^ e + 1)
```

| Paper | Lean name (namespace `Power`) | File |
|---|---|---|
| Definition 1.1 | `OnePath`, `IsPartial`, `HasBranches` | `Graph.lean` |
| Theorem 1.2 | `power_branches` | `Graph.lean` |
| Lemma 2.1 | `build` | `Graph.lean` |
| Lemma 3.1 (shears) | `Shears.bij`, `shear_one`, `Shears.total` | `Shear.lean` |
| Lemma 3.2 (the switch) | `Sw.Good.sum` | `Switch.lean` |
| The transfer, equation (1) | `transfer_sum`, `effect` | `Transfer.lean` |
| Lemma 4.1 | `co_eq`, `co_zero` | `Select.lean` |
| The chains | `chain`, `array` | `Window.lean` |
| Lemma 5.1 | `tok_pins`, `tok_z_pins` | `Tokens.lean` |
| The random choice | `exists_avoid`, `stageA`, `stageB` | `Select.lean`, `Tokens.lean` |

`HasBranches` is the same definition as in the Lean proof of [paper 12](../../three-branches/lean/README.md). To trust the result, read the statement of `power_branches` and the definitions in the first row. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
