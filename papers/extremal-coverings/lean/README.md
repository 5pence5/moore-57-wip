# Lean proofs for paper 49

This directory proves the theorems of [Coverings with the smallest new eigenvalues](../extremal-coverings.pdf) on regular graphs, and parts of the others. It has three separate packages.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` in each package prints.

| Paper | Lean name | Package and file |
|---|---|---|
| Theorems 1.1 and 1.2 | `levels_of_graphs` | `regular`, `Floor.lean` |
| Theorem 1.3 for prime powers, Theorem 4.2 | `exists_level_three` | `regular`, `Final.lean` |
| Theorem 1.3 for every degree, Theorem 4.1 | `exists_levelThree` | `level-three`, `Main.lean` |
| Theorem 1.4 | `Cubic.six_complete`, `Cubic.six_exist` | `regular`, `Cubic/Six.lean` |
| Theorem 4.3 | `dvd_card`, `card_ge_of_odd`, `card_ge_of_even`, `smallest_three`, `smallest_four`, `smallest_five` | `level-three` |
| Theorem 4.5, closure under reflections | `gram_sq`, `reflection_closed` | `two-degrees`, `Roots.lean` |
| Theorem 6.1, after the trace formula | `floor`, `floor_odd` | `two-degrees`, `Floor.lean` |
| Theorem 6.2 (2), without the formula for the multiplicity | `odd_level_factor` | `two-degrees`, `Odd.lean` |

- `levels_of_graphs` is stated for two regular graphs of the same degree without short cycles, where the spectrum of the second is that of the first and a list of new eigenvalues. It gives the upper bound for the new eigenvalues as a hypothesis and concludes that they are roots of F_m. For actual coverings the limit on the level is also proved in `Cubic/Cover.lean` (`spectral_step`).
- `six_complete` and `six_exist` are about actual coverings. Read the definitions `IsCover` and `NewBound` in `Cubic/Cover.lean` and the graphs in `Cubic/Named.lean`. The names of the graphs are not part of the statement.
- Theorems 1.5 and 4.4, the classification in Theorem 4.5, and parts 1, 3 and 4 of Theorem 6.2 are not in Lean.

To check a package, install [elan](https://github.com/leanprover/elan) and run this from its directory. The first command downloads Mathlib, which needs about 8 GB of disk space. Two files of `regular` need several minutes and about 8 GB of memory.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
