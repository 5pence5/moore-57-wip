# Lean proof of paper 62

This directory proves the theorems of [Almost projective planes](../almost-planes.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `General.plane_or_many` | `General/Both.lean` |
| Theorem 1.2 | `General.exchange`, `General.exists_cross` | `General/Sharp.lean` |
| Theorem 1.3 | `General.plane_or_both` | `General/Distinct.lean` |
| Theorem 1.4 | `General.design_repair` | `General/Apply.lean` |
| Theorem 1.5 | `General.repair_lines`, and `General.restore` for the uniqueness | `General/Complete.lean` |
| Theorem 1.6 | `General.srg_repair` | `General/Apply.lean` |
| Theorem 1.7 | `General.none_or_many`, `General.none_or_many'` | `General/Srg.lean` |
| Theorem 1.8 | `General.design_or_many` | `General/Design.lean` |
| Theorem 5.1 | `General.repair` | `General/Repair.lean` |

To trust the results, read the statements and these definitions: `Reg` (a structure of order n), `WP` and `WL` (the wrong points and lines) in `General/Plane.lean`, `IsPlane` and `swap` in `General/Sharp.lean`, `Wr` (the wrong vertices) in `General/Srg.lean`, `Fam` in `General/Complete.lean`, and `DReg`, `DP` and `DL` in `General/Design.lean`. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
