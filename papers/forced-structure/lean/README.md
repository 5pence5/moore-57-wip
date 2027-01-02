# Lean proof of the main bounds of paper 44

This directory proves the main bounds of [How much of a structure determines the rest](../forced-structure.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `Forced` |
|---|---|---|
| Theorem 1.1 | `trace_bound` | `Trace.lean` |
| Corollary 1.2 | `same_blocks` | `Trace.lean` |
| Theorem 1.4 for m = 2 | `Ext.pasch` | `Space.lean` |
| Corollary 1.5, the bounds | `design_eq`, `plane_eq` | `Designs.lean` |
| Theorem 1.7 | `restore` | `Graphs.lean` |
| Theorem 1.8 | `quadrangle_eq` | `Quadrangle.lean` |
| Theorem 1.10 | `hexagon_eq` | `Hexagon.lean` |
| Proposition 1.11 | `net_bound` | `Designs.lean` |

For Theorem 1.4 with m ≥ 3 the axioms of a projective space are proved (`meet_trans` in `Extremal.lean`, and `Ext.trans`, `Ext.line_card`, `Ext.component_card` and `Ext.veblen` in `Space.lean`). The theorem of Veblen and Young, which then gives the space, is cited and not in Lean.
Propositions 1.3 and 1.9, Theorem 1.6 and the sharpness in Corollary 1.5 are not in Lean. The number m² − m + 1 is written `m * (m - 1) + 1`.

To trust the result, read the statements of the theorems and these definitions. Lean checks the rest.

- `Design` in `Designs.lean` and `Ext` in `Space.lean`: designs, and the extremal families of Theorem 1.4.
- `Reg`, `ins` and `out` in `Graphs.lean`: the graphs of Theorem 1.7, and the neighbours inside and outside S.
- `GQ` in `Quadrangle.lean` and `GH` in `Hexagon.lean`: generalised quadrangles and hexagons, given by their lines.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
