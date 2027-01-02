# Lean proof of paper 59

This directory proves Theorems 1.1 and 1.2 of [A gap in Desargues' theorem for finite planes](../desargues-gap.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `DesarguesGap.desargues_gap` | `DesarguesGap.lean` |
| Theorem 1.2 | `DesarguesGap.desargues_threshold`, `DesarguesGap.threshold_large` | `Threshold.lean` |
| Few failures make the plane a plane over a field | `DesarguesGap.plane_over_field` | `Threshold.lean` |
| Lemma 2.1 | `DesarguesGap.gap`, `DesarguesGap.gap_one` | `Gap.lean`, `Plane.lean` |
| Lemma 2.2 | `DesarguesGap.exists_homology`, `DesarguesGap.Hm.not_fail` | `Homology.lean` |
| Lemma 3.1 | `DesarguesGap.card_fail_of_not_Tr` | `DesarguesGap.lean` |
| Lemma 3.2 | `DesarguesGap.closed_all`, with `Tr.points` and `Tr.lines` | `DesarguesGap.lean` |

The proof of Theorem 1.2 follows Section 5 of the paper, with explicit constants and some changes in detail.

| Part of Section 5 | Files |
|---|---|
| 5.1, translations and addition | `Prism.lean`, `PrismCount.lean`, `Group.lean` |
| 5.1, from a partial addition to a group (the same files as in [paper 51](../../near-projective/lean/README.md)) | `NearProjective.lean`, `NearGroup99.lean`, `PartialGroup.lean`, `Hom99.lean` |
| 5.1, subgroups and the field | `Sub.lean`, `FieldK.lean`, `Scale.lean`, `Vect.lean`, `Vect2.lean` |
| 5.1, matching with the plane over the field | `Geo.lean`, `Lines.lean`, `Field3.lean`, `Embed.lean` |
| 5.2 | `Pln.lean`, `Match.lean`, `Full.lean`, `Close.lean`, `Trim.lean` |
| 5.3 (`DesarguesGap.interp`, `DesarguesGap.rigid`) | `Interp.lean`, `Frame.lean`, `Rigid.lean` |
| All steps together | `NearIso.lean`, `Closed.lean`, `Threshold.lean` |

To trust the theorems, read their statements and the definitions `jn` (the line through two points), `mt` (the common point of two lines), `Val`, `Off`, `img` (the point X′) and `Fail`, all in `Plane.lean`. For `plane_over_field` read also `PK` (points or lines of the plane over `K`) and `IK` (incidence). Lean checks the rest. The planes are Mathlib's `Configuration.ProjectivePlane`.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
