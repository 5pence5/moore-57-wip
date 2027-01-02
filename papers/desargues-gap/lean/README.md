# Lean proof of paper 59

This directory proves the main theorem of [A gap in Desargues' theorem for finite planes](../desargues-gap.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `DesarguesGap.desargues_gap` | `DesarguesGap.lean` |
| Lemma 2.1 | `DesarguesGap.gap`, `DesarguesGap.gap_one` | `Gap.lean`, `Plane.lean` |
| Lemma 2.2 | `DesarguesGap.exists_homology`, `DesarguesGap.Hm.not_fail` | `Homology.lean` |
| Lemma 3.1 | `DesarguesGap.card_fail_of_not_Tr` | `DesarguesGap.lean` |
| Lemma 3.2 | `DesarguesGap.closed_all`, with `Tr.points` and `Tr.lines` | `DesarguesGap.lean` |

To trust the theorem, read its statement and the definitions `jn` (the line through two points), `mt` (the common point of two lines), `Val`, `Off`, `img` (the point X′) and `Fail`, all in `Plane.lean`. Lean checks the rest. The planes are Mathlib's `Configuration.ProjectivePlane`.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
