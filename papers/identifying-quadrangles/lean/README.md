# Lean proof of the main steps of paper 25

This directory proves the general theorems of [Small identifying sets in generalised quadrangles](../identifying-quadrangles.pdf). They are about abstract quadrangles. **That W(q), T₂\*(O) and H(4,q²) have the properties used is not proved in Lean.** This includes Lemma 3.4.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 2.1 (a) | `six` | `Main.lean` |
| Theorem 2.1 (b) | `seven` | `Main.lean` |
| Lemma 3.1 | `Exactly.ncard` | `Ident.lean` |
| Proposition 3.2 | `identifying_twice` | `Ident.lean` |
| Proposition 3.3 | `identifying_repaired` | `Ident.lean` |
| Theorem 4.1 | `six_lines` | `SixLines.lean` |

To trust the result, read these statements and the definitions `GQ`, `Order`, `Resolving`, `Regular`, `Antiregular`, `Identifying`, `Exactly`, `pointGraph`, `IsIdentifying` and `span`. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
