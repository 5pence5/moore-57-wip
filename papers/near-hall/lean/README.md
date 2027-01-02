# Lean proof of paper 73

This directory proves the theorems of [Steiner triple systems close to Hall systems](../near-hall.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name |
|---|---|
| Theorem 1.1 | `NearDist.repair` |
| Proposition 1.2 | `NearDist.fails_le` |
| Theorem 1.3 | `NearDist.steiner_repair` |
| N ≥ v²/30 if there is no Hall triple system on v points | `NearDist.many_fail` |

Everything is in `NearDist.lean`. Two facts are quoted in the paper and are not in Lean: Hall triple systems have 3^m points, and no left distributive Latin square has order 2 modulo 4. The step from triples to triangles in Corollary 1.4 is by hand.

To trust the theorems, read their statements and the definitions `Latin`, `fails` (the triples that break the law), `differ` (the changed cells), `Steiner` and `Hall`. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
