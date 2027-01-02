# Lean proof of paper 51

This directory proves the theorems of [Steiner triple systems close to projective spaces](../near-projective.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1, the conjecture | `NearProjective.STS.conjecture` | `Conjecture.lean` |
| Theorem 1.2 | `NearProjective.partial_core` | `NearProjective.lean` |
| Theorem 1.2 with φ(e) = 1 and the bound of Lemma 4.1 | `NearProjective.few_bad` | `NearProjective.lean` |
| Theorem 1.3 | `NearProjective.near_power_of_two` | `NearProjective.lean` |
| Theorem 1.4, lines of any size | `NearProjective.LS.veblen_young` | `VeblenYoung.lean` |
| Corollary 1.5 | `NearProjective.LS.many_failures` | `VeblenYoung.lean` |

To trust Theorem 1.1, read the definitions `STS`, `IsFano`, `indep`, `fanoTriples`, `rhoP`, `Respected`, `badPairs` and `Dpc` and the statement of `conjecture`, all in `Conjecture.lean`. For Theorem 1.4, read `LS`, `ln` and `Tst` in `Space.lean`, `TF` in `Count.lean` and the statement of `veblen_young`. For the other two, read `IsSteinerLoop`, `T` and the statements. Lean checks the rest. The formula with Pasch configurations is not in Lean.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
