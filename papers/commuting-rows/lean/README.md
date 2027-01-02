# Lean proof of paper 53

This directory proves the two theorems of [Latin squares in which almost all rows commute](../commuting-rows.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `NearGroup.least_all` | `LatinPrimeExample.lean` |
| Theorem 1.2, the criterion | `NearGroup.commute_all` | `NearGroup.lean` |
| Lemma 4.1, three rows at a prime order | `NearGroup.three_pair` | `LatinLower.lean` |
| Section 5, one or two rows are enough | `NearGroup.prime_lower`, `NearGroup.semi_lower` | `LatinSmall.lean` |

To trust Theorem 1.1, read the definitions `Sharp`, `np` and `leastPairs` and the statement of `least_all`. `Sharp` says that no two permutations in a set agree at any point, and `np` counts ordered pairs that do not commute, so it is twice the number in the paper. Lean checks the rest. It is not in Lean that the rows all commute only for the table of an abelian group, or that they always commute at orders up to 4.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
