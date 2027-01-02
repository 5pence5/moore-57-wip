# Lean proof of paper 63

This directory proves the main theorems of [Nearly perfect difference sets](../perfect-differences.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `PerfectGap.sidon_gap_strong` | `PerfectGap/Sidon.lean` |
| Corollary 1.2 | `PerfectGap.not_miss_one` | `PerfectGap/Sidon.lean` |
| Theorem 1.3 | `PerfectGap.main` | `PerfectGap/Gap.lean` |
| Groups of order n² + n + 1, and n ≡ 2 mod 4 | `PerfectGap.right_order_gap`, `PerfectGap.always_fails` | `PerfectGap/Gap.lean` |
| Lemma 2.3, for distinct differences | `PerfectGap.exists_translate_sidon` | `PerfectGap/Sidon.lean` |

Proposition 4.1 is not in Lean.

To trust the theorems, read their statements and the definitions `rep` (the number r(g) of ways to write g as a difference), `err` and `defect` (the number e), all in `PerfectGap/Basic.lean`. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
