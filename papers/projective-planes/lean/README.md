# Lean proof of paper 10

This directory proves the main theorems of [Different projective planes differ in many incidences](../projective-planes.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 for n ≥ 64 | `iso_of_close` | `Main.lean` |
| Theorem 1.2, the inequalities, with 1 ≤ r ≤ n/2 | `structure_theorem` | `Structure.lean` |
| Lemma 2.1, flow | `flow` | `Basic.lean` |
| Lemma 2.2, two steps | `two_steps`, `regular` | `Basic.lean`, `Main.lean` |
| Lemma 2.3, cost | `cost_bound` | `Stable.lean` |
| Lemma 2.4, split | `near_ge`, `split` | `Stable.lean` |
| Lemma 3.1 | `very_far_of_heavy` | `Structure.lean` |
| Lemma 3.2 | `stable_far` | `Main.lean` |

A plane of order n is a relation between points and lines that satisfies `IsPlane n`, defined at the top of `Basic.lean`. The number T is `dist A B`,
and a stable labelling is `Stable A B`. To trust the result, read these definitions and the statements of the theorems. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

Orders 16 to 63 of Theorem 1.1 rest on the program `check_orders.py`, not on Lean. The bound r ≤ √n/25, the count of exceptional points and lines,
the upper bound from the Hall planes, the small examples and the section on symmetric designs are not formalised.
