# Lean proof of part of paper 19

This directory proves Theorem 1.2, Proposition 3.1 and Proposition 3.2 of
[Small graphs that a Moore graph of degree 57 must contain](../small-graphs.pdf), at degree 57 and from the definition of the graph alone.
**Theorem 1.1, the list of small graphs, is not proved in Lean.** It rests on the programs in [the directory above](../).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`,
no added axiom and no unproved hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.2, any degree | `Moore.long_cycle` | `LongCycle.lean` |
| Theorem 1.2, degree 57 | `long_cycle_57` | `LongCycle.lean` |
| Proposition 3.1, and the third kind of F₁ minus an edge | `Moore.occurs_F1` | `Pictures.lean` |
| Proposition 3.2, any degree | `Moore.occurs_F2` | `Count.lean` |
| Propositions 3.1 and 3.2, degree 57 | `forced_57` | `Count.lean` |

The other files (`Graph`, `Shared`, `Grid`, `Main`, `Latin`, `Pentagon`, `Colouring`) are copies from
[the proof of paper 1](../../petersen-parity/lean/), which these results use.

To trust the result, read the statements of `long_cycle_57` and `forced_57` and the definitions `ShortCycles`, `Occurs`, `gr`, and the edge lists
`F1_07`, `F1_05`, `F1_17`, `F2_0A` and `F2_04`. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

## Where the Lean proof differs from the paper

- Proposition 3.1 is proved by following one six-cycle, without the count of quadruples.
- Proposition 3.2 uses a short identity between two permutations in place of the group of order 120.
- In `ShortCycles` a cycle of length at most three is written as a walk `w0, ..., w9` through the three branches.
