# Lean proof of paper 22

This directory proves both theorems in [Finding a moving robber in a graph without 4-cycles](../moving-robber.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1, every degree k ≥ 5: k − 1 | `IsMoore.localization` | `Probe.lean` |
| Theorem 1.1 at degrees 7 and 57: 6 and 56 | `localization_7`, `localization_57` | `Probe.lean` |
| Theorem 1.2, upper bound q + 1 for q ≥ 6 | `polarity_win` | `ProbePolar.lean` |
| Theorem 1.2, lower bound: at least q + 2 − 2w if q ≤ w² | `polarity_evade` | `ProbePolar.lean` |

The game is the inductive definition `Win` in `Probe.lean`. `Win G m Y` says that a robber known to be in `Y` can be located with at most `m` probes in each round, and
`probeNumbers G` is the set of `m` that work from the start. `IsMoore G k` says that `G` is strongly regular with parameters (k² + 1, k, 0, 1), in Mathlib's sense, and
`polarityGraph` is defined for Mathlib's `ProjectivePlane`. To trust the result, read these definitions and the statements of the theorems. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

`Count.lean`, `Moore.lean`, `Polar.lean` and `Polarity.lean` are copies of files from [paper 18](../../telling-apart/lean/README.md).

Not formalised: the values for polarity graphs of order 2 to 5, which were found by computer, and the cited theorem of Bondy, Erdős and Fajtlowicz.
