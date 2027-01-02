# Lean proof of paper 18

This directory proves the two theorems about Moore graphs in [Telling the vertices of a Moore graph apart](../telling-apart.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1, every degree from 3 | `metric_dimension` | `Moore.lean` |
| Theorem 1.1 at degree 57: 111 | `metric_dimension_57` | `Moore.lean` |
| Theorem 1.2: 112 at degree 57 | `locating_dominating_57` | `LocDom.lean` |
| Theorem 1.3, all graphs of diameter at most two | `resolving_bound` | `Count.lean` |
| Lemma 3.1 | `pair_le` | `LocDom.lean` |

`Resolves` uses Mathlib's graph distance. `IsMoore G k` says that `G` is strongly regular with parameters (k² + 1, k, 0, 1), in Mathlib's sense.
To trust the result, read the definitions and the statements of the theorems. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

Not formalised: Theorem 1.4 on polarity graphs, the cited theorem of Bondy, Erdős and Fajtlowicz, and the values 4 and 12 for the two smaller graphs.
