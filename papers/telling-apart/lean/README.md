# Lean proof of paper 18

This directory proves the two theorems about Moore graphs and most of the theorem on polarity graphs in [Telling the vertices of a Moore graph apart](../telling-apart.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom.
One theorem, `polarity_dimension_of`, takes a published result as a hypothesis, as explained below. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1, every degree from 3 | `metric_dimension` | `Moore.lean` |
| Theorem 1.1 at degree 57: 111 | `metric_dimension_57` | `Moore.lean` |
| Theorem 1.2: 112 at degree 57 | `locating_dominating_57` | `LocDom.lean` |
| Theorem 1.3, all graphs of diameter at most two | `resolving_bound` | `Count.lean` |
| Lemma 3.1 | `pair_le` | `LocDom.lean` |
| Theorem 1.4 for q = 3 and every q ≥ 11: 2q − 2 | `polarity_dimension` | `Polarity.lean` |
| Theorem 1.4 for q = 2: 3 | `polarity_dimension_two` | `Polarity.lean` |
| Theorem 1.4 for 5 ≤ q ≤ 10, given the lower bound of Héger, Szilárd and Takáts | `polarity_dimension_of` | `Polarity.lean` |
| Every q ≥ 3: the value is 2q − 3 or 2q − 2 | `polarity_dimension_bounds` | `Polarity.lean` |
| q = 4, two explicit polarities: 5 and 6 | `Four.sym_dimension`, `Four.herm_dimension` | `Four.lean` |
| Baer: every polarity has an absolute point | `Polar.absolute` | `Polarity.lean` |
| Lemmas 4.1 and 4.2 | `Polar.big`, `Polar.two_long` | `Polar.lean` |

`Resolves` uses Mathlib's graph distance. `IsMoore G k` says that `G` is strongly regular with parameters (k² + 1, k, 0, 1), in Mathlib's sense.
`polarityGraph` is defined for Mathlib's `ProjectivePlane`. `resolvingSizes G` is the set of sizes of resolving sets, and `IsLeast` says that the value is its minimum.
To trust the result, read the definitions and the statements of the theorems. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

Not formalised: the published bound used for 5 ≤ q ≤ 10, the fact that every polarity of the plane of order 4 is equivalent to one of the two in `Four.lean`, the cited theorem of Bondy, Erdős and Fajtlowicz, and the values 4 and 12 for the two smaller graphs.
