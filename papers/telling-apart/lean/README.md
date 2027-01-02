# Lean proof of paper 18

This directory proves most of the results in [Finding a vertex from its distances](../telling-apart.pdf). It includes the proofs that came with the former paper 22.
It also proves the main results of paper 28, [Finding a moving target in a Latin square](../../latin-target/latin-target.pdf). Theorem 1.1 is `latin_lower` in `ProbeLatin.lean`. There `Mixing L a t` is the condition on boxes, and `I` is the set of the n rows, columns and symbols. Theorem 1.4 is `Ternary.ternary_bounds` in `TernaryGame.lean`, where `G3 k` is (Z/3)^(k+2), and the published lower bound is `latin_two_thirds` in `LatinLower.lean`. Theorem 1.5 is `empty_box` in `LastRound.lean`, from the strategy `empty_box_win` in `EmptyBox.lean` and Lemmas 5.1 and 5.2, which are `cover` in `Cover.lean` and `last_round` in `LastRound.lean`. They use `nibble` in `Nibble.lean`, a weaker form of Theorem 1.2 of Ehard, Glock and Joos (arXiv 1907.09946), which is proved in the files `Nib*.lean`. Theorem 1.7 for the cyclic group of order n is `cyclic` in `Cyclic.lean`, with no hypothesis. It uses the strategy `colour_win` in `Colour.lean`, where the hypotheses `H1` to `H4` are the facts (F1) to (F4) of that paper. For cyclic groups these are proved with explicit probes: the first three rounds in `Thirds.lean` and `ThirdRounds.lean`, and the last round in `Seven.lean`, `SevenCells.lean` and `SevenRound.lean`.

Theorem 1.8 for abelian groups is `abelian_number` in `AllAbelian.lean`. It combines four cases: a large cyclic quotient (`large_cyclic`), a large quotient (Z/2)^k (`abelian_two`), a quotient Z/3 (`abelian_three`) and a quotient Z/p for a bounded prime p ≥ 5 (`abelian_prime`).
The limit 3/4 for symmetric groups is `symmetric_number` in `Symmetric.lean`. The upper bound is `sign_upper`, for large groups with a homomorphism onto two elements and few elements with x² = 1. Its strategy is in the files `Sign*.lean`. The lower bound is `sign_lower`, and `sym_rich` in `SymRich.lean` has the fact about symmetric groups that it needs. `place` in `Place.lean` and `deal` in `Deal.lean` place the probes in any Latin square, and `last_pair` in `LastGroup.lean` is the last round for two cells on a line.
For alternating groups the limit is 1, which is `alternating_number` in `Alternating.lean`.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom.
The theorem `polarity_dimension_of` takes a published result as a hypothesis, as explained below. The theorem `group_lower` for paper 28 takes a condition on products of sets as a hypothesis. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1, every degree from 3 | `metric_dimension` | `Moore.lean` |
| Theorem 1.1 at degree 57: 111 | `metric_dimension_57` | `Moore.lean` |
| Theorem 1.2, every degree k ≥ 5: k − 1 | `IsMoore.localization` | `Probe.lean` |
| Theorem 1.2 at degrees 7 and 57: 6 and 56 | `localization_7`, `localization_57` | `Probe.lean` |
| Theorem 1.5: 112 at degree 57 | `locating_dominating_57` | `LocDom.lean` |
| Theorem 1.6, one round of probes | `round_bound` | `OneRound.lean` |
| Theorem 1.7 (a) | `IsMoore.round_upper` | `OneRound.lean` |
| Theorem 1.7 (c), and p(k) ≥ k − 1 | `IsMoore.round_end`, `IsMoore.round_hub` | `OneRound.lean` |
| Theorem 1.9 | `probes_regular` | `ProbeGeneral.lean` |
| Theorem 8.1 | `probes_general`, `probes_diam_two` | `ProbeGeneral.lean` |
| Proposition 8.2, upper bound 4(q − 1)/t | `furedi_resolving` | `Furedi.lean` |
| Proposition 8.2, lower bound as an explicit inequality | `furedi_probes` | `Furedi.lean` |
| Proposition 8.3, upper bound (n = d + 1) | `space_resolving` | `Space.lean` |
| Proposition 8.3, lower bound as an explicit inequality | `space_probes` | `Space.lean` |
| Proposition 8.4, for every m ≤ q with 4(q + 1)⁸ ≤ 2^(m − 7), so at most 8 log₂(q + 1) + 10 | `half_plane` | `HalfField.lean` |
| Theorem 1.4, upper bound q + 1 for q ≥ 6 | `polarity_win` | `ProbePolar.lean` |
| Theorem 1.4, lower bound: at least q + 2 − 2w if q ≤ w² | `polarity_evade` | `ProbePolar.lean` |
| Theorem 1.6 for r = 1: resolving sets | `resolving_bound` | `Count.lean` |
| Lemma 3.1 | `pair_le` | `LocDom.lean` |
| Theorem 1.3 for q = 3 and every q ≥ 11: 2q − 2 | `polarity_dimension` | `Polarity.lean` |
| Theorem 1.3 for q = 2: 3 | `polarity_dimension_two` | `Polarity.lean` |
| Theorem 1.3 for 5 ≤ q ≤ 10, given the lower bound of Héger, Szilárd and Takáts | `polarity_dimension_of` | `Polarity.lean` |
| Every q ≥ 3: the value is 2q − 3 or 2q − 2 | `polarity_dimension_bounds` | `Polarity.lean` |
| q = 4, two explicit polarities: 5 and 6 | `Four.sym_dimension`, `Four.herm_dimension` | `Four.lean` |
| Baer: every polarity has an absolute point | `Polar.absolute` | `Polarity.lean` |
| Lemmas 4.1 and 4.2 | `Polar.big`, `Polar.two_long` | `Polar.lean` |

`Resolves` uses Mathlib's graph distance. `IsMoore G k` says that `G` is strongly regular with parameters (k² + 1, k, 0, 1), in Mathlib's sense.
`polarityGraph` is defined for Mathlib's `ProjectivePlane`. `resolvingSizes G` is the set of sizes of resolving sets, and `IsLeast` says that the value is its minimum.
The moving-target game is the inductive definition `Win` in `Probe.lean`: `Win G m Y` says that a target known to be in `Y` can be found with at most `m` probes in each round,
and `probeNumbers G` is the set of `m` that work from the start. `Leaves G S T r` says that every answer to the probes `S` leaves at most `r` unprobed places of `T`.
To trust the result, read the definitions and the statements of the theorems. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

Not formalised: the published bound used for 5 ≤ q ≤ 10, the fact that every polarity of the plane of order 4 is equivalent to one of the two in `Four.lean`, the cited theorem of Bondy, Erdős and Fajtlowicz, the values 4 and 12 for the two smaller graphs, the bound p(k) ≤ k − 1 in Theorem 1.7, and the localization numbers of polarity graphs of order 2 to 5.
