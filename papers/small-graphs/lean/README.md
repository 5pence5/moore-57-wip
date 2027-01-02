# Lean proof of paper 19

This directory proves Theorem 1.1, parts 1 to 3 of Theorem 1.2, Theorems 1.3, 1.4 and 1.5, and Propositions 4.2, 4.3 and 10.2 of
[Small graphs that a Moore graph of degree 57 must contain](../small-graphs.pdf), from the definition of the graph alone.
**Part 4 of Theorem 1.2, on 14 vertices, is not fully proved in Lean.** Lean checks that 368 listed graphs occur. That these and the graphs covered
by the two rules are all but 22 of the 347,160 rests on the programs in [`../rules`](../rules/).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`,
no added axiom and no unproved hypothesis. `Check.lean` and `CheckForced.lean` print the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1, with s + 5 edges | `Forced.patterns_16` | `Forced/Final.lean` |
| Theorem 1.1, with s + 4 edges | `Forced.patterns_16_four` | `Forced/Final.lean` |
| Theorem 1.2, part 1 | `Forced.patterns_11` | `Forced/Final.lean` |
| Theorem 1.2, part 2 | `Forced.patterns_12` | `Forced/Final.lean` |
| Theorem 1.2, part 3 | `Forced.patterns_13` | `Forced/Final.lean` |
| Theorem 1.2, part 4, for the 368 stiff graphs | `Forced.Base.occ14` | `Forced/Final14.lean` |
| Lemmas 2.1 and 2.2 | `Moore.put_back`, `Moore.attach` | `Forced/Apart.lean` |
| Theorem 1.3, any degree | `Moore.long_cycle` | `LongCycle.lean` |
| Theorem 1.3, degree 57 | `long_cycle_57` | `LongCycle.lean` |
| Theorem 1.4, part 1 | `Forced.patterns_31` | `Forced/Large.lean` |
| Theorem 1.4, part 2 | `Forced.patterns_22` | `Forced/Large.lean` |
| Theorem 1.5, part 1 | `Near.at_least`, `Near.occurs` | `NearExtremal.lean`, with `Sparse1` to `Sparse4` |
| Theorem 1.5, part 2, and regular graphs | `Near.exactly`, `Near.regular` | `NearExtremal.lean` |
| Theorem 1.5, last part | `Near.sharp` | `NearSharp.lean` |
| Lemma 10.1 | `Near.peel_two`, `Near.peel_none` | `Sparse1.lean` |
| Proposition 10.2 | `Polarity.closes`, `Polarity.no_induced_minusEdge` | `Polarity.lean` |
| Proposition 4.2, and the third kind of F₁ minus an edge | `Moore.occurs_F1` | `Pictures.lean` |
| Proposition 4.3, any degree | `Moore.occurs_F2` | `Count.lean` |
| Propositions 4.2 and 4.3, degree 57 | `forced_57` | `Count.lean` |

The files in `Forced/` named `Known`, `Table*`, `Run*`, `All*`, `Seeds`, `Final*`, `Targets14` and `Steps14_*` were written by the programs in
[`../rules`](../rules/). `Search` and `Sound` contain the search for stiff graphs and the proof that it misses nothing. Lean's kernel runs the search.

The other files (`Graph`, `Shared`, `Grid`, `Main`, `Latin`, `Pentagon`, `Colouring`) are copies from
[the proof of paper 1](../../petersen-parity/lean/), which these results use.

To trust the result, read the statements above and the definitions `openPattern`, `TwoDeg`, `ShortCycles`, `Occurs`, `gr`, and the edge lists
`F1_07`, `F1_05`, `F1_17`, `F2_0A` and `F2_04`. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

These commands cover Theorems 1.3 and 1.5 and the propositions. The next one covers Theorems 1.1, 1.2 and 1.4. It takes about 30 minutes on four cores and needs 12 GB of memory.

```sh
bash build_forced.sh
```

## Where the Lean proof differs from the paper

- Proposition 4.3 uses a short identity between two permutations in place of the group of order 120.
- Lemma 10.1 is proved directly, without the table of largest numbers of edges.
- In Theorem 1.5 the condition on H is `Near.Three`, where `Near.e H S` counts the lines inside `S`.
- In `ShortCycles` a cycle of length at most three is written as a walk `w0, ..., w9` through the three branches.
