# Lean proofs for paper 14

This directory proves the theorems of [The Hoffman-Singleton graph is not polygonal](../pentagon-systems.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name (namespace `Pentagons`) | File |
|---|---|---|
| A collection of 5-cycles with every path in exactly `l` of them | `IsSystem` | `Systems.lean` |
| The count modulo three, for any graph and division into halves | `three_dvd` | `Systems.lean` |
| Covers | `IsCover`, `cover_three_dvd` | `Systems.lean` |
| The Hoffman-Singleton graph | `hs`, `hs_srg` | `HoffmanSingleton.lean` |
| Theorem 1.1: a collection exists if and only if 3 divides `l` | `hs_iff` | `Triple.lean` |
| Proposition 2.2, what the count gives for any collection | `six_dvd_sum`, `hs_three_dvd_of_crossing`, `hs_packing` | `Crossing.lean` |
| Corollary 1.2, also for `l`-fold sets | `hs_petersens` | `HoffmanSingleton.lean` |
| Theorem 1.3, covers | `hs_cover` | `HoffmanSingleton.lean` |
| Theorem 1.4, the graph on 40 vertices | `forty_regular`, `rest_petersen`, `forty_system` | `Forty.lean` |

Theorem 1.4 is proved for one Petersen subgraph, with the 5-cycles given by the formula in the paper. Not in Lean: that all Petersen subgraphs are equivalent, that covers of every degree exist, and that the 40-vertex graph has exactly 14 systems.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
