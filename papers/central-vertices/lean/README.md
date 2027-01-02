# Lean proof of the results of paper 58

This directory proves the theorems of [Central vertices in radial Moore graphs of radius two](../central-vertices.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `Finished.twice` | `Finished/Twice.lean` |
| Theorem 1.2, lower bounds for b and s | `Nearly.main` | `Nearly/Graph.lean` |
| Theorem 1.2, growth, as 16b³ ≥ k⁵ for k ≥ 30 | `Nearly.moore_growth` | `Nearly/Apply.lean` |
| Theorem 1.3 | `Finished.exists_apart`, `Finished.Apart.regular`, `Finished.Apart.card_eq` | `Finished/Swap.lean` |
| Corollary 1.4 | `Finished.target` | `Finished/Swap.lean` |
| Theorem 1.5 | `Finished.repair` | `Finished/Cover.lean` |
| Lemma 2.1 | `Finished.other_sign`, `Finished.signs_le`, `Finished.squares` | `Finished/Basic.lean`, `Finished/Main.lean` |

Not in Lean: the constant 4^(−1/3) in Theorem 1.2.

To trust the result, read the statements of the theorems and the definitions of `Fin`, `B` and `M` in `Finished/Basic.lean`. There `Fin G x` says that x is central, and `B G` is the set of vertices that are not. `Nearly` treats all strongly regular parameters, and `W G 0 1` is the same set for graphs of Moore size.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
