# Lean proof of paper 71

This directory proves the theorems of [Completing a Moore graph that lacks a few vertices](../completing.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name (in the namespace `Finished`) | File in `Completing` |
|---|---|---|
| Theorem 1.1 | `fill_third` | `Third.lean` |
| Corollary 1.2, the 75 vertices | `fill75` | `More.lean` |
| Theorem 1.3 | `covered57` | `Far.lean` |
| Theorem 1.4 | `changed_count` | `Far.lean` |
| Proposition 2.1 | `put_back` | `More.lean` |

The Lean proof of Theorem 1.1 treats at most k + 1 vertices separately, in `Fill.lean`. The paper has a shorter argument that covers all sizes at once.

To trust the result, read the statements of the theorems and these definitions. Lean checks the rest.

- `M` in [`Finished/Basic.lean`](../../central-vertices/lean/Finished/Basic.lean) of paper 58: how far a pair of vertices is from the rule. `fill75` is stated without it.
- `Fin` and `B` there: a vertex that is central, and the set of those that are not.
- `Apart` and `swap` in `Finished/Swap.lean` of paper 58, for the edge swap.
- `Ch` in `Finished/Covered.lean` of paper 58: the set of vertices whose neighbourhoods differ in two graphs.
- `Ready` in `More.lean`, for Proposition 2.1.

The build uses modules of paper 58 from their own directory, so keep the whole repository. To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
