# Lean proof of the main results of paper 67

This directory proves the main results of [Restoring a Moore graph one vertex at a time](../one-at-a-time.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `One` |
|---|---|---|
| Theorem 1.1 | `Zip.rebuilds` | `Greedy.lean` |
| Theorem 1.2, the 262 | `zip57` | `Greedy.lean` |
| Theorem 1.3 | `erase657` | `Mixed.lean` |
| Theorem 4.1 | `Rebuilds.split` | `Basic.lean` |

The upper bound of 750 in Theorem 1.2 is not in Lean.

To trust the result, read the statements of the theorems and these definitions. Lean checks the rest.

- `Copy` and `Rebuilds` in `Basic.lean`: a copy of the kept graph, and what it means that the kept graph determines the whole graph.
- `Zip` in `Greedy.lean`: the erased vertices can be singled out in turn.
- `Moore` in [`Kept/Graph.lean`](../../kept-branches/lean/Kept/Graph.lean) of paper 35.

The build uses the modules of paper 35 from their own directory, so keep the whole repository. To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
