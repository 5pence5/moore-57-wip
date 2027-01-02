# Lean proof of the main results of paper 54

This directory proves the main results of [How many blocks must change](../changed-blocks.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `Few` |
|---|---|---|
| Theorem 1.1, the bound | `few` | `Count.lean` |
| Theorem 1.3 | `restore_few` | `Graph.lean` |
| Corollary 1.4 | `moore57_independent`, `moore57_any` | `Graph.lean` |
| Theorem 1.6 | `swap` | `Swap.lean` |
| Theorem 1.7 (444 and 117) | `changed444`, `extends_117` | `Kept117.lean` |
| Its first stage (322 and 239) | `changed322`, `extends_239` | `Kept47.lean` |
| Its second stage (432 and 129) | `changed432`, `extends_129` | `Kept129.lean` |

The third stage uses the eigenvalue bound in `Spectral.lean`, the count of traces that miss one (`Miss47.lean`) and the certificate in `Cert117.lean`. The kernel checks the certificate in about 80 seconds.

Proposition 1.2, the example in Theorem 1.1 and Theorem 1.5 are not in Lean.

To trust the result, read the statements of the theorems and these definitions. Lean checks the rest.

- `deg` and `new` in `Count.lean`: the number of blocks on a point, and the changed blocks.
- `Reg` and `ins` in [`Forced/Graphs.lean`](../../forced-structure/lean/Forced/Graphs.lean) of paper 44: the graphs, and the neighbours inside S. For a Moore graph of diameter two the parameters are `k 0 1 m`, with any `m ≥ 1`.
- `Moore` and `IsKept` in [`Kept/Graph.lean`](../../kept-branches/lean/Kept/Graph.lean) of paper 35, and `Same` in `Branch.lean`: Moore graphs, the kept part, and leaves with the same kept neighbours.

The build uses the modules of papers 35 and 44 from their own directories, so keep the whole repository. To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
