# Lean proof of the main results of paper 56

This directory proves Theorems 1.1 to 1.4, Corollary 1.5 and Theorem 5.1 of [Hamilton cycles in symmetric graphs with cliques](../symmetric-cliques.pdf). The better numbers in Section 7 are on paper only.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `CB/Axioms.lean` prints during the build.

| Paper | Lean name | File in `CB` |
|---|---|---|
| Theorem 1.1, cliques of size at least 12 | `clique_blocks` | `Clique.lean` |
| Theorem 1.2, dense blocks | `dense_blocks` | `Dense.lean` |
| Theorem 1.3, cliques in rows | `stack_four`, `stack_three` | `StackCayley.lean` |
| Theorem 1.4, unions of subgroups | `cayley_subgroups_nested` (from `cayley_subgroups`, which asks that no subgroup lie inside another) | `Nested.lean`, `Subgroups.lean` |
| Corollary 1.5 (a), (b) and the last statement | `cayley_subgroup`, `cayley_stack`, `cayley_dense` | `Clique.lean`, `StackCayley.lean`, `Dense.lean` |
| Theorem 5.1, overlapping cliques | `overlap` | `Overlap.lean` |

To trust the result, read the statements of these theorems. They use Mathlib's `SimpleGraph.IsHamiltonian`. Lean checks the rest.

The build uses some modules of paper 47 from [their own directory](../../all-vertex-transitive/lean/), so keep the whole repository. To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
```
