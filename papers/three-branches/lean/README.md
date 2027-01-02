# Lean proof of paper 12

This directory proves the theorem of [Three branches of a Moore graph can be built for every degree from 7](../three-branches.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name (namespace `Three`) | File |
|---|---|---|
| Definition 1.1 | `OnePath`, `IsPartial`, `HasBranches` | `Main.lean` |
| Theorem 1.2 | `three_branches_iff` | `Main.lean` |
| Section 2, from arrays to graphs and back | `graph_of_array`, `rows` | `Main.lean` |
| Lemma 2.1 | `not_small` | `Main.lean` |
| No three or more branches at degrees 4, 5, 6 | `no_branches` | `Main.lean` |
| Transversal designs over rings | `td_ring`, `td_coprime`, `td_field` | `Join.lean` |
| The recursion | `recursion` | `Join.lean` |
| Arrays of every size | `has_all` | `Join.lean` |
| The formula for even sizes | `has_even` | `Arrays.lean` |
| The formula for sizes q + 2, q prime to 6 | `has_coprime` | `Arrays.lean` |
| The starting arrays | `has_4`, `has_6`, `has_8`, `has_9`, `has_15`, `has_21`, `has_27` | `Main.lean`, `Arrays.lean` |

`Has g` means that the array X(g + 2) exists. To trust the result, read the statement of `three_branches_iff` and the definitions in the first row. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
