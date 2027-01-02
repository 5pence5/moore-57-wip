# Lean proof of paper 3

This directory proves the main results of [The critical group of a degree-57 Moore graph from its five-rank](../critical-group.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1, the exact sequence | `srg_extension` | `Graph.lean` |
| Theorem 1 for any matrix that satisfies equation (1), symmetric or not | `Quad.crit_extension` | `Vertex.lean` |
| Theorem 3, degree 57 | `moore57_critical_group` | `Graph.lean` |
| Lemma 4 | `quotient_equiv` | `Pid.lean` |

Theorem 2 is proved in Lean only in the case used for degree 57 (`FivePart.lean`).

The critical group is `Crit`, defined in `Vertex.lean`: vectors with sum zero, modulo the image of the Laplacian. Strongly regular graphs and Laplacians are
those of Mathlib. In `srg_extension` the multiplicities `f` and `g` are given by the number of vertices and the trace. To trust the result, read these
definitions and the statements of the theorems. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
