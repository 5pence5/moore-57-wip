# Lean proof of paper 13

This directory proves the main theorem of [How close can two strongly regular graphs be?](../close-graphs.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `lost_edges_ge_sharp` | `Graph.lean` |
| The bound up to one edge, for all parameters | `lost_edges_ge` | `Graph.lean` |
| Theorem 1.1 written with a minimum and a correction | `lost_edges_ge_min` | `Graph.lean` |
| Lemma 2.1, the trace | `trace_identity` | `Core.lean` |
| Lemma 2.2, the entries | `term_le` | `Core.lean` |
| Statements (a) and (b) of Section 3 | `eq_of_same`, `edge` | `Tight.lean` |
| The case c ≥ 1 | `tot_ge_of_pos` | `Tight.lean` |
| The pairs | `exists_maps` | `Pairs.lean` |
| The case c = −1 | `tight_neg_one` | `Pairs.lean` |
| The case c = 0 | `tight_zero` | `Zero.lean` |

The theorems use Mathlib's own definition of a strongly regular graph, `SimpleGraph.IsSRGWith v k l m`, with `l` for λ and `m` for μ. The number L is
`(G.edgeFinset \ H.edgeFinset).card`. The hypothesis `v ≠ 5` stands for "not the pentagon". To trust the result, read the statements of the theorems.
Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The corollaries, the examples and the section on switching are not formalised.
