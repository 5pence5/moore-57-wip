# Lean proofs for paper 2

This directory proves results of [A note on potential subgraphs of the missing Moore graph](../potential-subgraphs.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name (namespace `Potential`) | File |
|---|---|---|
| Definition 1.1, on the leaves | `IsPotential` | `Basic.lean` |
| Adding the centres makes no triangle or quadrangle | `centres_girth` | `Basic.lean` |
| Branches at a vertex of a Moore graph | `Moore`, `AtRoot` | `Basic.lean` |
| Transversals | `Transversal` | `Basic.lean` |
| The pair condition | `exists_transversal` | `Basic.lean` |
| In an extension every leaf lies in a transversal | `transversal_of_extension` | `Basic.lean` |
| The construction over every finite field | `semiplane`, `semiplane_potential` | `Basic.lean` |
| It has no transversal and cannot be extended | `semiplane_no_transversal`, `semiplane_maximal` | `Basic.lean` |
| For q > 2 it lies in no Moore graph | `semiplane_not_moore` | `Basic.lean` |
| The search for a transversal, and why it is correct | `run`, `run_sound` | `Search.lean` |
| The graph with 23 branches | `X23_potential`, `X23_pair`, `X23_not_moore` | `X23.lean` |
| The graph with 22 branches | `X22_potential`, `X22_pair`, `X22_not_moore` | `X22.lean` |

Not in Lean: the interlacing bounds, the count of 224 transversals, and the statement that the graph with 23 branches cannot be extended. The tables in `X22.lean` and `X23.lean`
were written by a program. [The check script](../verify_note.py) confirms that they describe the graphs of the paper. Building them needs about 9 GB of memory.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
