# Lean proofs for paper 66

This directory proves the main theorems of [Planar graphs determine Steiner systems and Latin squares](../linear-spaces.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `QuantumDesigns` |
|---|---|---|
| Theorem 1.1 | `space_rigid` | `Words.lean` |
| Theorem 1.2 | `latin_rigid`, `trans_rigid` | `Main.lean`, `Groups.lean` |
| Theorem 1.3 | `space_graphs`, `latin_graphs`, `trans_graphs` | `Designs.lean`, `Main.lean` |
| Theorem 1.4, part 1 | `triples_rigid` | `Triples.lean` |
| Lemma 3.1 | `QSys.good_of_ne` | `Space.lean` |
| Lemma 3.2 | `LinSpace.count`, `QSys.tri_of_ne`, `Tri.tr` | `Good.lean`, `Words.lean` |
| Lemma 3.3 | `QSys.gl_eq_gp` | `Words.lean` |
| Lemma 3.4 | `Tri.persp`, `QSys.gl_move` | `Good.lean`, `Words.lean` |
| Section 3.4 | `RowsT.comm` | `RowsT.lean` |
| Section 5 | `QGraph.exists_qsys` | `Graph.lean` |

Not in Lean: the theorem of Mančinska and Roberson, which links quantum isomorphism to planar counts; the published theorems of Bruck, Bose and Novotný; and parts 2 and 3 of Theorem 1.4.

To trust the result, read the statements of the theorems and these definitions. Lean checks the rest.

- `Magic`, `QSys` and `QSys.SysIso` in `Basic.lean`: magic unitaries, quantum isomorphisms and isomorphisms of systems.
- `QGraph` and `Meets` in `Graph.lean`: quantum isomorphisms of block graphs.
- `LinSpace` in `Good.lean`, `TransDesign` in `Groups.lean`, `Triples` in `Triples.lean`, `Latin` and `latInc` in `Main.lean`: the systems.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
