# Lean proofs for paper 45

This directory proves the theorems on planes in [Planar graphs tell projective planes apart, but not projective spaces](../planes-and-spaces.pdf), and the smallest case of the theorem on spaces.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorems depend only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `PlanesQuantum` |
|---|---|---|
| Theorem 1.1 | `planes_isomorphic` | `Main.lean` |
| Theorem 1.2 | `no_quantum_symmetry` | `Main.lean` |
| Theorem 1.3 for PG(3,2) | `Mate.quantum_isomorphic_not_isomorphic` | `Mate.lean` |
| Lemma 2.1 | `QIso.flag_comm` | `Plane.lean` |
| Lemma 3.1 | `QIso.gsum_step` | `Plane.lean` |
| Lemma 3.2 | `PlaneGraph.three` | `Plane.lean` |
| Proposition 4.1 | `QIso.pencil_comm`, with steps 1 to 4 in `Rows` | `Plane.lean`, `Rows.lean` |

Not in Lean: the theorem of Mančinska and Roberson, which links quantum isomorphism to planar counts; the step from any graph to a plane of the same order; Theorem 1.3 beyond PG(3,2); and the remark on the cube graph.

To trust the result, read the statements of the theorems and these definitions. Lean checks the rest.

- `QIso` in `Magic.lean`: a quantum isomorphism of two graphs, given by projections in a C*-algebra.
- `incGraph` in `Main.lean`: the incidence graph of a plane. The planes are Mathlib's `Configuration.ProjectivePlane`.
- `gr` and `inc` in `Mate.lean`: the two graphs with 15 points and 15 planes.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space. The file `Mate.lean` takes about a minute.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
