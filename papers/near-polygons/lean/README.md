# Lean proof of paper 65

This directory proves Theorems 1.1 and 1.2 of [Graphs close to the bipartite Moore bound](../near-polygons.pdf), assuming nothing beyond Mathlib. Theorem 1.3, on a power of the degree, is by hand and is not in Lean.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom. `Check.lean` prints the statements and the axioms used, which are Lean's three standard ones.

| Paper | Lean name | File |
|---|---|---|
| The bound B(d,k) | `bipartiteMoore` | `Diameter.lean` |
| Theorem 1.1 | `girth_unbounded`, `diameter_unbounded` | `Main.lean` |
| Theorem 1.2 | `girth_gap`, `diameter_gap` | `Main.lean` |
| Lemma 2.1 | `count_edges` | `Girth.lean` |
| Small gaps force a bipartite graph | `alternate` | `Excess.lean` |
| Section 3, walks and the error matrix | `aeval_W`, `nearData` | `Graph.lean`, `Common.lean` |
| Section 4, the same spread | `slice`, `slice_at` | `Slice.lean`, `Core.lean` |
| Section 5, products of differences | `pair_energy`, `atom` | `Energy.lean`, `Atom.lean` |
| Section 5, a single whole number | `integral`, `few_others` | `Integral.lean`, `MatrixMain.lean` |
| Section 6, some row is trivial | `matrix_main` | `MatrixMain.lean` |
| Section 6, no gap | `exact_main` | `Exact.lean` |

All names are in the namespace `NearPolygons`. The paper passes to limits. The Lean proof uses inequalities with errors that are small for large d, in the same order. It works with pairs of eigenvalues instead of irreducible factors.

To trust the result, read `bipartiteMoore` and the statements in `Main.lean`. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
