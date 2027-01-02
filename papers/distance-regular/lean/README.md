# Lean proof of paper 32

This directory proves the theorems about families in [Order-two automorphisms of distance-regular graphs](../distance-regular.pdf), stated for intersection arrays.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved
hypothesis. `Check.lean` prints the axioms used, which are Lean's three standard ones.

All names are in the namespace `DistanceRegular.Free`.

| Paper | Lean name | File |
|---|---|---|
| Definition of a distance-regular graph | `IsDRG` | `FreeScheme.lean` |
| Theorem 1.1, a fixed point for odd s | `hexagon` | `FreeFamilies.lean` |
| Theorem 1.2 | `plane_flags_all`, and `plane_flags` for odd s | `OddCount.lean`, `FreeFlags.lean` |
| Theorem 1.4 | `hexagon_flags_all`, and `hexagon_flags` for odd s | `OddCount.lean`, `FreeFlags.lean` |
| Theorem 1.5 | `unitary_all`, and `unitary` for even q | `OddCount.lean`, `FreeFamilies.lean` |
| No group of even order acts freely | `no_free_group` | `FreeFlags.lean` |
| Theorem 2.1 | `free_sum` | `FreeScheme.lean` |
| Theorem 2.1 for any prime and a finite abelian group | `idempotent_trace` | `FreeScheme.lean` |
| Lemma 2.2, for common neighbours | `IsDRG.mid` | `FreeScheme.lean` |
| Lemma 2.3 | `IsDRG.moved_le` | `FreeFlags.lean` |

Not in Lean: that the geometries give graphs with these arrays, duality and the case of even s in Theorem 1.1, Corollary 1.3, the second proof from Baer's theorems, and Section 7.
The other files are shared with [paper 17](../../order-two/lean/README.md).

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
