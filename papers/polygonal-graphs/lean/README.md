# Lean proof of paper 46

This directory proves the main theorem of [Polygonal graphs of every degree and every girth](../polygonal-graphs.pdf): for every r ≥ 2 and m ≥ 3 there is a finite r-regular graph of girth m in which every path with two edges lies in exactly one m-cycle.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. The theorem depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `Polygonal` |
|---|---|---|
| Main theorem | `exists_polygonal` | `Main.lean` |
| The inequality for walks | `dp_ge`, `dp_eq` | `Ineq.lean` |

The symmetries, connectedness, the 120-vertex example and the remarks are not in Lean. The program `degree7.py` in the parent directory checks the 120-vertex example.

To trust the result, read the statement of `exists_polygonal` in `Main.lean`. It uses Mathlib's `SimpleGraph`, `IsRegularOfDegree` and `girth`, and states that for every path u, v, w there is exactly one injective map `c : ZMod m → V` with c(-1) = u, c(0) = v, c(1) = w and consecutive values adjacent. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
