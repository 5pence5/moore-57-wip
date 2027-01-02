# Lean proof of paper 61

This directory proves the theorems of [Large groups do not help the cops](../large-groups.pdf), assuming nothing beyond Mathlib. Section 2, on the range of k, is by hand and is not in Lean.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom. `Check.lean` prints the axioms used, which are Lean's three standard ones, and the statements.

| Paper | Lean name | File |
|---|---|---|
| Rules of the game | `Chase.Win`, `Chase.CopsWin`, `Chase.HMove` | `Rules.lean` |
| Theorem 1.1 | `Chase.sqrt_needed` | `AllK.lean` |
| Corollary 1.2 | `Chase.hypergraph_conjecture_false_all` | `AllK.lean` |
| Theorem 1.3 | `Chase.family`, with `Chase.HM.robber`, `Chase.HM.uniform`, `Chase.HM.connected`, `Chase.HM.card_vt` | `AllK.lean` |
| Lemma 3.1 | `Chase.HM.codegree` | `AllK.lean` |
| Lemmas 4.1 and 4.2 | `Chase.HM.near_one`, `Chase.HM.touch_few` | `AllK.lean` |
| Proposition 4.3 | `Chase.HM.step` | `AllK.lean` |
| Theorem 5.1 | `Chase.Hyper.robber`, `Chase.Hyper.uniform`, `Chase.Hyper.connected`, `Chase.Hyper.card_vert` | `Simple.lean` |

`Chase.Hyper.card_vert` gives the number of vertices in Theorem 5.1 only as an upper bound.

To trust the result, read `Rules.lean` and the statement of Theorem 1.1. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
