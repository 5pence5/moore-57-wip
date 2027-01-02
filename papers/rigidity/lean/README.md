# Lean proof of paper 6

This directory proves the main theorem of [Moore graphs of degree 57 that share most of their edges](../rigidity.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no `native_decide`. The theorems below depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `rigidity`, `isomorphic` | `Rigid.lean` |
| Corollary 1.2 | `gap`, `lost_swap` | `Rigid.lean` |
| Corollary 1.3, first statement | `near_automorphism` | `Rigid.lean` |
| Lemma 2.1, every degree | `block` | `Local.lean` |
| Corollary 2.2, every degree | `flow` | `Local.lean` |
| Lemma 2.3, every degree | `pair_lemma` | `Local.lean` |
| Inequality (1) | `spectral`, `lower` | `Heavy.lean`, `Gap.lean` |
| Lemma 2.4 | `quad_bound`, `light` | `Gap.lean`, `Heavy.lean` |
| Lemma 3.1, every degree | `p_le`, `half` | `Window.lean` |
| Lemma 3.3, every degree | `clash` | `Window.lean` |
| Lemma 3.4, every degree | `few` | `Window.lean` |
| Proposition 3.5 | `light40` | `Gap.lean` |
| Lemma 4.1, second claim | `around` | `Gap.lean` |
| Proposition 4.2 | `large` | `Gap.lean` |
| Lemma 5.1 | `moved` | `Rigid.lean` |

`lost A B` is the number of edges of A missing from B. `f A B x` is the number f(x) of neighbours that x loses. `Moore G k` says that G has no triangles or 4-cycles, is k-regular, and has a common neighbour for any two distinct nonadjacent vertices. To trust the result, read these definitions and the statements of the theorems. Lean checks the rest.

Lean proves the eigenvalue inequality directly from the matrix equation, without eigenvectors. In places it uses slightly weaker constants than the paper, and it counts exceptional pairs with multiplicity. The statement about σ² = 1 in Corollary 1.3 is not formalised.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
