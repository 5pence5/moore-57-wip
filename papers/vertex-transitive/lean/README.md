# Lean proofs for "Vertex-transitive graphs in Conway's family"

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no `native_decide`. Every theorem below depends only on Lean's three standard axioms, which `GenMoore/Axioms.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 2.1, the rule about two primes | `TwoValue.no_free` | `FreeSRG.lean` |
| The multiplicity rule used in its proof | `free_mult` | `Free.lean` |
| Lemma 3.1, fixed vertices, without the two divisibilities | `SRG.fixed` | `Conway.lean` |
| Lemma 4.1, a normal subgroup has both primes or neither | `link` | `Link.lean` |
| Such a group is not solvable | `not_solvable_of_link` | `Link.lean` |
| Proposition 4.2 and its consequence, 6,273 vertices | `graph_6273` | `Conway.lean` |
| Proposition 4.2 and its consequence, 494,019 vertices | `graph_494019` | `Conway.lean` |
| Theorem 7.1, the infinite family without triangles | `SRG.rect` | `Rect.lean` |
| Its steps: the degree is one more than a square; no fixed vertices | `SRG.square`, `SRG.no_fixed` | `Rect.lean` |
| Lemma 7.5, a prime above 2t divides the order at most once | `SRG.prime_once` | `RectAll.lean` |
| Lemma 7.6, no group PSL(2, s) with s above 2t | `SRG.no_psl` | `RectAll.lean` |

Not in Lean: everything that uses the classification of finite simple groups (Section 5, Theorems 7.3 and 7.4, and Section 8), the other primes in Proposition 3.2, the details of Section 6, and the density statement in Theorem 7.2. The other files hold supporting lemmas, most of them shared with paper 16.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean GenMoore/Axioms.lean
```
