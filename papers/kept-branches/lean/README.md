# Lean proof of paper 35

This directory proves both theorems of [How many branches determine a Moore graph](../kept-branches.pdf), their consequences for symmetries, and the test with integer vectors.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File in `Kept` |
|---|---|---|
| Theorem 1.1, for k ≥ 5 | `extends_free` | `Free.lean` |
| Theorem 1.1 for any k with t > m, when root goes to root | `extends_iso` | `Graph.lean` |
| An isomorphism maps root to root | `root_root` | `Free.lean` |
| Theorem 1.2 and Corollary 1.3 (i), 48 branches | `extends_free48` | `Free48.lean` |
| Corollary 1.3 (ii), that symmetries extend | `extends_aut_48` | `Free48.lean` |
| Theorem 1.2 when root goes to root | `extends_48`, `extends_57'` | `Main48.lean` |
| Facts (1) to (7) of Section 3 | `Sys.pat`, `Sys.miss`, `Sys.spec`, `Sys.gram`, `Sys.meet8`, `Sys.eight8` | `Facts.lean`, `Facts2.lean`, `Main48.lean` |
| The certificates | `Pat.absurd` | `Cases.lean`, `Data0.lean` to `Data7.lean` |
| Lemma 2.1 | `Sys.overlap` | `Core.lean` |
| Statement (1), overlaps 0 or m − 1 | `Sys.overlap_eq` | `Core.lean` |
| Proposition 4.1 | `Sys.short`, `Sys.forced` | `Reveal.lean` |

In the case of equality the Lean proof ends differently from the paper. The statements about degree 7 are not in Lean.

To trust the result, read the statements of the theorems and these definitions. Lean checks the rest.

- `Moore` in `Graph.lean`: a Moore graph of diameter two and degree k.
- `IsKept` in `Graph.lean`: the vertices that are left when the branches of the set E are erased.
- `Sys` in `Core.lean`: a completion seen from the kept leaves. `sys` in `Graph.lean` shows that every Moore graph gives one.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
