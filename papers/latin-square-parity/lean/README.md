# Lean proof of paper 8

This directory proves the two theorems of [Every plausible parity of orthogonal Latin squares occurs](../latin-square-parity.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Lemma 2.1, sign of a linear map of F² | `sign_glPerm` | `Sign.lean` |
| Lemma 3.1, differences span (with one map fixed, which is slightly stronger) | `span_resVec` | `Span.lean` |
| Theorem 1.2, explicit orders qm | `exists_OA_parityVector` | `Explicit.lean` |
| Theorem 1.1, the conjecture of Francetić, Herke and Wanless | `plausible_actual` | `Conjecture.lean` |
| The same for parity vectors, for k ≥ 2 | `eventually_parityVector` | `Conjecture.lean` |
| Check on the definitions: every parity that occurs is plausible | `Actual.plausible` | `Conjecture.lean` |

To trust the result, read `Defs.lean` and the statements of these theorems. Lean checks the rest.
`Defs.lean` follows Definitions 2.1 and 2.3 and the definition of "plausible" in arXiv:1703.04764.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

## Where the Lean proof differs from the paper

- The proof of Lemma 3.1 varies two columns at once, where the paper varies one column and then compares two sets.
- Theorem 1.2 and Theorem 1.1 share one general lemma, `exists_parityVector` in `Sites.lean`.
- The construction for large orders is `exists_parityVector_wilson` in `Products.lean`, and the choice of orders is in
  `Conjecture.lean`.
- Remark 4.2 and the comments after Theorem 1.2 are not formalised.
