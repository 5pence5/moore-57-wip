# Lean proof of paper 8

This directory proves the theorems of [Every plausible parity of orthogonal Latin squares occurs](../latin-square-parity.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom.
Only `parity_of_sieve_rpow` has an unproved hypothesis, the sieve estimate, which is part of its statement. `parity_pow` uses the elementary sieve `Sv.sieve_pow`, which is proved here, and assumes nothing. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Lemma 2.1, sign of a linear map of F² | `sign_glPerm` | `Sign.lean` |
| Lemma 3.1, differences span (with one map fixed, which is slightly stronger) | `span_resVec` | `Span.lean` |
| Theorem 1.4, explicit orders qm | `exists_OA_parityVector` | `Explicit.lean` |
| Theorem 1.1, the conjecture of Francetić, Herke and Wanless | `plausible_actual` | `Conjecture.lean` |
| The same for parity vectors, for k ≥ 2 | `eventually_parityVector` | `Conjecture.lean` |
| Theorem 1.2, every order N ≥ 2^(8k+9) | `plausible_actual_explicit`, `parity_of_exp_le` | `Growing.lean` |
| Theorem 4.2, from the length of a sieve interval | `parity_of_sieve` | `Growing.lean` |
| Theorem 1.3, the bound N ≥ 32(k+2)^(3β+2) from the sieve estimate | `parity_of_sieve_rpow` | `Growing.lean` |
| The elementary sieve: ℓ(K) ≤ K^361 for K ≥ 2^512 | `Sv.sieve_pow` | `SvFinal.lean` (and `Sv*.lean`) |
| Every parity for N ≥ 32(k+2)^1085 when k+2 ≥ 2^512, nothing assumed | `parity_pow` | `SvFinal.lean` |
| Proposition 4.1, blocks of composite order | `exists_parityVector_wilson_mul` | `WilsonMul.lean` |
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
- All the theorems share one general lemma, `exists_parityVector` in `Sites.lean`.
- `Conjecture.lean` proves Theorem 1.1 a second time, with Dirichlet's theorem, as in the first version of the paper.
- The `Sv*.lean` files are shared with the Lean proof of paper 21.
- The published sieve estimate behind Theorem 1.3, the last step from the bound above to its statement, the remark at the end of
  Section 4 and the comments after Theorem 1.4 are not formalised.
