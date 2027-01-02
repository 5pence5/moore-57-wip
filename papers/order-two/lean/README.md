# Lean proof of paper 17

This directory proves every theorem and corollary of [Automorphisms of order two of strongly regular graphs](../order-two.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `no_free_involution` | `FreeInvolution.lean` |
| Corollary 1.2, groups of automorphisms | `free_group_odd` | `FreeInvolution.lean` |
| Corollary 1.2, as a statement about partial difference sets | `IsPDS.odd_card` | `Cayley.lean` |
| Corollary 3.1, groups of order 216 and 250 | `no_pds_216`, `no_pds_250` | `Cayley.lean` |
| Lemma 2.1 and Theorem 2.2(1) | `moved_parity` | `FixedParity.lean` |
| Theorem 2.2(2) | `fixed_count` | `FixedCount.lean` |
| Theorem 4.1, degree 57 | `no_involution`, `odd_automorphisms` | `Involution.lean` |
| Theorem 4.2, parameters (162, 21, 0, 3) | `G162.no_involution_162` | `Graph162.lean` |
| Theorem 5.1, other primes | `Prime.count` | `PrimeCount.lean` |
| Corollary 5.2, conjugates and centralisers | `Prime.pds_count`, `Prime.centralizer_dvd` | `PrimeCount.lean` |
| Corollary 5.3, centres and nilpotent groups | `Prime.centre`, `Prime.nilpotent` | `PrimeCount.lean` |

All of these except Theorem 4.1 and the partial difference sets use Mathlib's own definition of a strongly regular graph, `SimpleGraph.IsSRGWith n k l m`, with `l` for λ and `m` for μ. The definitions of a
partial difference set (`IsPDS`) and of a Moore graph (`Moore`) are at the start of `Cayley.lean` and `Graph.lean`. To trust the result, read these definitions
and the statements of the theorems. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

Not formalised: the reading of the table of Nelson and Swartz, the names of the groups in it, and the statements about Brouwer's tables. In `Prime.count` a finite abelian `p`-group acts, which includes the single automorphism of Theorem 5.1.
