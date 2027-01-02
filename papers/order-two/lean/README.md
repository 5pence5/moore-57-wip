# Lean proof of paper 17

This directory proves every theorem and corollary of [Automorphisms of order two of strongly regular graphs](../order-two.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom.
One theorem, 6.2, uses two known theorems on finite groups as stated hypotheses (see below); nothing else has an unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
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
| Theorem 6.1(1) | `Prime.coprime_odd`, `Prime.exists_kind` | `Coprime.lean`, `CoprimeGroups.lean` |
| Theorem 6.1(2), 6.1(3) | `Prime.no_mixed`, `Prime.multiplicities` | `Coprime.lean` |
| Theorem 6.2, **from two hypotheses** | `Prime.group_type` | `CoprimeGroups.lean` |

The hypotheses of `Prime.group_type` are `OddOrderTheorem` (Feit and Thompson: finite groups of odd order are solvable) and
`SolvableSplit` (the solvable case of the theorem of Gruenberg and Kegel). Both are known theorems. They are written out at the start of
`CoprimeGroups.lean` and are not proved here.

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

Not formalised: the example on generalised quadrangles and the remarks after Theorem 6.2, the reading of the table of Nelson and Swartz, the names of the groups in it, and the statements about Brouwer's tables. In `Prime.count` a finite abelian group acts, which includes the single automorphism of Theorem 5.1.
