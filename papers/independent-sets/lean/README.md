# Lean proof of paper 15

This directory proves the main theorem of [Independent sets just below the Hoffman bound](../independent-sets.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom
and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

| Paper | Lean name |
|---|---|
| Theorem 1.1 | `no_indep` |
| Lemma 2.1, parts (1), (2) and (3) | `gap_sum`, `gap_sq`, `gap_nbr` |
| No value is negative | `nonneg_of_small` |
| No value exceeds 1 | `le_of_sum` |
| Proposition 2.2, sets with edges | `edges_inside` |
| The six parameter sets in Section 4 | `indep_126`, `indep_209`, `indep_540`, `indep_649`, `indep_826`, `indep_1296` |
| The two families in Section 3 | `indep_family_one`, `indep_family_two` |

Everything is in `IndependentSets.lean`, in the namespace `Coclique`. The theorems use Mathlib's own definition of a strongly regular graph,
`SimpleGraph.IsSRGWith v k l u`, with `l` for λ and `u` for μ. To avoid fractions, they use `d = m v - (k + m) c` for a(k+m) and
`b = m (k - r) - u c` for aμ. To trust the result, read the statements of the theorems. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

Not formalised: the feasibility of the parameters in the two families, the comparison with quadratic counting, the set of size 12 in the
graph on 126 vertices, and the computer searches.
