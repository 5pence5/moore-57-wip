# Lean proofs for paper 21

This directory proves Theorem 1.5 and Lemma 7.1 of [Partial Moore graphs with many branches](../many-branches.pdf), a version of Theorem 1.2 that has the sieve as a hypothesis, and the elementary sieve of Section 9 that removes it (Theorem 1.5(c)). Theorems 1.2, 1.3 and 1.4 themselves are proved by hand in the paper and are **not** proved here.

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom. Everything depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

```lean
theorem branches_of_primePow {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (h4 : p ^ a ≠ 4) :
    HasBranches (p ^ a) ((p ^ a) ^ 8 + 1)

theorem branches_of_log {t k : ℕ} (ht : 3 ≤ t) (hk : 2 ^ (54 * t + 105) < k) : HasBranches t k

theorem branches_of_power_sieve {b K₀ : ℕ} (hS : ∀ K ≥ K₀, Sieve K (K ^ b)) {t n : ℕ} (ht : 3 ≤ t)
    (ht₀ : K₀ ≤ t + 2) (hn : 2 ^ 51 * (t + 2) ^ (3 * b + 48) ≤ n) : HasBranches t (n + 1)

theorem Sv.sieve_pow (K : ℕ) (hK : 2 ^ 512 ≤ K) : Sieve K (K ^ 361)

theorem branches_pow {t n : ℕ} (ht : 3 ≤ t) (hn : 2 ^ 51 * (max (t + 2) (2 ^ 512)) ^ 1131 ≤ n) :
    HasBranches t (n + 1)
```

`HasBranches.mono` gives the same with fewer branches. `Sieve K L` says that any `L` consecutive integers contain one that avoids two given residues modulo each prime below `K`, and one residue modulo 2.

| Paper | Lean name (namespace `Every`) | File |
|---|---|---|
| Definition 1.1 | `OnePath`, `IsPartial`, `HasBranches` | `Graph.lean` |
| Theorem 1.5(a) | `branches_of_primePow` | `Final.lean` |
| Theorem 1.5(b) | `branches_of_log` | `Final.lean` |
| Lemma 2.1 | `build` | `Graph.lean` |
| Lemma 2.2 (shears) | `Shears.bij`, `shear_one`, `Shears.total` | `Shear.lean` |
| The exchange and Lemma 3.1 | `telescope`, `shears`, `effect` | `Exchange.lean` |
| Choosing the vectors | `avoid`, `extend`, `choose_all` | `Choose.lean` |
| The explicit tokens | `gg`, `hh`, `zz`, `par_tok` | `Tokens.lean` |
| The two rounds of transfers | `transfer`, `base_sum` | `Win.lean` |
| Lemma 7.1 (joining) | `join`, `mul` | `Glue.lean`, `Pieces.lean` |
| MacNeish's theorem | `hasOA_of_rough` | `Arrays.lean` |
| Two consecutive sizes, and n = Mu + w | `consec`, `reach` | `Final.lean` |
| Theorem 1.5(c) | `branches_pow` | `SvFinal.lean` |
| The elementary sieve (Section 9) | `Sv.sieve_pow` | `SvFinal.lean` |
| Counting in intervals, Chinese remainder count | `cnt_near`, `cnt_hit`, `count_near` | `SvCount.lean`, `SvHit.lean` |
| Truncated inclusion–exclusion, pointwise | `bonf` | `SvBon.lean` |
| Product over ranges, elementary symmetric sums | `prod_lower`, `esymm_le` | `SvEst.lean` |
| Primes with the same value of log₂ log₂ p | `sum_rg`, `card_rg` | `SvPrimes.lean` |

`HasBranches` is the same definition as in the Lean proof of [paper 12](../../three-branches/lean/README.md). To trust a result, read its statement and the definitions in the first row. Lean checks the rest.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
