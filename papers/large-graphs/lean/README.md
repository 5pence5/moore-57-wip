# Lean proof of paper 31

This directory proves most of [Large graphs of fixed diameter for every large degree](../large-graphs.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry` and no added axiom. The theorems depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

Two published theorems are hypotheses. Lean does not prove them.

- `JiaTheorem` in `Jia.lean` is Jia's 1996 theorem on primes in almost all short intervals, as he states it.
- `PrimeGap θ` in `Main.lean` says that there is a prime between x − x^θ and x for all large x. Baker, Harman and Pintz proved it for θ = 0.525. Only the last row of the table uses it.

| Paper | Lean name | File in `DiameterTwo` |
|---|---|---|
| Theorem 1.1 | `diameter_two_of_jia` | `Jia.lean` |
| Theorem 1.2 | `almost_every_degree` | `Almost.lean` |
| Theorem 1.3, with j = D for every odd D | `every_diameter` | `Rates.lean` |
| Theorem 1.4, with i = D − 1 for every even D | `every_bipartite` | `Rates.lean` |
| Proposition 2.2 | `full_two_le`, `product_limit` | `Rates.lean` |
| Statement (2) | `almostAll_of_jia` | `Jia.lean` |
| Proposition 3.1 | `semiprime_below` | `Semiprime.lean` |
| Lemma 4.1 | `exists_regular` | `Regular.lean` |
| Lemma 5.1, even and odd D | `block_even`, `block_odd` | `Rates.lean` |
| The sequence of flags | `chain` | `Flags.lean` |
| Theorem 6.1 | `primePow_bound`, `primePow_regular` | `Main.lean`, `Final.lean` |
| Proposition 6.5 | `copying_limit` | `Final.lean` |
| Copies, all large degrees | `general_bound`, `general_regular` | `Main.lean`, `Final.lean` |

Not in Lean: the better exponents for D = 3 and D = 5 in Theorem 1.3, and for D = 4 and D = 6 in Theorem 1.4. They use generalised quadrangles and hexagons.

To trust the result, read the statements of the theorems and these definitions: `JiaTheorem`, `primesIn`, `HasRegular`, `Good` and `expo`. Lean checks the rest. `HasRegular D n` also allows a graph in which all vertices are linked, which happens only when n = D + 1.

To check it, install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads
Mathlib, which needs about 8 GB of disk space.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
