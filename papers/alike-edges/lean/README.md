# Lean proofs for paper 30

Lean and Mathlib v4.37.1. Build with `lake exe cache get` and then `lake build`. `UniformPaths/Axioms.lean` prints the axioms of each theorem: `propext`, `Classical.choice` and `Quot.sound`.

| Lean name | Statement |
|---|---|
| `distanceRegular_hamiltonian_fixed_diameter` | For each D, every distance-regular graph of diameter at most D with enough vertices has a Hamilton cycle. |
| `distanceRegular_hamiltonian` | There are m and N such that every distance-regular graph with at least N vertices, degree k and D^m ≤ k has a Hamilton cycle. |
| `edgeTransitive_hamiltonian`, `vertexTransitive_hamiltonian` | Theorem 1.3, with unnamed constants and exponents. |
| `distanceRegular_hamiltonian_of_recurrence` | The main case of Theorem 1.2: integer eigenvalues with θ_{i−1} + θ_{i+1} = pθ_i + r and p ≠ ±2. |
| `normal_hamiltonian` | Theorem 6.2, when the expander on the normal subgroup is far from bipartite. |
| `cayley_hamiltonian` | Theorem 1.4. |
| `exists_basis` | Lemma 7.2. |
| `transitive_hamiltonian` | Theorem 7.1, with exponent 2a + 1 where a is the exponent of `PathCover`. |
| `transitive_hamiltonian_bipartite` | Theorem 8.1, with exponent 4a + 3 where a is the exponent of `PathCoverBip`. |

`transitive_hamiltonian` assumes only `PathCover a`. The proof of Theorem 7.1 is in `Match.lean` (Lemma 7.2), `Trail.lean` and `Assemble.lean` (from the chosen edges to the Hamilton cycle), `Orbits.lean` (stages and cuts) and `Transitive.lean`.

`transitive_hamiltonian_bipartite` assumes only `PathCoverBip a`. The proof of Theorem 8.1 is in `Cuts.lean` (Lemma 8.2), `Random.lean` (Lemma 8.3), `Balance.lean` (Hall's theorem), `Double.lean` (the double cover), `Select.lean`, `BipJoin.lean` and `Bipartite.lean`. The numbers differ slightly from the paper.

## What is assumed

Theorems of others appear as hypotheses of these statements. Nothing is added as an axiom.

- `SpectralHam a b` and `SpectralHamBip a b`: Theorem 2.1 of the paper, for graphs that are not bipartite and for bipartite graphs, with the exponents of 1/δ and log n left free. Section 9 proves them on paper.
- `PathCover a`: a special case of Theorem 6.5 of Bradač and Janzer, arXiv 2605.15043.
- `PathCoverBip a`: a special case of Theorem 6.4 of the same paper.
- `ClassWidth c`: a theorem of Liebeck and Shalev (2001) on products of conjugacy classes in finite simple groups.

Not in Lean: section 9, the bipartite case of Theorem 6.2, Theorem 5.1, and the facts about Q-polynomial graphs that Theorem 1.2 takes from the survey.
