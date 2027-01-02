# Lean proofs for paper 20

This directory proves the theorems of [Hamilton cycles from few common neighbours](../hamilton-cycles.pdf).

Lean 4 (v4.37.1) with Mathlib (v4.37.1). AI generated all of it, and Jack Eames claims no credit for the mathematics. There is no `sorry`, no added axiom and no unproved hypothesis. Every theorem below depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which `Check.lean` prints.

```lean
theorem isHamiltonian_of_common_le (hv : 3 ≤ Fintype.card V) (hd : ∀ x, d ≤ G.degree x)
    (hμ : ∀ x z, x ≠ z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ)
    (h : (2 * μ + 3) * (Fintype.card V - 1) ≤ 3 * d ^ 2) : G.IsHamiltonian

theorem isHamiltonian_iff (hs : G.IsSRGWith v k l μ) (hc : G.Connected) (hv : 3 ≤ v) :
    G.IsHamiltonian ↔ ¬ Nonempty (Petersen ≃g G)
```

`IsSRGWith`, `IsHamiltonian` and `Connected` are Mathlib's own definitions. To trust the results, read the statements. Lean checks the rest.

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1, few common neighbours | `isHamiltonian_of_common_le` | `CommonNbrs.lean` |
| Theorem 3.2, the version with connectivity | `isHamiltonian_of_connected_free` | `Free.lean` |
| The same when κ and μ are at most d | `isHamiltonian_of_common_le_of_connected` | `CommonNbrs.lean` |
| Proposition 3.1, what a missed vertex costs | `Miss.few` | `CommonNbrs.lean` |
| Theorem 3.4, Hamilton paths | `exists_hamiltonian_path` | `Paths.lean` |
| Theorem 3.5, Hamilton cycles that survive deletions | `many_cycles_sub` | `Count.lean` |
| The same count for any p, with no logarithms | `many_cycles` | `Count.lean` |
| 729 vertices, every degree at least 103 | `isHamiltonian_729` | `CommonNbrs.lean` |
| Theorem 1.2, the whole conjecture | `isHamiltonian_iff` | `TwoAll.lean` |
| Theorem 6.1, μ ≥ 3 | `isHamiltonian_of_three_le` | `Main.lean` |
| Theorem 7.2, μ = 2 | `isHamiltonian_two` | `Two352.lean` |
| Theorem 8.1, μ = 1 with triangles | `isHamiltonian_one` | `OneMain.lean` |
| μ = 1, with or without triangles | `isHamiltonian_or_petersen` | `MooreMain.lean` |
| The Petersen graph has no Hamilton cycle | `petersen_not` | `MoorePetersen.lean` |

The lemmas are in these files of `HamiltonSRG`.

| File | Content |
|---|---|
| `Cycle.lean`, `Miss.lean` | A longest cycle, and what it looks like when it misses a vertex (section 2) |
| `Srg.lean`, `Param.lean` | Counting in strongly regular graphs, integer eigenvalues, b ≥ k, the Hoffman bound |
| `Final.lean`, `Gap.lean`, `Cert.lean` | The count with weights, and a finite check for (162,21,0,3) |
| `TwoSetup.lean` to `TwoWeight.lean` | μ = 2: restarts, switches, weights, and the cases of 16, 56 and 352 vertices (sections 4, 5 and 7) |
| `OneRing.lean` to `OneMain.lean` | μ = 1 with triangles |
| `MooreGraphs.lean`, `MoorePetersen.lean`, `MooreMain.lean` | μ = 1 without triangles |

`HSUnique` proves that the Hoffman–Singleton graph is the only 7-regular graph on 50 vertices without triangles or 4-cycles. The Hamilton cycle in a graph of degree 57 comes from the [Lean files of paper 9](../../cycle-lengths/lean/), which this project uses by path. So keep the two directories in place.

## Differences from the paper

**μ ≥ 3.** `Miss.few` with d = k and b ≥ k settles all parameters except (28,9,0,4), (64,21,0,10), (77,16,0,4) and (162,21,0,3). Those four have short separate arguments. Proposition 5.2 is used only for μ = 2.

**16 vertices.** Give a pair of indices at distance g the weight g − 3 and each index the weight 4. A set with span s then has weight at most 5 + s. In total this gives 140 on one side and at most 130 on the other.

**μ = 1 with triangles.** The construction is shorter than in section 8. Let q = λ + 1. The neighbours of a root r split into t cliques of size q, so k = qt. Order them as a₀, …, a_{k−1} so that consecutive ones are in different cliques. The other neighbours of a_i form a set L_i of T = t − 1 cliques, and a perfect matching M_i joins L_i to L_{i+1}. Following the matchings round gives at most qT disjoint cycles through all the L_i. Put r, a₀ and a₁ into one edge of M₀. Then go through M₁, M₂, … in order. Each matching puts one more a_i on the cycles, whatever the number c of cycles. Write x' for the partner of x.

- c ≥ 2T. Take one edge of M_i on each cycle. By the pigeonhole principle there are four of them with x₃x₁ and x₂x₄ in cliques of L_i and x₁'x₂' in a clique of L_{i+1}. Cut the four edges, use these three clique edges, and close up through a_{i+1}. Four cycles become one.
- T < c < 2T. Two cycles use the same clique of L_i. Cut xx' and yy', and add xy and x', a_{i+1}, y'. Two cycles become one.
- 2 ≤ c ≤ T. Skip M_i. On M_{i+1}, cut one edge on each of two cycles and join them through a_{i+1} and a_{i+2}.
- c = 1. Three vertices of one clique give two edges xx' and yy' of M_i that run in the same direction. Cut them, and add xy and x', a_{i+1}, y'. It stays one cycle.

There are k − 2 steps, and they are enough when 7T ≤ 2qT + 3q. This holds for q ≥ 4, and for q = 3, where T = 6. There is no graph with q = 2.

## Building

Install [elan](https://github.com/leanprover/elan) and run this from this directory. The first command downloads Mathlib, which needs about 8 GB of disk space. The build then takes a few minutes.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```
