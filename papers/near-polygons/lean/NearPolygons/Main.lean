import NearPolygons.Excess

/-!
# Graphs close to the bipartite Moore bound

`bipartiteMoore d k = 2 (1 + (d-1) + ⋯ + (d-1)^(k-1))`.
-/

namespace NearPolygons

/-- **The girth problem.** Let `k = 5` or `k ≥ 7`. For every `C` and all large `d`, a graph with all degrees
at least `d` and girth at least `2k` has more than `bipartiteMoore d k + C` vertices. -/
theorem girth_unbounded {k : ℕ} (hk : k = 5 ∨ 7 ≤ k) (C : ℕ) :
    ∃ d₀, ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
      (∀ v, d ≤ G.degree v) → ((2 * k : ℕ) : ℕ∞) ≤ G.egirth →
      bipartiteMoore d k + C < Fintype.card V := by
  obtain ⟨d₀, h⟩ := girth_near (k := k) (by omega) C
  refine ⟨d₀, fun G _ d hd h1 h2 => ?_⟩
  by_contra hcon
  have := (h G d hd h1 h2 (by omega)).2
  omega

/-- **The bipartite diameter problem.** Let `k = 5` or `k ≥ 7`. For every `C` and all large `d`, a connected
bipartite graph with all degrees at most `d` and all distances at most `k` has fewer than
`bipartiteMoore d k - C` vertices. -/
theorem diameter_unbounded {k : ℕ} (hk : k = 5 ∨ 7 ≤ k) (C : ℕ) :
    ∃ d₀, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
      G.IsBipartite → G.Connected → (∀ v, G.degree v ≤ d) → (∀ u v, G.dist u v ≤ k) →
      Fintype.card V + C < bipartiteMoore d k := by
  obtain ⟨d₀, h⟩ := diameter_near (k := k) (by omega) C
  refine ⟨d₀, fun G _ d hd h1 h2 h3 h4 => ?_⟩
  by_contra hcon
  have := (h G d hd h1 h2 h3 h4 (by omega)).2
  omega

/-- **Every `k ≥ 4`, girth.** The number of vertices is the bipartite Moore bound or exceeds it by more than
`C`. -/
theorem girth_gap {k : ℕ} (hk : 4 ≤ k) (C : ℕ) :
    ∃ d₀, ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
      (∀ v, d ≤ G.degree v) → ((2 * k : ℕ) : ℕ∞) ≤ G.egirth →
      Fintype.card V = bipartiteMoore d k ∨ bipartiteMoore d k + C < Fintype.card V := by
  obtain ⟨d₀, h⟩ := girth_near hk C
  refine ⟨d₀, fun G _ d hd h1 h2 => ?_⟩
  by_contra hcon
  push Not at hcon
  exact hcon.1 (h G d hd h1 h2 hcon.2).1

/-- **Every `k ≥ 4`, diameter.** The number of vertices is the bipartite Moore bound or falls short of it by
more than `C`. -/
theorem diameter_gap {k : ℕ} (hk : 4 ≤ k) (C : ℕ) :
    ∃ d₀, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
      G.IsBipartite → G.Connected → (∀ v, G.degree v ≤ d) → (∀ u v, G.dist u v ≤ k) →
      Fintype.card V = bipartiteMoore d k ∨ Fintype.card V + C < bipartiteMoore d k := by
  obtain ⟨d₀, h⟩ := diameter_near hk C
  refine ⟨d₀, fun G _ d hd h1 h2 h3 h4 => ?_⟩
  by_contra hcon
  push Not at hcon
  exact hcon.1 (h G d hd h1 h2 h3 h4 hcon.2).1

end NearPolygons
