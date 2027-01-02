import Mathlib

/-! Copying vertices of a graph of diameter two. Pure graph theory: the diameter stays two, and
the degree grows only by the number of copied neighbours. -/

open Finset

namespace Copies

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Any two distinct vertices are linked or share a neighbour. -/
def DiamTwo {W : Type*} (G : SimpleGraph W) : Prop :=
  ∀ u v, u ≠ v → G.Adj u v ∨ ∃ z, G.Adj u z ∧ G.Adj z v

/-- `w v` copies of every vertex `v`; copies are linked when their originals are. -/
def copy (G : SimpleGraph V) (w : V → ℕ) : SimpleGraph (Σ v, Fin (w v)) := G.comap Sigma.fst

omit [Fintype V] in
theorem diamTwo_copy (G : SimpleGraph V) (w : V → ℕ) (h : DiamTwo G)
    (h0 : ∀ v, ∃ z, G.Adj v z) (hw : ∀ v, 0 < w v) : DiamTwo (copy G w) := by
  rintro ⟨u, i⟩ ⟨v, j⟩ -
  by_cases e : u = v
  · subst e
    obtain ⟨z, hz⟩ := h0 u
    exact Or.inr ⟨⟨z, ⟨0, hw z⟩⟩, hz, hz.symm⟩
  · rcases h u v e with a | ⟨z, a, b⟩
    · exact Or.inl a
    · exact Or.inr ⟨⟨z, ⟨0, hw z⟩⟩, a, b⟩

omit [DecidableEq V] in
theorem degree_copy (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℕ)
    [DecidableRel (copy G w).Adj] (x : Σ v, Fin (w v)) :
    (copy G w).degree x = ∑ u ∈ G.neighborFinset x.1, w u := by
  have : (copy G w).neighborFinset x = (G.neighborFinset x.1).sigma fun _ => univ := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp [copy]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, this, card_sigma]
  simp

/-- **Copying step.** If `G` has diameter two and degrees at most `k`, and every neighbourhood holds
at most `d` points of `S`, then there is a graph of diameter two with `|V| + |S|` vertices and
degrees at most `k + d`. -/
theorem exists_copy (G : SimpleGraph V) [DecidableRel G.Adj] (h : DiamTwo G)
    (h0 : ∀ v, ∃ z, G.Adj v z) (k d : ℕ) (hk : ∀ v, G.degree v ≤ k) (S : Finset V)
    (hS : ∀ v, (G.neighborFinset v ∩ S).card ≤ d) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
      DiamTwo H ∧ Fintype.card W = Fintype.card V + S.card ∧ ∀ x, H.degree x ≤ k + d := by
  classical
  let w : V → ℕ := fun v => 1 + if v ∈ S then 1 else 0
  refine ⟨_, inferInstance, copy G w, Classical.decRel _, diamTwo_copy G w h h0 (fun v => by simp [w]), ?_, ?_⟩
  · simp [w, sum_add_distrib, Fintype.card_sigma]
  · intro x
    rw [degree_copy]
    have := hS x.1
    have := hk x.1
    simp only [w, sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite_mem,
      SimpleGraph.card_neighborFinset_eq_degree]
    omega

/-- **Limit of the step.** If all degrees are at least `m`, such an `S` has `m |S| ≤ d |V|`. -/
theorem card_le (G : SimpleGraph V) [DecidableRel G.Adj] (m d : ℕ) (hm : ∀ v, m ≤ G.degree v)
    (S : Finset V) (hS : ∀ v, (G.neighborFinset v ∩ S).card ≤ d) :
    m * S.card ≤ d * Fintype.card V := by
  have e : ∑ v, (G.neighborFinset v ∩ S).card = ∑ s ∈ S, G.degree s := by
    have h1 : ∀ v, (G.neighborFinset v ∩ S).card = ∑ s ∈ S, if G.Adj s v then 1 else 0 := by
      intro v
      rw [← card_filter]
      congr 1
      ext s
      simp [G.adj_comm, and_comm]
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp
  calc m * S.card = ∑ _s ∈ S, m := by simp [mul_comm]
    _ ≤ ∑ s ∈ S, G.degree s := sum_le_sum fun s _ => hm s
    _ = ∑ v, (G.neighborFinset v ∩ S).card := e.symm
    _ ≤ ∑ _v : V, d := sum_le_sum fun v _ => hS v
    _ = d * Fintype.card V := by simp [mul_comm]

end Copies

