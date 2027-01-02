import CB.Join

/-!
# Vertex-transitive graphs with an invariant partition into cliques

**Theorem.** Let `G` be a finite connected graph and `π` a partition of its vertices into cliques.
Suppose the automorphisms of `G` that preserve the partition are transitive on the vertices, and the
cliques have at least 12 vertices. Then `G` has a Hamilton cycle.

There is no condition on the edges between the cliques, and none that links the degree to the number
of vertices.
-/

open Finset Classical UniformPaths

namespace CB

/-- In a complete graph, disjoint pairs of vertices can be joined by disjoint paths through all
vertices. -/
lemma complete_cover {W ι : Type*} [Fintype W] [Nonempty ι] {K : SimpleGraph W}
    (hK : ∀ x y, x ≠ y → K.Adj x y) (s e : ι → W) (hs : Function.Injective s)
    (he : Function.Injective e) (hse : ∀ i j, s i ≠ e j) : ∃ P, Covers K s e P := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let R : Finset W := {w | (∀ i, w ≠ s i) ∧ ∀ i, w ≠ e i}
  have hR : ∀ w, w ∈ R.toList ↔ (∀ i, w ≠ s i) ∧ ∀ i, w ≠ e i := fun w => by simp [R]
  have chain : ∀ l : List W, l.Nodup → l.IsChain K.Adj := fun l hl =>
    (List.Pairwise.imp (fun h => hK _ _ h) hl).isChain
  let P : ι → List W := fun i => s i :: ((if i = i₀ then R.toList else []) ++ [e i])
  have mem : ∀ i w, w ∈ P i ↔ w = s i ∨ (i = i₀ ∧ w ∈ R.toList) ∨ w = e i := by
    intro i w; by_cases h : i = i₀ <;> simp [P, h]
  have nd : ∀ i, (P i).Nodup := by
    intro i
    by_cases h : i = i₀
    · subst h
      simp only [P, if_pos, List.nodup_cons, List.mem_append, List.mem_singleton, not_or,
        List.nodup_append, true_and, hR, ite_true]
      refine ⟨⟨fun h => h.1 i rfl, hse i i⟩, R.nodup_toList, by simp, ?_⟩
      rintro w hw _ rfl rfl
      exact hw.2 i rfl
    · simpa [P, h] using hse i i
  refine ⟨P, fun i => chain _ (nd i), fun i => rfl, fun i => ?_, nd, ?_, ?_⟩
  · simp only [P]; rw [← List.cons_append, List.getLast?_append]; simp
  · intro i j v hi hj
    rw [mem] at hi hj
    rcases hi with rfl | ⟨rfl, hi⟩ | rfl
    · rcases hj with h | ⟨-, h⟩ | h
      · exact hs h
      · exact absurd rfl (((hR _).1 h).1 i)
      · exact absurd h (hse _ _)
    · rcases hj with rfl | ⟨rfl, h⟩ | rfl
      · exact absurd rfl (((hR _).1 hi).1 j)
      · rfl
      · exact absurd rfl (((hR _).1 hi).2 j)
    · rcases hj with h | ⟨-, h⟩ | h
      · exact absurd h.symm (hse _ _)
      · exact absurd rfl (((hR _).1 h).2 i)
      · exact he h
  · intro v
    by_cases h1 : ∃ i, v = s i
    · obtain ⟨i, rfl⟩ := h1; exact ⟨i, (mem _ _).2 (Or.inl rfl)⟩
    by_cases h2 : ∃ i, v = e i
    · obtain ⟨i, rfl⟩ := h2; exact ⟨i, (mem _ _).2 (Or.inr (Or.inr rfl))⟩
    push Not at h1 h2
    exact ⟨i₀, (mem _ _).2 (Or.inr (Or.inl ⟨rfl, (hR v).2 ⟨h1, h2⟩⟩))⟩

/-- **Cliques of size at least 12.** `π v` is the name of the clique of `v`. -/
theorem clique_blocks {V Q : Type} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (π : V → Q)
    (clique : ∀ x y, x ≠ y → π x = π y → G.Adj x y)
    (trans : ∀ x y, ∃ σ : G ≃g G, σ x = y ∧ ∀ u v, π (σ u) = π (σ v) ↔ π u = π v)
    (size : ∃ x, 12 ≤ #{y | π y = π x}) : G.IsHamiltonian := by
  let H : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ π x = π y
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hHr : ∀ x y, H.Reachable x y ↔ π x = π y := by
    intro x y
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => rfl
      | cons e _ ih => exact e.2.trans ih
    · intro h
      by_cases hxy : x = y
      · rw [hxy]
      · exact SimpleGraph.Adj.reachable (show H.Adj x y from ⟨hxy, h⟩)
  have tr : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y := by
    intro x y
    obtain ⟨σ, h1, h2⟩ := trans x y
    refine ⟨σ.toEquiv, ⟨fun u v => σ.map_adj_iff, fun u v => ?_⟩, h1⟩
    change (σ u ≠ σ v ∧ π (σ u) = π (σ v)) ↔ (u ≠ v ∧ π u = π v)
    rw [h2, σ.injective.ne_iff]
  obtain ⟨x₀, hx₀⟩ := size
  refine join G H hG (fun x y h => clique x y h.1 h.2) tr #{y | π y = π x₀} 1 one_pos (by omega) ?_ ?_
  · intro x
    have h1 := comp_card (K := H) (fun σ (hσ : σ ∈ Sym' G H) => hσ.2) tr x x₀
    have h2 : ({y | π y = π x₀} : Finset V) = ({y | H.Reachable x₀ y} : Finset V) := by
      ext y; simp only [mem_filter, mem_univ, true_and, hHr]; exact eq_comm
    rw [h2]; convert h1
  · intro q ι _ _ s e hs he hse _
    refine complete_cover ?_ s e hs he hse
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    exact ⟨fun h => hxy (Subtype.ext h), (hHr x y).1 (SimpleGraph.ConnectedComponent.eq.1 (hx.trans hy.symm))⟩

/-- **Cayley graphs.** If the connection set contains all elements other than 1 of a subgroup with at
least 12 elements, a connected Cayley graph has a Hamilton cycle. -/
theorem cayley_subgroup {Γ : Type} [Group Γ] [Fintype Γ] (S : Set Γ) (G : SimpleGraph Γ)
    (hS : ∀ x y, G.Adj x y ↔ x⁻¹ * y ∈ S) (hG : G.Connected) (A : Subgroup Γ)
    (hA : ∀ a ∈ A, a ≠ 1 → a ∈ S) (size : 12 ≤ Nat.card A) : G.IsHamiltonian := by
  have hq : ∀ x y : Γ, (x : Γ ⧸ A) = y ↔ x⁻¹ * y ∈ A := fun x y => QuotientGroup.eq
  refine clique_blocks G hG (fun x => (x : Γ ⧸ A)) ?_ ?_ ⟨1, ?_⟩
  · intro x y hxy h
    refine (hS x y).2 (hA _ ((hq x y).1 h) fun h1 => hxy ?_)
    exact (inv_mul_eq_one.1 h1)
  · intro x y
    refine ⟨⟨Equiv.mulLeft (y * x⁻¹), fun {u v} => ?_⟩, by simp, fun u v => ?_⟩
    · rw [hS, hS]; simp [mul_assoc]
    · change ((y * x⁻¹ * u : Γ) : Γ ⧸ A) = ((y * x⁻¹ * v : Γ) : Γ ⧸ A) ↔ _
      rw [hq, hq]; simp [mul_assoc]
  · refine size.trans (le_of_eq ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext y
    simp only [mem_filter, mem_univ, true_and]
    rw [eq_comm, hq]; simp

end CB
