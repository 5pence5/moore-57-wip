import MatchingsDRG.Good

/-!
# From cuts to perfect matchings, with Tutte's theorem
-/

open Finset

set_option linter.unusedSectionVars false

namespace MatchingsDRG

lemma ncard_aux {W : Type*} [Finite W] {H : SimpleGraph W} {M : H.Subgraph} (hM : M.IsMatching) :
    M.verts.ncard = 2 * M.coe.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite M.verts
  rw [SimpleGraph.Subgraph.isMatching_iff_forall_degree] at hM
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    ← M.coe.sum_degrees_eq_twice_card_edges]
  simp [hM, Finset.card_univ]

universe w
variable {V : Type w} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- If an even number of vertices remains after deleting `X` and no perfect matching of the rest
exists, some cut `S ⊇ X` leaves at least `|S| - |X| + 2` classes. -/
theorem exists_cut (X : Set V) (hev : Even (Nat.card (Xᶜ : Set V)))
    (hno : ¬ ∃ N : (G.induce Xᶜ).Subgraph, N.IsPerfectMatching) :
    ∃ (C : Type w) (_ : Fintype C) (_ : DecidableEq C) (S : Finset V) (p : V → C),
      IsCut G S p ∧ X ⊆ S ∧ S.card + 2 ≤ Fintype.card C + X.ncard := by
  classical
  rw [SimpleGraph.tutte] at hno
  push Not at hno
  obtain ⟨u, hu⟩ := hno
  unfold SimpleGraph.IsTutteViolator at hu
  set K := ((⊤ : (G.induce Xᶜ).Subgraph).deleteVerts u) with hK
  have hKv : K.verts = uᶜ := by rw [hK]; ext; simp
  -- the number of odd components has the parity of `u`
  have hpar := K.coe.odd_ncard_oddComponents
  have hcard : Nat.card K.verts + u.ncard = Nat.card (Xᶜ : Set V) := by
    rw [hKv, Nat.card_coe_set_eq, add_comm, Set.ncard_add_ncard_compl]
  have h2 : u.ncard + 2 ≤ K.coe.oddComponents.ncard := by
    by_contra hlt
    have he : K.coe.oddComponents.ncard = u.ncard + 1 := by omega
    rw [he] at hpar
    rw [← hcard] at hev
    rcases Nat.even_or_odd u.ncard with h | h
    · have h3 := hpar.1 h.add_one
      exact (Nat.not_even_iff_odd.2 (h3.add_even h)) hev
    · have h3 : ¬ Odd (Nat.card K.verts) := fun h4 =>
        (Nat.not_odd_iff_even.2 h.add_one) (hpar.2 h4)
      exact (Nat.not_even_iff_odd.2 ((Nat.not_odd_iff_even.1 h3).add_odd h)) hev
  have h3 : K.coe.oddComponents.ncard ≤ Nat.card K.coe.ConnectedComponent := Set.ncard_le_card _
  have : Nonempty K.coe.ConnectedComponent := by
    rw [← Finite.card_pos_iff]; omega
  let c0 : K.coe.ConnectedComponent := Classical.arbitrary _
  have hmem : ∀ v (hv : v ∉ X), (⟨v, hv⟩ : (Xᶜ : Set V)) ∉ u →
      (⟨v, hv⟩ : (Xᶜ : Set V)) ∈ K.verts := by
    intro v hv hvu; rw [hKv]; exact hvu
  let S : Finset V := (X ∪ (Subtype.val '' u)).toFinset
  have hS : ∀ v, v ∉ S ↔ ∃ hv : v ∉ X, (⟨v, hv⟩ : (Xᶜ : Set V)) ∉ u := by
    intro v
    simp only [S, Set.mem_toFinset, Set.mem_union, Set.mem_image, Subtype.exists,
      exists_and_right, exists_eq_right, not_or, not_exists]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, b a⟩
    · rintro ⟨a, b⟩; exact ⟨a, fun _ => b⟩
  let p : V → K.coe.ConnectedComponent := fun v =>
    if h : v ∉ X then
      if h' : (⟨v, h⟩ : (Xᶜ : Set V)) ∉ u then K.coe.connectedComponentMk ⟨_, hmem v h h'⟩ else c0
    else c0
  have hp : ∀ v (h : v ∉ X) (h' : (⟨v, h⟩ : (Xᶜ : Set V)) ∉ u),
      p v = K.coe.connectedComponentMk ⟨_, hmem v h h'⟩ := by
    intro v h h'; simp only [p, dite_eq_left h, dite_eq_left h']
  refine ⟨K.coe.ConnectedComponent, Fintype.ofFinite _, Classical.decEq _, S, p, ?_, ?_, ?_⟩
  · constructor
    · intro v w hv hw hvw
      obtain ⟨a, b⟩ := (hS v).1 hv
      obtain ⟨a', b'⟩ := (hS w).1 hw
      rw [hp v a b, hp w a' b']
      apply SimpleGraph.ConnectedComponent.sound
      apply SimpleGraph.Adj.reachable
      exact SimpleGraph.Subgraph.deleteVerts_adj.2 ⟨trivial, b, trivial, b', hvw⟩
    · intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v =>
        obtain ⟨⟨v, hv⟩, hvK⟩ := v
        have hvu : (⟨v, hv⟩ : (Xᶜ : Set V)) ∉ u := by rw [hKv] at hvK; exact hvK
        exact ⟨v, (hS v).2 ⟨hv, hvu⟩, hp v hv hvu⟩
  · intro v hv; simp [S, hv]
  · have h4 : S.card ≤ X.ncard + u.ncard := by
      rw [← Set.ncard_eq_toFinset_card']
      refine (Set.ncard_union_le _ _).trans ?_
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]
    omega

/-- A matching, together with a perfect matching of the other vertices, is a perfect matching. -/
theorem extend {M : G.Subgraph} (hM : M.IsMatching)
    (h : ∃ N : (G.induce M.vertsᶜ).Subgraph, N.IsPerfectMatching) :
    ∃ M' : G.Subgraph, M'.IsPerfectMatching ∧ M ≤ M' := by
  obtain ⟨N, hN⟩ := h
  let f : G.induce M.vertsᶜ →g G := (SimpleGraph.Embedding.induce _).toHom
  have hf : Function.Injective f := Subtype.val_injective
  have hN' := hN.1.map f hf
  have hv : (N.map f).verts = M.vertsᶜ := by
    rw [SimpleGraph.Subgraph.map_verts, hN.2.verts_eq_univ, Set.image_univ]
    exact Subtype.range_coe
  refine ⟨M ⊔ N.map f, ⟨hM.sup hN' ?_, ?_⟩, le_sup_left⟩
  · rw [hM.support_eq_verts, hN'.support_eq_verts, hv]
    exact disjoint_compl_right
  · intro v
    rw [SimpleGraph.Subgraph.verts_sup, hv, Set.union_compl_self]; trivial

/-- A matching with `e` edges covers `2e` vertices. -/
lemma ncard_verts {M : G.Subgraph} (hM : M.IsMatching) : M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  rw [← M.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)]
  exact ncard_aux hM

end MatchingsDRG
