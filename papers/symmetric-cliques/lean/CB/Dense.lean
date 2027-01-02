import CB.Join
import CB.Ore

/-!
# Vertex-transitive graphs with an invariant partition into dense blocks

**Theorem.** Let `G` be a finite connected graph with a partition into blocks of size `h`, such that
the automorphisms of `G` that preserve the partition are transitive on the vertices. If every vertex
has at least `(h + 27) / 2` neighbours in its own block, `G` has a Hamilton cycle.
-/

open Finset Classical UniformPaths

namespace CB

/-- In a graph with large degrees, `k` disjoint pairs of vertices can be joined by disjoint paths
through all vertices. -/
lemma dense_cover {W ι : Type} [Fintype W] [Fintype ι] [Nonempty ι] (K : SimpleGraph W) (d : ℕ)
    (hd : ∀ x, d ≤ #{y | K.Adj x y}) (big : Fintype.card W + 3 * Fintype.card ι ≤ 2 * d)
    (s e : ι → W) (hs : Function.Injective s) (he : Function.Injective e)
    (hse : ∀ i j, s i ≠ e j) : ∃ P, Covers K s e P := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set k := Fintype.card ι with hk
  have hk0 : 0 < k := Fintype.card_pos_iff.2 ⟨i₀⟩
  let T : Finset W := univ.image s ∪ univ.image e
  have hT : #T ≤ 2 * k := (card_union_le _ _).trans (by
    have h1 : #(univ.image s) ≤ k := card_image_le
    have h2 : #(univ.image e) ≤ k := card_image_le
    omega)
  let C : ι → Finset W := fun i => ({z | K.Adj (s i) z ∧ K.Adj (e i) z} : Finset W) \ T
  have hC : ∀ i, k ≤ #(C i) := by
    intro i
    have h1 := card_union_add_card_inter ({z | K.Adj (s i) z} : Finset W) {z | K.Adj (e i) z}
    have h2 : #(({z | K.Adj (s i) z} : Finset W) ∪ ({z | K.Adj (e i) z} : Finset W)) ≤ Fintype.card W :=
      card_le_univ _
    have h3 := hd (s i); have h4 := hd (e i)
    rw [← filter_and] at h1
    have h5 := le_card_sdiff T ({z | K.Adj (s i) z ∧ K.Adj (e i) z} : Finset W)
    change k ≤ #(({z | K.Adj (s i) z ∧ K.Adj (e i) z} : Finset W) \ T)
    omega
  obtain ⟨z, hz, hzC⟩ := (all_card_le_biUnion_card_iff_exists_injective C).1 (by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · exact (card_le_univ S).trans ((hC i).trans (card_le_card (subset_biUnion_of_mem C hi))))
  have hz' : ∀ i, K.Adj (s i) (z i) ∧ K.Adj (e i) (z i) ∧ (∀ j, z i ≠ s j) ∧ ∀ j, z i ≠ e j := by
    intro i
    have h1 := hzC i
    simp only [C, T, mem_sdiff, mem_filter, mem_univ, true_and, mem_union, mem_image, not_or,
      not_exists] at h1
    exact ⟨h1.1.1, h1.1.2, fun j h => h1.2.1 j h.symm, fun j h => h1.2.2 j h.symm⟩
  let D : Finset W := (univ.erase i₀).biUnion fun i => {s i, e i, z i}
  have hD : #D ≤ 3 * (k - 1) := by
    refine (card_biUnion_le_card_mul _ _ 3 fun i _ => card_le_three).trans ?_
    rw [card_erase_of_mem (mem_univ _), card_univ, mul_comm]
  have memD : ∀ w, w ∈ D ↔ ∃ i, i ≠ i₀ ∧ (w = s i ∨ w = e i ∨ w = z i) := by
    intro w; simp [D]
  let W' := {w // w ∉ D}
  let K' : SimpleGraph W' := K.comap Subtype.val
  have cW : Fintype.card W' + #D = Fintype.card W := by
    have h1 : Fintype.card W' = #(Dᶜ) := by
      rw [Fintype.card_subtype]; congr 1; ext w; simp
    have := card_compl_add_card D
    omega
  have dW : ∀ x : W', d ≤ #{y | K'.Adj x y} + #D := by
    intro x
    refine (hd x.1).trans ?_
    have h1 : ({y | K.Adj x.1 y} : Finset W) ⊆
        (({y | K'.Adj x y} : Finset W').image Subtype.val) ∪ D := by
      intro y hy
      by_cases hyD : y ∈ D
      · exact mem_union_right _ hyD
      · refine mem_union_left _ (mem_image.2 ⟨⟨y, hyD⟩, ?_, rfl⟩)
        simpa [K'] using hy
    exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have s0 : s i₀ ∉ D := by
    rw [memD]; rintro ⟨i, h, h1 | h1 | h1⟩
    · exact h (hs h1).symm
    · exact hse _ _ h1
    · exact (hz' i).2.2.1 _ h1.symm
  have e0 : e i₀ ∉ D := by
    rw [memD]; rintro ⟨i, h, h1 | h1 | h1⟩
    · exact hse _ _ h1.symm
    · exact h (he h1).symm
    · exact (hz' i).2.2.2 _ h1.symm
  obtain ⟨l, l1, l2, l3, l4, l5⟩ := ore_path _ K' le_rfl (by
    intro x y _ _
    have a := dW x; have b := dW y
    have c : Fintype.card W' + 1 ≤ #{z | K'.Adj x z} + #{z | K'.Adj y z} := by omega
    convert c) ⟨s i₀, s0⟩ ⟨e i₀, e0⟩ (fun h => hse i₀ i₀ (congrArg Subtype.val h))
  let P : ι → List W := fun i => if i = i₀ then l.map Subtype.val else [s i, z i, e i]
  have P0 : P i₀ = l.map Subtype.val := by simp [P]
  have P1 : ∀ i, i ≠ i₀ → P i = [s i, z i, e i] := fun i h => by simp [P, h]
  have mem0 : ∀ w, w ∈ P i₀ ↔ w ∉ D := by
    intro w
    rw [P0, List.mem_map]
    constructor
    · rintro ⟨x, -, rfl⟩; exact x.2
    · intro h; exact ⟨⟨w, h⟩, l5 _, rfl⟩
  have mem1 : ∀ i, i ≠ i₀ → ∀ w, w ∈ P i ↔ w = s i ∨ w = z i ∨ w = e i := fun i h w => by
    rw [P1 i h]; simp
  have inD : ∀ i, i ≠ i₀ → ∀ w, w ∈ P i → w ∈ D := fun i h w hw => by
    rw [memD]; refine ⟨i, h, ?_⟩; have := (mem1 i h w).1 hw; tauto
  refine ⟨P, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · by_cases h : i = i₀
    · subst h; rw [P0, List.isChain_map]; exact l1
    · rw [P1 i h]; simp [(hz' i).1, (hz' i).2.1.symm]
  · by_cases h : i = i₀
    · subst h; rw [P0, List.head?_map, l2]; rfl
    · rw [P1 i h]; rfl
  · by_cases h : i = i₀
    · subst h; rw [P0, List.getLast?_map, l3]; rfl
    · rw [P1 i h]; rfl
  · by_cases h : i = i₀
    · subst h; rw [P0]; exact l4.map Subtype.val_injective
    · rw [P1 i h]
      have a1 := (hz' i).2.2.1 i; have a2 := (hz' i).2.2.2 i
      simp [hse i i, a1.symm, a2]
  · intro i j v hi hj
    by_cases h1 : i = i₀ <;> by_cases h2 : j = i₀
    · rw [h1, h2]
    · subst h1; exact absurd (inD j h2 v hj) ((mem0 v).1 hi)
    · subst h2; exact absurd (inD i h1 v hi) ((mem0 v).1 hj)
    · rw [mem1 _ h1] at hi; rw [mem1 _ h2] at hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with h | h | h
      · exact hs h
      · exact absurd h.symm ((hz' j).2.2.1 _)
      · exact absurd h (hse _ _)
      · exact absurd h ((hz' i).2.2.1 _)
      · exact hz h
      · exact absurd h ((hz' i).2.2.2 _)
      · exact absurd h.symm (hse _ _)
      · exact absurd h.symm ((hz' j).2.2.2 _)
      · exact he h
  · intro v
    by_cases h : v ∈ D
    · obtain ⟨i, h1, h2⟩ := (memD v).1 h
      exact ⟨i, (mem1 i h1 v).2 (by tauto)⟩
    · exact ⟨i₀, (mem0 v).2 h⟩

/-- **Dense blocks.** `π v` is the name of the block of `v`, and `h` is the size of the blocks. -/
theorem dense_blocks {V Q : Type} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (π : V → Q)
    (trans : ∀ x y, ∃ σ : G ≃g G, σ x = y ∧ ∀ u v, π (σ u) = π (σ v) ↔ π u = π v)
    (x₀ : V) (dense : #{y | π y = π x₀} + 27 ≤ 2 * #{y | G.Adj x₀ y ∧ π x₀ = π y}) :
    G.IsHamiltonian := by
  let H : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ π x = π y
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  set h := #{y | π y = π x₀} with hh
  have tr : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y := by
    intro x y
    obtain ⟨σ, h1, h2⟩ := trans x y
    refine ⟨σ.toEquiv, ⟨fun u v => σ.map_adj_iff, fun u v => ?_⟩, h1⟩
    change (G.Adj (σ u) (σ v) ∧ π (σ u) = π (σ v)) ↔ (G.Adj u v ∧ π u = π v)
    rw [h2, σ.map_adj_iff]
  have size : ∀ x, #{y | π y = π x} = h := by
    intro x
    obtain ⟨σ, h1, h2⟩ := trans x₀ x
    symm
    refine card_bij (fun y _ => σ y) ?_ (fun _ _ _ _ h => σ.injective h) ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [← h1]; exact (h2 _ _).2 hy
    · intro y hy
      refine ⟨σ.symm y, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [← h2, h1]; simpa using hy
  have deg : ∀ x, h + 27 ≤ 2 * #{y | H.Adj x y} := by
    intro x
    obtain ⟨σ, hσ, h1⟩ := tr x₀ x
    refine dense.trans (Nat.mul_le_mul_left _ ?_)
    refine card_le_card_of_injOn σ ?_ σ.injective.injOn
    intro y hy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    rw [← h1]; exact (hσ.2 _ _).2 hy
  have sub : ∀ x, ({y | H.Adj x y} : Finset V) ⊆ ({y | π y = π x} : Finset V).erase x := by
    intro x y hy
    simp only [mem_filter, mem_univ, true_and, mem_erase] at hy ⊢
    exact ⟨hy.ne.symm, hy.2.symm⟩
  have hsz : 29 ≤ h := by
    have h1 := card_le_card (sub x₀)
    rw [card_erase_of_mem (by simp), size] at h1
    have := deg x₀; omega
  have hHr : ∀ x y, H.Reachable x y ↔ π x = π y := by
    intro x y
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => rfl
      | cons e _ ih => exact e.2.trans ih
    · intro hxy
      have h1 := card_union_add_card_inter ({z | H.Adj x z} : Finset V) {z | H.Adj y z}
      have h2 : #(({z | H.Adj x z} : Finset V) ∪ ({z | H.Adj y z} : Finset V)) ≤ h := by
        rw [← size x]
        refine card_le_card (union_subset ((sub x).trans (erase_subset _ _)) ?_)
        rw [hxy]; exact (sub y).trans (erase_subset _ _)
      have h3 := deg x; have h4 := deg y
      obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < #(({z | H.Adj x z} : Finset V) ∩ ({z | H.Adj y z} : Finset V)))
      simp only [mem_inter, mem_filter, mem_univ, true_and] at hz
      exact hz.1.reachable.trans hz.2.reachable.symm
  have hreach : ∀ x, #{y | H.Reachable x y} = h := by
    intro x
    rw [← size x]; congr 1; ext y
    simp only [mem_filter, mem_univ, true_and, hHr]; exact eq_comm
  have hg : 0 < h / 12 := by omega
  refine join G H hG (fun x y h => h.1) tr h (h / 12) hg (by omega)
    (fun x => by convert hreach x) ?_
  intro q ι _ _ s e hs he hse hι
  have hι' : Fintype.card ι ≤ 9 := by
    have : h / (h / 12) < 18 := by
      rw [Nat.div_lt_iff_lt_mul hg]; omega
    omega
  have hq : ∀ x, H.connectedComponentMk x = q → Fintype.card {v // H.connectedComponentMk v = q} = h := by
    rintro x rfl
    rw [Fintype.card_subtype, ← hreach x]
    congr 1; ext y
    simp only [mem_filter, mem_univ, true_and]
    exact SimpleGraph.ConnectedComponent.eq.trans ⟨fun h => h.symm, fun h => h.symm⟩
  have hcard := hq _ (s (Classical.arbitrary ι)).2
  refine dense_cover _ ((h + 28) / 2) ?_ (by rw [hcard]; omega) s e hs he hse
  rintro ⟨x, hx⟩
  have h1 : (h + 28) / 2 ≤ #{y | H.Adj x y} := by have := deg x; omega
  refine h1.trans ?_
  refine card_le_card_of_surjOn Subtype.val ?_
  intro y hy
  have hy' : H.Adj x y := by simpa using hy
  exact ⟨⟨y, (SimpleGraph.ConnectedComponent.eq.2 hy'.symm.reachable).trans hx⟩, by simpa using hy',
    rfl⟩

/-- **Cayley graphs.** If the connection set contains at least `(|A| + 27) / 2` elements other than 1
of a subgroup `A`, a connected Cayley graph has a Hamilton cycle. -/
theorem cayley_dense {Γ : Type} [Group Γ] [Fintype Γ] (S : Set Γ) (G : SimpleGraph Γ)
    (hS : ∀ x y, G.Adj x y ↔ x⁻¹ * y ∈ S) (hG : G.Connected) (A : Subgroup Γ)
    (dense : Nat.card A + 27 ≤ 2 * #{a | a ∈ A ∧ a ∈ S}) : G.IsHamiltonian := by
  have hq : ∀ x y : Γ, (x : Γ ⧸ A) = y ↔ x⁻¹ * y ∈ A := fun x y => QuotientGroup.eq
  refine dense_blocks G hG (fun x => (x : Γ ⧸ A)) ?_ 1 ?_
  · intro x y
    refine ⟨⟨Equiv.mulLeft (y * x⁻¹), fun {u v} => ?_⟩, by simp, fun u v => ?_⟩
    · rw [hS, hS]; simp [mul_assoc]
    · change ((y * x⁻¹ * u : Γ) : Γ ⧸ A) = ((y * x⁻¹ * v : Γ) : Γ ⧸ A) ↔ _
      rw [hq, hq]; simp [mul_assoc]
  · have h1 : #{y : Γ | (y : Γ ⧸ A) = (1 : Γ)} = Nat.card A := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext y
      simp only [mem_filter, mem_univ, true_and]
      rw [eq_comm, hq]; simp
    have h2 : #{y : Γ | G.Adj 1 y ∧ ((1 : Γ) : Γ ⧸ A) = y} = #{a | a ∈ A ∧ a ∈ S} := by
      congr 1; ext y
      simp only [mem_filter, mem_univ, true_and]
      rw [hq, hS]; simp [and_comm]
    have h3 : #{y : Γ | (y : Γ ⧸ A) = (1 : Γ)} + 27 ≤
        2 * #{y : Γ | G.Adj 1 y ∧ ((1 : Γ) : Γ ⧸ A) = y} := by rw [h1, h2]; exact dense
    convert h3

end CB
