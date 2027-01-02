import VT.Parts

/-!
# Deleting few vertices

In a graph of degree `k` whose automorphisms are transitive on a component, at least `k / 2` vertices
must be deleted to divide the component. This is a weak form of a theorem of Watkins and Mader.
-/

open Finset Classical

namespace VT

open UniformPaths

section mader

variable {U : Type*} [Fintype U] (K : SimpleGraph U)

/-- The neighbours outside `A`. -/
noncomputable def nbr (A : Finset U) : Finset U := {y | y ∉ A ∧ ∃ x ∈ A, K.Adj x y}

/-- The vertices of `D` that are not in `A` and not next to it. -/
noncomputable def rest (D A : Finset U) : Finset U := D \ (A ∪ nbr K A)

variable {K} {A B D : Finset U}

lemma mem_nbr {y : U} : y ∈ nbr K A ↔ y ∉ A ∧ ∃ x ∈ A, K.Adj x y := by simp [nbr]

lemma mem_rest {y : U} : y ∈ rest K D A ↔ y ∈ D ∧ y ∉ A ∧ ∀ x ∈ A, ¬ K.Adj x y := by
  simp only [rest, mem_sdiff, mem_union, mem_nbr, not_or, not_and, not_exists]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2 h.2.1⟩, fun h => ⟨h.1, h.2.1, fun _ => h.2.2⟩⟩

lemma nbr_inter_union : #(nbr K (A ∩ B)) + #(nbr K (A ∪ B)) ≤ #(nbr K A) + #(nbr K B) := by
  have e1 : nbr K (A ∩ B) ∪ nbr K (A ∪ B) ⊆ nbr K A ∪ nbr K B := by
    intro y hy
    rw [mem_union, mem_nbr, mem_nbr] at hy ⊢
    rcases hy with ⟨h, x, hx, hxy⟩ | ⟨h, x, hx, hxy⟩
    · obtain ⟨h1, h2⟩ := mem_inter.1 hx
      rw [mem_inter, not_and_or] at h
      exact h.imp (fun h => ⟨h, x, h1, hxy⟩) fun h => ⟨h, x, h2, hxy⟩
    · rw [mem_union, not_or] at h
      exact (mem_union.1 hx).imp (fun h1 => ⟨h.1, x, h1, hxy⟩) fun h1 => ⟨h.2, x, h1, hxy⟩
  have e2 : nbr K (A ∩ B) ∩ nbr K (A ∪ B) ⊆ nbr K A ∩ nbr K B := by
    intro y hy
    rw [mem_inter, mem_nbr, mem_nbr] at hy ⊢
    obtain ⟨⟨-, x, hx, hxy⟩, h, -⟩ := hy
    obtain ⟨h1, h2⟩ := mem_inter.1 hx
    rw [mem_union, not_or] at h
    exact ⟨⟨h.1, x, h1, hxy⟩, h.2, x, h2, hxy⟩
  have := card_le_card e1
  have := card_le_card e2
  have := card_union_add_card_inter (nbr K (A ∩ B)) (nbr K (A ∪ B))
  have := card_union_add_card_inter (nbr K A) (nbr K B)
  omega

lemma nbr_sub (hD : Closed K D) (hA : A ⊆ D) : nbr K A ⊆ D := by
  intro y hy; obtain ⟨-, x, hx, h⟩ := mem_nbr.1 hy; exact hD x (hA hx) y h

lemma card_split (hD : Closed K D) (hA : A ⊆ D) : #D = #A + #(nbr K A) + #(rest K D A) := by
  have h1 : Disjoint A (nbr K A) := disjoint_left.2 fun y h h' => (mem_nbr.1 h').1 h
  have h2 : A ∪ nbr K A ⊆ D := union_subset hA (nbr_sub hD hA)
  have := card_sdiff_add_card_eq_card h2
  rw [card_union_of_disjoint h1] at this
  unfold rest; omega

lemma nbr_rest (hD : Closed K D) : nbr K (rest K D A) ⊆ nbr K A := by
  intro y hy
  obtain ⟨h1, x, hx, h⟩ := mem_nbr.1 hy
  obtain ⟨h2, h3, h4⟩ := mem_rest.1 hx
  have hyD := hD x h2 y h
  rw [mem_rest] at h1
  have h5 : y ∉ A := fun h5 => h4 y h5 h.symm
  rw [mem_nbr]
  refine ⟨h5, ?_⟩
  by_contra h6
  exact h1 ⟨hyD, h5, fun x hx h => h6 ⟨x, hx, h⟩⟩

lemma rest_anti (h : A ⊆ B) : rest K D B ⊆ rest K D A := by
  intro y hy
  obtain ⟨h1, h2, h3⟩ := mem_rest.1 hy
  exact mem_rest.2 ⟨h1, fun h' => h2 (h h'), fun x hx => h3 x (h hx)⟩

lemma nbr_map (σ : Equiv.Perm U) (hσ : ∀ x y, K.Adj (σ x) (σ y) ↔ K.Adj x y) (A : Finset U) :
    nbr K (A.map σ.toEmbedding) = (nbr K A).map σ.toEmbedding := by
  ext y
  obtain ⟨y, rfl⟩ := σ.surjective y
  simp only [mem_nbr, mem_map_equiv, Equiv.symm_apply_apply]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨x, hx, h⟩; exact ⟨_, hx, by rw [← hσ]; simpa using h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨σ x, by simpa using hx, (hσ _ _).2 h⟩

lemma rest_map (σ : Equiv.Perm U) (hσ : ∀ x y, K.Adj (σ x) (σ y) ↔ K.Adj x y)
    (hD : D.map σ.toEmbedding = D) (A : Finset U) :
    rest K D (A.map σ.toEmbedding) = (rest K D A).map σ.toEmbedding := by
  unfold rest
  rw [nbr_map σ hσ, ← map_union, Finset.map_sdiff, hD]

/-- **Watkins, Mader (weak form).** -/
theorem half_degree (hD : Closed K D) (hconn : ∀ x ∈ D, ∀ y ∈ D, K.Reachable x y)
    (trans : ∀ x ∈ D, ∀ y ∈ D, ∃ σ : Equiv.Perm U, (∀ x y, K.Adj (σ x) (σ y) ↔ K.Adj x y) ∧
      D.map σ.toEmbedding = D ∧ σ x = y) {k : ℕ} (hk : ∀ x ∈ D, k ≤ #{y | K.Adj x y})
    (hA : A ⊆ D) (hne : A.Nonempty) (hR : (rest K D A).Nonempty) : k ≤ 2 * #(nbr K A) := by
  let Fr : Finset (Finset U) := {A | A ⊆ D ∧ A.Nonempty ∧ (rest K D A).Nonempty}
  have mFr : ∀ A, A ∈ Fr ↔ A ⊆ D ∧ A.Nonempty ∧ (rest K D A).Nonempty := fun A => by simp [Fr]
  obtain ⟨A₀, h0, hmin⟩ := exists_min_image Fr (fun A => #(nbr K A)) ⟨A, (mFr A).2 ⟨hA, hne, hR⟩⟩
  set m := #(nbr K A₀) with hm
  obtain ⟨A₁, h1, hsm⟩ := exists_min_image ({A ∈ Fr | #(nbr K A) = m}) card
    ⟨A₀, mem_filter.2 ⟨h0, rfl⟩⟩
  obtain ⟨h1F, h1m⟩ := mem_filter.1 h1
  obtain ⟨a1, a2, a3⟩ := (mFr _).1 h1F
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (hmin A ((mFr A).2 ⟨hA, hne, hR⟩)))
  have small : ∀ B ∈ Fr, #B < #A₁ → m < #(nbr K B) := by
    intro B hB hlt
    refine lt_of_le_of_ne (hmin B hB) fun h => ?_
    have := hsm B (mem_filter.2 ⟨hB, h.symm⟩); omega
  have sp1 := card_split hD a1
  -- the other side
  have R1 : rest K D A₁ ∈ Fr := by
    refine (mFr _).2 ⟨sdiff_subset, a3, ?_⟩
    obtain ⟨x, hx⟩ := a2
    exact ⟨x, mem_rest.2 ⟨a1 hx, fun h => (mem_rest.1 h).2.1 hx,
      fun y hy h => (mem_rest.1 hy).2.2 x hx h.symm⟩⟩
  have R1m : #(nbr K (rest K D A₁)) = m :=
    le_antisymm ((card_le_card (nbr_rest hD)).trans h1m.le) (hmin _ R1)
  have a1R : #A₁ ≤ #(rest K D A₁) := hsm _ (mem_filter.2 ⟨R1, R1m⟩)
  -- a neighbour
  obtain ⟨y, hy⟩ : (nbr K A₁).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    obtain ⟨x, hx⟩ := a2
    obtain ⟨z, hz⟩ := a3
    have cl : Closed K A₁ := by
      intro u hu v huv
      by_contra hv
      have : v ∈ nbr K A₁ := mem_nbr.2 ⟨hv, u, hu, huv⟩
      rw [h] at this; simp at this
    exact (mem_rest.1 hz).2.1 (closed_reach cl hx (hconn x (a1 hx) z (mem_rest.1 hz).1))
  obtain ⟨x, hx⟩ := a2
  obtain ⟨σ, s1, s2, s3⟩ := trans x (a1 hx) y (nbr_sub hD a1 hy)
  set B := A₁.map σ.toEmbedding with hB
  have yB : y ∈ B := by rw [hB, mem_map_equiv, ← s3]; simpa using hx
  have cB : #B = #A₁ := card_map _
  have nB : #(nbr K B) = m := by rw [hB, nbr_map σ s1, card_map, h1m]
  have rB : rest K D B = (rest K D A₁).map σ.toEmbedding := rest_map σ s1 s2 A₁
  have BD : B ⊆ D := by rw [← s2]; exact map_subset_map.2 a1
  have dis : A₁ ∩ B = ∅ := by
    by_contra h
    have hne' : (A₁ ∩ B).Nonempty := nonempty_iff_ne_empty.2 h
    have f1 : A₁ ∩ B ∈ Fr := (mFr _).2 ⟨inter_subset_left.trans a1, hne',
      a3.mono (rest_anti inter_subset_left)⟩
    have f2 : #(A₁ ∩ B) < #A₁ := by
      refine card_lt_card ⟨inter_subset_left, fun h' => ?_⟩
      have h3 : A₁ ⊆ B := h'.trans inter_subset_right
      have h4 : A₁ = B := eq_of_subset_of_card_le h3 cB.le
      exact (mem_nbr.1 hy).1 (h4 ▸ yB)
    have f3 := small _ f1 f2
    have f4 := nbr_inter_union (K := K) (A := A₁) (B := B)
    have f5 : #(nbr K (A₁ ∪ B)) < m := by omega
    have f6 : rest K D (A₁ ∪ B) = ∅ := by
      by_contra h7
      have := hmin (A₁ ∪ B) ((mFr _).2 ⟨union_subset a1 BD, hne'.mono
        (inter_subset_left.trans subset_union_left), nonempty_iff_ne_empty.2 h7⟩)
      omega
    have sp := card_split hD (union_subset a1 BD)
    rw [f6, card_empty] at sp
    have := card_union_add_card_inter A₁ B
    have := card_pos.2 hne'
    omega
  have key : #A₁ ≤ m := by
    by_cases hsub : B ⊆ nbr K A₁
    · rw [← cB, ← h1m]; exact card_le_card hsub
    · set P := B ∩ rest K D A₁ with hP
      have pne : P.Nonempty := by
        obtain ⟨z, hz, hz'⟩ := not_subset.1 hsub
        refine ⟨z, mem_inter.2 ⟨hz, ?_⟩⟩
        have hzA : z ∉ A₁ := fun h => by
          have : z ∈ A₁ ∩ B := mem_inter.2 ⟨h, hz⟩
          rw [dis] at this; simp at this
        exact mem_sdiff.2 ⟨BD hz, by simp [hzA, hz']⟩
      have rBne : (rest K D B).Nonempty := by rw [rB]; exact a3.map
      have f1 : P ∈ Fr := (mFr _).2 ⟨inter_subset_left.trans BD, pne,
        rBne.mono (rest_anti inter_subset_left)⟩
      have f2 : #P < #A₁ := by
        rw [← cB]
        refine card_lt_card ⟨inter_subset_left, fun h' => ?_⟩
        exact (mem_sdiff.1 (mem_inter.1 (h' yB)).2).2 (mem_union_right _ hy)
      have f3 := small _ f1 f2
      have f4 := nbr_inter_union (K := K) (A := B) (B := rest K D A₁)
      have f5 : #(nbr K (B ∪ rest K D A₁)) < m := by rw [hP] at f3; omega
      have f6 : rest K D (B ∪ rest K D A₁) = ∅ := by
        by_contra h7
        have := hmin (B ∪ rest K D A₁) ((mFr _).2 ⟨union_subset BD sdiff_subset,
          ⟨y, mem_union_left _ yB⟩, nonempty_iff_ne_empty.2 h7⟩)
        omega
      rw [← nB]
      refine card_le_card fun z hz => ?_
      have hzB : z ∉ B := fun h => by
        have : z ∈ A₁ ∩ B := mem_inter.2 ⟨hz, h⟩
        rw [dis] at this; simp at this
      refine mem_nbr.2 ⟨hzB, ?_⟩
      by_contra h8
      have : z ∈ rest K D (B ∪ rest K D A₁) := by
        refine mem_rest.2 ⟨a1 hz, ?_, ?_⟩
        · rw [mem_union, not_or]; exact ⟨hzB, fun h => (mem_rest.1 h).2.1 hz⟩
        · intro u hu huz
          rcases mem_union.1 hu with hu | hu
          · exact h8 ⟨u, hu, huz⟩
          · exact (mem_rest.1 hu).2.2 z hz huz.symm
      rw [f6] at this; simp at this
  have : #{z | K.Adj x z} ≤ #A₁ + #(nbr K A₁) := by
    refine (card_le_card fun z hz => ?_).trans (card_union_le _ _)
    have hz := (mem_filter.1 hz).2
    by_cases h : z ∈ A₁
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_nbr.2 ⟨h, x, hx, hz⟩)
  have := hk x (a1 hx)
  omega

end mader

/-- The double cover of `H` stays connected after few vertices are deleted. -/
theorem robust {V : Type} [Fintype V] {G H : SimpleGraph V}
    (trans : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y) {d κ : ℕ} (hreg : ∀ x, #{y | H.Adj x y} = d)
    (hκ : 2 * κ ≤ d) : Robust H κ := by
  intro D a b hab ha hb few X haX hX
  by_contra hbX
  let E : Finset (V × Bool) := {x | (dbl H).Reachable a x}
  have mE : ∀ x, x ∈ E ↔ (dbl H).Reachable a x := fun x => by simp [E]
  let A : Finset (V × Bool) := {x | x ∈ X ∧ x ∈ E ∧ x ∉ D}
  have mA : ∀ x, x ∈ A ↔ x ∈ X ∧ x ∈ E ∧ x ∉ D := fun x => by simp [A]
  have hE : Closed (dbl H) E := fun x hx y hxy => (mE y).2 (((mE x).1 hx).trans hxy.reachable)
  have nA : nbr (dbl H) A ⊆ ({d ∈ D | (dbl H).Reachable a d} : Finset _) := by
    intro y hy
    obtain ⟨h1, x, hx, h⟩ := mem_nbr.1 hy
    obtain ⟨h2, h3, h4⟩ := (mA x).1 hx
    have hyE := hE x h3 y h
    refine mem_filter.2 ⟨?_, (mE y).1 hyE⟩
    by_contra h5
    exact h1 ((mA y).2 ⟨hX x h2 y h5 h, hyE, h5⟩)
  have h1 := half_degree (K := dbl H) (D := E) (A := A) (k := d) hE
    (fun x hx y hy => ((mE x).1 hx).symm.trans ((mE y).1 hy)) (by
      intro x hx y hy
      obtain ⟨σ, hσ, h⟩ := dbl_trans (G := G) (H := H) trans x y
      refine ⟨σ, hσ.2, ?_, h⟩
      refine eq_of_subset_of_card_le (fun z hz => ?_) (card_map _).ge
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hz
      have h2 : (dbl H).Reachable (σ x) (σ u) :=
        (inv_reach (S := Sym' (dbl G) (dbl H)) (fun σ h => h.2) hσ).2
          (((mE x).1 hx).symm.trans ((mE u).1 hu))
      rw [h] at h2
      exact (mE _).2 (((mE y).1 hy).trans h2)) (by
      rintro ⟨x, i⟩ -
      rw [← hreg x]
      refine card_le_card_of_injOn (fun y => (y, !i)) (fun y hy => ?_) (fun _ _ _ _ h => congrArg Prod.fst h)
      have := (mem_filter.1 hy).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this, by simp⟩))
    (fun x hx => ((mA x).1 hx).2.1) ⟨a, (mA a).2 ⟨haX, (mE a).2 .rfl, ha⟩⟩
    ⟨b, mem_rest.2 ⟨(mE b).2 hab, fun h => hbX ((mA b).1 h).1, fun x hx h =>
      hbX (hX x ((mA x).1 hx).1 b hb h)⟩⟩
  have := card_le_card nA
  omega

end VT
