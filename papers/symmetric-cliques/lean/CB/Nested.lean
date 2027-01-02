import CB.Subgroups

/-!
# Unions of subgroups: nested subgroups are allowed

`cayley_subgroups` asks that no subgroup lie inside another. This hypothesis can go: keep only the
largest subgroups. Their number `r'` is at most `r`, so each still has order at least `2 r'`, and
their union is the same. If only one is left, it is the whole group and the graph is complete.
-/

open Finset Classical

namespace CB

variable {Γ : Type} [Group Γ] [Fintype Γ]

/-- **Unions of subgroups, nested subgroups allowed.** -/
theorem cayley_subgroups_nested {ι : Type} [Fintype ι] (H : ι → Subgroup Γ)
    (hr : 2 ≤ Fintype.card ι) (size : ∀ i, 2 * Fintype.card ι ≤ Nat.card (H i))
    (gen : ⨆ i, H i = ⊤) (G : SimpleGraph Γ)
    (hG : ∀ x y, G.Adj x y ↔ x⁻¹ * y ∈ {z : Γ | z ≠ 1 ∧ ∃ i, z ∈ H i}) : G.IsHamiltonian := by
  set T : Finset (Subgroup Γ) := univ.image H with hT
  set M : Finset (Subgroup Γ) := T.filter (fun K => ∀ K' ∈ T, K ≤ K' → K' = K) with hM
  -- every member lies below a maximal one
  have up : ∀ i, ∃ K ∈ M, H i ≤ K := by
    intro i
    have hne : (T.filter (fun K => H i ≤ K)).Nonempty :=
      ⟨H i, mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), le_rfl⟩⟩
    obtain ⟨K, hK, hmax⟩ := exists_max_image _ (fun K : Subgroup Γ => Nat.card K) hne
    obtain ⟨hKT, hiK⟩ := mem_filter.1 hK
    refine ⟨K, mem_filter.2 ⟨hKT, fun K' hK' hle => ?_⟩, hiK⟩
    have h1 := hmax K' (mem_filter.2 ⟨hK', hiK.trans hle⟩)
    exact (Subgroup.eq_of_le_of_card_ge hle h1).symm
  have inT : ∀ K ∈ M, ∃ i, H i = K := fun K hK => by
    obtain ⟨i, -, hi⟩ := mem_image.1 (mem_filter.1 hK).1; exact ⟨i, hi⟩
  have cM : #M ≤ Fintype.card ι :=
    (card_filter_le _ _).trans (card_image_le.trans (by simp))
  have hG' : ∀ x y, G.Adj x y ↔ x⁻¹ * y ∈ {z : Γ | z ≠ 1 ∧ ∃ K : M, z ∈ (K : Subgroup Γ)} := by
    intro x y
    rw [hG]
    constructor
    · rintro ⟨h1, i, hi⟩
      obtain ⟨K, hK, hle⟩ := up i
      exact ⟨h1, ⟨K, hK⟩, hle hi⟩
    · rintro ⟨h1, ⟨K, hK⟩, hz⟩
      obtain ⟨i, rfl⟩ := inT K hK
      exact ⟨h1, i, hz⟩
  have gen' : ⨆ K : M, (K : Subgroup Γ) = ⊤ := by
    rw [eq_top_iff, ← gen]
    refine iSup_le fun i => ?_
    obtain ⟨K, hK, hle⟩ := up i
    exact hle.trans (le_iSup (fun K : M => (K : Subgroup Γ)) ⟨K, hK⟩)
  by_cases h2 : 2 ≤ #M
  · refine cayley_subgroups (fun K : M => (K : Subgroup Γ)) (by simpa using h2) ?_ ?_ gen' G hG'
    · rintro ⟨K, hK⟩
      obtain ⟨i, rfl⟩ := inT K hK
      have := size i
      simp only [Fintype.card_coe]
      omega
    · rintro ⟨K, hK⟩ ⟨K', hK'⟩ hne hle
      exact hne (Subtype.ext ((mem_filter.1 hK).2 K' (mem_filter.1 hK').1 hle).symm)
  · -- one maximal subgroup: it is the whole group, and the graph is complete
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨K, hK, -⟩ := up i₀
    have hsub : M ⊆ {K} := by
      intro K' hK'
      by_contra hne
      have : 2 ≤ #M := by
        have : ({K, K'} : Finset _) ⊆ M := by
          intro x hx; rcases mem_insert.1 hx with rfl | hx
          · exact hK
          · rw [mem_singleton.1 hx]; exact hK'
        have h3 := card_le_card this
        rw [card_pair (Ne.symm (by simpa using hne))] at h3; exact h3
      exact h2 this
    have htop : K = ⊤ := by
      rw [eq_top_iff, ← gen']
      refine iSup_le fun ⟨K', hK'⟩ => ?_
      exact le_of_eq (mem_singleton.1 (hsub hK'))
    have hcomp : G = ⊤ := by
      ext x y
      rw [hG', SimpleGraph.top_adj]
      constructor
      · rintro ⟨h1, -⟩ rfl; exact h1 (by simp)
      · intro hxy
        refine ⟨fun h => hxy (inv_mul_eq_one.1 h), ⟨K, hK⟩, ?_⟩
        change x⁻¹ * y ∈ K
        rw [htop]; exact Subgroup.mem_top _
    rw [hcomp]
    refine SimpleGraph.isHamiltonian_top ?_
    have h1 := size i₀
    have h3 : Nat.card (H i₀) ≤ Nat.card Γ := Subgroup.card_le_card_group _
    rw [Nat.card_eq_fintype_card (α := Γ)] at h3
    omega

end CB
