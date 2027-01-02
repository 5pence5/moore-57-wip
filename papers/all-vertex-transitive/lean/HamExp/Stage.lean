import HamExp.Good
import HamExp.Helpers

/-! One stage of joining pairs, through reservoirs made of good parts. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma dg_biUnion {ι : Type*} (x : V) (u : Finset ι) (R : ι → Finset V)
    (hR : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (R i) (R j)) :
    (dg G x (u.biUnion R) : ℝ) = ∑ i ∈ u, (dg G x (R i) : ℝ) := by
  simp only [← sum_ad]; rw [sum_biUnion hR]

lemma dg_biUnion_le {ι : Type*} (x : V) (u : Finset ι) (R : ι → Finset V) {D : ℝ}
    (hD : ∀ i ∈ u, (dg G x (R i) : ℝ) ≤ D) : (dg G x (u.biUnion R) : ℝ) ≤ u.card * D := by
  have h1 : dg G x (u.biUnion R) ≤ ∑ i ∈ u, dg G x (R i) := by
    rw [dg, filter_biUnion]; exact card_biUnion_le
  calc (dg G x (u.biUnion R) : ℝ) ≤ ∑ i ∈ u, (dg G x (R i) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _i ∈ u, D := sum_le_sum hD
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- distinct ends next to `v` are neighbours of `v` -/
lemma ends_count {ι : Type*} [Fintype ι] (a b : ι → V) (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j) (v : V) {T : Finset V}
    (hT : ∀ i, (G.Adj v (a i) → a i ∈ T) ∧ (G.Adj v (b i) → b i ∈ T)) :
    (((univ : Finset ι).filter fun i => G.Adj v (a i)).card : ℝ)
      + ((univ : Finset ι).filter fun i => G.Adj v (b i)).card ≤ dg G v T := by
  have h : ((univ : Finset ι).filter fun i => G.Adj v (a i)).card
      + ((univ : Finset ι).filter fun i => G.Adj v (b i)).card ≤ dg G v T := by
    rw [← card_image_of_injective _ ha, ← card_image_of_injective _ hb, ← card_union_of_disjoint]
    · refine card_le_card ?_
      intro y hy
      rcases mem_union.1 hy with hy | hy <;> obtain ⟨i, hi, rfl⟩ := mem_image.1 hy <;>
        have hi' := (mem_filter.1 hi).2
      · exact mem_filter.2 ⟨(hT i).1 hi', hi'⟩
      · exact mem_filter.2 ⟨(hT i).2 hi', hi'⟩
    · rw [Finset.disjoint_left]; intro y hy hy'
      obtain ⟨i, _, rfl⟩ := mem_image.1 hy
      obtain ⟨j, _, h⟩ := mem_image.1 hy'
      exact hab i j h.symm
  exact_mod_cast h

theorem stage {β δ η : ℝ} {e N J n : ℕ} (hβ : 0 < β) (hδ0 : 0 < δ) (hδ : δ ≤ 1) (hη0 : 0 ≤ η)
    (hη : η ≤ δ / 32) (he : 0 < e) (hN : 0 < N) {X Y : Finset V} (hXY : Disjoint X Y)
    (iX : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) (iY : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y)
    (A B : Fin J → Fin N → Finset V) (hA : ∀ j i, A j i ⊆ X) (hB : ∀ j i, B j i ⊆ Y)
    (dA : ∀ j i j' i', (j, i) ≠ (j', i') → Disjoint (A j i) (A j' i'))
    (dB : ∀ j i j' i', (j, i) ≠ (j', i') → Disjoint (B j i) (B j' i'))
    (hgood : ∀ j i i', Good G β δ η e (A j i) (B j i'))
    (hdX : ∀ v ∈ X, ∀ j i, 3 / 4 * (β * e) ≤ dg G v (B j i))
    (hdY : ∀ v ∈ Y, ∀ j i, 3 / 4 * (β * e) ≤ dg G v (A j i))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → V) (ha : ∀ i, a i ∈ X ∪ Y) (hb : ∀ i, b i ∈ X ∪ Y)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (ht : ∀ v ∈ X ∪ Y, (((univ : Finset ι).filter fun i => G.Adj v (a i)).card : ℝ)
      + ((univ : Finset ι).filter fun i => G.Adj v (b i)).card ≤ τ)
    (h1 : τ * (33 / δ * (2 * n + 3)) < N * (β * e) / 2)
    (h2 : 33 / δ * (2 * n + 3) * Fintype.card ι ≤ N * e / 4)
    (h3 : (Fintype.card V : ℝ) < 2 * (1 + δ / 32) ^ n) (h4 : Fintype.card ι < 2 ^ J) :
    ∃ s : ι → Finset V, (∀ i, s i ⊆ (univ.biUnion fun j => univ.biUnion (A j)) ∪
        (univ.biUnion fun j => univ.biUnion (B j)) ∧ (s i).card ≤ 2 * n + 3 ∧ Jn G a b i (s i)) ∧
      ∀ i j, i ≠ j → Disjoint (s i) (s j) := by
  classical
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hAX : ∀ j, univ.biUnion (A j) ⊆ X := fun j => biUnion_subset.2 fun i _ => hA j i
  have hBY : ∀ j, univ.biUnion (B j) ⊆ Y := fun j => biUnion_subset.2 fun i _ => hB j i
  have hdA : ∀ j, ∀ i ∈ (univ : Finset (Fin N)), ∀ i' ∈ (univ : Finset (Fin N)), i ≠ i' →
      Disjoint (A j i) (A j i') := fun j i _ i' _ h => dA j i j i' (by simpa using h)
  have hdB : ∀ j, ∀ i ∈ (univ : Finset (Fin N)), ∀ i' ∈ (univ : Finset (Fin N)), i ≠ i' →
      Disjoint (B j i) (B j i') := fun j i _ i' _ h => dB j i j i' (by simpa using h)
  have hG : ∀ j, Good G β δ η (N * e) (univ.biUnion (A j)) (univ.biUnion (B j)) := by
    intro j
    exact good_union univ univ (A j) (B j) (by simp) (by simp) (hdA j) (hdB j)
      (disjoint_of_subset_left (hAX j) (disjoint_of_subset_right (hBY j) hXY))
      (fun x hx y hy => iX x (hAX j hx) y (hAX j hy)) (fun x hx y hy => iY x (hBY j hx) y (hBY j hy))
      hβ.le hδ (fun i _ i' _ => hgood j i i') hN
  let R : Fin J → Finset V := fun j => univ.biUnion (A j) ∪ univ.biUnion (B j)
  have hRc : ∀ j, (R j).card = 2 * (N * e) := by
    intro j; rw [card_union_of_disjoint (hG j).disj, (hG j).cP, (hG j).cQ]; ring
  set S : ℝ := β * (N * e) with hS
  have hS0 : 0 < S := by positivity
  have hκ : 0 < δ / 8 * S := by positivity
  have hrat : 1 + 2 * (2 * S) / (δ / 8 * S) ≤ 33 / δ := by
    have : 2 * (2 * S) / (δ / 8 * S) = 32 / δ := by field_simp; norm_num
    rw [this]
    have : 1 ≤ 1 / δ := (one_le_div hδ0).2 hδ
    have e1 : 33 / δ = 1 / δ + 32 / δ := by ring
    linarith
  have hrat2 : δ / 8 * S / (2 * (2 * S)) = δ / 32 := by field_simp; norm_num
  have hn3 : (0:ℝ) ≤ 2 * n + 3 := by positivity
  have hend : ∀ v ∈ X ∪ Y, ∀ j, S / 2 ≤ dg G v (R j) := by
    intro v hv j
    have key : ∀ C : Fin N → Finset V, (∀ i ∈ (univ : Finset (Fin N)), ∀ i' ∈ (univ : Finset (Fin N)),
        i ≠ i' → Disjoint (C i) (C i')) → (∀ i, 3 / 4 * (β * e) ≤ dg G v (C i)) →
        univ.biUnion C ⊆ R j → S / 2 ≤ dg G v (R j) := by
      intro C hC hd hsub
      have e1 : (dg G v (univ.biUnion C) : ℝ) ≤ dg G v (R j) := by exact_mod_cast dg_mono G hsub
      rw [dg_biUnion v _ C hC] at e1
      have e2 : ∑ _i : Fin N, 3 / 4 * (β * e) ≤ ∑ i, (dg G v (C i) : ℝ) := sum_le_sum fun i _ => hd i
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e2
      have e3 : (N:ℝ) * (3 / 4 * (β * e)) = 3 / 4 * S := by rw [hS]; ring
      linarith
    rcases mem_union.1 hv with h | h
    · exact key (B j) (hdB j) (hdX v h j) subset_union_right
    · exact key (A j) (hdA j) (hdY v h j) subset_union_left
  have hRXY : ∀ j, R j ⊆ X ∪ Y := fun j => union_subset_union (hAX j) (hBY j)
  obtain ⟨s, hs1, hs2⟩ := join_all G (κ := δ / 8 * S) (Δ := 2 * S) (d := S / 2) (τ := τ) hκ (by positivity)
    n (Fintype.card ι) a b hτ
    (by
      calc τ * ((1 + 2 * (2 * S) / (δ / 8 * S)) * (2 * n + 3)) ≤ τ * (33 / δ * (2 * n + 3)) := by gcongr
        _ < N * (β * e) / 2 := h1
        _ = S / 2 := by rw [hS]; ring)
    J R
    (by
      intro j j' hj
      have a1 : Disjoint (univ.biUnion (A j)) (univ.biUnion (A j')) := by
        rw [disjoint_biUnion_left]; intro i _
        rw [disjoint_biUnion_right]; intro i' _
        exact dA j i j' i' (by simp [hj])
      have a2 : Disjoint (univ.biUnion (B j)) (univ.biUnion (B j')) := by
        rw [disjoint_biUnion_left]; intro i _
        rw [disjoint_biUnion_right]; intro i' _
        exact dB j i j' i' (by simp [hj])
      have a3 : ∀ j j', Disjoint (univ.biUnion (A j)) (univ.biUnion (B j')) := fun j j' =>
        disjoint_of_subset_left (hAX j) (disjoint_of_subset_right (hBY j') hXY)
      simp only [R, disjoint_union_left, disjoint_union_right]
      exact ⟨⟨a1, (a3 j' j).symm⟩, a3 j j', a2⟩)
    (by
      intro j S' hS' hc
      have := (hG j).expand hβ.le hδ0.le hδ hη0 (by positivity) S' hS' hc
      refine le_trans ?_ this
      push_cast
      rw [← hS]
      gcongr
      linarith)
    (by
      intro j v hv
      have h2S : (1 + η) * S ≤ 2 * S := by nlinarith
      rcases mem_union.1 hv with h | h
      · have e1 := (abs_le.1 ((hG j).dP v h)).2
        have e2 : dg G v (R j) ≤ dg G v (univ.biUnion (B j)) := by
          refine card_le_card fun y hy => ?_
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          refine mem_filter.2 ⟨?_, hy2⟩
          rcases mem_union.1 hy1 with h' | h'
          · exact absurd hy2 ((hG j).iP v h y h')
          · exact h'
        have e3 : (dg G v (R j) : ℝ) ≤ dg G v (univ.biUnion (B j)) := by exact_mod_cast e2
        push_cast at e1; rw [← hS] at e1; linarith
      · have e1 := (abs_le.1 ((hG j).dQ v h)).2
        have e2 : dg G v (R j) ≤ dg G v (univ.biUnion (A j)) := by
          refine card_le_card fun y hy => ?_
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          refine mem_filter.2 ⟨?_, hy2⟩
          rcases mem_union.1 hy1 with h' | h'
          · exact h'
          · exact absurd hy2 ((hG j).iQ v h y h')
        have e3 : (dg G v (R j) : ℝ) ≤ dg G v (univ.biUnion (A j)) := by exact_mod_cast e2
        push_cast at e1; rw [← hS] at e1; linarith)
    (by
      intro j
      rw [hRc]
      calc _ ≤ 33 / δ * ((2 * n + 3) * Fintype.card ι) := by gcongr
        _ = 33 / δ * (2 * n + 3) * Fintype.card ι := by ring
        _ ≤ N * e / 4 := h2
        _ = _ := by push_cast; ring)
    (by
      intro j
      rw [hrat2]
      refine lt_of_le_of_lt ?_ h3
      exact_mod_cast card_le_univ _)
    univ (by rwa [card_univ]) (by rw [card_univ])
    (fun j i _ => hend _ (ha i) j) (fun j i _ => hend _ (hb i) j)
    (fun j v hv => ht v (hRXY j hv))
  refine ⟨s, fun i => ⟨(hs1 i (mem_univ _)).1.trans ?_, (hs1 i (mem_univ _)).2⟩,
    fun i j h => hs2 i (mem_univ _) j (mem_univ _) h⟩
  refine biUnion_subset.2 fun j _ => union_subset_union ?_ ?_
  · exact subset_biUnion_of_mem (fun j => univ.biUnion (A j)) (mem_univ j)
  · exact subset_biUnion_of_mem (fun j => univ.biUnion (B j)) (mem_univ j)

end HamExp
