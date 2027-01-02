import MetricDimension.Matching
import MetricDimension.EmptyBox
import MetricDimension.TernaryGame

/-! The two facts about matchings that the strategies for Latin squares use, from the theorem of Ehard,
Glock and Joos (`MatchingTheorem`), and the bound for squares with a large empty box. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I}

/-- The cells on two lines of different directions: one. -/
lemma one_meet (h : IsLatin L) {d e : Fin 3} (de : d ≠ e) (i j : I) :
    (univ.filter fun x => lab L d x = i ∧ lab L e x = j).card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => ?_
  simp only [mem_filter, mem_univ, true_and] at hx hy
  exact h.lab_inj de (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)

lemma succ_ne : ∀ d : Fin 3, d ≠ d + 1 := by decide

/-- A line has at most `n` cells. -/
lemma line_card (h : IsLatin L) (d : Fin 3) (i : I) :
    (univ.filter fun x => lab L d x = i).card ≤ Fintype.card I := by
  have de : d ≠ d + 1 := by revert d; decide
  rw [← card_univ]
  refine card_le_card_of_injOn (lab L (d + 1)) (fun _ _ => mem_univ _) fun x hx y hy q => ?_
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy
  exact h.lab_inj de (hx.trans hy.symm) q

/-- Two sets of lines in different directions meet in a cell for each pair. -/
lemma box_card (h : IsLatin L) {d e : Fin 3} (de : d ≠ e) (A B : Finset I) :
    A.card * B.card ≤ (univ.filter fun x => lab L d x ∈ A ∧ lab L e x ∈ B).card := by
  rw [← card_product]
  refine card_le_card_of_surjOn (fun x => (lab L d x, lab L e x)) fun q hq => ?_
  obtain ⟨x, h1, h2⟩ := h.meet de q.1 q.2
  simp only [coe_product, Set.mem_prod, mem_coe] at hq
  exact ⟨x, by simp [h1, h2, hq.1, hq.2], by simp [h1, h2]⟩

/-- A set of cells without two on a line. -/
def Partial (L : I → I → I) (M : Finset (I × I)) : Prop := ∀ d, ∀ p ∈ M, ∀ q ∈ M, lab L d p = lab L d q → p = q

/-- The lines of one direction without a cell of `M`. -/
lemma missed {M : Finset (I × I)} (hM : Partial L M) (d : Fin 3) :
    (univ \ M.image (lab L d)).card + M.card = Fintype.card I := by
  rw [card_sdiff_of_subset (subset_univ _), card_image_of_injOn fun p hp q hq e => hM d p hp q hq e, card_univ]
  have : (M.image (lab L d)).card ≤ Fintype.card I := card_le_univ _
  rw [card_image_of_injOn fun p hp q hq e => hM d p hp q hq e] at this
  omega

/-- **Lemma 5.1 of the paper.** If in each direction at least `α n` lines need no probe, then
`(1 - α² + η) n` probes reach all others. -/
theorem cover (T : MatchingTheorem) {α η : ℝ} (ha : 0 < α) (he : 0 < η) :
    ∃ n0 : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (L : I → I → I), IsLatin L → n0 ≤ Fintype.card I →
      ∀ F : Fin 3 → Finset I, (∀ d, α * Fintype.card I ≤ (F d).card) →
        ∃ P : Finset (I × I), (P.card : ℝ) ≤ (1 - α ^ 2 + η) * Fintype.card I ∧
          ∀ d i, i ∉ F d → Seen L P d i := by
  classical
  obtain ⟨n0, H⟩ := nibble T 3 (by norm_num) (show 0 < α ^ 2 by positivity) (show 0 < η / 4 by positivity)
  refine ⟨max n0 1, fun I _ _ L h hn F hF => ?_⟩
  set n := Fintype.card I with hnd
  have n1 : 1 ≤ n := (le_max_right _ _).trans hn
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have a1 : α ≤ 1 := by
    have h1 := hF 0
    have h2 : ((F 0).card : ℝ) ≤ n := by exact_mod_cast card_le_univ _
    by_contra q; push Not at q; nlinarith
  let g : I × I → Finset (Fin 3 × I) := fun x => univ.image fun d => (d, lab L d x)
  have mg : ∀ x d i, (d, i) ∈ g x ↔ lab L d x = i := fun x d i => by simp [g]
  let A : Fin 3 → Finset (I × I) := ![univ, univ.filter fun x => lab L 0 x ∈ F 0 ∧ lab L 2 x ∈ F 2,
    univ.filter fun x => lab L 1 x ∈ F 1 ∧ lab L 2 x ∈ F 2]
  have prod : ∀ d e, α ^ 2 * (n : ℝ) ^ 2 ≤ (F d).card * (F e).card := fun d e => by
    have := mul_le_mul (hF d) (hF e) (by positivity) (by positivity)
    nlinarith
  have cA : ∀ j, α ^ 2 * (n : ℝ) ^ 2 ≤ (A j).card := fun j => by
    fin_cases j
    · show _ ≤ (((univ : Finset (I × I)).card : ℕ) : ℝ)
      rw [card_univ, Fintype.card_prod]; push_cast
      have : α ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (n : ℝ)]
    · exact (prod 0 2).trans (by exact_mod_cast box_card h (by decide) (F 0) (F 2))
    · exact (prod 1 2).trans (by exact_mod_cast box_card h (by decide) (F 1) (F 2))
  obtain ⟨M, dis, hM⟩ := H n ((le_max_left _ _).trans hn) (I × I) (Fin 3 × I) g
    (fun x y e => h.lab_inj (d := 0) (e := 1) (by decide)
      ((mg x 0 _).mp (by rw [e]; exact (mg y 0 _).mpr rfl)) ((mg x 1 _).mp (by rw [e]; exact (mg y 1 _).mpr rfl)))
    (fun x => by
      rw [card_image_of_injective _ fun a b q => (Prod.mk.inj q).1]; simp)
    (fun ⟨d, i⟩ => by simp only [mg]; exact line_card h d i)
    (fun ⟨d, i⟩ ⟨e, j⟩ uv => by
      simp only [mg]
      by_cases de : d = e
      · subst de
        rw [filter_eq_empty_iff.mpr fun x _ q => uv (by rw [← q.1, ← q.2])]; simp
      · exact (one_meet h de i j).trans (by norm_num))
    (by rw [Fintype.card_prod, sq]) A cA
  have pM : Partial L M := fun d p hp q hq e => by
    by_contra c
    exact Finset.disjoint_left.mp (dis p hp q hq c) ((mg p d _).mpr rfl) ((mg q d _).mpr e.symm)
  let X := (M ∩ A 1) \ A 2
  let Y := (M ∩ A 2) \ A 1
  let C := M ∩ A 1 ∩ A 2
  have mA1 : ∀ x, x ∈ A 1 ↔ lab L 0 x ∈ F 0 ∧ lab L 2 x ∈ F 2 := fun x => by simp [A]
  have mA2 : ∀ x, x ∈ A 2 ↔ lab L 1 x ∈ F 1 ∧ lab L 2 x ∈ F 2 := fun x => by simp [A]
  obtain ⟨X', sX, cX⟩ := exists_subset_card_eq (min_le_left X.card Y.card)
  obtain ⟨Y', sY, cY⟩ := exists_subset_card_eq (min_le_right X.card Y.card)
  let φ : X' ≃ Y' := Finset.equivOfCardEq (cX.trans cY.symm)
  choose pr pr1 pr2 using fun x : X' => h.meet (d := 0) (e := 1) (by decide) (lab L 0 (φ x).1) (lab L 1 x.1)
  choose on hon using fun q : Fin 3 × I => (h.meet (d := q.1) (e := q.1 + 1) (succ_ne q.1) q.2 q.2)
  let R := univ.filter fun q : Fin 3 × I => q.2 ∉ M.image (lab L q.1)
  let P := (M \ (C ∪ X' ∪ Y')) ∪ univ.image pr ∪ R.image on
  have cC1 : C.card + X.card = (M ∩ A 1).card := card_inter_add_card_sdiff _ _
  have cC2 : C.card + Y.card = (M ∩ A 2).card := by
    have : C = M ∩ A 2 ∩ A 1 := by simp only [C, inter_assoc, inter_comm (A 1)]
    rw [this]; exact card_inter_add_card_sdiff _ _
  have sXM : X' ⊆ M := fun x hx => (mem_inter.mp (mem_sdiff.mp (sX hx)).1).1
  have sYM : Y' ⊆ M := fun x hx => (mem_inter.mp (mem_sdiff.mp (sY hx)).1).1
  have cU : (C ∪ X' ∪ Y').card = C.card + X'.card + Y'.card := by
    rw [card_union_of_disjoint, card_union_of_disjoint]
    · refine disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (sX h2)).2 (mem_inter.mp h1).2
    · refine disjoint_left.mpr fun x h1 h2 => ?_
      have y2 := (mem_sdiff.mp (sY h2)).2
      rcases mem_union.mp h1 with k | k
      · exact y2 (mem_inter.mp (mem_inter.mp k).1).2
      · exact y2 (mem_inter.mp (mem_sdiff.mp (sX k)).1).2
  have sU : C ∪ X' ∪ Y' ⊆ M := union_subset (union_subset
    (fun x hx => (mem_inter.mp (mem_inter.mp hx).1).1) sXM) sYM
  have cR : R.card = 3 * (n - M.card) := by
    have : R = univ.biUnion fun d : Fin 3 => (univ \ M.image (lab L d)).image fun i => (d, i) := by
      ext ⟨d, i⟩; simp [R]
    rw [this, card_biUnion fun d _ e _ de => disjoint_left.mpr fun x hx hy => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp hx
      obtain ⟨_, _, q⟩ := mem_image.mp hy
      exact de (Prod.mk.inj q).1.symm]
    rw [sum_congr rfl fun d _ => (show _ = n - M.card by
      rw [card_image_of_injective _ fun a b q => (Prod.mk.inj q).2]; have := missed pM d; omega)]
    simp
  have cM : M.card ≤ n := by have := missed pM 0; omega
  have cP : P.card + min (M ∩ A 1).card (M ∩ A 2).card ≤ M.card + 3 * (n - M.card) := by
    have e1 : P.card ≤ (M.card - (C.card + X'.card + Y'.card)) + X'.card + R.card := by
      refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ?_ ?_)) card_image_le)
      · rw [card_sdiff_of_subset sU, cU]
      · exact card_image_le.trans (by rw [card_univ, Fintype.card_coe])
    have e2 := card_le_card sU
    rw [cU] at e2
    omega
  refine ⟨P, ?_, fun d i hi => ?_⟩
  · have m0 := hM 0
    have big : ∀ j, (1 - η / 4) * (α ^ 2 * n) ≤ ((M ∩ A j).card : ℝ) ∨ 1 < η / 4 := fun j => by
      by_cases q : η / 4 ≤ 1
      · left
        refine le_trans ?_ (hM j)
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [le_div_iff₀ (by linarith)]; nlinarith [cA j]
      · exact .inr (not_le.mp q)
    have a2 : α ^ 2 ≤ 1 := by nlinarith
    have cP' : (P.card : ℝ) + min ((M ∩ A 1).card : ℝ) (M ∩ A 2).card ≤ M.card + 3 * (n - M.card) := by
      have := cP
      rw [← Nat.cast_min]
      have e : ((n - M.card : ℕ) : ℝ) = n - M.card := Nat.cast_sub cM
      rw [← e]; exact_mod_cast this
    have m1 : (1 - η / 4) * n ≤ M.card := by
      have : ((A 0).card : ℝ) / n = n := by
        show (((univ : Finset (I × I)).card : ℕ) : ℝ) / n = n
        rw [card_univ, Fintype.card_prod, ← hnd, Nat.cast_mul, mul_div_assoc, div_self (by linarith), mul_one]
      rw [this] at m0
      exact m0.trans (by exact_mod_cast card_le_card inter_subset_left)
    have cM' : (M.card : ℝ) ≤ n := by exact_mod_cast cM
    have mm : (1 - η / 4) * (α ^ 2 * n) ≤ min ((M ∩ A 1).card : ℝ) (M ∩ A 2).card := by
      rcases big 1 with b1 | b1
      · rcases big 2 with b2 | b2
        · exact le_min b1 b2
        · exact le_trans (by nlinarith [show 0 ≤ α ^ 2 * n by positivity]) (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      · exact le_trans (by nlinarith [show 0 ≤ α ^ 2 * n by positivity]) (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have : η / 4 * (α ^ 2 * n) ≤ η / 4 * n := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity); nlinarith
    nlinarith
  · by_cases c : i ∈ M.image (lab L d)
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp c
      by_cases pu : p ∈ C ∪ X' ∪ Y'
      · rcases mem_union.mp pu with pu | pY
        · rcases mem_union.mp pu with pC | pX
          · have := (mA1 p).mp (mem_inter.mp (mem_inter.mp pC).1).2
            have := (mA2 p).mp (mem_inter.mp pC).2
            fin_cases d <;> simp_all
          · have := (mA1 p).mp (mem_inter.mp (mem_sdiff.mp (sX pX)).1).2
            have d1 : d = 1 := by
              fin_cases d
              · exact absurd this.1 hi
              · rfl
              · exact absurd this.2 hi
            subst d1
            exact ⟨pr ⟨p, pX⟩, mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))), pr2 _⟩
        · have := (mA2 p).mp (mem_inter.mp (mem_sdiff.mp (sY pY)).1).2
          have d0 : d = 0 := by
            fin_cases d
            · rfl
            · exact absurd this.1 hi
            · exact absurd this.2 hi
          subst d0
          refine ⟨pr (φ.symm ⟨p, pY⟩), mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))), ?_⟩
          rw [pr1, Equiv.apply_symm_apply]
      · exact ⟨p, mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hp, pu⟩)), rfl⟩
    · exact ⟨on (d, i), mem_union_right _ (mem_image_of_mem _ (by simpa [R] using c)), (hon (d, i)).1⟩

end MetricDimension
