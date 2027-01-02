import Cops.Info

/-!
# One update of the guess

The cop holds a guess for the value of `Y` and replaces it by a guess for the value of `Y'`,
knowing the value of `P`. It copies a robber walk that agrees with `P` and with the old guess.
-/

open Finset
open scoped Classical

namespace Cops

variable {Ω V α : Type*} [Fintype Ω] [Fintype V]

/-- The walks that agree with the known value `a` and the guess `y`. -/
noncomputable def sel (P : Ω → α) (Y : Ω → V) (a : α) (y : V) : Finset Ω :=
  univ.filter fun ω => P ω = a ∧ Y ω = y

omit [Fintype V] in
lemma card_sel (P : Ω → α) (Y : Ω → V) (ω : Ω) :
    (#(sel P Y (P ω) (Y ω)) : ℝ) = cs (fun ω => (P ω, Y ω)) ω := by
  unfold cs; congr 2; ext; simp [sel, cell]

/-- The average of `f ω` over the new guess. -/
noncomputable def ker (P : Ω → α) (Y Y' : Ω → V) (f : Ω → V → ℝ) (ω : Ω) (y : V) : ℝ :=
  if (sel P Y (P ω) y).Nonempty then
    (#(sel P Y (P ω) y) : ℝ)⁻¹ * ∑ ω' ∈ sel P Y (P ω) y, f ω (Y' ω')
  else f ω y

/-- The law of the new guess. -/
noncomputable def push (P : Ω → α) (Y Y' : Ω → V) (μ : Ω → V → ℝ) (ω : Ω) (z : V) : ℝ :=
  ∑ y, μ ω y * ker P Y Y' (fun _ x => if x = z then 1 else 0) ω y

omit [Fintype V] in
lemma ker_nonneg (P : Ω → α) (Y Y' : Ω → V) {f : Ω → V → ℝ} (hf : ∀ ω y, 0 ≤ f ω y) (ω : Ω) (y : V) :
    0 ≤ ker P Y Y' f ω y := by
  unfold ker; split_ifs
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _ _)
  · exact hf _ _

lemma sum_push (P : Ω → α) (Y Y' : Ω → V) (μ : Ω → V → ℝ) (f : Ω → V → ℝ) (ω : Ω) :
    ∑ z, push P Y Y' μ ω z * f ω z = ∑ y, μ ω y * ker P Y Y' f ω y := by
  unfold push
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [mul_assoc]
  rw [← mul_sum]
  congr 1
  unfold ker
  split_ifs
  · simp_rw [mul_assoc]
    rw [← mul_sum]
    congr 1
    simp_rw [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun ω' _ => by simp
  · simp

lemma push_nonneg (P : Ω → α) (Y Y' : Ω → V) {μ : Ω → V → ℝ} (hμ : ∀ ω y, 0 ≤ μ ω y) (ω : Ω) (z : V) :
    0 ≤ push P Y Y' μ ω z :=
  sum_nonneg fun _ _ => mul_nonneg (hμ _ _)
    (ker_nonneg _ _ _ (fun _ _ => by split_ifs <;> norm_num) _ _)

lemma push_sum (P : Ω → α) (Y Y' : Ω → V) (μ : Ω → V → ℝ) (ω : Ω) :
    ∑ z, push P Y Y' μ ω z = ∑ y, μ ω y := by
  have := sum_push P Y Y' μ (fun _ _ => 1) ω
  simp only [mul_one] at this
  rw [this]
  refine sum_congr rfl fun y _ => ?_
  unfold ker
  split_ifs with h
  · have : (#(sel P Y (P ω) y) : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    simp [this]
  · simp

lemma push_inv (P : Ω → α) (Y Y' : Ω → V) {μ : Ω → V → ℝ}
    (hμ : ∀ ω ω', P ω = P ω' → μ ω = μ ω') {ω ω' : Ω} (h : P ω = P ω') :
    push P Y Y' μ ω = push P Y Y' μ ω' := by
  funext z; simp only [push, ker, hμ _ _ h, h]

lemma le_push (P : Ω → α) (Y Y' : Ω → V) {μ : Ω → V → ℝ} (h0 : ∀ ω y, 0 ≤ μ ω y)
    (hμ : ∀ ω ω', P ω = P ω' → μ ω = μ ω') (ω : Ω) :
    ∑ ω' ∈ cell (fun ω => (P ω, Y' ω)) ω, μ ω' (Y ω') / cs (fun ω => (P ω, Y ω)) ω' ≤
      push P Y Y' μ ω (Y' ω) := by
  rw [← sum_fiberwise (s := cell _ ω) (g := Y)]
  unfold push
  refine sum_le_sum fun y _ => ?_
  unfold ker
  split_ifs with h
  · have e : ∀ ω' ∈ (cell (fun ω => (P ω, Y' ω)) ω).filter (fun ω' => Y ω' = y),
        μ ω' (Y ω') / cs (fun ω => (P ω, Y ω)) ω' = μ ω y * (#(sel P Y (P ω) y) : ℝ)⁻¹ := by
      intro ω' hω'
      obtain ⟨h1, h2⟩ := mem_filter.1 hω'
      have h3 : P ω' = P ω := congrArg Prod.fst (mem_cell.1 h1)
      rw [← card_sel, h2, h3, hμ _ _ h3, div_eq_mul_inv]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
    have : (cell (fun ω => (P ω, Y' ω)) ω).filter (fun ω' => Y ω' = y) =
        (sel P Y (P ω) y).filter fun ω' => Y' ω' = Y' ω := by
      ext ω'; simp only [mem_filter, mem_cell, sel, mem_univ, true_and, Prod.mk.injEq]; tauto
    rw [this]; exact le_of_eq (by ring)
  · have : (cell (fun ω => (P ω, Y' ω)) ω).filter (fun ω' => Y ω' = y) = ∅ := by
      rw [← not_nonempty_iff_eq_empty]
      rintro ⟨ω', hω'⟩
      obtain ⟨h1, h2⟩ := mem_filter.1 hω'
      exact h ⟨ω', mem_filter.2 ⟨mem_univ _, congrArg Prod.fst (mem_cell.1 h1), h2⟩⟩
    rw [this, sum_empty]
    exact mul_nonneg (h0 _ _) (by dsimp only; split_ifs <;> norm_num)

omit [Fintype V] in
/-- A fixed choice does at least as well as the average. -/
lemma exists_choice (P : Ω → α) (Y Y' : Ω → V) (f : Ω → V → ℝ) :
    ∃ g : α → V → V, (∀ a y, g a y = y ∨ ∃ ω, Y ω = y ∧ Y' ω = g a y) ∧
      ∀ η : Ω → V, (∀ ω ω', P ω = P ω' → η ω = η ω') →
        ∑ ω, ker P Y Y' f ω (η ω) ≤ ∑ ω, f ω (g (P ω) (η ω)) := by
  have hex : ∀ a y, ∃ z, (z = y ∨ ∃ ω, Y ω = y ∧ Y' ω = z) ∧
      ((sel P Y a y).Nonempty → (#(sel P Y a y) : ℝ)⁻¹ * ∑ ω' ∈ sel P Y a y,
        ∑ ω ∈ univ.filter (fun ω => P ω = a), f ω (Y' ω') ≤
          ∑ ω ∈ univ.filter (fun ω => P ω = a), f ω z) ∧
      (¬ (sel P Y a y).Nonempty → z = y) := by
    intro a y
    by_cases h : (sel P Y a y).Nonempty
    · obtain ⟨ω', h1, h2⟩ := exists_max_image (sel P Y a y)
        (fun ω' => ∑ ω ∈ univ.filter (fun ω => P ω = a), f ω (Y' ω')) h
      refine ⟨Y' ω', .inr ⟨ω', (mem_filter.1 h1).2.2, rfl⟩, fun _ => ?_, fun h' => absurd h h'⟩
      have hc : (0 : ℝ) < #(sel P Y a y) := by exact_mod_cast h.card_pos
      rw [inv_mul_le_iff₀ hc, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ h2
    · exact ⟨y, .inl rfl, fun h' => absurd h' h, fun _ => rfl⟩
  choose g h1 h2 h3 using hex
  refine ⟨g, h1, fun η hη => ?_⟩
  rw [← sum_cell_inv P, ← sum_cell_inv P (fun ω => f ω (g (P ω) (η ω)))]
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (inv_pos.2 (cs_pos _ _)).le
  have e1 : ∑ ω' ∈ cell P ω, ker P Y Y' f ω' (η ω') =
      ∑ ω' ∈ cell P ω, ker P Y Y' f ω' (η ω) :=
    sum_congr rfl fun ω' h => by rw [hη _ _ (mem_cell.1 h)]
  have e2 : ∑ ω' ∈ cell P ω, f ω' (g (P ω') (η ω')) = ∑ ω' ∈ cell P ω, f ω' (g (P ω) (η ω)) :=
    sum_congr rfl fun ω' h => by rw [hη _ _ (mem_cell.1 h), mem_cell.1 h]
  rw [e1, e2]
  by_cases h : (sel P Y (P ω) (η ω)).Nonempty
  · refine le_trans (le_of_eq ?_) (h2 _ _ h)
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun ω' hω' => ?_
    have := mem_cell.1 hω'
    rw [ker, this, ite_eq_left h]
  · rw [h3 _ _ h]
    refine le_of_eq (sum_congr rfl fun ω' hω' => ?_)
    rw [ker, mem_cell.1 hω', ite_eq_right h]

end Cops
