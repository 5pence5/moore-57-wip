import Halving.Process

/-!
# Differences of a two-colouring, and the lower limit 7

`sg X w` is `1` on `X` and `-1` off `X`; `df G X w` is the number of neighbours of `w` in `X`
minus the number outside `X`.
-/

open Finset

namespace Halving

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def sg (X : Finset V) (w : V) : ℤ := if w ∈ X then 1 else -1

def df (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (w : V) : ℤ :=
  #(G.neighborFinset w ∩ X) - #(G.neighborFinset w \ X)

def tot (X : Finset V) : ℤ := ∑ w, sg X w

omit [Fintype V] in
lemma sg_sq (X : Finset V) (w : V) : sg X w * sg X w = 1 := by unfold sg; split_ifs <;> rfl

lemma df_eq (X : Finset V) (w : V) : df G X w = ∑ v, G.adjMatrix ℤ w v * sg X v := by
  have : ∑ v, G.adjMatrix ℤ w v * sg X v = ∑ v ∈ G.neighborFinset w, sg X v := by
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.neighborFinset_eq_filter, sum_filter]
  rw [this, ← sum_inter_add_sum_sdiff (G.neighborFinset w) X]
  rw [sum_congr rfl fun v hv => show sg X v = 1 from ite_eq_left (mem_inter.1 hv).2,
    sum_congr rfl fun v (hv : v ∈ G.neighborFinset w \ X) =>
      show sg X v = -1 from ite_eq_right (mem_sdiff.1 hv).2]
  simp [df]; ring

lemma tot_eq (X : Finset V) : tot X = 2 * #X - Fintype.card V := by
  unfold tot sg
  rw [sum_ite, sum_const, sum_const, filter_mem_eq_inter, univ_inter]
  have h1 : #{x | x ∉ X} = #Xᶜ := by congr 1; ext; simp
  have h2 := card_compl_add_card X
  rw [h1]; simp; omega

section
variable (hG : G.IsSRGWith 3250 57 0 1)
include hG

lemma sq_entry (u v : V) : ∑ w, G.adjMatrix ℤ w u * G.adjMatrix ℤ w v =
    (if u = v then 56 else 0) + 1 - G.adjMatrix ℤ u v := by
  have h := congrFun (congrFun (hG.matrix_eq (α := ℤ)) u) v
  rw [sq, Matrix.mul_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.smul_apply] at h
  have e : ∀ w, G.adjMatrix ℤ w u = G.adjMatrix ℤ u w := fun w => by
    simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  simp_rw [e, h]
  by_cases a : u = v
  · subst a; simp
  · by_cases b : G.Adj u v <;> simp [a, b, SimpleGraph.adjMatrix_apply]

/-- `∑ f² = 56 n + T² - ∑ x f`. -/
theorem sum_sq (X : Finset V) :
    ∑ w, df G X w ^ 2 = 56 * 3250 + tot X ^ 2 - ∑ w, sg X w * df G X w := by
  have h1 : ∑ w, df G X w ^ 2 =
      ∑ u, ∑ v, (∑ w, G.adjMatrix ℤ w u * G.adjMatrix ℤ w v) * (sg X u * sg X v) := by
    simp_rw [df_eq, sq, sum_mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
  rw [h1]
  simp_rw [sq_entry hG, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, sg_sq]
  have h2 : ∑ u, ∑ v, 1 * (sg X u * sg X v) = tot X ^ 2 := by
    simp [tot, sq, sum_mul_sum]
  have h3 : ∑ u, ∑ v, G.adjMatrix ℤ u v * (sg X u * sg X v) = ∑ w, sg X w * df G X w := by
    refine sum_congr rfl fun u _ => ?_
    rw [df_eq, mul_sum]; exact sum_congr rfl fun v _ => by ring
  rw [h2, h3]; simp [hG.card]

lemma sum_df (X : Finset V) : ∑ w, df G X w = 57 * tot X := by
  simp_rw [df_eq, tot, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul]; congr 1
  have : ∑ w, G.adjMatrix ℤ w v = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
    push_cast; exact sum_congr rfl fun w _ => by simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  rw [this, hG.regular v]; rfl

/-- `15 (∑ f² - 49 n) = 14 T² + ∑ (7 x - f)²`. -/
theorem key_identity (X : Finset V) :
    15 * (∑ w, df G X w ^ 2 - 49 * 3250) = 14 * tot X ^ 2 + ∑ w, (7 * sg X w - df G X w) ^ 2 := by
  have h : ∑ w, (7 * sg X w - df G X w) ^ 2 =
      49 * 3250 - 14 * ∑ w, sg X w * df G X w + ∑ w, df G X w ^ 2 := by
    have : ∀ w, (7 * sg X w - df G X w) ^ 2 = 49 - 14 * (sg X w * df G X w) + df G X w ^ 2 :=
      fun w => by linear_combination 49 * sg_sq X w
    simp_rw [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]; simp [hG.card]
  have := sum_sq hG X
  rw [h]; linarith

/-- Every two-colouring has a vertex where the two counts differ by at least 7. -/
theorem seven_le (X : Finset V) : ∃ w, 7 ≤ |df G X w| := by
  by_contra! h
  have h1 := key_identity hG X
  have h2 : ∑ w, df G X w ^ 2 ≤ ∑ _w : V, 36 := sum_le_sum fun w _ => by
    have := abs_lt.1 (h w); nlinarith [this.1, this.2]
  have h3 : 0 ≤ ∑ w, (7 * sg X w - df G X w) ^ 2 := sum_nonneg fun w _ => sq_nonneg _
  simp [hG.card] at h2
  nlinarith [sq_nonneg (tot X)]

/-- If no difference exceeds 7, then `X` is a half, and every vertex has exactly 32 neighbours of
its own colour and 25 of the other. -/
theorem seven_eq {X : Finset V} (h : ∀ w, |df G X w| ≤ 7) :
    #X = 1625 ∧ ∀ w, p G X w = if w ∈ X then 32 else 25 := by
  have h1 := key_identity hG X
  have h2 : ∑ w, df G X w ^ 2 ≤ ∑ _w : V, 49 := sum_le_sum fun w _ => by
    have := abs_le.1 (h w); nlinarith [this.1, this.2]
  have h3 : 0 ≤ ∑ w, (7 * sg X w - df G X w) ^ 2 := sum_nonneg fun w _ => sq_nonneg _
  simp [hG.card] at h2
  have h4 : tot X ^ 2 = 0 := by nlinarith [sq_nonneg (tot X)]
  have h5 : ∑ w, (7 * sg X w - df G X w) ^ 2 = 0 := by nlinarith [sq_nonneg (tot X)]
  have h6 : tot X = 0 := by simpa using h4
  refine ⟨?_, fun w => ?_⟩
  · rw [tot_eq, hG.card] at h6; omega
  · have h7 := (sum_eq_zero_iff_of_nonneg fun w _ => sq_nonneg _).1 h5 w (mem_univ _)
    have h8 : 7 * sg X w = df G X w := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h7; linarith
    have h9 := p_compl hG X w
    have h10 := p_le hG X w
    unfold df at h8
    rw [sdiff_eq_inter_compl] at h8
    unfold p at *
    rw [h9] at h8
    unfold sg at h8
    split_ifs at h8 ⊢ <;> omega

end

lemma df_p (hG : G.IsSRGWith 3250 57 0 1) (X : Finset V) (w : V) : df G X w = 2 * p G X w - 57 := by
  have h9 := p_compl hG X w
  have h10 := p_le hG X w
  unfold df; rw [sdiff_eq_inter_compl]; unfold p at *; rw [h9]; omega

end Halving
