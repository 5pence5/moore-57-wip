/-
Real inequalities for the sieve: products, elementary symmetric sums.
-/
import Mathlib

open Finset

namespace MolsParity.Sv

/-- If `0 ≤ f ≤ U ≤ f + N` termwise, the product of the `f` is at least the product of the `U`
less, for each `j`, the product with `N j` in place of `U j`. -/
theorem prod_lower {α : Type*} [DecidableEq α] (s : Finset α) (f U N : α → ℝ)
    (h0 : ∀ j ∈ s, 0 ≤ f j) (h1 : ∀ j ∈ s, f j ≤ U j) (h2 : ∀ j ∈ s, U j ≤ f j + N j) :
    ∏ j ∈ s, U j - ∑ j ∈ s, ∏ i ∈ s, (if i = j then N i else U i) ≤ ∏ j ∈ s, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h0' := fun j hj => h0 j (mem_insert_of_mem hj)
    have h1' := fun j hj => h1 j (mem_insert_of_mem hj)
    have h2' := fun j hj => h2 j (mem_insert_of_mem hj)
    have iha := ih h0' h1' h2'
    have fa := h0 a (mem_insert_self a s)
    have ua := h1 a (mem_insert_self a s)
    have na := h2 a (mem_insert_self a s)
    have hU : 0 ≤ ∏ j ∈ s, U j := prod_nonneg fun j hj => (h0' j hj).trans (h1' j hj)
    have hf : ∏ j ∈ s, f j ≤ ∏ j ∈ s, U j := prod_le_prod₀ h0' h1'
    rw [prod_insert ha, prod_insert ha, sum_insert ha, prod_insert ha, if_pos rfl]
    have e1 : ∏ i ∈ s, (if i = a then N i else U i) = ∏ i ∈ s, U i :=
      prod_congr rfl fun i hi => if_neg fun (e : i = a) => ha (e ▸ hi)
    have e2 : ∑ j ∈ s, ∏ i ∈ insert a s, (if i = j then N i else U i) =
        U a * ∑ j ∈ s, ∏ i ∈ s, (if i = j then N i else U i) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [prod_insert ha, if_neg fun (e : a = j) => ha (e ▸ hj)]
    rw [e1, e2]
    have hS : 0 ≤ ∑ j ∈ s, ∏ i ∈ s, (if i = j then N i else U i) := by linarith
    have : f a * (∏ j ∈ s, U j - ∑ j ∈ s, ∏ i ∈ s, (if i = j then N i else U i)) ≤ f a * ∏ j ∈ s, f j :=
      mul_le_mul_of_nonneg_left iha fa
    nlinarith [mul_le_mul_of_nonneg_right ua hS, mul_le_mul_of_nonneg_right (show U a - f a ≤ N a by linarith) hU]

/-- `∏ (1 - g) · exp (3 ∑ g) ≥ 1` when every `g` lies in `[0, 2/3]`. -/
theorem prod_one_sub {α : Type*} (s : Finset α) (g : α → ℝ) (h0 : ∀ j ∈ s, 0 ≤ g j) (h1 : ∀ j ∈ s, g j ≤ 2 / 3) :
    1 ≤ (∏ j ∈ s, (1 - g j)) * Real.exp (3 * ∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun j hj => h0 j (mem_insert_of_mem hj)) (fun j hj => h1 j (mem_insert_of_mem hj))
    have g0 := h0 a (mem_insert_self a s)
    have g1 := h1 a (mem_insert_self a s)
    rw [prod_insert ha, sum_insert ha, mul_add, Real.exp_add]
    have e : 1 ≤ (1 - g a) * Real.exp (3 * g a) := by
      have := Real.add_one_le_exp (3 * g a)
      nlinarith
    have : 0 ≤ (1 - g a) * Real.exp (3 * g a) := by linarith
    calc (1 : ℝ) ≤ ((1 - g a) * Real.exp (3 * g a)) * ((∏ j ∈ s, (1 - g j)) * Real.exp (3 * ∑ j ∈ s, g j)) := by
          nlinarith
      _ = _ := by ring

/-- Elementary symmetric sum. -/
noncomputable def esymm {α : Type*} (s : Finset α) (g : α → ℝ) (m : ℕ) : ℝ :=
  ∑ S ∈ s.powersetCard m, ∏ p ∈ S, g p

theorem bernoulli (G g : ℝ) (hG : 0 ≤ G) (hg : 0 ≤ g) (m : ℕ) :
    G ^ (m + 1) + (m + 1) * g * G ^ m ≤ (G + g) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 0 ≤ G ^ m := pow_nonneg hG m
    have h2 : 0 ≤ G + g := by linarith
    calc G ^ (m + 2) + ((m + 1 : ℕ) + 1 : ℝ) * g * G ^ (m + 1)
        ≤ (G + g) * (G ^ (m + 1) + (m + 1) * g * G ^ m) := by
          push_cast; rw [pow_succ G (m + 1), pow_succ G m]; nlinarith [mul_nonneg (mul_nonneg hg hg) h1,
            mul_nonneg (mul_nonneg (mul_nonneg hg hg) h1) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      _ ≤ (G + g) * (G + g) ^ (m + 1) := mul_le_mul_of_nonneg_left ih h2
      _ = (G + g) ^ (m + 1 + 1) := by ring

theorem esymm_le {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℝ) (h0 : ∀ j ∈ s, 0 ≤ g j) (m : ℕ) :
    esymm s g m * m.factorial ≤ (∑ j ∈ s, g j) ^ m := by
  induction s using Finset.induction_on generalizing m with
  | empty =>
    cases m with
    | zero => simp [esymm]
    | succ m => rw [esymm, powersetCard_eq_empty.2 (by simp)]; simp
  | insert a s ha ih =>
    have h0' := fun j hj => h0 j (mem_insert_of_mem hj)
    have ga := h0 a (mem_insert_self a s)
    have hG : 0 ≤ ∑ j ∈ s, g j := sum_nonneg h0'
    cases m with
    | zero => simp [esymm]
    | succ m =>
      have e : esymm (insert a s) g (m + 1) = esymm s g (m + 1) + g a * esymm s g m := by
        unfold esymm
        rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
        · congr 1
          refine sum_congr rfl fun S hS => ?_
          rw [prod_insert fun h => ha ((mem_powersetCard.1 hS).1 h)]
        · intro S hS T hT e
          have hS' : a ∉ S := fun h => ha ((mem_powersetCard.1 hS).1 h)
          have hT' : a ∉ T := fun h => ha ((mem_powersetCard.1 hT).1 h)
          rw [← erase_insert hS', ← erase_insert hT', e]
        · rw [disjoint_left]
          intro S hS hS'
          obtain ⟨T, _, rfl⟩ := mem_image.1 hS'
          exact ha ((mem_powersetCard.1 hS).1 (mem_insert_self a T))
      have i1 := ih h0' (m + 1)
      have i2 := ih h0' m
      have f1 : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf : (0 : ℝ) ≤ m.factorial := by positivity
      have he : 0 ≤ esymm s g m := sum_nonneg fun S hS => prod_nonneg fun p hp => h0' p ((mem_powersetCard.1 hS).1 hp)
      rw [e, sum_insert ha, add_comm (g a)]
      refine le_trans ?_ (bernoulli _ _ hG ga m)
      have hm : (0 : ℝ) ≤ m + 1 := by positivity
      calc (esymm s g (m + 1) + g a * esymm s g m) * ((m + 1).factorial : ℝ)
          = esymm s g (m + 1) * (m + 1).factorial + (m + 1) * g a * (esymm s g m * m.factorial) := by
            rw [f1]; ring
        _ ≤ _ := add_le_add i1 (mul_le_mul_of_nonneg_left i2 (mul_nonneg hm ga))

end MolsParity.Sv
