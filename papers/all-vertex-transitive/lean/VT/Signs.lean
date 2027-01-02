import HamExp.Signs
import HamExp.Split

/-!
# Counting bad signs

Of all choices of signs, few make a given signed sum large. The matrices may depend on the
signs outside a set `T`, if only the signs in `T` are used in the sum.
-/

open Finset Matrix Classical

namespace VT

open HamExp

variable {ι n : Type*} [Fintype ι] [Fintype n]

/-- Numbers: signed sums. -/
theorem bad_numbers (a : ι → ℝ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (h : ∑ i, a i ^ 2 ≤ s) :
    (#{e : ι → Bool | t < |∑ i, sg (e i) * a i|} : ℝ) ≤
      2 * Real.exp (-(t ^ 2 / (2 * s))) * 2 ^ Fintype.card ι := by
  have key : ∀ l : ℝ, ∑ e : ι → Bool, Real.exp (l * ∑ i, sg (e i) * a i) ≤
      2 ^ Fintype.card ι * Real.exp (l ^ 2 * s / 2) := by
    intro l
    have h1 : ∀ e : ι → Bool, Real.exp (l * ∑ i, sg (e i) * a i) =
        ∏ i, Real.exp (l * (sg (e i) * a i)) := fun e => by rw [mul_sum, Real.exp_sum]
    simp only [h1]
    rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ : ι => (univ : Finset Bool))
      (fun i b => Real.exp (l * (sg b * a i)))]
    calc _ ≤ ∏ i : ι, 2 * Real.exp (l ^ 2 * a i ^ 2 / 2) := by
          refine prod_le_prod₀ (fun i _ => sum_nonneg fun b _ => (Real.exp_pos _).le) fun i _ => ?_
          have h2 := Real.cosh_le_exp_half_sq (l * a i)
          rw [Real.cosh_eq] at h2
          simp only [Fintype.sum_bool, sg, if_true, Bool.false_eq_true, if_false]
          rw [show l * (1 * a i) = l * a i by ring, show l * (-1 * a i) = -(l * a i) by ring,
            show l ^ 2 * a i ^ 2 / 2 = (l * a i) ^ 2 / 2 by ring]
          linarith
      _ = 2 ^ Fintype.card ι * Real.exp (l ^ 2 * (∑ i, a i ^ 2) / 2) := by
          rw [prod_mul_distrib, ← Real.exp_sum]; simp [mul_sum, sum_div]
      _ ≤ _ := by gcongr
  set l := t / s with hl
  have hl0 : 0 ≤ l := div_nonneg ht hs.le
  have h1 := key l
  have h2 := key (-l)
  have h3 : ∀ e ∈ ({e : ι → Bool | t < |∑ i, sg (e i) * a i|} : Finset (ι → Bool)), Real.exp (l * t) ≤
      Real.exp (l * ∑ i, sg (e i) * a i) + Real.exp (-l * ∑ i, sg (e i) * a i) := by
    intro e he
    have he := (mem_filter.1 he).2
    rcases lt_abs.1 he with h | h
    · have : Real.exp (l * t) ≤ Real.exp (l * ∑ i, sg (e i) * a i) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h.le hl0)
      have := Real.exp_pos (-l * ∑ i, sg (e i) * a i); linarith
    · have : Real.exp (l * t) ≤ Real.exp (-l * ∑ i, sg (e i) * a i) :=
        Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h.le hl0])
      have := Real.exp_pos (l * ∑ i, sg (e i) * a i); linarith
  have h4 := card_nsmul_le_sum _ _ _ h3
  rw [nsmul_eq_mul] at h4
  have h5 := h4.trans (sum_le_univ_sum_of_nonneg fun e => by positivity)
  rw [sum_add_distrib] at h5
  have e1 : (-l) ^ 2 * s / 2 = l ^ 2 * s / 2 := by ring
  rw [e1] at h2
  have e2 : Real.exp (l ^ 2 * s / 2) = Real.exp (-(t ^ 2 / (2 * s))) * Real.exp (l * t) := by
    rw [← Real.exp_add]; congr 1; rw [hl]; field_simp; ring
  rw [e2] at h1 h2
  have h6 := Real.exp_pos (l * t)
  refine le_of_mul_le_mul_right ?_ h6
  nlinarith

/-- Numbers, with the bound in the form `√(8 p s)`. -/
theorem bad_numbers' (a : ι → ℝ) {s : ℝ} (h : ∑ i, a i ^ 2 ≤ s) (p : ℕ) :
    (#{e : ι → Bool | √(8 * p * s) < |∑ i, sg (e i) * a i|} : ℝ) ≤
      2 * Real.exp (-(4 * p)) * 2 ^ Fintype.card ι := by
  have s0 : 0 ≤ s := (sum_nonneg fun i _ => sq_nonneg _).trans h
  rcases s0.eq_or_lt with h0 | h0
  · have : ∀ i, a i = 0 := by
      intro i
      have h1 := single_le_sum (f := fun i => a i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg (a i)))
    have e0 : ({e : ι → Bool | √(8 * p * s) < |∑ i, sg (e i) * a i|} : Finset (ι → Bool)) = ∅ :=
      filter_eq_empty_iff.2 fun e _ => by
        simp only [this, mul_zero, sum_const_zero, abs_zero, not_lt]; exact Real.sqrt_nonneg _
    rw [e0]; simp only [card_empty, Nat.cast_zero]; positivity
  · refine (bad_numbers a (Real.sqrt_nonneg _) h0 h).trans (le_of_eq ?_)
    rw [Real.sq_sqrt (by positivity)]; congr 3; field_simp; ring

/-- Matrices. -/
theorem bad_signs (A : (ι → Bool) → ι → Matrix n n ℝ) (T : ι → Prop)
    (hdep : ∀ e e', (∀ i, ¬ T i → e i = e' i) → A e = A e') (h0 : ∀ e i, ¬ T i → A e i = 0)
    (hA : ∀ e i, (A e i).IsSymm) {s : ℝ} (hs : 0 < s)
    (hV : ∀ e x, qf (∑ i, A e i * A e i) x ≤ s * (x ⬝ᵥ x)) {p : ℕ} (hp0 : p ≠ 0) :
    (#{e : ι → Bool | ∃ x, √(8 * p * s) * (x ⬝ᵥ x) < |qf (S (A e) e) x|} : ℝ) ≤
      Fintype.card n / 4 ^ p * 2 ^ Fintype.card ι := by
  have hpp : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  let tr : (ι → Bool) → ℝ := fun e => trace (S (A e) e ^ (2 * p))
  have tr0 : ∀ e, 0 ≤ tr e := by
    intro e
    have hg : S (A e) e ^ (2*p) = (S (A e) e ^ p)ᵀ * (S (A e) e ^ p) := by
      rw [transpose_pow, (S_symm (hA e) e).eq, two_mul, pow_add]
    simp only [tr]
    rw [hg, trace_mul_comm]
    exact sum_nonneg fun i _ => by
      rw [diag_apply, Matrix.mul_apply]
      exact sum_nonneg fun j _ => by rw [transpose_apply]; exact mul_self_nonneg _
  let τ : (ι → Bool) → (ι → Bool) → (ι → Bool) := fun g e i => if T i then (e i == g i) else e i
  have ττ : ∀ g e, τ g (τ g e) = e := by
    intro g e; funext i; simp only [τ]; split_ifs <;> cases e i <;> cases g i <;> rfl
  let τE : ∀ g : ι → Bool, (ι → Bool) ≃ (ι → Bool) := fun g => ⟨τ g, τ g, ττ g, ττ g⟩
  have h1 : ∀ g, ∑ e, tr e = ∑ e, tr (τ g e) := fun g => ((τE g).sum_comp tr).symm
  have sgx : ∀ a b : Bool, sg (a == b) = sg a * sg b := by intro a b; cases a <;> cases b <;> simp [sg]
  have h2 : ∀ g e, tr (τ g e) = trace (S (fun i => sg (e i) • A e i) g ^ (2 * p)) := by
    intro g e
    have : A (τ g e) = A e := hdep _ _ fun i hi => by simp [τ, hi]
    have h5 : S (A e) (τ g e) = S (fun i => sg (e i) • A e i) g := by
      show ∑ i, sg (τ g e i) • A e i = ∑ i, sg (g i) • (sg (e i) • A e i)
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : T i
      · simp only [τ, hi, if_true, sgx, smul_smul]; rw [mul_comm]
      · simp [h0 e i hi]
    simp only [tr, this, h5]
  have h3 : ∀ e, ∑ g, tr (τ g e) ≤ (2 * p * s) ^ p * (Fintype.card n * 2 ^ Fintype.card ι) := by
    intro e
    simp only [h2]
    refine trace_moment (fun i => ?_) hs.le (fun x => ?_) p p le_rfl
    · unfold Matrix.IsSymm; rw [transpose_smul, (hA e i).eq]
    · have h5 : ∑ i, (sg (e i) • A e i) * (sg (e i) • A e i) = ∑ i, A e i * A e i :=
        Finset.sum_congr rfl fun i _ => by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sg_sq, one_smul]
      rw [h5]; exact hV e x
  have h4 : 2 ^ Fintype.card ι * ∑ e, tr e ≤
      2 ^ Fintype.card ι * ((2 * p * s) ^ p * (Fintype.card n * 2 ^ Fintype.card ι)) := by
    calc _ = ∑ g : ι → Bool, ∑ e, tr e := by simp
      _ = ∑ g, ∑ e, tr (τ g e) := sum_congr rfl fun g _ => h1 g
      _ = ∑ e, ∑ g, tr (τ g e) := sum_comm
      _ ≤ ∑ _e : ι → Bool, _ := sum_le_sum fun e _ => h3 e
      _ = _ := by simp
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  have h6 : ∀ e ∈ ({e : ι → Bool | ∃ x, √(8 * p * s) * (x ⬝ᵥ x) < |qf (S (A e) e) x|} :
      Finset (ι → Bool)), (8 * p * s) ^ p ≤ tr e := by
    intro e he
    have := trace_gt (S_symm (hA e) e) (Real.sqrt_nonneg _) hp0 (mem_filter.1 he).2
    rw [pow_mul, Real.sq_sqrt (by positivity)] at this
    exact this.le
  have h7 := card_nsmul_le_sum _ _ _ h6
  rw [nsmul_eq_mul] at h7
  have h8 := (h7.trans (sum_le_univ_sum_of_nonneg tr0)).trans h5
  have h9 : 0 < (2 * p * s) ^ p := by positivity
  have e8 : (8 * (p:ℝ) * s) ^ p = (2 * p * s) ^ p * 4 ^ p := by rw [← mul_pow]; congr 1; ring
  rw [e8] at h8
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ h9
  generalize (2 * (p:ℝ) * s) ^ p = K at h8 ⊢
  refine le_trans (le_of_eq ?_) h8
  ring

end VT
