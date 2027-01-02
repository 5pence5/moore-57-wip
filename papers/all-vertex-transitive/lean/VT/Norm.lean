import VT.Signs

/-!
# Weighted norms, and one random change of the row weights

`Nm M P Q μ ω ν`: the matrix `M` on `P × Q`, with weights `μ` on the rows and `ω` on the columns, has
norm at most `ν`.
-/

open Finset Matrix Classical

namespace VT

open HamExp

variable {V : Type*} [Fintype V]

def Nm (M : V → V → ℝ) (P Q : Finset V) (μ ω : V → ℝ) (ν : ℝ) : Prop :=
  ∀ g : V → ℝ, ∑ u ∈ P, μ u * (∑ v ∈ Q, ω v * M u v * g v) ^ 2 ≤ ν ^ 2 * ∑ v ∈ Q, ω v * g v ^ 2

variable {M : V → V → ℝ} {P Q : Finset V} {μ ω : V → ℝ} {ν C : ℝ}

/-- The bilinear form. -/
lemma Nm.bil (h : Nm M P Q μ ω ν) (hμ : ∀ v, 0 ≤ μ v) (hν : 0 ≤ ν) (f g : V → ℝ) :
    |∑ u ∈ P, ∑ v ∈ Q, μ u * ω v * M u v * f u * g v| ≤
      ν * (√(∑ u ∈ P, μ u * f u ^ 2) * √(∑ v ∈ Q, ω v * g v ^ 2)) := by
  have e : ∑ u ∈ P, ∑ v ∈ Q, μ u * ω v * M u v * f u * g v =
      ∑ u ∈ P, (√(μ u) * f u) * (√(μ u) * ∑ v ∈ Q, ω v * M u v * g v) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show √(μ u) * f u * (√(μ u) * ∑ v ∈ Q, ω v * M u v * g v) =
      (√(μ u) * √(μ u)) * f u * ∑ v ∈ Q, ω v * M u v * g v by ring, Real.mul_self_sqrt (hμ u), mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h1 := sum_mul_sq_le_sq_mul_sq P (fun u => √(μ u) * f u)
    (fun u => √(μ u) * ∑ v ∈ Q, ω v * M u v * g v)
  simp only [mul_pow, Real.sq_sqrt (hμ _)] at h1
  have n1 : 0 ≤ ∑ u ∈ P, μ u * f u ^ 2 := sum_nonneg fun u _ => mul_nonneg (hμ u) (sq_nonneg _)
  have n2 := (sum_nonneg fun u (_ : u ∈ P) => mul_nonneg (hμ u) (sq_nonneg
    (∑ v ∈ Q, ω v * M u v * g v))).trans (h g)
  rw [e, ← Real.sqrt_mul n1]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow]
  refine h1.trans ((mul_le_mul_of_nonneg_left (h g) n1).trans ?_)
  rcases hν.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have n3 : 0 ≤ ∑ v ∈ Q, ω v * g v ^ 2 := nonneg_of_mul_nonneg_right n2 (by positivity)
  rw [Real.sq_sqrt (mul_nonneg n1 n3)]
  apply le_of_eq; ring

lemma Nm.tr (h : Nm M P Q μ ω ν) (hμ : ∀ v, 0 ≤ μ v) (hω : ∀ v, 0 ≤ ω v) (hν : 0 ≤ ν) :
    Nm (fun u v => M v u) Q P ω μ ν := by
  intro g
  let H : V → ℝ := fun v => ∑ u ∈ P, μ u * M u v * g u
  have h1 := h.bil hμ hν g H
  have e : ∑ u ∈ P, ∑ v ∈ Q, μ u * ω v * M u v * g u * H v = ∑ v ∈ Q, ω v * H v ^ 2 := by
    rw [sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sq, show ω v * (H v * H v) = ω v * H v * H v by ring]
    nth_rewrite 3 [show H v = ∑ u ∈ P, μ u * M u v * g u from rfl]
    rw [mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [e] at h1
  change ∑ v ∈ Q, ω v * H v ^ 2 ≤ _
  set X := ∑ v ∈ Q, ω v * H v ^ 2
  set Y := ∑ u ∈ P, μ u * g u ^ 2
  have X0 : 0 ≤ X := sum_nonneg fun u _ => mul_nonneg (hω u) (sq_nonneg _)
  have Y0 : 0 ≤ Y := sum_nonneg fun u _ => mul_nonneg (hμ u) (sq_nonneg _)
  rw [abs_of_nonneg X0] at h1
  rcases X0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have h2 : √X ≤ ν * √Y := by
    refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 h0)
    rw [Real.mul_self_sqrt X0]; linarith
  calc X = √X ^ 2 := (Real.sq_sqrt X0).symm
    _ ≤ (ν * √Y) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt Y0]

lemma Nm.mono {ν' : ℝ} (h : Nm M P Q μ ω ν) (hω : ∀ v, 0 ≤ ω v) (h0 : 0 ≤ ν) (hν : ν ≤ ν') :
    Nm M P Q μ ω ν' := fun g => (h g).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h0 hν 2) (sum_nonneg fun v _ => mul_nonneg (hω v) (sq_nonneg _)))

/-- The norm in terms of `x v = √(ω v) g v`. -/
lemma nm_iff (hω : ∀ v, 0 ≤ ω v) : Nm M P Q μ ω ν ↔
    ∀ x : V → ℝ, ∑ u ∈ P, μ u * (∑ v ∈ Q, √(ω v) * M u v * x v) ^ 2 ≤ ν ^ 2 * ∑ v ∈ Q, x v ^ 2 := by
  constructor
  · intro h x
    have h1 := h fun v => x v / √(ω v)
    have e1 : ∀ u, ∑ v ∈ Q, ω v * M u v * (x v / √(ω v)) = ∑ v ∈ Q, √(ω v) * M u v * x v := by
      intro u
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases (Real.sqrt_nonneg (ω v)).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · nth_rewrite 1 [← Real.mul_self_sqrt (hω v)]; field_simp
    simp only [e1] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (sq_nonneg _))
    rcases (Real.sqrt_nonneg (ω v)).eq_or_lt with h0 | h0
    · rw [← h0]; simp; positivity
    · rw [div_pow, Real.sq_sqrt (hω v)]
      have : 0 < ω v := Real.sqrt_pos.1 h0
      apply le_of_eq; field_simp
  · intro h g
    have h1 := h fun v => √(ω v) * g v
    have e1 : ∀ u, ∑ v ∈ Q, √(ω v) * M u v * (√(ω v) * g v) = ∑ v ∈ Q, ω v * M u v * g v := by
      intro u
      refine Finset.sum_congr rfl fun v _ => ?_
      nth_rewrite 3 [← Real.mul_self_sqrt (hω v)]; ring
    simp only [e1, mul_pow, Real.sq_sqrt (hω _)] at h1
    exact h1

lemma vmv_sq (a : V → ℝ) : vecMulVec a a * vecMulVec a a = (a ⬝ᵥ a) • vecMulVec a a := by
  ext i j
  rw [Matrix.smul_apply, Matrix.mul_apply, vecMulVec_apply, smul_eq_mul, dotProduct, sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [vecMulVec_apply, vecMulVec_apply]; ring

lemma qf_vmv (a x : V → ℝ) : qf (vecMulVec a a) x = (a ⬝ᵥ x) ^ 2 := by
  simp only [qf, dotProduct, mulVec, vecMulVec_apply]
  rw [sq, sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **One random change of the row weights.** The column weights may depend on the other signs. -/
theorem bad_rows (ω : (V → Bool) → V → ℝ) (hω : ∀ e v, 0 ≤ ω e v)
    (hdep : ∀ e e', (∀ v, v ∉ P → e v = e' v) → ω e = ω e') {y : V → ℝ} (hμ : ∀ v, 0 ≤ μ v)
    (hμ1 : ∀ v, μ v ≤ 1) (hy : ∀ v, |y v| ≤ μ v) (hν : 0 < ν) (hC : 0 < C) {p : ℕ} (hp : p ≠ 0) :
    (#{e : V → Bool | (∀ u ∈ P, ∑ v ∈ Q, ω e v * M u v ^ 2 ≤ C ^ 2) ∧ Nm M P Q μ (ω e) ν ∧
      ¬ Nm M P Q (fun v => μ v + sg (e v) * y v) (ω e) (ν + 2 * √(2 * p) * C)} : ℝ) ≤
      Fintype.card V / 4 ^ p * 2 ^ Fintype.card V := by
  let ok : (V → Bool) → Prop := fun e =>
    (∀ u ∈ P, ∑ v ∈ Q, ω e v * M u v ^ 2 ≤ C ^ 2) ∧ Nm M P Q μ (ω e) ν
  let a : (V → Bool) → V → V → ℝ := fun e u v => if v ∈ Q then √(ω e v) * M u v else 0
  let A : (V → Bool) → V → Matrix V V ℝ := fun e u =>
    if u ∈ P ∧ ok e then y u • vecMulVec (a e u) (a e u) else 0
  have ad : ∀ e u (x : V → ℝ), a e u ⬝ᵥ x = ∑ v ∈ Q, √(ω e v) * M u v * x v := by
    intro e u x
    simp only [a, dotProduct, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  have aa : ∀ e u, ok e → u ∈ P → a e u ⬝ᵥ a e u ≤ C ^ 2 := by
    intro e u h hu
    rw [ad]; refine le_trans (le_of_eq ?_) (h.1 u hu)
    refine Finset.sum_congr rfl fun v hv => ?_
    simp only [a, hv, if_true]
    nth_rewrite 3 [← Real.mul_self_sqrt (hω e v)]; ring
  have nm : ∀ e, ok e → ∀ x : V → ℝ, ∑ u ∈ P, μ u * (a e u ⬝ᵥ x) ^ 2 ≤ ν ^ 2 * (x ⬝ᵥ x) := by
    intro e h x
    simp only [ad]
    refine ((nm_iff (hω e)).1 h.2 x).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    simp only [dotProduct, ← sq]
    exact sum_le_univ_sum_of_nonneg fun v => sq_nonneg _
  have xx : ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ x := fun x => sum_nonneg fun i _ => mul_self_nonneg _
  have key := bad_signs (ι := V) (n := V) A (fun v => v ∈ P) (fun e e' h => by
      have h1 := hdep e e' h
      have h2 : ok e = ok e' := by simp only [ok, h1]
      have h3 : a e = a e' := by simp only [a, h1]
      funext u; simp only [A, h2, h3]) (fun e i hi => by simp [A, hi]) (fun e i => by
      simp only [A]; split_ifs
      · unfold Matrix.IsSymm; rw [transpose_smul, transpose_vecMulVec]
      · exact transpose_zero) (s := C ^ 2 * ν ^ 2) (by positivity) (fun e x => by
      by_cases h : ok e
      · have e1 : qf (∑ i, A e i * A e i) x =
            ∑ u ∈ P, y u ^ 2 * (a e u ⬝ᵥ a e u) * (a e u ⬝ᵥ x) ^ 2 := by
          have : ∑ i, A e i * A e i =
              ∑ i, (if i ∈ P then y i ^ 2 * (a e i ⬝ᵥ a e i) else 0) • vecMulVec (a e i) (a e i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ P
            · simp only [A, hi, h, and_self, if_true]
              rw [Matrix.smul_mul, Matrix.mul_smul, vmv_sq, smul_smul, smul_smul]; congr 1; ring
            · simp [A, hi]
          rw [this, qf_sum]
          simp only [qf_smul, qf_vmv, ite_mul, zero_mul, sum_ite_mem, univ_inter]
        rw [e1]
        calc _ ≤ ∑ u ∈ P, C ^ 2 * (μ u * (a e u ⬝ᵥ x) ^ 2) := by
              refine sum_le_sum fun u hu => ?_
              have h1 : y u ^ 2 ≤ μ u := by
                rw [← sq_abs]; have := hy u; have := hμ1 u; have := abs_nonneg (y u); nlinarith
              have h2 := aa e u h hu
              calc _ ≤ μ u * C ^ 2 * (a e u ⬝ᵥ x) ^ 2 :=
                    mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (xx _) (hμ u)) (sq_nonneg _)
                _ = _ := by ring
          _ = C ^ 2 * ∑ u ∈ P, μ u * (a e u ⬝ᵥ x) ^ 2 := by rw [mul_sum]
          _ ≤ C ^ 2 * (ν ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (nm e h x) (sq_nonneg _)
          _ = _ := by ring
      · have : ∑ i, A e i * A e i = 0 := Finset.sum_eq_zero fun i _ => by simp [A, h]
        rw [this]; simp only [qf, zero_mulVec, dotProduct_zero]
        exact mul_nonneg (by positivity) (xx x)) hp
  refine le_trans (Nat.cast_le.2 (card_le_card fun e he => ?_)) key
  obtain ⟨h1, h2, h3⟩ := (mem_filter.1 he).2
  have hok : ok e := ⟨h1, h2⟩
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra hc
  push Not at hc
  apply h3
  rw [nm_iff (hω e)]
  intro x'
  let x : V → ℝ := fun v => if v ∈ Q then x' v else 0
  have x1 : x ⬝ᵥ x = ∑ v ∈ Q, x' v ^ 2 := by
    simp only [x, dotProduct, mul_ite, mul_zero, ite_mul, zero_mul]
    rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ Q)]
    rw [Finset.sum_eq_zero (s := univ.filter fun v => v ∉ Q) fun v hv => by simp [(mem_filter.1 hv).2]]
    rw [add_zero, filter_mem_eq_inter, univ_inter]
    exact Finset.sum_congr rfl fun v hv => by simp [hv]; ring
  have x2 : ∀ u, a e u ⬝ᵥ x = ∑ v ∈ Q, √(ω e v) * M u v * x' v := by
    intro u; rw [ad]; exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
  have q1 := hc x
  have e1 : qf (S (A e) e) x = ∑ u ∈ P, sg (e u) * y u * (a e u ⬝ᵥ x) ^ 2 := by
    have : S (A e) e = ∑ i, (if i ∈ P then sg (e i) * y i else 0) • vecMulVec (a e i) (a e i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ P
      · simp only [A, hi, hok, and_self, if_true, smul_smul]
      · simp [A, hi]
    rw [this, qf_sum]
    simp only [qf_smul, qf_vmv, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  rw [e1] at q1
  have q2 := nm e hok x
  have pp : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have sq1 : √(8 * p * (C ^ 2 * ν ^ 2)) = 2 * √(2 * p) * C * ν := by
    rw [show 8 * (p:ℝ) * (C ^ 2 * ν ^ 2) = (2 * C * ν) ^ 2 * (2 * p) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  rw [sq1] at q1
  have q3 := (le_abs_self _).trans q1
  simp only [← x2, ← x1]
  calc _ = ∑ u ∈ P, μ u * (a e u ⬝ᵥ x) ^ 2 + ∑ u ∈ P, sg (e u) * y u * (a e u ⬝ᵥ x) ^ 2 := by
        rw [← sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ ν ^ 2 * (x ⬝ᵥ x) + 2 * √(2 * p) * C * ν * (x ⬝ᵥ x) := add_le_add q2 q3
    _ = (ν ^ 2 + 2 * √(2 * p) * C * ν) * (x ⬝ᵥ x) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (xx x)
        have : 0 ≤ 2 * √(2 * p) * C := by positivity
        nlinarith [mul_nonneg this hν.le, mul_nonneg this this]

end VT
