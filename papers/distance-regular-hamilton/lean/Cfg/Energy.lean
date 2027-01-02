import Cfg.Config

/-! # Energies of symmetric stochastic matrices, and the constant attached to an edge -/

open Finset Matrix
open scoped Classical

namespace Cfg

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V]

/-- Symmetric stochastic matrices. -/
structure Sto (W : Matrix V V ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ W x y
  symm : ∀ x y, W x y = W y x
  row : ∀ x, ∑ y, W x y = 1

noncomputable def energy (W : Matrix V V ℝ) (f : V → ℝ) : ℝ :=
  (∑ x, ∑ y, W x y * (f x - f y) ^ 2) / 2

theorem Sto.transpose {W : Matrix V V ℝ} (h : Sto W) : Wᵀ = W := by
  ext x y; exact h.symm y x

theorem Sto.one : Sto (1 : Matrix V V ℝ) where
  nonneg x y := by rw [Matrix.one_apply]; split_ifs <;> norm_num
  symm x y := by simp [Matrix.one_apply, eq_comm]
  row x := by simp [Matrix.one_apply]

theorem energy_nonneg {W : Matrix V V ℝ} (h : Sto W) (f : V → ℝ) : 0 ≤ energy W f :=
  div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (h.nonneg x y) (sq_nonneg _))
    (by norm_num)

theorem energy_eq {W : Matrix V V ℝ} (h : Sto W) (f : V → ℝ) :
    energy W f = f ⬝ᵥ ((1 - W) *ᵥ f) := by
  have h1 : ∑ x, ∑ y, W x y * f x ^ 2 = ∑ x, f x ^ 2 := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, h.row, one_mul]
  have h2 : ∑ x, ∑ y, W x y * f y ^ 2 = ∑ x, f x ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul]
    simp_rw [h.symm _ x]
    rw [h.row, one_mul]
  have h3 : f ⬝ᵥ (W *ᵥ f) = ∑ x, ∑ y, W x y * (f x * f y) := by
    simp only [dotProduct, mulVec, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [sub_mulVec, one_mulVec, dotProduct_sub, h3]
  have h4 : f ⬝ᵥ f = ∑ x, f x ^ 2 := by simp [dotProduct, sq]
  have h5 : ∑ x, ∑ y, W x y * (f x - f y) ^ 2 =
      ∑ x, ∑ y, W x y * f x ^ 2 + ∑ x, ∑ y, W x y * f y ^ 2
        - 2 * ∑ x, ∑ y, W x y * (f x * f y) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [energy, h5, h1, h2, h4]; ring

/-- `E_R(f) + E_Ω(Rf)`. -/
noncomputable def B (R Ω : Matrix V V ℝ) (f : V → ℝ) : ℝ := energy R f + energy Ω (R *ᵥ f)

noncomputable def allOnes (V : Type) [Fintype V] : Matrix V V ℝ := fun _ _ => 1 / Fintype.card V

/-- The matrix of `B`, made invertible. -/
noncomputable def S (R Ω : Matrix V V ℝ) : Matrix V V ℝ := (1 - R) + R * (1 - Ω) * R + allOnes V

theorem B_nonneg {R Ω : Matrix V V ℝ} (hR : Sto R) (hΩ : Sto Ω) (f : V → ℝ) : 0 ≤ B R Ω f :=
  add_nonneg (energy_nonneg hR _) (energy_nonneg hΩ _)

theorem S_quad {R Ω : Matrix V V ℝ} (hR : Sto R) (hΩ : Sto Ω) (f : V → ℝ) :
    f ⬝ᵥ (S R Ω *ᵥ f) = B R Ω f + (∑ x, f x) ^ 2 / Fintype.card V := by
  have h1 : f ⬝ᵥ ((R * (1 - Ω) * R) *ᵥ f) = energy Ω (R *ᵥ f) := by
    rw [energy_eq hΩ, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hR.transpose]
  have h2 : f ⬝ᵥ (allOnes V *ᵥ f) = (∑ x, f x) ^ 2 / Fintype.card V := by
    simp only [dotProduct, mulVec, allOnes, ← mul_sum, ← sum_mul]
    ring
  rw [S, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, h1, h2, B, energy_eq hR]

theorem S_symm {R Ω : Matrix V V ℝ} (hR : Sto R) (hΩ : Sto Ω) : (S R Ω)ᵀ = S R Ω := by
  have : (allOnes V)ᵀ = allOnes V := rfl
  simp only [S, transpose_add, transpose_sub, transpose_one, transpose_mul, hR.transpose,
    hΩ.transpose, this, Matrix.mul_assoc]

/-- The matrix connects all vertices: only constants have energy zero. -/
def Joined (R : Matrix V V ℝ) : Prop := ∀ f, energy R f = 0 → ∀ x y, f x = f y

theorem S_pos {R Ω : Matrix V V ℝ} (hR : Sto R) (hΩ : Sto Ω) (hJ : Joined R) {f : V → ℝ}
    (h : f ⬝ᵥ (S R Ω *ᵥ f) ≤ 0) : f = 0 := by
  rw [S_quad hR hΩ] at h
  by_cases hV : Nonempty V
  swap
  · funext x; exact absurd ⟨x⟩ hV
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h1 := energy_nonneg hR f
  have h2 := energy_nonneg hΩ (R *ᵥ f)
  have h3 : 0 ≤ (∑ x, f x) ^ 2 / Fintype.card V := by positivity
  unfold B at h
  have h4 : energy R f = 0 := by linarith
  have h5 : (∑ x, f x) ^ 2 / Fintype.card V = 0 := by linarith
  have h6 : ∑ x, f x = 0 := by
    rcases div_eq_zero_iff.1 h5 with h | h
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
    · exact absurd h hn.ne'
  funext x
  have h7 : ∑ y, f y = Fintype.card V * f x := by
    rw [sum_congr rfl fun y _ => hJ f h4 y x]; simp
  rw [h6] at h7
  rcases mul_eq_zero.1 h7.symm with h | h
  · exact absurd h hn.ne'
  · exact h

theorem S_unit {R Ω : Matrix V V ℝ} (hR : Sto R) (hΩ : Sto Ω) (hJ : Joined R) :
    IsUnit (S R Ω).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (S_pos hR hΩ hJ (by rw [h, dotProduct_zero]))

/-- Cauchy-Schwarz for a symmetric matrix with nonnegative quadratic form. -/
theorem cs {M : Matrix V V ℝ} (hs : Mᵀ = M) (hp : ∀ f, 0 ≤ f ⬝ᵥ (M *ᵥ f)) (p q : V → ℝ) :
    (p ⬝ᵥ (M *ᵥ q)) ^ 2 ≤ (p ⬝ᵥ (M *ᵥ p)) * (q ⬝ᵥ (M *ᵥ q)) := by
  have hc : q ⬝ᵥ (M *ᵥ p) = p ⬝ᵥ (M *ᵥ q) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  have h : ∀ t : ℝ, 0 ≤ (p ⬝ᵥ (M *ᵥ p)) * (t * t) + (2 * (p ⬝ᵥ (M *ᵥ q))) * t
      + q ⬝ᵥ (M *ᵥ q) := by
    intro t
    have := hp (t • p + q)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hc] at this
    linarith
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

theorem S_psd {R Ω : Matrix V V ℝ} (hR : Sto R) (hΩ : Sto Ω) (f : V → ℝ) :
    0 ≤ f ⬝ᵥ (S R Ω *ᵥ f) := by
  rw [S_quad hR hΩ]; have := B_nonneg hR hΩ f; positivity

theorem Sinv_quad {R Ω : Matrix V V ℝ} (hR : Sto R) (hΩ : Sto Ω) (hJ : Joined R) (f : V → ℝ) :
    f ⬝ᵥ ((S R Ω)⁻¹ *ᵥ f) =
      ((S R Ω)⁻¹ *ᵥ f) ⬝ᵥ (S R Ω *ᵥ ((S R Ω)⁻¹ *ᵥ f)) := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (S_unit hR hΩ hJ), one_mulVec, dotProduct_comm]

/-- For all `f, l`: `(l·f)^2 ≤ (l·S⁻¹l)(f·Sf)`. -/
theorem dual_cs {R Ω : Matrix V V ℝ} (hR : Sto R) (hΩ : Sto Ω) (hJ : Joined R) (l f : V → ℝ) :
    (l ⬝ᵥ f) ^ 2 ≤ (l ⬝ᵥ ((S R Ω)⁻¹ *ᵥ l)) * (f ⬝ᵥ (S R Ω *ᵥ f)) := by
  have h := cs (S_symm hR hΩ) (S_psd hR hΩ) f ((S R Ω)⁻¹ *ᵥ l)
  rw [← Sinv_quad hR hΩ hJ, mulVec_mulVec, Matrix.mul_nonsing_inv _ (S_unit hR hΩ hJ),
    one_mulVec] at h
  rw [dotProduct_comm l f]; linarith

/-- `1_x - 1_y`. -/
noncomputable def dif (x y : V) : V → ℝ := Pi.single x 1 - Pi.single y 1

theorem dif_dot (x y : V) (f : V → ℝ) : dif x y ⬝ᵥ f = f x - f y := by
  simp [dif, sub_dotProduct]

theorem dif_quad (M : Matrix V V ℝ) (x y : V) :
    dif x y ⬝ᵥ (M *ᵥ dif x y) = M x x + M y y - M x y - M y x := by
  rw [dif_dot]; simp [dif, mulVec_sub]; ring

/-- The constant of the pair `x, y`. -/
noncomputable def cst (R Ω : Matrix V V ℝ) (x y : V) : ℝ :=
  dif x y ⬝ᵥ ((R * (S R Ω)⁻¹ * R) *ᵥ dif x y)

theorem cst_eq {R Ω : Matrix V V ℝ} (hR : Sto R) (x y : V) :
    cst R Ω x y = (R *ᵥ dif x y) ⬝ᵥ ((S R Ω)⁻¹ *ᵥ (R *ᵥ dif x y)) := by
  rw [cst, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, hR.transpose]

theorem cst_dot {R : Matrix V V ℝ} (hR : Sto R) (x y : V) (f : V → ℝ) :
    (R *ᵥ dif x y) ⬝ᵥ f = (R *ᵥ f) x - (R *ᵥ f) y := by
  rw [← dif_dot, dotProduct_mulVec, ← mulVec_transpose, hR.transpose]

theorem Sto.mulVec_const {W : Matrix V V ℝ} (h : Sto W) (a : ℝ) (x : V) :
    (W *ᵥ fun _ => a) x = a := by simp [mulVec, dotProduct, ← sum_mul, h.row]

theorem energy_shift (W : Matrix V V ℝ) (f : V → ℝ) (a : ℝ) :
    energy W (fun x => f x - a) = energy W f := by
  simp [energy]

theorem R_shift {R : Matrix V V ℝ} (hR : Sto R) (f : V → ℝ) (a : ℝ) :
    R *ᵥ (fun x => f x - a) = fun x => (R *ᵥ f) x - a := by
  have : (fun x => f x - a) = f - fun _ => a := rfl
  rw [this, mulVec_sub]; funext x; simp [hR.mulVec_const]

/-- The inequality that defines the constant of a pair. -/
theorem cst_bound {R Ω : Matrix V V ℝ} (hR : Sto R) (hΩ : Sto Ω) (hJ : Joined R) (x y : V)
    (f : V → ℝ) : ((R *ᵥ f) x - (R *ᵥ f) y) ^ 2 ≤ cst R Ω x y * B R Ω f := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  set a := (∑ z, f z) / Fintype.card V with ha
  have h := dual_cs hR hΩ hJ (R *ᵥ dif x y) (fun z => f z - a)
  rw [cst_dot hR, ← cst_eq hR, S_quad hR hΩ, R_shift hR] at h
  have h0 : ∑ z, (f z - a) = 0 := by
    rw [sum_sub_distrib]; simp [ha]; field_simp; simp
  rw [h0] at h
  have hB : B R Ω (fun z => f z - a) = B R Ω f := by
    rw [B, B, energy_shift, R_shift hR, energy_shift]
  rw [hB] at h
  simpa using h

theorem cst_nonneg {R Ω : Matrix V V ℝ} (hR : Sto R) (hΩ : Sto Ω) (hJ : Joined R) (x y : V) :
    0 ≤ cst R Ω x y := by
  rw [cst_eq hR, Sinv_quad hR hΩ hJ]; exact S_psd hR hΩ _

/-- The constants are at most those of `Ω = 1`, which do not depend on `Ω`. -/
theorem cst_le {R Ω : Matrix V V ℝ} (hR : Sto R) (hΩ : Sto Ω) (hJ : Joined R) (x y : V) :
    cst R Ω x y ≤ cst R 1 x y := by
  have h0 := cst_nonneg hR hΩ hJ x y
  have h1 := cst_nonneg hR Sto.one hJ x y
  set q := (S R Ω)⁻¹ *ᵥ (R *ᵥ dif x y) with hq
  have e1 : (R *ᵥ q) x - (R *ᵥ q) y = cst R Ω x y := by rw [cst_eq hR, ← hq, cst_dot hR]
  have h := cst_bound hR Sto.one hJ x y q
  have e2 : B R 1 q = energy R q := by rw [B, energy_eq Sto.one (R *ᵥ q)]; simp
  have e3 : energy R q ≤ cst R Ω x y := by
    have : cst R Ω x y = q ⬝ᵥ (S R Ω *ᵥ q) := by rw [cst_eq hR, Sinv_quad hR hΩ hJ]
    rw [this, S_quad hR hΩ, B]
    have := energy_nonneg hΩ (R *ᵥ q)
    have : 0 ≤ (∑ x, q x) ^ 2 / (Fintype.card V : ℝ) := by positivity
    linarith
  rw [e1, e2] at h
  by_contra hlt
  push Not at hlt
  have : cst R 1 x y * energy R q ≤ cst R 1 x y * cst R Ω x y := mul_le_mul_of_nonneg_left e3 h1
  nlinarith

end Cfg
