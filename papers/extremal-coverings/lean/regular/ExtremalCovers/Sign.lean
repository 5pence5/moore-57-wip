import ExtremalCovers.Basic
import ExtremalCovers.CharSum

open Matrix Finset

namespace ExtremalCovers

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F

open Classical in
/-- `g` carries the reference pair to `(I,J)`; the sign is the quadratic character of `det g`. -/
noncomputable def sgn (P₀ A₀ I J : M2 F) : ℤ :=
  if h : ∃ g : (M2 F)ˣ, (g : M2 F) * P₀ = I * g ∧ (g : M2 F) * A₀ = J * g
  then χ ((h.choose : M2 F).det) else 0

/-- The data fixed throughout: `-c` is not a square and `(P₀, A₀)` is a perpendicular pair. -/
structure Ref (c : F) (P₀ A₀ : M2 F) : Prop where
  two : ringChar F ≠ 2
  ns : ∀ x : F, x * x ≠ -c
  hP : Unit2 c P₀
  hA : Unit2 c A₀
  perp : P₀ * A₀ = -(A₀ * P₀)

variable {c : F} {P₀ A₀ : M2 F}

theorem Ref.c0 (R : Ref c P₀ A₀) : c ≠ 0 := by rintro rfl; exact R.ns 0 (by simp)
theorem Ref.h2 (R : Ref c P₀ A₀) : (2 : F) ≠ 0 := Ring.two_ne_zero R.two

theorem sgn_eq (R : Ref c P₀ A₀) {I J : M2 F} (g : (M2 F)ˣ)
    (h1 : (g : M2 F) * P₀ = I * g) (h2 : (g : M2 F) * A₀ = J * g) :
    sgn P₀ A₀ I J = χ ((g : M2 F).det) := by
  have hex : ∃ g : (M2 F)ˣ, (g : M2 F) * P₀ = I * g ∧ (g : M2 F) * A₀ = J * g := ⟨g, h1, h2⟩
  rw [sgn, dif_pos hex]
  obtain ⟨k1, k2⟩ := hex.choose_spec
  set k := hex.choose
  have key : ∀ (B B' : M2 F), (g : M2 F) * B = B' * g → (k : M2 F) * B = B' * k →
      ((↑g⁻¹ : M2 F) * k) * B = B * ((↑g⁻¹ : M2 F) * k) := by
    intro B B' e1 e2
    have e3 : (↑g⁻¹ : M2 F) * B' = B * (↑g⁻¹ : M2 F) := by
      rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, e1, mul_assoc, Units.mul_inv, mul_one]
    rw [mul_assoc, e2, ← mul_assoc, e3, mul_assoc]
  obtain ⟨s, hs⟩ := scalar_of_comm R.ns R.h2 R.hP R.hA R.perp (key _ _ h1 k1) (key _ _ h2 k2)
  have hk : (k : M2 F) = g * (s • 1) := by rw [← hs, Units.mul_inv_cancel_left]
  have hs0 : s ≠ 0 := by
    rintro rfl
    have := det_ne k
    rw [hk] at this; simp at this
  rw [hk, Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, mul_comm,
    pow_two, chi_sq_mul hs0]

theorem sgn_conj (R : Ref c P₀ A₀) {I J I' J' : M2 F} (h : (M2 F)ˣ)
    (h1 : (h : M2 F) * I = I' * h) (h2 : (h : M2 F) * J = J' * h) :
    sgn P₀ A₀ I' J' = χ ((h : M2 F).det) * sgn P₀ A₀ I J := by
  by_cases hex : ∃ g : (M2 F)ˣ, (g : M2 F) * P₀ = I * g ∧ (g : M2 F) * A₀ = J * g
  · obtain ⟨g, g1, g2⟩ := hex
    rw [sgn_eq R g g1 g2, sgn_eq R (h * g), Units.val_mul, Matrix.det_mul, map_mul]
    · rw [Units.val_mul, mul_assoc, g1, ← mul_assoc, h1, mul_assoc]
    · rw [Units.val_mul, mul_assoc, g2, ← mul_assoc, h2, mul_assoc]
  · have hex' : ¬ ∃ g : (M2 F)ˣ, (g : M2 F) * P₀ = I' * g ∧ (g : M2 F) * A₀ = J' * g := by
      rintro ⟨g, g1, g2⟩
      have inv : ∀ B B' : M2 F, (h : M2 F) * B = B' * h →
          (↑h⁻¹ : M2 F) * B' = B * (↑h⁻¹ : M2 F) := by
        intro B B' e
        rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_assoc, Units.mul_inv, mul_one]
      refine hex ⟨h⁻¹ * g, ?_, ?_⟩
      · rw [Units.val_mul, mul_assoc, g1, ← mul_assoc, inv _ _ h1, mul_assoc]
      · rw [Units.val_mul, mul_assoc, g2, ← mul_assoc, inv _ _ h2, mul_assoc]
    rw [sgn, sgn, dif_neg hex, dif_neg hex', mul_zero]

/-- All members of `X` are conjugate. -/
theorem exists_conj (hc : ∀ x : F, x * x ≠ -c) {I I' : M2 F} (h : Unit2 c I) (h' : Unit2 c I') :
    ∃ g : (M2 F)ˣ, (g : M2 F) * I = I' * g := by
  have std : ∀ {I : M2 F}, Unit2 c I →
      ∃ g : (M2 F)ˣ, (g : M2 F) * !![0, -c; 1, 0] = I * g := by
    intro I h
    obtain ⟨h1, h2⟩ := ent h
    have hd : I 1 0 ≠ 0 := by
      intro h0; apply hc (I 0 0); rw [h0] at h2; linear_combination -h2
    obtain ⟨g, hg⟩ := exists_unit (z := !![1, I 0 0; 0, I 1 0]) (by simp [hd])
    refine ⟨g, ?_⟩
    rw [hg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1] <;>
      first | linear_combination h2 | linear_combination -h2 | ring
  obtain ⟨g, hg⟩ := std h
  obtain ⟨g', hg'⟩ := std h'
  refine ⟨g' * g⁻¹, ?_⟩
  have e : (↑g⁻¹ : M2 F) * I = !![0, -c; 1, 0] * (↑g⁻¹ : M2 F) := by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, hg, mul_assoc, Units.mul_inv, mul_one]
  rw [Units.val_mul, mul_assoc, e, ← mul_assoc, hg', mul_assoc]

theorem exists_perp (R : Ref c P₀ A₀) {P : M2 F} (h : Unit2 c P) :
    ∃ A, Unit2 c A ∧ P * A = -(A * P) := by
  obtain ⟨g, hg⟩ := exists_conj R.ns R.hP h
  refine ⟨g * A₀ * (↑g⁻¹ : M2 F), conj_unit R.hA g, ?_⟩
  have e : P = g * P₀ * (↑g⁻¹ : M2 F) := by rw [hg, mul_assoc, Units.mul_inv, mul_one]
  rw [e]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc P₀, R.perp]; simp [mul_assoc]

theorem zz_unit (hc : ∀ x : F, x * x ≠ -c) {P : M2 F} (h : Unit2 c P) {s t : F}
    (hst : s ≠ 0 ∨ t ≠ 0) : ∃ g : (M2 F)ˣ, (g : M2 F) = zz P s t :=
  exists_unit (by rw [zz_det h]; exact zz_ne hc hst)

theorem sgn_sq (R : Ref c P₀ A₀) {I J : M2 F} (hI : Unit2 c I) (hJ : Unit2 c J)
    (h : I * J = -(J * I)) : sgn P₀ A₀ I J * sgn P₀ A₀ I J = 1 := by
  obtain ⟨g, hg⟩ := exists_conj R.ns R.hP hI
  have hJ' : Unit2 c (g * A₀ * (↑g⁻¹ : M2 F)) := conj_unit R.hA g
  have e : I = g * P₀ * (↑g⁻¹ : M2 F) := by rw [hg, mul_assoc, Units.mul_inv, mul_one]
  have hp : I * (g * A₀ * (↑g⁻¹ : M2 F)) = -((g * A₀ * (↑g⁻¹ : M2 F)) * I) := by
    rw [e]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc P₀, R.perp]; simp [mul_assoc]
  obtain ⟨s, t, hst, hz⟩ := exists_zz R.ns hI hJ' hJ hp h
  obtain ⟨z, hz'⟩ := zz_unit R.ns hI hst
  have := sgn_eq R (I := I) (J := J) (z * g)
    (by rw [Units.val_mul, mul_assoc, hg, ← mul_assoc, hz', zz_comm, mul_assoc])
    (by
      rw [← hz'] at hz
      rw [Units.val_mul, ← mul_assoc, ← hz]
      simp [mul_assoc])
  rw [this]; exact chi_mul_self (det_ne _)

theorem sgn_zero (R : Ref c P₀ A₀) {I J : M2 F} (h : ¬ I * J = -(J * I)) :
    sgn P₀ A₀ I J = 0 := by
  rw [sgn, dif_neg]
  rintro ⟨g, g1, g2⟩
  apply h
  have e1 : I = g * P₀ * (↑g⁻¹ : M2 F) := by rw [g1, mul_assoc, Units.mul_inv, mul_one]
  have e2 : J = g * A₀ * (↑g⁻¹ : M2 F) := by rw [g2, mul_assoc, Units.mul_inv, mul_one]
  rw [e1, e2]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc P₀, R.perp]; simp [mul_assoc]

theorem self_unit (R : Ref c P₀ A₀) {I : M2 F} (hI : Unit2 c I) :
    ∃ g : (M2 F)ˣ, (g : M2 F) = I := exists_unit (by rw [hI.2]; exact R.c0)

theorem sgn_neg_right (R : Ref c P₀ A₀) {I J : M2 F} (hI : Unit2 c I) :
    sgn P₀ A₀ I (-J) = χ c * sgn P₀ A₀ I J := by
  by_cases h : I * J = -(J * I)
  · obtain ⟨g, hg⟩ := self_unit R hI
    rw [sgn_conj R (I := I) (J := J) g (by rw [hg]) (by rw [hg, h]; simp), hg, hI.2]
  · rw [sgn_zero R h, sgn_zero R (by simpa using fun h' => h (by rw [← neg_neg (I * J), h'])), mul_zero]

theorem sgn_neg_left (R : Ref c P₀ A₀) {I J : M2 F} (hJ : Unit2 c J) :
    sgn P₀ A₀ (-I) J = χ c * sgn P₀ A₀ I J := by
  by_cases h : I * J = -(J * I)
  · obtain ⟨g, hg⟩ := self_unit R hJ
    rw [sgn_conj R (I := I) (J := J) g (by rw [hg, neg_mul, h, neg_neg]) (by rw [hg]), hg, hJ.2]
  · rw [sgn_zero R h, sgn_zero R (by simpa using fun h' => h (by rw [← neg_neg (I * J), h'])), mul_zero]

end ExtremalCovers
