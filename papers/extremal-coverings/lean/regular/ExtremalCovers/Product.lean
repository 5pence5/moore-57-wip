import ExtremalCovers.Main

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ExtremalCovers

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F

variable {c : F} {P₀ A₀ : M2 F}

local notation "q" => (Fintype.card F : ℤ)

theorem perp_iff {I J : M2 F} (hI : Unit2 c I) (hJ : Unit2 c J) :
    I * J = -(J * I) ↔ (I * J).trace = 0 := by
  obtain ⟨h1, _⟩ := ent hI
  obtain ⟨k1, _⟩ := ent hJ
  have tr : (I * J).trace = 2 * (I 0 0 * J 0 0) + I 0 1 * J 1 0 + I 1 0 * J 0 1 := by
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h1, k1]; ring
  rw [tr]
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination this
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, k1] <;>
      first | linear_combination h | ring

theorem aniso (R : Ref c P₀ A₀) {N B : M2 F} (hB : Unit2 c B) (h1 : N 1 1 = -N 0 0)
    (h2 : N 0 0 * N 0 0 + N 0 1 * N 1 0 = 0)
    (h3 : 2 * (N 0 0 * B 0 0) + N 0 1 * B 1 0 + N 1 0 * B 0 1 = 0) : N = 0 := by
  obtain ⟨_, b2⟩ := ent hB
  have key : (N 0 1 * B 1 0 - N 1 0 * B 0 1) * (N 0 1 * B 1 0 - N 1 0 * B 0 1)
      = -c * ((2 * N 0 0) * (2 * N 0 0)) := by
    linear_combination (N 0 1 * B 1 0 + N 1 0 * B 0 1 - 2 * (N 0 0 * B 0 0)) * h3
      - 4 * B 0 1 * B 1 0 * h2 - 4 * N 0 0 * N 0 0 * b2
  have n0 : N 0 0 = 0 := by
    by_contra hn
    have h2' : 2 * N 0 0 ≠ 0 := mul_ne_zero R.h2 hn
    apply R.ns ((N 0 1 * B 1 0 - N 1 0 * B 0 1) / (2 * N 0 0))
    rw [div_mul_div_comm, key, mul_div_assoc, div_self (mul_ne_zero h2' h2'), mul_one]
  rw [n0] at key h2 h3
  have b10 : B 1 0 ≠ 0 := by
    intro h0; apply R.ns (B 0 0); rw [h0] at b2; linear_combination -b2
  have b01 : B 0 1 ≠ 0 := by
    intro h0; apply R.ns (B 0 0); rw [h0] at b2; linear_combination -b2
  have d : N 0 1 * B 1 0 - N 1 0 * B 0 1 = 0 := mul_self_eq_zero.1 (by rw [key]; ring)
  have e1 : N 0 1 = 0 := by
    have : 2 * (N 0 1 * B 1 0) = 0 := by linear_combination d + h3
    simpa [R.h2, b10] using this
  have e2 : N 1 0 = 0 := by
    have : 2 * (N 1 0 * B 0 1) = 0 := by linear_combination h3 - d
    simpa [R.h2, b01] using this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, n0, e1, e2]

theorem trace_eq {I J : M2 F} (hI : Unit2 c I) (hJ : Unit2 c J) :
    (I * J).trace = 2 * (I 0 0 * J 0 0) + I 0 1 * J 1 0 + I 1 0 * J 0 1 := by
  obtain ⟨h1, _⟩ := ent hI
  obtain ⟨k1, _⟩ := ent hJ
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h1, k1]; ring

theorem eq_of_trace (R : Ref c P₀ A₀) {A B : M2 F} (hA : Unit2 c A) (hB : Unit2 c B)
    (h : (A * B).trace = -(2 * c)) : A = B := by
  obtain ⟨a1, a2⟩ := ent hA
  obtain ⟨b1, b2⟩ := ent hB
  rw [trace_eq hA hB] at h
  refine sub_eq_zero.1 (aniso R (N := A - B) hB ?_ ?_ ?_)
  · simp [a1, b1]; ring
  · simp; linear_combination -a2 - b2 - h
  · simp; linear_combination h + 2 * b2

theorem neg_unit {A : M2 F} (hA : Unit2 c A) : Unit2 c (-A) := by
  obtain ⟨h1, h2⟩ := hA
  exact ⟨by simp [h1], by rw [Matrix.det_neg, h2]; simp⟩

theorem eq_neg_of_trace (R : Ref c P₀ A₀) {A B : M2 F} (hA : Unit2 c A) (hB : Unit2 c B)
    (h : (A * B).trace = 2 * c) : B = -A := by
  rw [← eq_of_trace R (neg_unit hA) hB (by simp [h])]

/-- The character value attached to a pair of vectors. -/
def kk (c τ : F) : ℤ := χ (c * (2 * c - τ))

theorem pair_sum (R : Ref c P₀ A₀) {A B : M2 F} (hA : Unit2 c A) (hB : Unit2 c B)
    (h1 : B ≠ A) (h2 : B ≠ -A) :
    ∑ C : X c, sgn P₀ A₀ C.1 A * sgn P₀ A₀ C.1 B
      = kk c (A * B).trace + χ c * kk c (-(A * B).trace) := by
  classical
  set τ := (A * B).trace with hτ
  have t1 : 2 * c - τ ≠ 0 := fun h => h2 (eq_neg_of_trace R hA hB (by linear_combination -h))
  have t2 : 2 * c + τ ≠ 0 := fun h => h1 (eq_of_trace R hA hB (by linear_combination h)).symm
  obtain ⟨a1, a2⟩ := ent hA
  obtain ⟨b1, b2⟩ := ent hB
  have te : τ = 2 * (A 0 0 * B 0 0) + A 0 1 * B 1 0 + A 1 0 * B 0 1 := trace_eq hA hB
  set Z : M2 F := A * B - B * A with hZ
  have z00 : Z 0 0 = A 0 1 * B 1 0 - A 1 0 * B 0 1 := by
    simp [hZ, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have z01 : Z 0 1 = 2 * (A 0 0 * B 0 1 - A 0 1 * B 0 0) := by
    simp [hZ, Matrix.mul_apply, Fin.sum_univ_two, a1, b1]; ring
  have z10 : Z 1 0 = 2 * (A 1 0 * B 0 0 - A 0 0 * B 1 0) := by
    simp [hZ, Matrix.mul_apply, Fin.sum_univ_two, a1, b1]; ring
  have z11 : Z 1 1 = -Z 0 0 := by
    rw [z00]; simp [hZ, Matrix.mul_apply, Fin.sum_univ_two]; ring
  set D := (2 * c - τ) * (2 * c + τ) with hD
  have D0 : D ≠ 0 := mul_ne_zero t1 t2
  have dZ : Z.det = D := by
    rw [Matrix.det_fin_two, z11, z00, z01, z10, hD, te]
    linear_combination 4 * (-(B 0 0 * B 0 0) - B 0 1 * B 1 0) * a2 + 4 * c * b2
  have zA : (Z * A).trace = 0 := by
    rw [hZ, sub_mul, Matrix.trace_sub, mul_assoc, Matrix.trace_mul_comm A, sub_self]
  have zB : (Z * B).trace = 0 := by
    rw [hZ, sub_mul, Matrix.trace_sub, mul_assoc B, Matrix.trace_mul_comm B, mul_assoc,
      sub_self]
  -- the value of each nonzero term
  obtain ⟨g, hg⟩ := exists_unit (z := c • (1 : M2 F) - B * A) (by
    have : (c • (1 : M2 F) - B * A).det = c * (2 * c - τ) := by
      rw [Matrix.det_fin_two, te]
      simp [Matrix.mul_apply, Fin.sum_univ_two, a1, b1]
      linear_combination (-(B 0 0 * B 0 0) - B 0 1 * B 1 0) * a2 + c * b2
    rw [this]; exact mul_ne_zero R.c0 t1)
  have hgd : (g : M2 F).det = c * (2 * c - τ) := by
    rw [hg, Matrix.det_fin_two, te]
    simp [Matrix.mul_apply, Fin.sum_univ_two, a1, b1]
    linear_combination (-(B 0 0 * B 0 0) - B 0 1 * B 1 0) * a2 + c * b2
  have hgA : (g : M2 F) * A = B * g := by
    rw [hg, sub_mul, mul_sub, mul_assoc, sq_eq hA, ← mul_assoc, sq_eq hB]; simp; abel
  have term : ∀ C : X c, sgn P₀ A₀ C.1 A * sgn P₀ A₀ C.1 B
      = if (C.1 * A).trace = 0 ∧ (C.1 * B).trace = 0 then kk c τ else 0 := by
    intro C
    by_cases p1 : (C.1 * A).trace = 0
    · by_cases p2 : (C.1 * B).trace = 0
      · rw [if_pos ⟨p1, p2⟩]
        have q1 := (perp_iff C.2 hA).2 p1
        have q2 := (perp_iff C.2 hB).2 p2
        have hgC : (g : M2 F) * C.1 = C.1 * g := by
          rw [hg, sub_mul, mul_sub, ← mul_assoc, q2, neg_mul, mul_assoc B C.1 A, q1]
          simp [mul_assoc]
        rw [sgn_conj R g hgC hgA, hgd, kk, mul_left_comm, sgn_sq R C.2 hA q1, mul_one]
      · rw [if_neg (fun h => p2 h.2), sgn_zero R (fun h => p2 ((perp_iff C.2 hB).1 h)), mul_zero]
    · rw [if_neg (fun h => p1 h.1), sgn_zero R (fun h => p1 ((perp_iff C.2 hA).1 h)), zero_mul]
  have zz2 : (Z * Z).trace = -(2 * D) := by
    rw [← dZ, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, z11]; ring
  have span : ∀ C : M2 F, Unit2 c C → (C * A).trace = 0 → (C * B).trace = 0 →
      (Z * Z).trace • C = (C * Z).trace • Z := by
    intro C hC p1 p2
    obtain ⟨c1, _⟩ := ent hC
    rw [trace_eq hC hA] at p1
    rw [trace_eq hC hB] at p2
    have e1 : (Z * Z).trace = 2 * (Z 0 0 * Z 0 0) + 2 * (Z 0 1 * Z 1 0) := by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, z11]; ring
    have e2 : (C * Z).trace = 2 * (C 0 0 * Z 0 0) + C 0 1 * Z 1 0 + C 1 0 * Z 0 1 := by
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, z11, c1]; ring
    rw [e1, e2]
    have f00 : (2 * (Z 0 0 * Z 0 0) + 2 * (Z 0 1 * Z 1 0)) * C 0 0
        = (2 * (C 0 0 * Z 0 0) + C 0 1 * Z 1 0 + C 1 0 * Z 0 1) * Z 0 0 := by
      have u1 := congrArg (· * (B 0 1 * Z 1 0 - B 1 0 * Z 0 1)) p1
      have u2 := congrArg (· * (Z 0 1 * A 1 0 - Z 1 0 * A 0 1)) p2
      simp only [z00, z01, z10] at u1 u2 ⊢
      linear_combination u1 + u2
    have f01 : (2 * (Z 0 0 * Z 0 0) + 2 * (Z 0 1 * Z 1 0)) * C 0 1
        = (2 * (C 0 0 * Z 0 0) + C 0 1 * Z 1 0 + C 1 0 * Z 0 1) * Z 0 1 := by
      have u1 := congrArg (· * (2 * (B 0 0 * Z 0 1 - B 0 1 * Z 0 0))) p1
      have u2 := congrArg (· * (2 * (Z 0 0 * A 0 1 - Z 0 1 * A 0 0))) p2
      simp only [z00, z01, z10] at u1 u2 ⊢
      linear_combination u1 + u2
    have f10 : (2 * (Z 0 0 * Z 0 0) + 2 * (Z 0 1 * Z 1 0)) * C 1 0
        = (2 * (C 0 0 * Z 0 0) + C 0 1 * Z 1 0 + C 1 0 * Z 0 1) * Z 1 0 := by
      have u1 := congrArg (· * (2 * (B 1 0 * Z 0 0 - B 0 0 * Z 1 0))) p1
      have u2 := congrArg (· * (2 * (Z 1 0 * A 0 0 - Z 0 0 * A 1 0))) p2
      simp only [z00, z01, z10] at u1 u2 ⊢
      linear_combination u1 + u2
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using f00
    · simpa using f01
    · simpa using f10
    · simp [c1, z11]; linear_combination f00
  have zz0 : (Z * Z).trace ≠ 0 := by rw [zz2]; exact neg_ne_zero.2 (mul_ne_zero R.h2 D0)
  have back : ∀ C : M2 F, Unit2 c C → (C * A).trace = 0 → (C * B).trace = 0 →
      ((C * Z).trace / (Z * Z).trace) • Z = C := by
    intro C hC p1 p2
    rw [div_eq_inv_mul, mul_smul, ← span C hC p1 p2, smul_smul, inv_mul_cancel₀ zz0, one_smul]
  rw [Finset.sum_congr rfl (fun C _ => term C), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have card : ((Finset.univ.filter fun C : X c => (C.1 * A).trace = 0 ∧ (C.1 * B).trace = 0).card : ℤ)
      = χ (c / D) + 1 := by
    rw [← quadraticChar_card_sqrts R.two]
    norm_cast
    symm
    refine Finset.card_bij' (i := fun l hl => (⟨l • Z, ?_, ?_⟩ : X c))
      (j := fun C _ => (C.1 * Z).trace / (Z * Z).trace) ?_ ?_ ?_ ?_
    · rw [Matrix.trace_smul, Matrix.trace_fin_two, z11]; simp
    · have hl' : l ^ 2 = c / D := by simpa using hl
      rw [Matrix.det_smul, Fintype.card_fin, dZ, hl', div_mul_cancel₀ _ D0]
    · intro l _
      simp [zA, zB]
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      have h := congrArg Matrix.det (back C.1 C.2 hC.1 hC.2)
      rw [Matrix.det_smul, Fintype.card_fin, dZ, C.2.2] at h
      simpa using (eq_div_iff D0).2 h
    · intro l _
      simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      exact mul_div_cancel_right₀ _ zz0
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      exact Subtype.ext (back C.1 C.2 hC.1 hC.2)
  have k1 : χ (c / D) = χ c * χ D := by
    have : c / D = (1 / D) * (1 / D) * (c * D) := by field_simp
    rw [this, chi_sq_mul (one_div_ne_zero D0), map_mul]
  have k2 : kk c (-τ) = χ D * kk c τ := by
    unfold kk
    have : (2 * c - τ) * (2 * c - τ) * (c * (2 * c - -τ)) = D * (c * (2 * c - τ)) := by
      rw [hD]; ring
    rw [← map_mul, ← this, chi_sq_mul t1]
  rw [card, k1, k2]; ring

/-- `Mᵀ M`. -/
theorem gram (R : Ref c P₀ A₀) {A B : M2 F} (hA : Unit2 c A) (hB : Unit2 c B) :
    ∑ C : X c, sgn P₀ A₀ C.1 A * sgn P₀ A₀ C.1 B
      = kk c (A * B).trace + χ c * kk c (-(A * B).trace)
        + q * ((if B = A then 1 else 0) + χ c * if B = -A then 1 else 0) := by
  classical
  have c0 := R.c0
  have sq : ∑ C : X c, sgn P₀ A₀ C.1 A * sgn P₀ A₀ C.1 A = q + 1 := by
    rw [← card_perp R hA]
    refine Finset.sum_congr rfl fun C _ => ?_
    by_cases p : C.1 * A = -(A * C.1)
    · rw [sgn_sq R C.2 hA p, if_pos (by rw [p, neg_neg])]
    · rw [sgn_zero R p, if_neg (fun h => p (by rw [h, neg_neg]))]; simp
  have nn : A ≠ -A := by
    intro h
    have : (2 : F) • A = 0 := by rw [two_smul]; nth_rw 2 [h]; simp
    have h0 := (smul_eq_zero.1 this).resolve_left R.h2
    have := hA.2; rw [h0] at this; simp at this; exact c0 this.symm
  have tA : (A * A).trace = -(2 * c) := by
    rw [sq_eq hA]; simp [Matrix.trace_fin_two]; ring
  have k4 : kk c (-(2 * c)) = 1 := by
    unfold kk
    have : c * (2 * c - -(2 * c)) = (2 * c) * (2 * c) * 1 := by ring
    rw [this, chi_sq_mul (mul_ne_zero R.h2 c0), map_one]
  have k0 : kk c (2 * c) = 0 := by unfold kk; simp
  by_cases h1 : B = A
  · subst h1
    rw [sq, tA, k4, neg_neg, k0, if_pos rfl, if_neg nn]; ring
  by_cases h2 : B = -A
  · subst h2
    rw [if_neg h1, if_pos rfl, mul_neg, Matrix.trace_neg, tA, neg_neg, k0, k4]
    simp only [sgn_neg_right R (Subtype.prop _), mul_left_comm _ (χ c), ← Finset.mul_sum, sq]
    ring
  · rw [pair_sum R hA hB h1 h2, if_neg h1, if_neg h2]; ring

end ExtremalCovers
