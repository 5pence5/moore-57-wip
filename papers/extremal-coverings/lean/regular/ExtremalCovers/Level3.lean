import ExtremalCovers.Product

open Matrix Finset

set_option linter.unusedSectionVars false

namespace ExtremalCovers

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "χ" => quadraticChar F

variable {c : F} {P₀ A₀ : M2 F}

local notation "q" => (Fintype.card F : ℤ)

/-- The sum that reduces to a binary quadratic form. -/
theorem tsum (R : Ref c P₀ A₀) {P B : M2 F} (hP : Unit2 c P) (hB : Unit2 c B) :
    ∑ A : X c, sgn P₀ A₀ P A.1 * kk c (A.1 * B).trace = q * sgn P₀ A₀ P B := by
  classical
  have hq : (1 : ℤ) < q := by exact_mod_cast Fintype.one_lt_card
  have c0 := R.c0
  -- for any reference `U` perpendicular to `P`
  have main : ∀ U : M2 F, Unit2 c U → P * U = -(U * P) →
      (q - 1) * ∑ A : X c, sgn P₀ A₀ P A.1 * kk c (A.1 * B).trace
        = sgn P₀ A₀ P U * ∑ v : F × F, χ ((c * (2 * c - (U * B).trace)) * (v.1 * v.1)
            + (-(2 * c * (P * U * B).trace)) * (v.1 * v.2)
            + (c * c * (2 * c + (U * B).trace)) * (v.2 * v.2)) := by
    intro U hU hPU
    have form : ∀ s t : F, (zz P s t * U * zz P s (-t) * B).trace
        = s * s * (U * B).trace + 2 * (s * t) * (P * U * B).trace - c * (t * t) * (U * B).trace := by
      intro s t
      have e1 : U * P = -(P * U) := by rw [hPU, neg_neg]
      have e2 : P * (P * U) = -(c • U) := by
        rw [← mul_assoc, sq_eq hP]; simp
      have : zz P s t * U * zz P s (-t) * B
          = (s * s) • (U * B) + (2 * (s * t)) • (P * U * B) - (c * (t * t)) • (U * B) := by
        have : zz P s t * U * zz P s (-t)
            = (s * s) • U + (2 * (s * t)) • (P * U) - (c * (t * t)) • U := by
          simp only [zz, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            mul_assoc, e2, smul_smul, neg_smul, e1, smul_neg, smul_add, mul_neg]
          module
        rw [this, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
      rw [this]; simp [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul]
    have h := sum_perp R hP hU hPU (fun A => sgn P₀ A₀ P A.1 * kk c (A.1 * B).trace)
      (fun v => sgn P₀ A₀ P U * χ ((c * (2 * c - (U * B).trace)) * (v.1 * v.1)
            + (-(2 * c * (P * U * B).trace)) * (v.1 * v.2)
            + (c * c * (2 * c + (U * B).trace)) * (v.2 * v.2))) (by simp) (by
        rintro ⟨s, t⟩ hv A hA
        have hst : s ≠ 0 ∨ t ≠ 0 := by
          by_contra hcon; push Not at hcon; exact hv (by rw [hcon.1, hcon.2])
        obtain ⟨g, hg⟩ := zz_unit R.ns hP hst
        simp only at hA ⊢
        have hN := zz_det hP s t
        have sA := sgn_conj R (I := P) (J := U) (I' := P) (J' := A.1) g
          (by rw [hg]; exact zz_comm _ _ _) (by rw [hg]; exact hA)
        rw [sA, hg, hN, mul_comm (χ (s * s + c * (t * t))) (sgn P₀ A₀ P U),
          mul_assoc (sgn P₀ A₀ P U)]
        congr 1
        unfold kk
        rw [← map_mul]
        congr 1
        have hz : zz P s t * zz P s (-t) = (s * s + c * (t * t)) • (1 : M2 F) := by
          simp only [zz, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            sq_eq hP, smul_smul, neg_smul, mul_neg, smul_neg]
          module
        have hT : (s * s + c * (t * t)) * (A.1 * B).trace
            = (zz P s t * U * zz P s (-t) * B).trace := by
          rw [hA, mul_assoc A.1, hz]; simp [Matrix.trace_smul]
        rw [form] at hT
        linear_combination c * hT)
    rw [← Finset.mul_sum] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases p : P * A.1 = -(A.1 * P)
    · rw [if_pos p]
    · rw [if_neg p, sgn_zero R p, zero_mul]
  by_cases hPB : P * B = -(B * P)
  · have h := main B hB hPB
    have t1 : (B * B).trace = -(2 * c) := by
      rw [sq_eq hB]; simp [Matrix.trace_fin_two]; ring
    have t2 : (P * B * B).trace = 0 := by
      rw [mul_assoc, sq_eq hB]; simp [hP.1]
    have : ∀ v : F × F, χ ((c * (2 * c - (B * B).trace)) * (v.1 * v.1)
            + (-(2 * c * (P * B * B).trace)) * (v.1 * v.2)
            + (c * c * (2 * c + (B * B).trace)) * (v.2 * v.2)) = χ (v.1 * v.1) := by
      intro v
      rw [t1, t2, ← chi_sq_mul (mul_ne_zero R.h2 c0) (v.1 * v.1)]
      congr 1; ring
    rw [Finset.sum_congr rfl (fun v _ => this v), sum_sq] at h
    apply mul_left_cancel₀ (show q - 1 ≠ 0 by omega)
    rw [h]; ring
  · obtain ⟨U, hU, hPU⟩ := exists_perp R hP
    have h := main U hU hPU
    have id : (P * U * B).trace * (P * U * B).trace + c * ((U * B).trace * (U * B).trace)
        + c * ((P * B).trace * (P * B).trace) = 4 * (c * c * c) := by
      have hpu := (perp_iff hP hU).1 hPU
      rw [trace_eq hP hU] at hpu
      rw [trace_eq hU hB, trace_eq hP hB]
      obtain ⟨p1, p2⟩ := ent hP
      obtain ⟨u1, u2⟩ := ent hU
      obtain ⟨b1, b2⟩ := ent hB
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, p1, u1, b1]
      set u := -(U 0 0 * U 0 0) - U 0 1 * U 1 0
      set b := -(B 0 0 * B 0 0) - B 0 1 * B 1 0
      linear_combination (4 * u * b - (2 * (U 0 0 * B 0 0) + U 0 1 * B 1 0 + U 1 0 * B 0 1) ^ 2) * p2
        + (4 * c * b - (2 * (P 0 0 * B 0 0) + P 0 1 * B 1 0 + P 1 0 * B 0 1) ^ 2) * u2
        + 4 * c ^ 2 * b2
        - (b * (2 * (P 0 0 * U 0 0) + P 0 1 * U 1 0 + P 1 0 * U 0 1)
          + (2 * (P 0 0 * B 0 0) + P 0 1 * B 1 0 + P 1 0 * B 0 1)
            * (2 * (U 0 0 * B 0 0) + U 0 1 * B 1 0 + U 1 0 * B 0 1)) * hpu
    have hr : (P * B).trace ≠ 0 := fun h => hPB ((perp_iff hP hB).2 h)
    have ha : c * (2 * c - (U * B).trace) ≠ 0 := by
      refine mul_ne_zero c0 fun h0 => ?_
      have h1 : (U * B).trace = 2 * c := by linear_combination -h0
      rw [h1] at id
      apply R.ns ((P * U * B).trace / (P * B).trace)
      field_simp; linear_combination id
    rw [sum_form R.two ha, mul_zero] at h
    · rw [(mul_eq_zero.1 h).resolve_left (by omega), sgn_zero R hPB, mul_zero]
    · have : -(2 * c * (P * U * B).trace) * -(2 * c * (P * U * B).trace)
          - 4 * (c * (2 * c - (U * B).trace)) * (c * c * (2 * c + (U * B).trace))
          = -(4 * (c * c * c) * ((P * B).trace * (P * B).trace)) := by
        linear_combination 4 * (c * c) * id
      rw [this]
      have h4 : (4 : F) ≠ 0 := by
        have := mul_ne_zero R.h2 R.h2; norm_num at this; exact this
      simp [h4, c0, hr]

/-- The matrix of signs on `X`. -/
noncomputable def MM (c : F) (P₀ A₀ : M2 F) : Matrix (X c) (X c) ℤ :=
  fun I J => sgn P₀ A₀ I.1 J.1

/-- `M Mᵀ M = 4q M`. -/
theorem level3 (R : Ref c P₀ A₀) :
    MM c P₀ A₀ * (MM c P₀ A₀)ᵀ * MM c P₀ A₀ = (4 * q) • MM c P₀ A₀ := by
  classical
  ext P B
  rw [mul_assoc, Matrix.mul_apply]
  have e : ∀ A : X c, ((MM c P₀ A₀)ᵀ * MM c P₀ A₀) A B
      = kk c (A.1 * B.1).trace + χ c * kk c (-(A.1 * B.1).trace)
        + q * ((if B.1 = A.1 then 1 else 0) + χ c * if B.1 = -A.1 then 1 else 0) := by
    intro A
    rw [Matrix.mul_apply, ← gram R A.2 B.2]; rfl
  have cc : χ c * χ c = 1 := chi_mul_self R.c0
  let ng : X c ≃ X c :=
    { toFun := fun A => ⟨-A.1, neg_unit A.2⟩
      invFun := fun A => ⟨-A.1, neg_unit A.2⟩
      left_inv := fun A => Subtype.ext (neg_neg _)
      right_inv := fun A => Subtype.ext (neg_neg _) }
  have T := tsum R P.2 B.2
  have T' : ∑ A : X c, sgn P₀ A₀ P.1 A.1 * kk c (-(A.1 * B.1).trace)
      = χ c * (q * sgn P₀ A₀ P.1 B.1) := by
    rw [← T, ← Equiv.sum_comp ng, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [ng, Equiv.coe_fn_mk]
    rw [sgn_neg_right R P.2, neg_mul, Matrix.trace_neg, neg_neg, mul_assoc]
  have D1 : ∑ A : X c, sgn P₀ A₀ P.1 A.1 * (if B.1 = A.1 then 1 else 0) = sgn P₀ A₀ P.1 B.1 := by
    rw [Finset.sum_eq_single B]
    · simp
    · intro A _ h; rw [if_neg (fun h' => h (Subtype.ext h'.symm)), mul_zero]
    · simp
  have D2 : ∑ A : X c, sgn P₀ A₀ P.1 A.1 * (if B.1 = -A.1 then 1 else 0)
      = χ c * sgn P₀ A₀ P.1 B.1 := by
    rw [Finset.sum_eq_single (ng B)]
    · simp [ng, sgn_neg_right R P.2]
    · intro A _ h
      rw [if_neg (fun h' => h (Subtype.ext (by simp [ng, h']))), mul_zero]
    · simp
  simp only [e]
  have split : ∀ A : X c, MM c P₀ A₀ P A * (kk c (A.1 * B.1).trace + χ c * kk c (-(A.1 * B.1).trace)
        + q * ((if B.1 = A.1 then 1 else 0) + χ c * if B.1 = -A.1 then 1 else 0))
      = sgn P₀ A₀ P.1 A.1 * kk c (A.1 * B.1).trace
        + χ c * (sgn P₀ A₀ P.1 A.1 * kk c (-(A.1 * B.1).trace))
        + q * (sgn P₀ A₀ P.1 A.1 * (if B.1 = A.1 then 1 else 0))
        + q * χ c * (sgn P₀ A₀ P.1 A.1 * (if B.1 = -A.1 then 1 else 0)) := by
    intro A; simp only [MM]; ring
  rw [Finset.sum_congr rfl (fun A _ => split A)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, T, T', D1, D2]
  simp only [MM, Matrix.smul_apply, smul_eq_mul]
  linear_combination (2 * q * sgn P₀ A₀ P.1 B.1) * cc

end ExtremalCovers
