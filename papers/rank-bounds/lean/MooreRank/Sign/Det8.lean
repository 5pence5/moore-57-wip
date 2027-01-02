import MooreRank.Parity
/-! # Determinants of even symmetric matrices modulo eight -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset Polynomial

/-- Over `ZMod 8` an alternating matrix of even size with odd determinant has determinant one. -/
theorem det_skew (j : ℕ) : ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Matrix α α (ZMod 8)),
    Fintype.card α = 2 * j → Sᵀ = -S → (∀ i, S i i = 0) → IsUnit S.det → S.det = 1 := by
  have fact : ∀ b : ZMod 8, 4 * b ≠ 0 → b * b = 1 := by decide
  induction j with
  | zero =>
    intro α _ _ S hc _ _ _
    have : IsEmpty α := Fintype.card_eq_zero_iff.1 hc
    simp
  | succ j ih =>
    intro α _ _ S hc hS hd hu
    have hsym : ∀ x y, S y x = -S x y := fun x y => congrFun (congrFun hS x) y
    obtain ⟨i⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨l, hl⟩ : ∃ l, 4 * S i l ≠ 0 := by
      by_contra h
      push Not at h
      have h1 : 4 * S.det = 0 := by
        have h2 := det_updateRow_smul S i 4 (S i)
        rw [updateRow_eq_self] at h2
        rw [← h2]
        exact det_eq_zero_of_row_eq_zero i fun x => by simp [h x]
      obtain ⟨u, hu⟩ := hu
      rw [← hu] at h1
      have := congrArg (· * (↑u⁻¹ : ZMod 8)) h1
      simp at this
      exact absurd this (by decide)
    have hil : i ≠ l := by rintro rfl; exact hl (by rw [hd, mul_zero])
    let β := {x : α // x ≠ i ∧ x ≠ l}
    let g : Fin 2 ⊕ β → α := Sum.elim ![i, l] Subtype.val
    have hg : Function.Bijective g := by
      constructor
      · rintro (x | x) (y | y) h
        · fin_cases x <;> fin_cases y <;> simp [g, hil, hil.symm] at h ⊢
        · fin_cases x
          · exact absurd h.symm y.2.1
          · exact absurd h.symm y.2.2
        · fin_cases y
          · exact absurd h x.2.1
          · exact absurd h x.2.2
        · exact congrArg _ (Subtype.ext h)
      · intro x
        by_cases h1 : x = i
        · exact ⟨Sum.inl 0, h1.symm⟩
        by_cases h2 : x = l
        · exact ⟨Sum.inl 1, h2.symm⟩
        exact ⟨Sum.inr ⟨x, h1, h2⟩, rfl⟩
    let e := Equiv.ofBijective g hg
    have hcβ : Fintype.card β = 2 * j := by
      have := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_fin, hc] at this; omega
    have f2 := fact (S i l) hl
    let P : Matrix (Fin 2) (Fin 2) (ZMod 8) := !![0, S i l; -S i l, 0]
    let P' : Matrix (Fin 2) (Fin 2) (ZMod 8) := !![0, -S i l; S i l, 0]
    have hPP : P * P' = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp [P, P', Matrix.mul_apply, Fin.sum_univ_two, f2]
    have hPP' : P' * P = 1 := mul_eq_one_comm.1 hPP
    let _ : Invertible P := ⟨P', hPP', hPP⟩
    let C : Matrix (Fin 2) β (ZMod 8) := of fun x y => S (![i, l] x) y
    let D : Matrix β β (ZMod 8) := of fun x y => S x y
    have hb : S.submatrix e e = fromBlocks P C (-Cᵀ) D := by
      ext (x | x) (y | y)
      · fin_cases x <;> fin_cases y <;> simp [P, e, g, hd]; exact hsym _ _
      · rfl
      · exact hsym _ _
      · rfl
    have hdet : S.det = (D - -Cᵀ * P' * C).det := by
      rw [← det_submatrix_equiv_self e S, hb, det_fromBlocks₁₁]
      have : P.det = 1 := by rw [det_fin_two_of]; linear_combination f2
      rw [this, one_mul]; rfl
    have h5 : ∀ x y, (D - -Cᵀ * P' * C) x y = S x y + (S l x * S i l * S i y -
        S i x * S i l * S l y) := fun x y => by
      simp [Matrix.mul_apply, Fin.sum_univ_two, C, D, P', Function.swap]; ring
    rw [hdet, ih β _ hcβ ?_ ?_ ?_]
    · ext x y; change (D - -Cᵀ * P' * C) y x = -((D - -Cᵀ * P' * C) x y); rw [h5, h5, hsym x y]; ring
    · intro x; rw [h5, hd]; ring
    · rwa [hdet] at hu

/-! ### The second coefficient of `det (1 + X M)` -/

section
variable {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β]

noncomputable def e2 (M : Matrix α α R) : R := (det (1 + (X : R[X]) • M.map C)).coeff 2

theorem map_det_one_add {S : Type*} [CommRing S] (g : R[X] →+* S) (M : Matrix α α R) :
    g (det (1 + (X : R[X]) • M.map C)) = det (1 + g X • M.map (fun x => g (C x))) := by
  rw [RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, map_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_apply, map_apply,
    Matrix.one_apply, Matrix.one_apply, apply_ite g, map_one, map_zero]

theorem coeff_zero_det (M : Matrix α α R) : (det (1 + (X : R[X]) • M.map C)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, map_det_one_add]; simp

theorem e2_map {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix α α R) :
    e2 (M.map f) = f (e2 M) := by
  unfold e2
  rw [← coeff_map, ← coe_mapRingHom, map_det_one_add]
  congr 3
  simp; rfl

theorem e2_comm (M : Matrix α β R) (N : Matrix β α R) : e2 (M * N) = e2 (N * M) := by
  unfold e2
  have h : ∀ {a b : Type _} [Fintype a] [Fintype b] (M : Matrix a b R) (N : Matrix b a R),
      (X : R[X]) • (M * N).map C = ((X : R[X]) • M.map C) * N.map C := fun M N => by
    rw [Matrix.map_mul, Matrix.smul_mul]
  rw [h, det_one_add_mul_comm, Matrix.mul_smul, ← Matrix.map_mul]

theorem det_eval (M : Matrix α α R) (r : R) : ∃ c, det (1 + r • M) =
    1 + r * M.trace + r ^ 2 * e2 M + r ^ 3 * c := by
  set p := det (1 + (X : R[X]) • M.map C) with hp
  have h0 : p.coeff 0 = 1 := coeff_zero_det M
  have h1 : p.coeff 1 = M.trace := coeff_det_one_add_X_smul_one M
  have h2 : p.eval r = det (1 + r • M) := by
    rw [hp, ← coe_evalRingHom, map_det_one_add]; simp
  refine ⟨(divX (divX (divX p))).eval r, ?_⟩
  have h3 := congrArg (eval r) (divX_mul_X_add p)
  have h4 := congrArg (eval r) (divX_mul_X_add (divX p))
  have h5 := congrArg (eval r) (divX_mul_X_add (divX (divX p)))
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_divX, h0, h1] at h3 h4 h5
  rw [← h2, ← h3, ← h4, ← h5]
  have : e2 M = p.coeff 2 := rfl
  norm_num
  rw [this]; ring

theorem two_e2 (M : Matrix α α R) : 2 * e2 M = M.trace ^ 2 - (M * M).trace := by
  set p := det (1 + (X : R[X]) • M.map C) with hp
  have h0 : p.coeff 0 = 1 := coeff_zero_det M
  have h1 : p.coeff 1 = M.trace := coeff_det_one_add_X_smul_one M
  have hn : det (1 - (X : R[X]) • M.map C) = p.comp (-X) := by
    rw [hp, ← coe_compRingHom_apply, map_det_one_add, sub_eq_add_neg, ← neg_smul]
    congr 3
    · simp
    · ext i j; simp
  set q := det (1 + (X : R[X]) • (-(M * M)).map C) with hq
  have h2 : q.coeff 1 = -(M * M).trace := by
    rw [hq, coeff_det_one_add_X_smul_one, trace_neg]
  have h3 : p * p.comp (-X) = q.comp (X ^ 2) := by
    rw [← hn, hp, ← det_mul, hq, ← coe_compRingHom_apply, map_det_one_add]
    have : (1 + (X : R[X]) • M.map C) * (1 - (X : R[X]) • M.map C) =
        1 - (X ^ 2 : R[X]) • (M * M).map C := by
      rw [Matrix.map_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.add_mul, Matrix.mul_one, smul_add, Matrix.smul_mul, smul_smul, sq,
        Matrix.one_mul]; abel
    rw [this, sub_eq_add_neg, ← smul_neg]
    congr 3
    · simp
    · ext i j : 2; simp [← Matrix.map_mul]
  have h4 := congrArg (fun p => p.coeff 2) h3
  have h5 : ∀ n, (p.comp (-X)).coeff n = (-1) ^ n * p.coeff n := fun n => by
    rw [show (-X : R[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, mul_comm]
  have h6 : (q.comp (X ^ 2)).coeff 2 = q.coeff 1 := by
    rw [← expand_eq_comp_X_pow, coeff_expand (by norm_num)]; norm_num
  rw [h6, h2, coeff_mul] at h4
  have h7 : antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [h7] at h4
  simp [h5, h0, h1] at h4
  have : e2 M = p.coeff 2 := rfl
  rw [this]; linear_combination h4
end

/-- **The determinant modulo eight** of an even symmetric matrix `L + Lᵀ` of size `2 j`, through
the inverse `W` of the alternating matrix `L - Lᵀ`. -/
theorem det_eight {α : Type} [Fintype α] [DecidableEq α] (L W : Matrix α α (ZMod 8)) (j : ℕ)
    (hc : Fintype.card α = 2 * j) (hW : W * (L - Lᵀ) = 1) :
    (L + Lᵀ).det = 1 - 2 * j + 4 * e2 (W * Lᵀ) := by
  have hW' : (L - Lᵀ) * W = 1 := mul_eq_one_comm.1 hW
  have hK : (L - Lᵀ).det = 1 := by
    refine det_skew j α _ hc ?_ ?_ ?_
    · rw [transpose_sub, transpose_transpose, neg_sub]
    · intro i; simp
    · exact IsUnit.of_mul_eq_one W.det (by rw [← det_mul, hW', det_one])
  have h1 : L + Lᵀ = (L - Lᵀ) * (1 + (2 : ZMod 8) • (W * Lᵀ)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hW', Matrix.one_mul,
      two_smul]; abel
  have hWT : Wᵀ = -W := by
    have h2 := congrArg transpose hW'
    rw [transpose_mul, transpose_sub, transpose_transpose, transpose_one] at h2
    have h3 : -Wᵀ * (L - Lᵀ) = 1 := by
      rw [← h2, Matrix.neg_mul, ← Matrix.mul_neg, neg_sub]
    have h4 : -Wᵀ = W := by
      calc -Wᵀ = -Wᵀ * ((L - Lᵀ) * W) := by rw [hW', Matrix.mul_one]
        _ = W := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
    rw [← neg_neg Wᵀ, h4]
  have h2 : 2 * (W * Lᵀ).trace = -(2 * j) := by
    have h3 : (W * L).trace = -(W * Lᵀ).trace := by
      rw [← trace_transpose, transpose_mul, hWT, Matrix.mul_neg, trace_neg, trace_mul_comm]
    have h4 := congrArg trace hW
    rw [Matrix.mul_sub, trace_sub, h3, trace_one, hc] at h4
    push_cast at h4
    linear_combination -h4
  obtain ⟨c, h3⟩ := det_eval (W * Lᵀ) 2
  rw [h1, det_mul, hK, one_mul, h3, h2]
  have : (2 : ZMod 8) ^ 3 = 0 := by decide
  rw [this]; ring

end MooreRank
