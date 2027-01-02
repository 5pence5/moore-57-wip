import RulingOut.Explicit

/-!
# Theorem 2.1, with zero diagonal
-/

open Matrix Polynomial

namespace RulingOut

/-- Everything about the adjacency matrix of a Moore graph of degree 57, over a ring, except that its
entries are 0 and 1. -/
structure Good {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) :
    Prop where
  symm : M.IsSymm
  diag : ∀ i, M i i = 0
  row : ∀ i, ∑ j, M i j = 57
  quad : M * M + M = (56 : R) • 1 + of fun _ _ => 1
  charpoly : M.charpoly = (X - C 57) * (X - C 7) ^ 1729 * (X + C 8) ^ 1520

section
variable {n : Type*} [Fintype n] [DecidableEq n] {N : Matrix n n ℤ} {D : ℤ}

/-- The eigenvalues and their multiplicities. -/
theorem StandIn.charpoly (H : StandIn N D) (hD : 0 < D) :
    N.charpoly = (X - C (57 * D)) * (X - C (7 * D)) ^ 1729 * (X + C (8 * D)) ^ 1520 := by
  let M : Matrix n n ℝ := N.map (Int.castRingHom ℝ)
  have hM : M.IsHermitian := by
    ext i j; simpa [M] using congrFun (congrFun H.symm i) j
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  let JR : Matrix n n ℝ := of fun _ _ => 1
  have hJ : (J n).map (Int.castRingHom ℝ) = JR := by ext; simp [JR]
  have row : M * JR = (57 * D : ℝ) • JR := by
    have := congrArg (Int.castRingHom ℝ).mapMatrix H.row
    rw [map_mul] at this
    simp only [RingHom.mapMatrix_apply, hJ] at this
    rw [this]; ext; simp [JR]
  have quad : M * M + (D : ℝ) • M = (D * D : ℝ) • ((56 : ℝ) • 1 + JR) := by
    ext i j
    have h := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun H.quad i) j)
    rw [Matrix.add_apply, Matrix.mul_apply] at h ⊢
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply, M, JR,
      Matrix.map_apply, eq_intCast] at h ⊢
    push_cast at h; exact h
  -- each eigenvalue
  have ev : ∀ i, hM.eigenvalues i = 57 * D ∨ hM.eigenvalues i = 7 * D ∨ hM.eigenvalues i = -8 * D := by
    intro i
    let v : n → ℝ := hM.eigenvectorBasis i
    have hv : M *ᵥ v = hM.eigenvalues i • v := hM.mulVec_eigenvectorBasis i
    have hv0 : v ≠ 0 := fun h => hM.eigenvectorBasis.orthonormal.ne_zero i (by ext k; exact congrFun h k)
    have h1 : (D * D : ℝ) • (JR *ᵥ v) =
        (hM.eigenvalues i * hM.eigenvalues i + D * hM.eigenvalues i - D * D * 56) • v := by
      have := congrArg (· *ᵥ v) quad
      simp only [add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, hv, mulVec_smul] at this
      linear_combination (norm := module) -this
    have h2 : M *ᵥ (JR *ᵥ v) = (57 * D : ℝ) • (JR *ᵥ v) := by
      rw [mulVec_mulVec, row, smul_mulVec]
    have h3 := congrArg (M *ᵥ ·) h1
    simp only [mulVec_smul, h2, hv] at h3
    rw [smul_comm, h1, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at h3
    have h4 := (smul_eq_zero.1 h3).resolve_right hv0
    have h5 : (hM.eigenvalues i - 57 * D) * ((hM.eigenvalues i - 7 * D) * (hM.eigenvalues i + 8 * D)) = 0 := by
      linear_combination -h4
    rcases mul_eq_zero.1 h5 with h | h
    · left; linarith
    rcases mul_eq_zero.1 h with h | h
    · right; left; linarith
    · right; right; linarith
  -- traces
  have t1 : ∑ i, hM.eigenvalues i = 0 := by
    have := hM.trace_eq_sum_eigenvalues
    have h0 : M.trace = 0 := by simp [Matrix.trace, M, H.diag]
    rw [h0] at this; simpa using this.symm
  have t2 : ∑ i, hM.eigenvalues i ^ 2 = 3250 * 57 * D ^ 2 := by
    have h1 : (M * M).trace = ∑ i, hM.eigenvalues i ^ 2 := by
      have h3 : (diagonal hM.eigenvalues : Matrix n n ℝ) * diagonal hM.eigenvalues =
          diagonal fun i => hM.eigenvalues i ^ 2 := by
        rw [diagonal_mul_diagonal]; simp only [pow_two]
      have h4 := congrArg (fun T => (T * T).trace) hM.spectral_theorem
      simp only [← map_mul] at h4
      rw [h4, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
      exact (congrArg trace h3).trans (trace_diagonal _)
    have h2 := congrArg Matrix.trace quad
    rw [trace_add, trace_smul, trace_smul, trace_add, trace_smul, trace_one, H.card, h1,
      show M.trace = 0 by simp [Matrix.trace, M, H.diag],
      show JR.trace = 3250 by simp [Matrix.trace, JR, H.card]] at h2
    simp only [smul_eq_mul] at h2
    push_cast at h2; linarith
  let A := Finset.univ.filter fun i => hM.eigenvalues i = 57 * D
  let B := Finset.univ.filter fun i => hM.eigenvalues i = 7 * D
  let E := Finset.univ.filter fun i => hM.eigenvalues i = -8 * D
  have key : ∀ {S : Type} [CommMonoid S] (f : ℝ → S), ∏ i, f (hM.eigenvalues i) =
      f (57 * D) ^ A.card * f (7 * D) ^ B.card * f (-8 * D) ^ E.card := by
    intro S _ f
    have e1 : ∀ i, f (hM.eigenvalues i) = (if hM.eigenvalues i = 57 * D then f (57 * D) else 1) *
        (if hM.eigenvalues i = 7 * D then f (7 * D) else 1) *
        (if hM.eigenvalues i = -8 * D then f (-8 * D) else 1) := by
      intro i
      rcases ev i with h | h | h <;> rw [h]
      · rw [ite_eq_left rfl, ite_eq_right (by intro h; nlinarith), ite_eq_right (by intro h; nlinarith), mul_one, mul_one]
      · rw [ite_eq_right (by intro h; nlinarith), ite_eq_left rfl, ite_eq_right (by intro h; nlinarith), mul_one, one_mul]
      · rw [ite_eq_right (by intro h; nlinarith), ite_eq_right (by intro h; nlinarith), ite_eq_left rfl, one_mul, one_mul]
    simp_rw [e1, Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]; rfl
  have add : ∀ f : ℝ → ℝ, ∑ i, f (hM.eigenvalues i) =
      A.card * f (57 * D) + B.card * f (7 * D) + E.card * f (-8 * D) := by
    intro f
    have := key (S := Multiplicative ℝ) fun x => Multiplicative.ofAdd (f x)
    have := congrArg Multiplicative.toAdd this
    simpa using this
  have c0 := add fun _ => 1
  have c1 := add id
  have c2 := add (· ^ 2)
  simp only [id, t1, t2] at c1 c2
  simp only [Finset.sum_const, Finset.card_univ, H.card, nsmul_eq_mul, mul_one] at c0
  have c1' : 57 * (A.card : ℝ) + 7 * B.card - 8 * E.card = 0 := by
    have : (D : ℝ) * (57 * A.card + 7 * B.card - 8 * E.card) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hDr.ne'
  have c2' : 57 ^ 2 * (A.card : ℝ) + 49 * B.card + 64 * E.card = 3250 * 57 := by
    have : (D : ℝ) ^ 2 * (57 ^ 2 * (A.card : ℝ) + 49 * B.card + 64 * E.card - 3250 * 57) = 0 := by
      linarith
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  push_cast at c0
  have a1 : A.card = 1 := by exact_mod_cast (by linarith : (A.card : ℝ) = 1)
  have a2 : B.card = 1729 := by exact_mod_cast (by linarith : (B.card : ℝ) = 1729)
  have a3 : E.card = 1520 := by exact_mod_cast (by linarith : (E.card : ℝ) = 1520)
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  rw [← Matrix.charpoly_map, hM.charpoly_eq]
  have := key fun x => (X - C x : ℝ[X])
  rw [a1, a2, a3, pow_one] at this
  refine this.trans ?_
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, map_X, map_C]
  simp [sub_eq_add_neg]

/-- Divide by `D` in any ring where `D` is invertible. -/
theorem StandIn.good (H : StandIn N D) (hD : 0 < D) {R : Type*} [CommRing R] (u : R) (hu : u * D = 1) :
    Good (u • N.map (Int.castRingHom R)) := by
  have hc : ∀ i j, (u • N.map (Int.castRingHom R)) i j = u * (N i j : R) := fun _ _ => rfl
  refine ⟨?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · ext i j; rw [transpose_apply, hc, hc, show N j i = N i j from congrFun (congrFun H.symm i) j]
  · rw [hc, H.diag, Int.cast_zero, mul_zero]
  · have h := congrFun (congrFun H.row i) i
    rw [Matrix.mul_apply] at h
    simp only [Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul] at h
    simp only [hc, ← Finset.mul_sum, ← Int.cast_sum, h]
    push_cast; linear_combination 57 * hu
  · ext i j
    have h := congrArg (Int.cast : ℤ → R) (congrFun (congrFun H.quad i) j)
    rw [Matrix.add_apply, Matrix.mul_apply] at h ⊢
    simp only [hc, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply] at h ⊢
    push_cast at h
    have e : ∑ x, u * (N i x : R) * (u * (N x j : R)) = u * u * ∑ x, (N i x : R) * N x j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    linear_combination u * u * h + (-(u * (N i j : R)) + (u * D + 1) * (56 * (if i = j then 1 else 0) + 1)) * hu
  · let f : ℤ[X] →+* R[X] := Polynomial.eval₂RingHom (C.comp (Int.castRingHom R)) (C (D : R) * X)
    have hCu : C u * C (D : R) = 1 := by rw [← C_mul, hu, C_1]
    have h1 : charmatrix (u • N.map (Int.castRingHom R)) = C u • (charmatrix N).map f := by
      ext1 i j
      rw [Matrix.smul_apply, Matrix.map_apply, charmatrix_apply, charmatrix_apply, hc]
      by_cases hij : i = j
      · subst hij
        simp only [diagonal_apply_eq, map_sub, smul_eq_mul, f, coe_eval₂RingHom, eval₂_X, eval₂_C]
        rw [C_mul, RingHom.comp_apply, eq_intCast]
        linear_combination -X * hCu
      · simp only [diagonal_apply_ne _ hij, map_sub, smul_eq_mul, f, coe_eval₂RingHom, eval₂_C, map_zero]
        rw [C_mul, RingHom.comp_apply, eq_intCast]
        ring
    rw [Matrix.charpoly, h1, det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      ← Matrix.charpoly, H.charpoly hD, H.card, show 3250 = 1 + 1729 + 1520 by norm_num, pow_add, pow_add,
      pow_one]
    have fX : f X = C (D : R) * X := eval₂_X _ _
    have fC : ∀ z : ℤ, f (C z) = C (z : R) := fun z => eval₂_C _ _
    rw [map_mul f, map_mul f, map_pow, map_pow, map_sub, map_sub, map_add, fX, fC, fC, fC, Int.cast_mul,
      Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_ofNat, Int.cast_ofNat, C_mul, C_mul, C_mul]
    have g : ∀ a : R[X], C u * (C (D : R) * X - a * C (D : R)) = X - a := fun a => by
      linear_combination (X - a) * hCu
    have g' : ∀ a : R[X], C u * (C (D : R) * X + a * C (D : R)) = X + a := fun a => by
      linear_combination (X + a) * hCu
    rw [← g (C 57), ← g (C 7), ← g' (C 8), mul_pow, mul_pow]
    generalize (C (D : R) * X - C 7 * C (D : R)) ^ 1729 = p
    generalize (C (D : R) * X + C 8 * C (D : R)) ^ 1520 = q
    generalize C u ^ 1729 = p'
    generalize C u ^ 1520 = q'
    ring

end

theorem Good.reindex {R : Type*} [CommRing R] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {M : Matrix n n R} (H : Good M) (e : n ≃ m) : Good (M.submatrix e.symm e.symm) where
  symm := by ext i j; exact congrFun (congrFun H.symm _) _
  diag i := H.diag _
  row i := by rw [← H.row (e.symm i)]; exact e.symm.sum_comp fun j => M (e.symm i) j
  quad := by
    rw [submatrix_mul_equiv]
    ext i j
    have := congrFun (congrFun H.quad (e.symm i)) (e.symm j)
    simp only [Matrix.add_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      e.symm.injective.eq_iff] at this ⊢
    exact this
  charpoly := by rw [← H.charpoly]; exact Matrix.charpoly_reindex e M

theorem Good.prod {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n R} {N : Matrix n n S} (H : Good M) (K : Good N) :
    Good (of fun i j => (M i j, N i j) : Matrix n n (R × S)) := by
  have h1 : (of fun i j => (M i j, N i j) : Matrix n n (R × S)).map (RingHom.fst R S) = M := rfl
  have h2 : (of fun i j => (M i j, N i j) : Matrix n n (R × S)).map (RingHom.snd R S) = N := rfl
  refine ⟨?_, fun i => Prod.ext (H.diag i) (K.diag i), fun i => Prod.ext ?_ ?_, ?_, ?_⟩
  · ext i j
    · exact congrFun (congrFun H.symm i) j
    · exact congrFun (congrFun K.symm i) j
  · rw [Prod.fst_sum]; exact H.row i
  · rw [Prod.snd_sum]; exact K.row i
  · ext i j
    · have := congrFun (congrFun H.quad i) j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Prod.fst_add, Prod.fst_sum, Prod.fst_mul, smul_eq_mul, apply_ite Prod.fst] at this ⊢
      exact this
    · have := congrFun (congrFun K.quad i) j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Prod.snd_add, Prod.snd_sum, Prod.snd_mul, smul_eq_mul, apply_ite Prod.snd] at this ⊢
      exact this
  · have e1 := H.charpoly
    have e2 := K.charpoly
    rw [← h1, charpoly_map] at e1
    rw [← h2, charpoly_map] at e2
    have f1 : ∀ p q : (R × S)[X], p.map (RingHom.fst R S) = q.map (RingHom.fst R S) →
        p.map (RingHom.snd R S) = q.map (RingHom.snd R S) → p = q := fun p q h h' => by
      refine Polynomial.ext_iff.2 fun k => Prod.ext ?_ ?_
      · have := Polynomial.ext_iff.1 h k
        rwa [coeff_map, coeff_map] at this
      · have := Polynomial.ext_iff.1 h' k
        rwa [coeff_map, coeff_map] at this
    refine f1 _ _ (e1.trans ?_) (e2.trans ?_) <;>
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, map_X,
        map_ofNat, Polynomial.map_ofNat]

theorem Good.map {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n R} (H : Good M) (f : R →+* S) : Good (M.map f) where
  symm := by ext i j; exact congrArg f (congrFun (congrFun H.symm i) j)
  diag i := by rw [Matrix.map_apply, H.diag, map_zero]
  row i := by simp only [Matrix.map_apply, ← map_sum, H.row, map_ofNat]
  quad := by
    have := congrArg f.mapMatrix H.quad
    rw [map_add, map_mul] at this
    refine Eq.trans this ?_
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, map_add, map_one,
      apply_ite f, map_ofNat, map_zero]
  charpoly := by
    rw [charpoly_map, H.charpoly]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, map_X,
      map_ofNat, Polynomial.map_ofNat]

/-- A stand-in exists over every ring in which 325 is invertible, ... -/
theorem exists_good₁ {R : Type*} [CommRing R] (u : R) (hu : u * 325 = 1) :
    ∃ M : Matrix (Fin 3250) (Fin 3250) R, Good M :=
  ⟨_, (standIn₁.good (by norm_num) u (by simpa using hu)).reindex
    (Fintype.equivFinOfCardEq standIn₁.card)⟩

/-- ... and over every ring in which 56 is invertible. -/
theorem exists_good₂ {R : Type*} [CommRing R] (u : R) (hu : u * 56 = 1) :
    ∃ M : Matrix (Fin 3250) (Fin 3250) R, Good M :=
  ⟨_, (standIn₂.good (by norm_num) u (by simpa using hu)).reindex
    (Fintype.equivFinOfCardEq standIn₂.card)⟩

/-- Over the rationals. -/
theorem exists_good_rat : ∃ M : Matrix (Fin 3250) (Fin 3250) ℚ, Good M :=
  exists_good₂ (1 / 56) (by norm_num)

/-- **Theorem 2.1 of paper 7, with zero diagonal**: a stand-in exists modulo every `m ≥ 1`. -/
theorem exists_good_zmod (m : ℕ) (hm : m ≠ 0) : ∃ M : Matrix (Fin 3250) (Fin 3250) (ZMod m), Good M := by
  have inv : ∀ c n : ℕ, Nat.Coprime c n → ∃ u : ZMod n, u * (c : ZMod n) = 1 := fun c n h =>
    ⟨(c : ZMod n)⁻¹, by rw [mul_comm]; exact ZMod.coe_mul_inv_eq_one c h⟩
  let c := ordCompl[2] m
  have hc : c ≠ 0 := (Nat.ordCompl_pos 2 hm).ne'
  let b := ordCompl[7] c
  let a := ordProj[2] m * ordProj[7] c
  have hab : a * b = m := by
    change ordProj[2] m * ordProj[7] c * ordCompl[7] c = m
    rw [mul_assoc, Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]
  have h7 : Nat.Coprime 7 b := Nat.coprime_ordCompl (by norm_num) hc
  have h2 : Nat.Coprime 2 b :=
    (Nat.coprime_ordCompl (by norm_num) hm).coprime_dvd_right (Nat.ordCompl_dvd c 7)
  have hcop : Nat.Coprime a b :=
    Nat.Coprime.mul_left (h2.pow_left _) (h7.pow_left _)
  have ha : Nat.Coprime 325 a :=
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (by norm_num)) (Nat.Coprime.pow_right _ (by norm_num))
  have hb : Nat.Coprime 56 b := by
    rw [show 56 = 2 ^ 3 * 7 by norm_num]; exact Nat.Coprime.mul_left (h2.pow_left _) h7
  obtain ⟨u, hu⟩ := inv _ _ ha
  obtain ⟨w, hw⟩ := inv _ _ hb
  obtain ⟨M, hM⟩ := exists_good₁ u (by simpa using hu)
  obtain ⟨N, hN⟩ := exists_good₂ w (by simpa using hw)
  rw [← hab]
  exact ⟨_, (hM.prod hN).map (ZMod.chineseRemainder hcop).symm.toRingHom⟩

end RulingOut
