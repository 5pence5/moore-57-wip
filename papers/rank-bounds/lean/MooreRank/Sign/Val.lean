import MooreRank.Parity
/-! # Powers of a prime dividing a determinant, to second order -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset

theorem map_intCast_mul {R : Type*} [CommRing R] {α β γ : Type*} [Fintype β] (P : Matrix α β ℤ)
    (Q : Matrix β γ ℤ) : (P * Q).map (Int.cast : ℤ → R) =
      P.map (Int.cast : ℤ → R) * Q.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

/-- columns adapted to the kernel modulo `p` -/
theorem adapted (p : ℕ) [Fact p.Prime] {m : ℕ} (S : Matrix (Fin m) (Fin m) ℤ) :
    ∃ (a : ℕ) (P N : Matrix (Fin m) (Fin m) ℤ) (b : Fin m → Prop), ∃ _ : DecidablePred b,
      a + (S.map (Int.cast : ℤ → ZMod p)).rank = m ∧ ¬ (p : ℤ) ∣ P.det ∧
      S * P = N * diagonal (fun j => if b j then (p : ℤ) else 1) ∧
      ∏ j, (if b j then (p : ℤ) else 1) = (p : ℤ) ^ a ∧
      ∀ y : Fin m → ℤ, (S.map (Int.cast : ℤ → ZMod p)) *ᵥ (fun i => (((P *ᵥ y) i : ℤ) : ZMod p)) = 0 →
        ∀ j, ¬ b j → (p : ℤ) ∣ y j := by
  set M := S.map (Int.cast : ℤ → ZMod p) with hM
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl (LinearMap.ker M.mulVecLin)
  set K := LinearMap.ker M.mulVecLin with hK
  let B := ((Module.finBasis (ZMod p) K).prod (Module.finBasis (ZMod p) K')).map
    (Submodule.prodEquivOfIsCompl K K' hK')
  have hm : Module.finrank (ZMod p) K + M.rank = m := by
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [finrank_range_mulVecLin, Module.finrank_fin_fun, add_comm] at this
    exact this
  have hc : Fintype.card (Fin (Module.finrank (ZMod p) K) ⊕ Fin (Module.finrank (ZMod p) K')) =
      Fintype.card (Fin m) := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun, Fintype.card_fin]
  let σ := Fintype.equivOfCardEq hc
  let B' := B.reindex σ
  choose lift hlift using ZMod.intCast_surjective (n := p)
  let P : Matrix (Fin m) (Fin m) ℤ := of fun i j => lift (B' j i)
  have hP : P.map (Int.cast : ℤ → ZMod p) = (Pi.basisFun (ZMod p) (Fin m)).toMatrix B' := by
    ext i j; simp [P, hlift, Module.Basis.toMatrix_apply]
  have hPd : ¬ (p : ℤ) ∣ P.det := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_det, hP]
    intro h
    have := congrArg det ((Pi.basisFun (ZMod p) (Fin m)).toMatrix_mul_toMatrix_flip B')
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  have hcol : ∀ x i, (p : ℤ) ∣ (S * P) i (σ (Sum.inl x)) := fun x i => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : B' (σ (Sum.inl x)) ∈ K := by simp [B', B]
    have h2 : (M *ᵥ B' (σ (Sum.inl x))) i = 0 := congrFun (LinearMap.mem_ker.1 h1) i
    rw [← h2]
    simp [Matrix.mul_apply, mulVec, dotProduct, hM, P, hlift]
  choose q hq using hcol
  let b : Fin m → Prop := fun j => (σ.symm j).isLeft = true
  let N : Matrix (Fin m) (Fin m) ℤ := of fun i j =>
    Sum.elim (fun x => q x i) (fun _ => (S * P) i j) (σ.symm j)
  refine ⟨_, P, N, b, inferInstance, hm, hPd, ?_, ?_, ?_⟩
  · ext i j
    rw [mul_diagonal]
    obtain ⟨y, rfl⟩ := σ.surjective j
    rcases y with y | y
    · simp [N, b, hq, mul_comm]
    · simp [N, b]
  · rw [← Equiv.prod_comp σ]; simp [b, Fintype.prod_sum_type]
  · intro y hy j hj
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : (fun i => (((P *ᵥ y) i : ℤ) : ZMod p)) = ∑ j, ((y j : ℤ) : ZMod p) • B' j := by
      ext i; simp [mulVec, dotProduct, P, hlift, mul_comm, Finset.sum_apply]
    have h2 : ∑ j, ((y j : ℤ) : ZMod p) • B' j ∈ K := by rw [← h1]; exact hy
    have h3 : B'.repr (∑ j, ((y j : ℤ) : ZMod p) • B' j) j = ((y j : ℤ) : ZMod p) := by
      rw [Module.Basis.repr_sum_self]
    rw [← h3]
    obtain ⟨x, rfl⟩ := σ.surjective j
    rcases x with x | x
    · exact absurd (by simp [b]) hj
    · generalize ∑ j, ((y j : ℤ) : ZMod p) • B' j = z at h2
      have h4 : (Submodule.prodEquivOfIsCompl K K' hK').symm z = (⟨z, h2⟩, 0) :=
        Submodule.prodEquivOfIsCompl_symm_apply_left K K' hK' ⟨z, h2⟩
      simp [B', B, h4]

/-- **The valuation lemma.** If `S W` vanishes modulo `p²`, then `p` divides `det S` at least
(corank of `S`) + (rank of `W`) times, the ranks being taken modulo `p`. -/
theorem pow_corank_dvd_two (p : ℕ) [Fact p.Prime] {m : ℕ} (S W : Matrix (Fin m) (Fin m) ℤ)
    (hSW : ∀ i j, (p : ℤ) ^ 2 ∣ (S * W) i j) :
    ∃ a, a + (S.map (Int.cast : ℤ → ZMod p)).rank = m ∧
      (p : ℤ) ^ (a + (W.map (Int.cast : ℤ → ZMod p)).rank) ∣ S.det := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have hp0 : (p : ℤ) ≠ 0 := hp.ne_zero
  obtain ⟨a, P, N, b, hb, ha, hPd, hN, hD, hK⟩ := adapted p S
  refine ⟨a, ha, ?_⟩
  let W' := P.adjugate * W
  have hW' : P * W' = P.det • W := by
    rw [← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  have h1 : ∀ i j, ¬ b i → (p : ℤ) ∣ W' i j := fun i j hi => by
    refine hK (fun i => W' i j) ?_ i hi
    ext l
    have h2 : (p : ℤ) ∣ (S * (P * W')) l j := by
      rw [hW', Matrix.mul_smul, Matrix.smul_apply]
      exact Dvd.dvd.mul_left ((dvd_pow_self _ two_ne_zero).trans (hSW l j)) _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.mul_apply, Int.cast_sum] at h2
    rw [Pi.zero_apply, ← h2]
    simp only [mulVec, dotProduct, map_apply, Int.cast_mul, Matrix.mul_apply]
  choose t ht using h1
  let W'' : Matrix (Fin m) (Fin m) ℤ := of fun i j => if h : b i then W' i j else t i j h
  have h2 : diagonal (fun j => if b j then (p : ℤ) else 1) * W' = (p : ℤ) • W'' := by
    ext i j
    rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases h : b i
    · simp [W'', h]
    · simp [W'', h, ← ht i j h]
  have h3 : W' = diagonal (fun j => if b j then (1 : ℤ) else p) * W'' := by
    ext i j
    rw [diagonal_mul]
    by_cases h : b i
    · simp [W'', h]
    · simp [W'', h, ← ht i j h]
  have h4 : ∀ i j, (p : ℤ) ∣ (N * W'') i j := fun i j => by
    have h5 : (p : ℤ) * (N * W'') i j = P.det * (S * W) i j := by
      have : (p : ℤ) • (N * W'') = P.det • (S * W) := by
        rw [← Matrix.mul_smul, ← h2, ← Matrix.mul_assoc, ← hN, Matrix.mul_assoc, hW',
          Matrix.mul_smul]
      exact congrFun (congrFun this i) j
    rw [← mul_dvd_mul_iff_left hp0, h5, ← sq]
    exact (hSW i j).mul_left _
  have h5 : N.map (Int.cast : ℤ → ZMod p) * W''.map (Int.cast : ℤ → ZMod p) = 0 := by
    rw [← map_intCast_mul]; ext i j
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h4 i j)
  have h6 := rank_add_rank_le_card_of_mul_eq_zero h5
  rw [Fintype.card_fin] at h6
  have h7 : (W.map (Int.cast : ℤ → ZMod p)).rank ≤ (W''.map (Int.cast : ℤ → ZMod p)).rank := by
    have hu : ((P.det : ℤ) : ZMod p) ≠ 0 := fun h =>
      hPd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    have e1 : W.map (Int.cast : ℤ → ZMod p) = (((P.det : ℤ) : ZMod p)⁻¹ •
        (P.map (Int.cast : ℤ → ZMod p) * (diagonal (fun j => if b j then (1 : ℤ) else p)).map
          (Int.cast : ℤ → ZMod p))) * W''.map (Int.cast : ℤ → ZMod p) := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, ← map_intCast_mul, ← h3, ← map_intCast_mul, hW']
      ext i j
      change _ = ((P.det : ℤ) : ZMod p)⁻¹ * ((P.det * W i j : ℤ) : ZMod p)
      rw [Int.cast_mul, inv_mul_cancel_left₀ hu]; rfl
    rw [e1]; exact rank_mul_le_right _ _
  obtain ⟨a', ha', hd⟩ := pow_corank_dvd p N
  have h := congrArg det hN
  rw [det_mul, det_mul, det_diagonal, hD] at h
  have h8 : (p : ℤ) ^ (a + (W.map (Int.cast : ℤ → ZMod p)).rank) ∣ S.det * P.det := by
    rw [h, add_comm, pow_add]
    exact mul_dvd_mul ((pow_dvd_pow _ (by omega)).trans hd) dvd_rfl
  exact (IsCoprime.pow_left ((hp.coprime_iff_not_dvd).2 hPd)).dvd_of_dvd_mul_right h8

end MooreRank
