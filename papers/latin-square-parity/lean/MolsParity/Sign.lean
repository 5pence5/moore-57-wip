import MolsParity.Defs

/-!
# Lemma 2.1: the sign of an invertible linear map of `F²`
-/

open Equiv Equiv.Perm Matrix

namespace MolsParity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- An invertible `2 × 2` matrix as a permutation of the vectors of `F²`. -/
def glPerm : GL (Fin 2) F →* Perm (Fin 2 → F) where
  toFun g :=
    { toFun := fun x => (g : Matrix (Fin 2) (Fin 2) F) *ᵥ x
      invFun := fun x => ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ x
      left_inv := fun x => by
        change _ *ᵥ (_ *ᵥ x) = x
        rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
      right_inv := fun x => by
        change _ *ᵥ (_ *ᵥ x) = x
        rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] }
  map_one' := by ext x; simp
  map_mul' g h := Equiv.ext fun x => (mulVec_mulVec x _ _).symm

omit [Fintype F] [DecidableEq F] in
@[simp] theorem glPerm_apply (g : GL (Fin 2) F) (x : Fin 2 → F) :
    glPerm g x = (g : Matrix (Fin 2) (Fin 2) F) *ᵥ x := rfl

/-- Multiplication by a generator of `Fˣ` is a cycle of length `q - 1`, so it is odd. -/
theorem sign_mul_generator (hF : ringChar F ≠ 2) (g : Fˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    sign (MulAction.toPerm g : Perm F) = -1 := by
  have hg1 : (g : F) ≠ 1 := by
    intro h
    have h1 : g = 1 := Units.ext h
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
    have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 a ha0))
    rw [h1, _root_.one_zpow] at hn
    have : a = 1 := by simpa using (congrArg Units.val hn).symm
    exact ha ⟨1, by simp [this]⟩
  have hz : ∀ n : ℤ, ((MulAction.toPerm g : Perm F) ^ n) 1 = ((g ^ n : Fˣ) : F) := by
    intro n
    have : (MulAction.toPerm g : Perm F) ^ n = MulAction.toPerm (g ^ n) := by
      have := map_zpow (MulAction.toPermHom Fˣ F) g n
      exact this.symm
    rw [this]; simp [Units.smul_def]
  have hc : IsCycle (MulAction.toPerm g : Perm F) := by
    refine ⟨1, by simpa [Units.smul_def] using hg1, fun y hy => ?_⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 y hy0))
    exact ⟨n, by rw [hz, hn]; rfl⟩
  have hs : (MulAction.toPerm g : Perm F).supportFinset = Finset.univ.erase 0 := by
    ext y
    simp only [mem_supportFinset_iff, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul, Finset.mem_erase,
      Finset.mem_univ, and_true]
    constructor
    · rintro h rfl; simp at h
    · intro h h'; exact hg1 (mul_right_cancel₀ h (by rw [h', one_mul]))
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  rw [hc.sign, hs, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Even.neg_one_pow (Nat.Odd.sub_odd (Nat.odd_iff.2 hodd) odd_one)]

/-- Multiplication by `c ≠ 0` is an even permutation of `F` exactly when `c` is a square. -/
theorem sign_mul_unit (hF : ringChar F ≠ 2) (c : Fˣ) :
    ((sign (MulAction.toPerm c : Perm F) : ℤˣ) : ℤ) = quadraticChar F c := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hχ : quadraticChar F (g : F) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare]
    rintro ⟨y, hy⟩
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
    have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 a ha0))
    have : a = (g : F) ^ n := by rw [← Units.val_zpow_eq_zpow_val, hn]; rfl
    exact ha ⟨y ^ n, by rw [this, hy, mul_zpow]⟩
  obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.2 (hg c) : c ∈ Submonoid.powers g)
  have h1 : (MulAction.toPerm c : Perm F) = (MulAction.toPerm g) ^ n := by
    rw [← hn]; exact map_pow (MulAction.toPermHom Fˣ F) g n
  have h2 : (c : F) = (g : F) ^ n := by rw [← hn]; rfl
  rw [h1, map_pow, sign_mul_generator hF g hg, h2, map_pow, hχ]; simp

/-- **Lemma 2.1.** An invertible linear map of `F²`, for a finite field `F` of odd order, is an
even permutation of the vectors if its determinant is a square, and odd otherwise. -/
theorem sign_glPerm (hF : ringChar F ≠ 2) (g : GL (Fin 2) F) :
    ((sign (glPerm g) : ℤˣ) : ℤ) = quadraticChar F (g : Matrix (Fin 2) (Fin 2) F).det := by
  let P : Matrix (Fin 2) (Fin 2) F → Prop := fun M =>
    ∀ g : GL (Fin 2) F, (g : Matrix (Fin 2) (Fin 2) F) = M →
      ((sign (glPerm g) : ℤˣ) : ℤ) = quadraticChar F M.det
  have hdet : ∀ g : GL (Fin 2) F, (g : Matrix (Fin 2) (Fin 2) F).det ≠ 0 := fun g =>
    ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  refine diagonal_transvection_induction_of_det_ne_zero P _ (hdet g) ?_ ?_ ?_ g rfl
  · intro D hD g hg
    rw [det_diagonal, Fin.prod_univ_two] at hD ⊢
    have h0 := left_ne_zero_of_mul hD
    have h1 := right_ne_zero_of_mul hD
    have hodd := FiniteField.odd_card_of_char_ne_two hF
    let e : (Fin 2 → F) ≃ F × F := finTwoArrowEquiv F
    have : e.permCongr (glPerm g) =
        prodCongrRight (fun _ : F => (MulAction.toPerm (Units.mk0 _ h1) : Perm F)) *
        (Equiv.prodComm F F).permCongr
          (prodCongrRight (fun _ : F => (MulAction.toPerm (Units.mk0 _ h0) : Perm F))) := by
      ext x <;> simp [e, hg, Equiv.permCongr_apply, Units.smul_def,
        finTwoArrowEquiv]
    have hp : ∀ u : ℤˣ, u ^ Fintype.card F = u := fun u => by
      rw [Int.units_pow_eq_pow_mod_two, hodd, pow_one]
    rw [← sign_permCongr e, this, Perm.sign_mul, sign_permCongr, sign_prodCongrRight,
      sign_prodCongrRight, Finset.prod_const, Finset.prod_const, Finset.card_univ,
      hp, hp, Units.val_mul, sign_mul_unit hF, sign_mul_unit hF, map_mul, mul_comm]
    rfl
  · intro t g hg
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    have : NeZero (2 : F) := ⟨h2⟩
    let u : GL (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero
      (transvection t.i t.j (t.c / 2)) (by rw [det_transvection_of_ne _ _ t.hij]; exact one_ne_zero)
    have hgu : g = u * u := by
      apply Units.ext
      rw [hg, Units.val_mul]
      change transvection _ _ _ = transvection _ _ _ * transvection _ _ _
      rw [transvection_mul_transvection_same _ _ t.hij, add_halves]
    rw [hgu, map_mul, Perm.sign_mul, Int.units_mul_self, TransvectionStruct.det]; simp
  · intro A B hA hB hPA hPB g hg
    have : g = GeneralLinearGroup.mkOfDetNeZero A hA * GeneralLinearGroup.mkOfDetNeZero B hB :=
      Units.ext hg
    rw [this, map_mul, Perm.sign_mul, Units.val_mul, hPA _ rfl, hPB _ rfl, det_mul, map_mul]

end MolsParity
