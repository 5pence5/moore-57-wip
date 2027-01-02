import MooreRank.Sign.Gram5
import MooreRank.Sign.Count
/-! # The determinant of the `-8` lattice is one modulo eight -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- an integer matrix supported on the other two eigenspaces, equal to `-A` modulo eight -/
def TC (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ :=
  (455 : ℤ) • G.adjMatrix ℤ + (8 : ℤ) • JZ V + (3640 : ℤ) • 1

theorem TC_T : (TC G)ᵀ = TC G := by
  rw [TC, transpose_add, transpose_add, transpose_smul, transpose_smul, transpose_smul,
    transpose_one, SimpleGraph.transpose_adjMatrix]; rfl

theorem TT_T : (TT G)ᵀ = TT G := by
  rw [TT_eq, transpose_add, transpose_sub, transpose_smul, transpose_smul, transpose_one,
    SimpleGraph.transpose_adjMatrix]; rfl

theorem TT_J (hG : Moore G 57) [Nonempty V] : TT G * JZ V = 0 := by
  rw [TT_eq, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, int_AJ hG,
    int_JJ hG, Matrix.one_mul]
  module

theorem TT_TC (hG : Moore G 57) [Nonempty V] : TT G * TC G = 0 := by
  have h := congrArg transpose (A_TT hG)
  rw [transpose_mul, TT_T, SimpleGraph.transpose_adjMatrix, transpose_smul, TT_T] at h
  rw [TC, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, h,
    TT_J hG, Matrix.mul_one]
  module

theorem TC_cube (hG : Moore G 57) [Nonempty V] :
    TC G * ((62400 : ℤ) • 1 - TC G) * TC G = (379299375 : ℤ) • TC G := by
  have h1 : TC G * TC G = (455 * 455 * 56 + 3640 * 3640 : ℤ) • 1 +
      (2 * 455 * 3640 - 455 * 455 : ℤ) • G.adjMatrix ℤ +
      (455 * 455 + 2 * 455 * 8 * 57 + 64 * 3250 + 2 * 8 * 3640 : ℤ) • JZ V := by
    rw [TC]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, int_sq hG,
      int_AJ hG, int_JA hG, int_JJ hG, Matrix.mul_one, Matrix.one_mul]
    module
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1, TC]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, int_sq hG,
    int_AJ hG, int_JA hG, int_JJ hG, Matrix.mul_one, Matrix.one_mul]
  module

theorem rank_split {F : Type*} [Field F] {m : ℕ} {T : Matrix V V ℤ} {X : Matrix (Fin m) V ℤ}
    {R : Matrix V (Fin m) ℤ} (h : T = Xᵀ * (Rᵀ * T * R) * X) :
    (T.map (Int.cast : ℤ → F)).rank = ((Rᵀ * T * R).map (Int.cast : ℤ → F)).rank := by
  apply le_antisymm
  · conv_lhs => rw [h]
    rw [map_intCast_mul, map_intCast_mul]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · rw [map_intCast_mul, map_intCast_mul]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem full_of_odd {m : ℕ} {S : Matrix (Fin m) (Fin m) ℤ} (h : Odd S.det) :
    (S.map (Int.cast : ℤ → ZMod 2)).rank = m := by
  have : IsUnit (S.map (Int.cast : ℤ → ZMod 2)) := by
    rw [isUnit_iff_isUnit_det, ← Int.cast_det, (ZMod.intCast_eq_one_iff_odd).2 h]
    exact isUnit_one
  rw [rank_of_isUnit _ this, Fintype.card_fin]

/-- the determinant of the whole form -/
theorem det_whole (hG : Moore G 57) [Nonempty V] {m : ℕ} (hm : m = 1520) {X : Matrix (Fin m) V ℤ}
    {S : Matrix (Fin m) (Fin m) ℤ} (h2 : TT G = Xᵀ * S * X)
    (h3 : S * (X * Xᵀ) = (975 : ℤ) • 1) : (((TT G + TC G).det : ℤ) : ZMod 8) = -1 := by
  have e1 : (1 + (2 : ℤ) • TT G).det = 1951 ^ 1520 := by
    have : (1 + (2 : ℤ) • TT G) = 1 + ((2 : ℤ) • Xᵀ) * (S * X) := by
      rw [h2, Matrix.smul_mul, Matrix.mul_assoc]
    rw [this, det_one_add_mul_comm, Matrix.mul_smul, Matrix.mul_assoc, h3, smul_smul,
      show (1 : Matrix (Fin m) (Fin m) ℤ) + ((2 : ℤ) * 975) • 1 = (1951 : ℤ) • 1 by module,
      det_smul, det_one, mul_one, Fintype.card_fin, hm]
  have e2 : (1 - JZ V).det = -3249 := by
    have : (1 - JZ V) = 1 + (of fun _ _ => -1 : Matrix V Unit ℤ) * (of fun _ _ => 1 : Matrix Unit V ℤ) := by
      ext i j; simp [Matrix.mul_apply, sub_eq_add_neg]
    rw [this, det_one_add_mul_comm, det_unique]
    simp [Matrix.mul_apply, hG.card]
  have e3 : TT G + TC G = (1 + (2 : ℤ) • TT G) * (1 - JZ V) +
      (8 : ℤ) • ((65 : ℤ) • G.adjMatrix ℤ + JZ V + (398 : ℤ) • 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul, TT_J hG, Matrix.one_mul,
      TT_eq, TC]
    module
  have e4 : (TT G + TC G).map (Int.cast : ℤ → ZMod 8) =
      ((1 + (2 : ℤ) • TT G) * (1 - JZ V)).map (Int.cast : ℤ → ZMod 8) := by
    rw [e3]; ext i j
    have h8 : ((8 : ℤ) : ZMod 8) = 0 := by decide
    rw [map_apply, map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, h8, zero_mul, add_zero]
  rw [Int.cast_det, e4, ← Int.cast_det, det_mul, e1, e2, Int.cast_mul, Int.cast_pow,
    show ((1951 : ℤ) : ZMod 8) = -1 by decide, show ((-3249 : ℤ) : ZMod 8) = -1 by decide]
  rw [Even.neg_one_pow (by decide)]; norm_num

/-- the determinant on the other two eigenspaces -/
theorem det_other (hG : Moore G 57) [Nonempty V] {m : ℕ} (hm : m = 1730) {X : Matrix (Fin m) V ℤ}
    {S : Matrix (Fin m) (Fin m) ℤ} (h2 : TC G = Xᵀ * S * X)
    (h3 : (X * ((62400 : ℤ) • 1 - TC G) * Xᵀ) * S = (379299375 : ℤ) • 1)
    (hST : Sᵀ = S) (hS : Odd S.det) : ((S.det : ℤ) : ZMod 8) = -1 := by
  obtain ⟨U, hU⟩ : ∃ U, U = X * Xᵀ := ⟨_, rfl⟩
  have hUT : Uᵀ = U := by rw [hU, transpose_mul, transpose_transpose]
  have hQ : U * S * U * S = (62400 : ℤ) • (U * S) - (379299375 : ℤ) • 1 := by
    rw [← h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.smul_mul, h2]
    simp only [hU, Matrix.mul_assoc]; abel
  let o : V → ℕ := fun x => (Fintype.equivFin V x : ℕ)
  have ho : Function.Injective o := fun x y h => (Fintype.equivFin V).injective (Fin.ext h)
  let L : Matrix V V ℤ := of fun p q =>
    if o p < o q then TC G p q else if p = q then 1824 else 0
  have hsym : ∀ p q, TC G q p = TC G p q := fun p q => congrFun (congrFun TC_T p) q
  have hL : TC G = L + Lᵀ := by
    ext p q
    rw [Matrix.add_apply, transpose_apply]
    simp only [L, of_apply]
    rcases lt_trichotomy (o p) (o q) with h | h | h
    · have : q ≠ p := by rintro rfl; exact lt_irrefl _ h
      simp [h, not_lt.2 h.le, this]
    · obtain rfl := ho h
      have : TC G p p = 3648 := by
        simp only [TC, Matrix.add_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply,
          smul_eq_mul, of_apply, G.irrefl, Matrix.one_apply, ite_true, ite_false]; norm_num
      simp [this]
    · have : p ≠ q := by rintro rfl; exact lt_irrefl _ h
      simp [h, not_lt.2 h.le, this, hsym p q]
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = Xᵀ * (S * U * S) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = U * S * U * S := ⟨_, rfl⟩
  have hXR : X * R0 = Q := by rw [hR0, hQd, hU]; simp only [Matrix.mul_assoc]
  obtain ⟨L', hL'd⟩ : ∃ L', L' = R0ᵀ * L * R0 := ⟨_, rfl⟩
  have hL'T : L'ᵀ = R0ᵀ * Lᵀ * R0 := by
    rw [hL'd, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hL' : L' + L'ᵀ = Qᵀ * S * Q := by
    have : L' + L'ᵀ = R0ᵀ * TC G * R0 := by
      rw [hL'T, hL'd, hL, Matrix.mul_add, Matrix.add_mul]
    rw [this, h2, ← hXR, transpose_mul]; simp only [Matrix.mul_assoc]
  -- modulo two
  let c2 : ℤ → ZMod 2 := Int.cast
  have hQ2 : Q.map c2 = 1 := by
    rw [hQd, hQ]; ext i j
    have a1 : ((62400 : ℤ) : ZMod 2) = 0 := by decide
    have a2 : ((379299375 : ℤ) : ZMod 2) = -1 := by decide
    simp only [map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, c2, Int.cast_sub,
      Int.cast_mul, a1, a2, Matrix.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]
    ring
  set s := S.map c2 with hs
  set u := U.map c2 with hu
  have hus : u * s * u * s = 1 := by
    rw [← hQ2, hQd, hu, hs]; simp only [c2]; rw [map_intCast_mul, map_intCast_mul, map_intCast_mul]
  have hsu : s * (u * s * u) = 1 := mul_eq_one_comm.1 hus
  have hS2 : (L' + L'ᵀ).map c2 = s := by
    rw [hL']
    have : (Qᵀ).map c2 = 1 := by rw [transpose_map, hQ2, transpose_one]
    simp only [c2] at this hQ2 ⊢
    rw [map_intCast_mul, map_intCast_mul, this, hQ2, Matrix.one_mul, Matrix.mul_one]
  -- modulo eight
  let c8 : ℤ → ZMod 8 := Int.cast
  let f : ZMod 8 →+* ZMod 2 := ZMod.castHom (by norm_num) (ZMod 2)
  have hf : ∀ z : ℤ, f (c8 z) = c2 z := fun z => map_intCast f z
  let K := (L' - L'ᵀ).map c8
  have hK2 : K.map f = s := by
    rw [← hS2]; ext i j
    simp only [K, map_apply, hf]
    simp only [Matrix.sub_apply, Matrix.add_apply, c2, Int.cast_sub, Int.cast_add]
    exact CharTwo.sub_eq_add _ _
  have hKu : IsUnit K.det := by
    have h1 : f K.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hK2, hs]
      simp only [c2]; rw [← Int.cast_det]; exact (ZMod.intCast_eq_one_iff_odd).2 hS
    have : ∀ z : ZMod 8, ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) z = 1 → z * z = 1 := by decide
    exact IsUnit.of_mul_eq_one _ (this _ h1)
  let W := K⁻¹
  have hWK : W * K = 1 := nonsing_inv_mul _ hKu
  have hW2 : W.map f = u * s * u := by
    have h1 : W.map f * s = 1 := by
      rw [← hK2, ← Matrix.map_mul, hWK]; exact Matrix.map_one _ (map_zero f) (map_one f)
    calc W.map f = W.map f * (s * (u * s * u)) := by rw [hsu, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hKL : K = L'.map c8 - (L'.map c8)ᵀ := by
    ext i j; simp [K, c8]
  have h5 := det_eight (L'.map c8) W 865 (by rw [Fintype.card_fin, hm]) (by rw [← hKL]; exact hWK)
  have h6 : f (e2 (W * (L'.map c8)ᵀ)) = 0 := by
    have b1 : (L'.map c8)ᵀ.map f = (R0ᵀ.map c2) * ((Lᵀ).map c2 * R0.map c2) := by
      have : (L'.map c8)ᵀ.map f = (L'ᵀ).map c2 := by
        ext i j; simp only [map_apply, transpose_apply, hf]
      rw [this, hL'T, Matrix.mul_assoc]; simp only [c2]
      rw [map_intCast_mul, map_intCast_mul]
    have b2 : R0.map c2 = (X.map c2)ᵀ * (s * u * s) := by
      rw [hR0, hs, hu]; simp only [c2]
      rw [map_intCast_mul, map_intCast_mul, map_intCast_mul, transpose_map]
    have hsT : sᵀ = s := by
      rw [hs, ← transpose_map, hST]
    have huT : uᵀ = u := by rw [hu, ← transpose_map, hUT]
    have b3 : R0.map c2 * (u * s * u) * R0ᵀ.map c2 = (G.adjMatrix ℤ).map c2 := by
      have t : (R0ᵀ).map c2 = (s * u * s) * X.map c2 := by
        rw [transpose_map, b2, transpose_mul, transpose_transpose, transpose_mul, transpose_mul,
          hsT, huT]; simp only [Matrix.mul_assoc]
      have t2 : (s * u * s) * (u * s * u) * (s * u * s) = s := by
        calc (s * u * s) * (u * s * u) * (s * u * s) =
            s * u * (s * (u * s * u)) * (s * u * s) := by simp only [Matrix.mul_assoc]
          _ = s * (u * s * u * s) := by rw [hsu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = s := by rw [hus, Matrix.mul_one]
      calc R0.map c2 * (u * s * u) * R0ᵀ.map c2 =
          (X.map c2)ᵀ * ((s * u * s) * (u * s * u) * (s * u * s)) * X.map c2 := by
            rw [t, b2]; simp only [Matrix.mul_assoc]
        _ = (TC G).map c2 := by
            rw [t2, h2]; simp only [c2, hs]; rw [map_intCast_mul, map_intCast_mul, transpose_map]
        _ = _ := by
            ext p q
            have a1 : ((455 : ℤ) : ZMod 2) = 1 := by decide
            have a2 : ((8 : ℤ) : ZMod 2) = 0 := by decide
            have a3 : ((3640 : ℤ) : ZMod 2) = 0 := by decide
            simp only [TC, map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c2,
              Int.cast_add, Int.cast_mul, a1, a2, a3, one_mul, zero_mul, add_zero]
    have b4 : Lᵀ.map c2 = ((Up G o)ᵀ).map c2 := by
      ext q p
      have a1 : ((455 : ℤ) : ZMod 2) = 1 := by decide
      have a2 : ((8 : ℤ) : ZMod 2) = 0 := by decide
      have a4 : ((1824 : ℤ) : ZMod 2) = 0 := by decide
      simp only [map_apply, transpose_apply, L, Up, of_apply, c2]
      by_cases h : o p < o q
      · have hpq : p ≠ q := by rintro rfl; exact lt_irrefl _ h
        simp only [h, ite_true, and_true, TC, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Int.cast_add, Int.cast_mul, a1, a2, Matrix.one_apply, hpq, ite_false, mul_zero,
          Int.cast_zero, zero_mul, one_mul, add_zero, SimpleGraph.adjMatrix_apply, and_true]
      · by_cases hpq : p = q
        · simp [h, hpq]; decide
        · simp [h, hpq]
    rw [← e2_map, Matrix.map_mul, hW2, b1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [show R0.map c2 * (u * s * u) * R0ᵀ.map c2 * Lᵀ.map c2 =
      (G.adjMatrix ℤ * (Up G o)ᵀ).map (Int.castRingHom (ZMod 2)) by
        rw [b3, b4, Matrix.map_mul]; rfl, e2_map]
    exact (ZMod.intCast_eq_zero_iff_even).2 (e2_even hG o ho)
  have h7 : 4 * e2 (W * (L'.map c8)ᵀ) = 0 := by
    have : ∀ z : ZMod 8, ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) z = 0 → 4 * z = 0 := by decide
    exact this _ h6
  rw [h7, add_zero] at h5
  have h8 : L'.map c8 + (L'.map c8)ᵀ = (Qᵀ * S * Q).map c8 := by
    rw [← hL']; ext i j; simp [c8]
  rw [h8] at h5
  simp only [c8] at h5
  rw [← Int.cast_det, det_mul, det_mul, det_transpose, Int.cast_mul, Int.cast_mul] at h5
  have h9 : (1 : ZMod 8) - 2 * ((865 : ℕ) : ZMod 8) = -1 := by decide
  rw [h9] at h5
  have : ∀ a b : ZMod 8, a * b * a = -1 → b = -1 := by decide
  exact this _ _ h5

end MooreRank
