import MooreRank.Sign.Val
import MooreRank.Five.Gram
/-! # The Gram matrix of the `-8` lattice modulo five -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem cast_mulVec {R : Type*} [CommRing R] {α β : Type*} [Fintype β] (M : Matrix α β ℤ)
    (v : β → ℤ) : (fun i => (((M *ᵥ v) i : ℤ) : R)) =
      M.map (Int.cast : ℤ → R) *ᵥ fun j => ((v j : ℤ) : R) := by
  ext i; simp [mulVec, dotProduct]

abbrev JZ (V : Type*) : Matrix V V ℤ := of fun _ _ => 1

theorem int_AJ (hG : Moore G 57) : G.adjMatrix ℤ * JZ V = (57 : ℤ) • JZ V := by
  ext p q; simpa [Matrix.mul_apply] using int_row hG p
theorem int_JA (hG : Moore G 57) : JZ V * G.adjMatrix ℤ = (57 : ℤ) • JZ V := by
  have := congrArg transpose (int_AJ hG)
  rw [transpose_mul, SimpleGraph.transpose_adjMatrix, transpose_smul] at this
  exact this
theorem int_JJ (hG : Moore G 57) [Nonempty V] : JZ V * JZ V = (3250 : ℤ) • JZ V := by
  ext p q; simp [Matrix.mul_apply, hG.card]
theorem TT_eq : TT G = (455 : ℤ) • 1 - (65 : ℤ) • G.adjMatrix ℤ + JZ V := rfl

theorem A_TT (hG : Moore G 57) : G.adjMatrix ℤ * TT G = (-8 : ℤ) • TT G := by
  rw [TT_eq, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, int_sq hG,
    int_AJ hG, Matrix.mul_one]
  module

/-- the map `A - 7 I` over the integers -/
def NZ (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ := G.adjMatrix ℤ - (7 : ℤ) • 1

theorem TT_NZ (hG : Moore G 57) [Nonempty V] : TT G * NZ G = (975 : ℤ) • NZ G - (15 : ℤ) • JZ V := by
  rw [TT_eq, NZ, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul,
    int_sq hG, int_JA hG, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  module

theorem lift5 {a : Type*} (v : a → Five.K5) : ∃ w : a → ℤ, (fun i => ((w i : ℤ) : Five.K5)) = v :=
  ⟨fun i => (ZMod.intCast_surjective (v i)).choose,
    funext fun i => (ZMod.intCast_surjective (v i)).choose_spec⟩

theorem dim_image (hG : Moore G 57) [Nonempty V] (σ : (V → Five.K5) →ₗ[Five.K5] Five.K5)
    (hσ : ∀ z, σ z = ∑ i, z i) :
    Module.finrank Five.K5 (Submodule.map (Five.B G).mulVecLin (LinearMap.ker σ)) + 1 =
      (Five.B G).rank := by
  have hk : ((57 : ℕ) : Five.K5) = 2 := by decide
  set f := (Five.B G).mulVecLin with hf
  obtain ⟨p⟩ := ‹Nonempty V›
  have : Nonempty V := ⟨p⟩
  have hker : LinearMap.ker f ≤ LinearMap.ker σ := fun z hz => by
    rw [LinearMap.mem_ker, hσ]
    have h1 : Five.B G *ᵥ (Five.B G *ᵥ z) = 0 := by
      rw [show Five.B G *ᵥ z = 0 from hz, mulVec_zero]
    rw [mulVec_mulVec, Five.BB hG hk] at h1
    have := congrFun h1 p
    simpa [mulVec, dotProduct] using this
  have hs : Function.Surjective σ := fun c => ⟨Pi.single p c, by rw [hσ]; simp⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker σ
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  have h3 := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ (LinearMap.ker σ).subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    (Submodule.comapSubtypeEquivOfLe hker).finrank_eq] at h3
  rw [← finrank_range_mulVecLin, ← hf]
  omega

theorem rank_gram (hG : Moore G 57) [Nonempty V] {m : ℕ} (X : Matrix (Fin m) V ℤ)
    (R : Matrix V (Fin m) ℤ) (S : Matrix (Fin m) (Fin m) ℤ) (h1 : X * R = 1)
    (h2 : TT G = Xᵀ * S * X) (h3 : S * (X * Xᵀ) = (975 : ℤ) • 1) :
    ((X * Xᵀ).map (Int.cast : ℤ → Five.K5)).rank + (Five.B G).rank = m + 1 := by
  have hk : ((57 : ℕ) : Five.K5) = 2 := by decide
  have hT : (TT G)ᵀ = TT G := by
    rw [TT_eq, transpose_add, transpose_sub, transpose_smul, transpose_smul, transpose_one,
      SimpleGraph.transpose_adjMatrix]; rfl
  have c975 : ∀ {a b : Type _} (P Q : Matrix a b ℤ), (975 : ℤ) • P = (975 : ℤ) • Q → P = Q :=
    fun P Q h => by
      ext i j
      have := congrFun (congrFun h i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      omega
  have h1T : Rᵀ * Xᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  have e1 : TT G * Xᵀ = (975 : ℤ) • Xᵀ := by
    rw [h2, Matrix.mul_assoc, Matrix.mul_assoc, h3, Matrix.mul_smul, Matrix.mul_one]
  have e2 : G.adjMatrix ℤ * Xᵀ = (-8 : ℤ) • Xᵀ := by
    apply c975
    rw [← Matrix.mul_smul, ← e1, ← Matrix.mul_assoc, A_TT hG, Matrix.smul_mul, e1, smul_comm]
  have e3 : Xᵀ * Rᵀ * TT G = TT G := by
    rw [h2]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᵀ, h1T, Matrix.one_mul]
  have hNB : (NZ G).map (Int.cast : ℤ → Five.K5) = Five.B G := by
    ext p q
    have : ((7 : ℤ) : Five.K5) = 2 := by decide
    simp only [NZ, Five.B, Five.A, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      SimpleGraph.adjMatrix_apply, Int.cast_sub, Int.cast_mul, this, Int.cast_ite, Int.cast_one,
      Int.cast_zero, Matrix.one_apply]
    simp [Matrix.ofNat_apply, Matrix.one_apply, Matrix.smul_apply]
  have e4 : NZ G * Xᵀ = (-15 : ℤ) • Xᵀ := by
    rw [NZ, Matrix.sub_mul, e2, Matrix.smul_mul, Matrix.one_mul]; module
  let σ : (V → Five.K5) →ₗ[Five.K5] Five.K5 := ∑ i, LinearMap.proj i
  have hσ : ∀ z, σ z = ∑ i, z i := fun z => by simp [σ]
  let Φ : (Fin m → Five.K5) →ₗ[Five.K5] (V → Five.K5) := (Xᵀ.map (Int.cast : ℤ → Five.K5)).mulVecLin
  have hΦ : Function.Injective Φ := by
    have : (Rᵀ.map (Int.cast : ℤ → Five.K5)).mulVecLin ∘ₗ Φ = LinearMap.id := by
      rw [← mulVecLin_mul, ← map_intCast_mul, h1T]
      rw [Matrix.map_one _ Int.cast_zero Int.cast_one, mulVecLin_one]
    intro x y hxy
    have h := congrArg (Rᵀ.map (Int.cast : ℤ → Five.K5)).mulVecLin hxy
    have hx := LinearMap.congr_fun this x
    have hy := LinearMap.congr_fun this y
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, h]
  set U := (X * Xᵀ).map (Int.cast : ℤ → Five.K5) with hU
  have five0 : ((5 : ℤ) : Five.K5) = 0 := by decide
  have main : Submodule.map Φ (LinearMap.ker U.mulVecLin) =
      Submodule.map (Five.B G).mulVecLin (LinearMap.ker σ) := by
    apply le_antisymm
    · rintro _ ⟨c', hc, rfl⟩
      obtain ⟨c, rfl⟩ := lift5 c'
      have g1 : (fun i => ((((X * Xᵀ) *ᵥ c) i : ℤ) : Five.K5)) = 0 := by rw [cast_mulVec]; exact hc
      have g2 : ∀ i, (5 : ℤ) ∣ ((X * Xᵀ) *ᵥ c) i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 (congrFun g1 i)
      choose d hd using g2
      have g3 : (X * Xᵀ) *ᵥ c = (5 : ℤ) • d := funext hd
      let z := R *ᵥ d
      let x := Xᵀ *ᵥ c
      have g4 : (195 : ℤ) • x = TT G *ᵥ z := by
        have g5 : (975 : ℤ) • x = (5 : ℤ) • TT G *ᵥ z := by
          calc (975 : ℤ) • x = TT G *ᵥ x := by
                simp only [x]; rw [mulVec_mulVec, e1, smul_mulVec]
            _ = (Xᵀ * S) *ᵥ ((X * Xᵀ) *ᵥ c) := by
                simp only [x]; rw [mulVec_mulVec, mulVec_mulVec, h2]
                simp only [Matrix.mul_assoc]
            _ = _ := by
                rw [g3, mulVec_smul]; simp only [z]
                rw [mulVec_mulVec, h2, Matrix.mul_assoc _ X, h1, Matrix.mul_one]
        ext i
        have := congrFun g5 i
        simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
        omega
      have g6 : ∀ i, 195 * x i = 455 * z i - 65 * (G.adjMatrix ℤ *ᵥ z) i + ∑ j, z j := fun i => by
        have := congrFun g4 i
        rw [TT_eq, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec] at this
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at this
        rw [this]; simp [mulVec, dotProduct]
      obtain ⟨p⟩ := ‹Nonempty V›
      have : Nonempty V := ⟨p⟩
      obtain ⟨s, hs⟩ : (65 : ℤ) ∣ ∑ j, z j := by have := g6 p; omega
      have g7 : ∀ i, 3 * x i = -(NZ G *ᵥ z) i + s := fun i => by
        have := g6 i
        rw [NZ, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        omega
      let zb : V → Five.K5 := fun i => ((z i : ℤ) : Five.K5)
      let w : V → Five.K5 := Five.B G *ᵥ Pi.single p 1
      have hw : Five.B G *ᵥ w = 1 := by
        simp only [w]; rw [mulVec_mulVec, Five.BB hG hk]; ext i; simp
      refine ⟨(-2 : Five.K5) • zb + (2 * ((s : ℤ) : Five.K5)) • w, ?_, ?_⟩
      · change σ _ = 0
        rw [map_add, map_smul, map_smul, hσ, hσ]
        have k1 : ∑ i, zb i = 0 := by
          simp only [zb]; rw [← Int.cast_sum, hs, Int.cast_mul]
          rw [show ((65 : ℤ) : Five.K5) = 0 by decide, zero_mul]
        have k2 : ∑ i, w i = 0 := by
          have : ∑ i, w i = (1 : V → Five.K5) ⬝ᵥ (Five.B G *ᵥ Pi.single p 1) := by simp [dotProduct, w]
          rw [this, dotProduct_mulVec, ← mulVec_transpose, Five.B_T, Five.B_1 hG hk, zero_dotProduct]
        rw [k1, k2]; simp
      · rw [mulVecLin_apply, mulVec_add, mulVec_smul, mulVec_smul, hw]
        have k3 : Five.B G *ᵥ zb = fun i => (((NZ G *ᵥ z) i : ℤ) : Five.K5) := by
          rw [cast_mulVec, hNB]
        have k4 : Φ (fun i => ((c i : ℤ) : Five.K5)) = fun i => ((x i : ℤ) : Five.K5) := by
          simp only [x]; rw [cast_mulVec]; rfl
        rw [k3, k4]
        ext i
        have := congrArg (Int.cast : ℤ → Five.K5) (g7 i)
        rw [Int.cast_mul, Int.cast_add, Int.cast_neg] at this
        have k5 : (5 : Five.K5) = 0 := by decide
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
        have k6 : ((3 : ℤ) : Five.K5) = 3 := rfl
        rw [k6] at this
        linear_combination -2 * this + ((x i : ℤ) : Five.K5) * k5
    · rintro _ ⟨y', hy, rfl⟩
      obtain ⟨y0, rfl⟩ := lift5 y'
      obtain ⟨p⟩ := ‹Nonempty V›
      have : Nonempty V := ⟨p⟩
      have g1 : (5 : ℤ) ∣ ∑ i, y0 i := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 ?_
        rw [Int.cast_sum]
        have : σ (fun i => ((y0 i : ℤ) : Five.K5)) = 0 := hy
        rwa [hσ] at this
      let y : V → ℤ := y0 - Pi.single p (∑ i, y0 i)
      have hy0 : ∑ i, y i = 0 := by simp [y]
      have hyc : (fun i => ((y i : ℤ) : Five.K5)) = fun i => ((y0 i : ℤ) : Five.K5) := by
        ext i
        simp only [y, Pi.sub_apply, Int.cast_sub]
        by_cases h : i = p
        · subst h
          rw [Pi.single_eq_same, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 g1, sub_zero]
        · rw [Pi.single_eq_of_ne h]; simp
      let x := NZ G *ᵥ y
      have g2 : TT G *ᵥ x = (975 : ℤ) • x := by
        simp only [x]
        rw [mulVec_mulVec, TT_NZ hG, sub_mulVec, smul_mulVec, smul_mulVec]
        have : JZ V *ᵥ y = 0 := by ext i; simp [mulVec, dotProduct, hy0]
        rw [this, smul_zero, sub_zero]
      have g3 : Xᵀ *ᵥ (Rᵀ *ᵥ x) = x := by
        have h : (975 : ℤ) • Xᵀ *ᵥ (Rᵀ *ᵥ x) = (975 : ℤ) • x := by
          rw [← mulVec_smul, ← mulVec_smul, ← g2, mulVec_mulVec, mulVec_mulVec, e3]
        ext i
        have := congrFun h i
        simp only [Pi.smul_apply, smul_eq_mul] at this
        omega
      refine ⟨fun i => (((Rᵀ *ᵥ x) i : ℤ) : Five.K5), ?_, ?_⟩
      · change U *ᵥ _ = 0
        rw [hU, ← cast_mulVec, ← mulVec_mulVec, g3]
        have : X *ᵥ x = (-15 : ℤ) • X *ᵥ y := by
          simp only [x]
          have h := congrArg transpose e4
          have hNT : (NZ G)ᵀ = NZ G := by
            rw [NZ, transpose_sub, transpose_smul, transpose_one, SimpleGraph.transpose_adjMatrix]
          rw [transpose_mul, transpose_transpose, hNT, transpose_smul, transpose_transpose] at h
          rw [mulVec_mulVec, h, smul_mulVec]
        rw [this]; ext i
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
        rw [show ((-15 : ℤ) : Five.K5) = 0 by decide, zero_mul]; rfl
      · change Xᵀ.map _ *ᵥ _ = _
        rw [← cast_mulVec, g3, mulVecLin_apply, ← hNB, ← hyc, ← cast_mulVec]
  have h4 := dim_image hG σ hσ
  rw [← main, ← (Submodule.equivMapOfInjective Φ hΦ _).finrank_eq] at h4
  have h5 := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
  rw [finrank_range_mulVecLin, Module.finrank_fin_fun] at h5
  omega

end MooreRank
