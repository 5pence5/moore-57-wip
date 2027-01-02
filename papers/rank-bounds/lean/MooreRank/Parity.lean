import MooreRank.Bound
/-! # The rank of `A - I + J` modulo three is even in degree 57 -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset

/-! ### Even symmetric matrices modulo four -/

/-- Over `ZMod 4`: a symmetric matrix of size `2 j` with even diagonal and odd determinant has
determinant `(-1) ^ j`. -/
theorem det_even (j : ℕ) : ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Matrix α α (ZMod 4)),
    Fintype.card α = 2 * j → Sᵀ = S → (∀ i, 2 * S i i = 0) → IsUnit S.det → S.det = (-1) ^ j := by
  have fact : ∀ a b c : ZMod 4, 2 * a = 0 → 2 * c = 0 → 2 * b ≠ 0 →
      a * c - b * b = -1 := by decide
  induction j with
  | zero =>
    intro α _ _ S hc _ _ _
    have : IsEmpty α := Fintype.card_eq_zero_iff.1 hc
    simp
  | succ j ih =>
    intro α _ _ S hc hS hd hu
    have hsym : ∀ x y, S x y = S y x := fun x y => congrFun (congrFun hS y) x
    obtain ⟨i⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨l, hl⟩ : ∃ l, 2 * S i l ≠ 0 := by
      by_contra h
      push Not at h
      have h1 : 2 * S.det = 0 := by
        have h2 := det_updateRow_smul S i 2 (S i)
        rw [updateRow_eq_self] at h2
        rw [← h2]
        exact det_eq_zero_of_row_eq_zero i fun x => by simp [h x]
      obtain ⟨u, hu⟩ := hu
      rw [← hu] at h1
      have := congrArg (· * (↑u⁻¹ : ZMod 4)) h1
      simp at this
      exact absurd this (by decide)
    have hil : i ≠ l := by rintro rfl; exact hl (hd i)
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
    have f2 := fact (S i i) (S i l) (S l l) (hd i) (hd l) hl
    let P : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![S i i, S i l; S i l, S l l]
    let P' : Matrix (Fin 2) (Fin 2) (ZMod 4) := !![-S l l, S i l; S i l, -S i i]
    have hPP : P * P' = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;>
        simp [P, P', Matrix.mul_apply, Fin.sum_univ_two] <;> first | linear_combination -f2 | ring
    have hPP' : P' * P = 1 := mul_eq_one_comm.1 hPP
    let _ : Invertible P := ⟨P', hPP', hPP⟩
    let C : Matrix (Fin 2) β (ZMod 4) := of fun x y => S (![i, l] x) y
    let D : Matrix β β (ZMod 4) := of fun x y => S x y
    have hb : S.submatrix e e = fromBlocks P C Cᵀ D := by
      ext (x | x) (y | y)
      · fin_cases x <;> fin_cases y <;> simp [P, e, g]; exact hsym _ _
      · rfl
      · exact hsym _ _
      · rfl
    have hdet : S.det = -(D - Cᵀ * P' * C).det := by
      rw [← det_submatrix_equiv_self e S, hb, det_fromBlocks₁₁]
      have : P.det = -1 := by rw [det_fin_two_of]; exact f2
      rw [this, neg_one_mul]; rfl
    rw [hdet, ih β _ hcβ ?_ ?_ ?_, pow_succ]; ring
    · rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      congr 1
      · ext x y; exact hsym _ _
    · intro x
      have h5 : (D - Cᵀ * P' * C) x x = S x x - ((S i x * -S l l + S l x * S i l) * S i x +
          (S i x * S i l + S l x * -S i i) * S l x) := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, C, D, P', Function.swap]
      rw [h5]
      have h4 : (4 : ZMod 4) = 0 := by decide
      linear_combination hd x + (S i x) ^ 2 * hd l + (S l x) ^ 2 * hd i - S i x * S l x * S i l * h4
    · rw [hdet] at hu; exact (IsUnit.neg_iff _).1 hu

/-! ### Determinants and ranks modulo a prime -/

theorem pow_corank_dvd (p : ℕ) [Fact p.Prime] {m : ℕ} (S : Matrix (Fin m) (Fin m) ℤ) :
    ∃ a, a + (S.map (Int.cast : ℤ → ZMod p)).rank = m ∧ (p : ℤ) ^ a ∣ S.det := by
  set M := S.map (Int.cast : ℤ → ZMod p) with hM
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl (LinearMap.ker M.mulVecLin)
  set K := LinearMap.ker M.mulVecLin with hK
  let B := ((Module.finBasis (ZMod p) K).prod (Module.finBasis (ZMod p) K')).map
    (Submodule.prodEquivOfIsCompl K K' hK')
  have hm : Module.finrank (ZMod p) K + M.rank = m := by
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [finrank_range_mulVecLin, Module.finrank_fin_fun, add_comm] at this
    exact this
  refine ⟨_, hm, ?_⟩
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
  let D : Fin m → ℤ := fun j => Sum.elim (fun _ => (p : ℤ)) (fun _ => 1) (σ.symm j)
  let N : Matrix (Fin m) (Fin m) ℤ := of fun i j =>
    Sum.elim (fun x => q x i) (fun _ => (S * P) i j) (σ.symm j)
  have hN : S * P = N * diagonal D := by
    ext i j
    rw [mul_diagonal]
    obtain ⟨y, rfl⟩ := σ.surjective j
    rcases y with y | y
    · simp [N, D, hq, mul_comm]
    · simp [N, D]
  have hD : ∏ j, D j = (p : ℤ) ^ Module.finrank (ZMod p) K := by
    rw [← Equiv.prod_comp σ]; simp [D, Fintype.prod_sum_type]
  have h := congrArg det hN
  rw [det_mul, det_mul, det_diagonal, hD] at h
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  exact (IsCoprime.pow_left ((hp.coprime_iff_not_dvd).2 hPd)).dvd_of_dvd_mul_right
    (h ▸ Dvd.intro_left _ rfl)

/-! ### A matrix with `T * T = c T` over the integers -/

theorem split' {V : Type*} [Fintype V] [DecidableEq V] (T H : Matrix V V ℤ) (hT : Tᵀ = T) (c : ℤ)
    (hc : T * H * T = c • T) : ∃ (m : ℕ) (X : Matrix (Fin m) V ℤ) (R : Matrix V (Fin m) ℤ),
      X * R = 1 ∧ T = Xᵀ * (Rᵀ * T * R) * X ∧ (X * H * Xᵀ) * (Rᵀ * T * R) = c • 1 := by
  let L := LinearMap.range T.mulVecLin
  let b := Module.finBasis ℤ L
  let f : (V → ℤ) →ₗ[ℤ] (Fin (Module.finrank ℤ L) → ℤ) :=
    b.equivFun.toLinearMap ∘ₗ T.mulVecLin.rangeRestrict
  have hf : Function.Surjective f :=
    b.equivFun.surjective.comp T.mulVecLin.surjective_rangeRestrict
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  let h : (Fin (Module.finrank ℤ L) → ℤ) →ₗ[ℤ] (V → ℤ) := L.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hh : Function.Injective h := L.injective_subtype.comp b.equivFun.symm.injective
  have hhf : h ∘ₗ f = T.mulVecLin := by ext x; simp [h, f]
  let X := LinearMap.toMatrix' f
  let R := LinearMap.toMatrix' g
  let Y := LinearMap.toMatrix' h
  have h1 : X * R = 1 := by rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  have h2 : Y * X = T := by
    rw [← LinearMap.toMatrix'_comp, hhf]; exact Matrix.toMatrix'_mulVecLin T
  have h3 : T * R = Y := by rw [← h2, Matrix.mul_assoc, h1, Matrix.mul_one]
  have h4 : T * R * X = T := by rw [h3, h2]
  have h5 : Xᵀ * (Rᵀ * T) = T := by
    have := congrArg transpose h4
    rwa [transpose_mul, transpose_mul, hT] at this
  have cancel : ∀ Z W : Matrix (Fin (Module.finrank ℤ L)) (Fin (Module.finrank ℤ L)) ℤ,
      Y * Z = Y * W → Z = W := fun Z W hZ => by
    have := congrArg mulVecLin hZ
    rw [mulVecLin_mul, mulVecLin_mul, LinearMap.mulVecLin_toMatrix'] at this
    have h6 : Z.mulVecLin = W.mulVecLin := LinearMap.ext fun x => hh (LinearMap.congr_fun this x)
    rw [← Matrix.toMatrix'_mulVecLin Z, h6, Matrix.toMatrix'_mulVecLin]
  refine ⟨_, X, R, h1, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, h5, h4]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, h5, h3]
    apply cancel
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, ← h3, ← Matrix.mul_assoc, hc, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one]

theorem split {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℤ) (hT : Tᵀ = T) (c : ℤ)
    (hc : T * T = c • T) : ∃ (m : ℕ) (X : Matrix (Fin m) V ℤ) (R : Matrix V (Fin m) ℤ),
      X * R = 1 ∧ T = Xᵀ * (Rᵀ * T * R) * X ∧ (X * Xᵀ) * (Rᵀ * T * R) = c • 1 := by
  have h := split' T 1 hT c (by rw [Matrix.mul_one]; exact hc)
  simpa only [Matrix.mul_one] using h

theorem cast_mul {α β γ : Type*} [Fintype β] (P : Matrix α β ℤ) (Q : Matrix β γ ℤ) :
    (P * Q).map (Int.cast : ℤ → ZMod 3) =
      P.map (Int.cast : ℤ → ZMod 3) * Q.map (Int.cast : ℤ → ZMod 3) :=
  Matrix.map_mul (f := Int.castRingHom (ZMod 3))

theorem mod_four (n : ℕ) (h : ∀ p, p.Prime → p ∣ n → p % 4 = 1) (hn : n ≠ 0) : n % 4 = 1 := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => rfl
  | prime p hp => exact h p hp dvd_rfl
  | mul a b ha hb =>
    have h1 := ha (fun p hp hd => h p hp (hd.mul_right _)) (by rintro rfl; simp at hn)
    have h2 := hb (fun p hp hd => h p hp (hd.mul_left _)) (by rintro rfl; simp at hn)
    rw [Nat.mul_mod, h1, h2]

/-- **The parity step.** -/
theorem even_rank {V : Type*} [Fintype V] [DecidableEq V] (T : Matrix V V ℤ) (hT : Tᵀ = T)
    (hd : ∀ i, Even (T i i)) (hc : T * T = (975 : ℤ) • T) (ht : T.trace = 975 * 1520) :
    Even (T.map (Int.cast : ℤ → ZMod 3)).rank := by
  obtain ⟨m, X, R, h1, h2, h3⟩ := split T hT 975 hc
  set S := Rᵀ * T * R with hS
  set U := X * Xᵀ with hU
  have hm : m = 1520 := by
    have h4 : T.trace = (U * S).trace := by
      rw [hU, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, ← h2]
    rw [h3, trace_smul, trace_one, ht, Fintype.card_fin, smul_eq_mul] at h4
    exact_mod_cast (mul_left_cancel₀ (by norm_num) h4).symm
  have hST : Sᵀ = S := by rw [hS, transpose_mul, transpose_mul, transpose_transpose, hT, Matrix.mul_assoc]
  have hdet : U.det * S.det = 975 ^ m := by
    rw [← det_mul, h3, det_smul, det_one, mul_one, Fintype.card_fin]
  have hU0 : 0 ≤ U.det := by
    have h4 : (0 : ℝ) ≤ (U.map (Int.cast : ℤ → ℝ)).det := by
      have h5 : U.map (Int.cast : ℤ → ℝ) =
          X.map (Int.cast : ℤ → ℝ) * (X.map (Int.cast : ℤ → ℝ))ᴴ := by
        ext i j; simp [hU, Matrix.mul_apply]
      rw [h5]; exact (posSemidef_self_mul_conjTranspose _).det_nonneg
    rw [← Int.cast_det] at h4; exact_mod_cast h4
  have hS0 : 0 < S.det := by
    have : 0 < U.det * S.det := by rw [hdet]; positivity
    exact pos_of_mul_pos_right this hU0
  -- modulo four
  have hev : ∀ i, Even (S i i) := fun i => by
    have h4 : S i i = ∑ x, ∑ y, R x i * T x y * R y i := by
      rw [hS, Matrix.mul_assoc]; simp only [Matrix.mul_apply, transpose_apply, mul_sum, mul_assoc]
    rw [← ZMod.intCast_eq_zero_iff_even, h4, ← Fintype.sum_prod_type', Int.cast_sum]
    refine sum_involution (fun z _ => z.swap) ?_ ?_ (fun _ _ => mem_univ _) (fun _ _ => rfl)
    · rintro ⟨x, y⟩ _
      have h5 : T y x = T x y := congrFun (congrFun hT x) y
      simp only [Prod.swap, h5]
      rw [show R y i * T x y * R x i = R x i * T x y * R y i by ring]
      exact CharTwo.add_self_eq_zero _
    · rintro ⟨x, y⟩ _ h h'
      obtain rfl : y = x := congrArg Prod.fst h'
      exact h ((ZMod.intCast_eq_zero_iff_even).2 (((hd y).mul_left _).mul_right _))
  have h4 : ((S.det : ℤ) : ZMod 4) = 1 := by
    rw [Int.cast_det, det_even 760 (Fin m) _ (by rw [Fintype.card_fin, hm]) ?_ ?_ ?_]
    · norm_num
    · rw [← transpose_map, hST]
    · intro i
      obtain ⟨r, hr⟩ := hev i
      rw [map_apply, hr]; push_cast
      have h4 : (4 : ZMod 4) = 0 := by decide
      linear_combination (r : ZMod 4) * h4
    · rw [← Int.cast_det]
      have h5 := congrArg (Int.cast : ℤ → ZMod 4) hdet
      rw [Int.cast_mul, Int.cast_pow] at h5
      refine IsUnit.of_mul_eq_one ((U.det : ZMod 4) * (-1) ^ m) ?_
      have h6 : ((975 : ℤ) : ZMod 4) = -1 := by decide
      rw [h6] at h5
      rw [← mul_assoc, mul_comm (S.det : ZMod 4), h5, ← mul_pow]; norm_num
  -- modulo three
  obtain ⟨a, ha, x, hx⟩ := pow_corank_dvd 3 S
  obtain ⟨b, hb, y, hy⟩ := pow_corank_dvd 3 U
  have hab : m ≤ a + b := by
    have h5 : U.map (Int.cast : ℤ → ZMod 3) * S.map (Int.cast : ℤ → ZMod 3) = 0 := by
      rw [← cast_mul, h3]
      ext i j
      have h6 : ((975 : ℤ) : ZMod 3) = 0 := by decide
      change (((975 : ℤ) * (1 : Matrix (Fin m) (Fin m) ℤ) i j : ℤ) : ZMod 3) = 0
      rw [Int.cast_mul, h6, zero_mul]
    have := rank_add_rank_le_card_of_mul_eq_zero h5
    rw [Fintype.card_fin] at this
    omega
  have hx0 : 0 < x := by
    rw [hx] at hS0; exact pos_of_mul_pos_right hS0 (by positivity)
  have hx3 : ¬ (3 : ℤ) ∣ x := by
    rintro ⟨z, rfl⟩
    have h5 : (3 : ℤ) ^ (m + 1) ∣ 3 ^ m * 325 ^ m := by
      rw [← mul_pow, show (3 : ℤ) * 325 = 975 by norm_num, ← hdet, hx, hy]
      refine (pow_dvd_pow 3 (show m + 1 ≤ b + (a + 1) by omega)).trans ⟨y * z, ?_⟩
      push_cast; ring
    rw [pow_succ, mul_dvd_mul_iff_left (by positivity)] at h5
    exact absurd (Int.prime_three.dvd_of_dvd_pow h5) (by norm_num)
  have hx4 : ((x : ℤ) : ZMod 4) = 1 := by
    lift x to ℕ using hx0.le
    have h5 := mod_four x (fun p hp hpx => by
      have h6 : p ∣ 975 ^ m := by
        have : (x : ℤ) ∣ 975 ^ m := by
          rw [← hdet, hx]; exact ⟨U.det * (3 : ℕ) ^ a, by ring⟩
        exact hpx.trans (by exact_mod_cast this)
      have h7 := hp.dvd_of_dvd_pow h6
      have h8 : p ∈ Nat.primeFactors 975 := Nat.mem_primeFactors.2 ⟨hp, h7, by norm_num⟩
      have h9 : p ≠ 3 := by rintro rfl; exact hx3 (by exact_mod_cast hpx)
      have h10 : p ∣ 3 * (5 * (5 * 13)) := by exact h7
      have q : ∀ r, r.Prime → p ∣ r → p = r := fun r hr h => (Nat.prime_dvd_prime_iff_eq hp hr).1 h
      rcases hp.dvd_mul.1 h10 with h | h
      · exact absurd (q 3 (by norm_num) h) h9
      rcases hp.dvd_mul.1 h with h | h
      · rw [q 5 (by norm_num) h]
      rcases hp.dvd_mul.1 h with h | h
      · rw [q 5 (by norm_num) h]
      · rw [q 13 (by norm_num) h]) (by rintro rfl; simp at hx0)
    have h6 : ((x : ℕ) : ZMod 4) = ((1 : ℕ) : ZMod 4) := (ZMod.natCast_eq_natCast_iff' _ _ _).2 h5
    simpa using h6
  have haE : Even a := by
    rw [hx] at h4
    rw [Int.cast_mul, Int.cast_pow, hx4, mul_one,
      show (((3 : ℕ) : ℤ) : ZMod 4) = -1 by decide] at h4
    by_contra h
    rw [(Nat.not_even_iff_odd.1 h).neg_one_pow] at h4
    exact absurd h4 (by decide)
  have hr : (T.map (Int.cast : ℤ → ZMod 3)).rank = (S.map (Int.cast : ℤ → ZMod 3)).rank := by
    apply le_antisymm
    · conv_lhs => rw [h2]
      rw [cast_mul, cast_mul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · rw [hS, cast_mul, cast_mul]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  rw [hr]
  obtain ⟨z, hz⟩ := haE
  exact ⟨760 - z, by omega⟩

/-- the integer matrix `455 I - 65 A + J` -/
def TT {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix V V ℤ := (455 : ℤ) • 1 - (65 : ℤ) • G.adjMatrix ℤ + of fun _ _ => 1

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem int_row {k : ℕ} (hG : Moore G k) (p : V) : ∑ q, G.adjMatrix ℤ p q = k := by
  have h := hG.regular p
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h
  simp [SimpleGraph.adjMatrix_apply, sum_boole, h]

theorem int_sq {k : ℕ} (hG : Moore G k) : G.adjMatrix ℤ * G.adjMatrix ℤ =
    ((k : ℤ) - 1) • 1 - G.adjMatrix ℤ + of fun _ _ => 1 := by
  ext p q
  have h0 := int_row hG p
  simp only [Matrix.mul_apply, SimpleGraph.adjMatrix_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, of_apply] at h0 ⊢
  by_cases hpq : p = q
  · subst hpq
    have : ∀ w, ((if G.Adj p w then (1 : ℤ) else 0) * if G.Adj w p then 1 else 0) =
        if G.Adj p w then 1 else 0 := fun w => by
      by_cases h : G.Adj p w <;> simp [h, G.adj_comm]
    simp only [this, h0]; simp
  · by_cases hA : G.Adj p q
    · rw [sum_eq_zero]
      · simp [hA, hpq]
      · intro w _
        by_cases h1 : G.Adj p w <;> by_cases h2 : G.Adj w q <;> simp [h1, h2]
        exact hG.tri h1 h2 hA.symm
    · obtain ⟨w, h1, h2⟩ := hG.ex hpq hA
      rw [sum_eq_single w]
      · simp [h1.symm, h2, hA, hpq]
      · intro x _ hx
        by_cases h3 : G.Adj p x <;> by_cases h4 : G.Adj x q <;> simp [h3, h4]
        exact hx (hG.uniq hpq h3.symm h4 h1 h2)
      · simp

theorem TT_sq (hG : Moore G 57) [Nonempty V] : TT G * TT G = (975 : ℤ) • TT G := by
  have h1 := int_sq hG
  have h2 : G.adjMatrix ℤ * (of fun _ _ => 1) = (57 : ℤ) • of fun _ _ => 1 := by
    ext p q; simpa [Matrix.mul_apply] using int_row hG p
  have h3 : (of fun _ _ => 1) * G.adjMatrix ℤ = (57 : ℤ) • of fun _ _ => 1 := by
    have := congrArg transpose h2
    rw [transpose_mul, SimpleGraph.transpose_adjMatrix, transpose_smul] at this
    exact this
  have h4 : ((of fun _ _ => 1) * (of fun _ _ => 1) : Matrix V V ℤ) =
      (3250 : ℤ) • of fun _ _ => 1 := by
    ext p q; simp [Matrix.mul_apply, hG.card]
  unfold TT
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h1, h2, h3, h4]
  module

theorem TT_mod3 : (TT G).map (Int.cast : ℤ → ZMod 3) = N G := by
  ext p q
  have e1 : ((455 : ℤ) : ZMod 3) = -1 := by decide
  have e2 : ((65 : ℤ) : ZMod 3) = -1 := by decide
  simp only [TT, N_apply, map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, of_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply, A_apply, Int.cast_add,
    Int.cast_sub, Int.cast_mul, e1, e2, Int.cast_ite, Int.cast_one, Int.cast_zero]
  ring

/-- **The rank of `A - I + J` modulo three is even** in degree 57. -/
theorem N_even (hG : Moore G 57) [Nonempty V] : Even (N G).rank := by
  have h1 := TT_mod3 (G := G)
  have happ : ∀ p q, TT G p q = 455 * (if p = q then 1 else 0) -
      65 * (if G.Adj p q then 1 else 0) + 1 := fun p q => by
    simp only [TT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      of_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply]
  rw [← h1]
  apply even_rank
  · ext p q; simp only [transpose_apply, happ, G.adj_comm p q, eq_comm]
  · intro i; rw [happ]; simp; decide
  · exact TT_sq hG
  · rw [Matrix.trace]; simp [happ, hG.card]

/-- **The rank of `A - I` modulo three is at least 431** for a Moore graph of degree 57. -/
theorem rank_ge_431 (hG : Moore G 57) [Nonempty V] : 431 ≤ (G.adjMatrix (ZMod 3) - 1).rank := by
  have h1 := rank_ge hG
  have h2 : (G.adjMatrix (ZMod 3) - 1).rank = (N G).rank + 1 := rank_eq hG (by decide)
  obtain ⟨z, hz⟩ := N_even hG
  omega
end

end MooreRank
