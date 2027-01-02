import MooreRank.Sign.Eight
/-! # The rank of `A - 2 I` modulo five is odd in degree 57 -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- splitting an integer form `D = S ⊕ S2` by a square integer matrix -/
theorem det_blocks {m n : ℕ} (e : Fin m ⊕ Fin n ≃ V) (X : Matrix (Fin m) V ℤ)
    (Y : Matrix (Fin n) V ℤ) (S : Matrix (Fin m) (Fin m) ℤ) (S2 : Matrix (Fin n) (Fin n) ℤ) :
    ∃ z : ℤ, (Xᵀ * S * X + Yᵀ * S2 * Y).det = z * z * (S.det * S2.det) := by
  let Z : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℤ := (fromRows X Y).submatrix id e
  refine ⟨Z.det, ?_⟩
  have h1 : Xᵀ * S * X + Yᵀ * S2 * Y =
      (fromRows X Y)ᵀ * fromBlocks S 0 0 S2 * fromRows X Y := by
    rw [transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows]; simp
  have h2 : (Xᵀ * S * X + Yᵀ * S2 * Y).submatrix e e = Zᵀ * fromBlocks S 0 0 S2 * Z := by
    rw [h1]; rfl
  rw [← det_submatrix_equiv_self e, h2, det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁]
  ring

theorem rank_J (p : ℕ) [Fact p.Prime] (hp : ((455 : ℤ) : ZMod p) = 0) (hp' : ((65 : ℤ) : ZMod p) = 0)
    [Nonempty V] : ((TT G).map (Int.cast : ℤ → ZMod p)).rank = 1 := by
  have h : (TT G).map (Int.cast : ℤ → ZMod p) = vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext i j
    simp only [TT, map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, of_apply,
      smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, hp, hp', vecMulVec_apply]
    simp
  apply le_antisymm
  · rw [h]; exact rank_vecMulVec_le _ _
  · obtain ⟨i⟩ := ‹Nonempty V›
    have h1 := le_rank_of_mul (M := (TT G).map (Int.cast : ℤ → ZMod p))
      (of fun (_ : Unit) q => if q = i then 1 else 0) (of fun q (_ : Unit) => if q = i then 1 else 0)
      (by rw [h, det_unique]; simp [Matrix.mul_apply, vecMulVec_apply])
    simpa using h1

/-- a product known exactly, with each factor divisible by its share -/
theorem exact_share {x y a b : ℤ} (hx : 0 < x) (ha : a ∣ x) (hb : b ∣ y) (ha0 : 0 < a)
    (h : x * y = a * b) (hb0 : 0 < b) : x = a := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  have h1 : s * t = 1 := by
    have : a * b * (s * t) = a * b * 1 := by linear_combination h
    exact mul_left_cancel₀ (by positivity) this
  have h2 : 0 < s := pos_of_mul_pos_right hx ha0.le
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
  · rw [h, mul_one]
  · omega

instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- **The determinant of the lattice** of integer vectors with `A x = -8 x`, with its exact value,
and its value modulo eight. The rows of `X` are a basis. -/
theorem lattice (hG : Moore G 57) [Nonempty V] : ∃ (X : Matrix (Fin 1520) V ℤ)
    (S : Matrix (Fin 1520) (Fin 1520) ℤ), TT G = Xᵀ * S * X ∧ (X * Xᵀ) * S = (975 : ℤ) • 1 ∧
      (X * Xᵀ).det * S.det = 975 ^ 1520 ∧
      (X * Xᵀ).det = 3 ^ (N G).rank * 5 ^ (Five.B G).rank * 13 ∧
      (((X * Xᵀ).det : ℤ) : ZMod 8) = 1 := by
  obtain ⟨m, X, R, h1, h2, h3⟩ := split (TT G) TT_T 975 (TT_sq hG)
  obtain ⟨n, Y, Q, k1, k2, k3⟩ := split' (TC G) ((62400 : ℤ) • 1 - TC G) TC_T _ (TC_cube hG)
  have hT := rank_split (F := ZMod 2) h2
  have hC := rank_split (F := ZMod 2) k2
  have hT3 := rank_split (F := ZMod 3) h2
  have hT5 := rank_split (F := ZMod 5) h2
  have hT13 := rank_split (F := ZMod 13) h2
  have hST : (Rᵀ * TT G * R)ᵀ = Rᵀ * TT G * R := by
    rw [transpose_mul, transpose_mul, transpose_transpose, TT_T, Matrix.mul_assoc]
  have hST2 : (Qᵀ * TC G * Q)ᵀ = Qᵀ * TC G * Q := by
    rw [transpose_mul, transpose_mul, transpose_transpose, TC_T, Matrix.mul_assoc]
  generalize Rᵀ * TT G * R = S at *
  generalize Qᵀ * TC G * Q = S2 at *
  have hm : m = 1520 := by
    have h4 : (TT G).trace = ((X * Xᵀ) * S).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, ← h2]
    have h5 : (TT G).trace = 975 * 1520 := by
      have : ∀ p, TT G p p = 456 := fun p => by
        simp only [TT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          of_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply, G.irrefl, ite_true, ite_false]
        norm_num
      simp [Matrix.trace, this, hG.card]
    rw [h3, trace_smul, trace_one, h5, Fintype.card_fin, smul_eq_mul] at h4
    exact_mod_cast (mul_left_cancel₀ (by norm_num) h4).symm
  have h3' : S * (X * Xᵀ) = (975 : ℤ) • 1 := by
    have := congrArg transpose h3
    rwa [transpose_mul, transpose_mul, transpose_transpose, hST, transpose_smul,
      transpose_one] at this
  have hgram := rank_gram hG X R S h1 h2 h3'
  have hU0 : 0 ≤ (X * Xᵀ).det := by
    have h4 : (0 : ℝ) ≤ ((X * Xᵀ).map (Int.cast : ℤ → ℝ)).det := by
      have h5 : (X * Xᵀ).map (Int.cast : ℤ → ℝ) =
          X.map (Int.cast : ℤ → ℝ) * (X.map (Int.cast : ℤ → ℝ))ᴴ := by
        ext i j; simp [Matrix.mul_apply]
      rw [h5]; exact (posSemidef_self_mul_conjTranspose _).det_nonneg
    rw [← Int.cast_det] at h4; exact_mod_cast h4
  generalize hU : X * Xᵀ = U at *
  have hdet : U.det * S.det = 975 ^ m := by
    rw [← det_mul, h3, det_smul, det_one, mul_one, Fintype.card_fin]
  have hUpos : 0 < U.det := by
    rcases hU0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hdet; exact absurd hdet.symm (by positivity)
  -- the determinant modulo eight
  have hSo : Odd S.det := by
    have : Odd (U.det * S.det) := by rw [hdet]; exact Odd.pow (by decide)
    exact (Int.odd_mul.1 this).2
  have hS2o : Odd S2.det := by
    have h4 := congrArg det k3
    rw [det_mul, det_smul, det_one, mul_one] at h4
    have : Odd ((Y * ((62400 : ℤ) • 1 - TC G) * Yᵀ).det * S2.det) := by
      rw [h4]; exact Odd.pow (by decide)
    exact (Int.odd_mul.1 this).2
  have hw := det_whole hG hm h2 (by rw [hU]; exact h3')
  have hwo : Odd (TT G + TC G).det := by
    have h4 : (((TT G + TC G).det + 1 : ℤ) : ZMod 8) = 0 := by rw [Int.cast_add, hw]; decide
    have h5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 h4
    rw [Int.odd_iff]; push_cast at h5; omega
  have hcard : m + n = Fintype.card V := by
    rw [full_of_odd hSo] at hT
    rw [full_of_odd hS2o] at hC
    apply le_antisymm
    · have h4 : (TT G).map (Int.cast : ℤ → ZMod 2) * (TC G).map (Int.cast : ℤ → ZMod 2) = 0 := by
        rw [← map_intCast_mul, TT_TC hG]; ext i j; simp
      have h5 := rank_add_rank_le_card_of_mul_eq_zero h4
      omega
    · have h4 : IsUnit ((TT G + TC G).map (Int.cast : ℤ → ZMod 2)) := by
        rw [isUnit_iff_isUnit_det, ← Int.cast_det, (ZMod.intCast_eq_one_iff_odd).2 hwo]
        exact isUnit_one
      have h5 := rank_of_isUnit _ h4
      have h6 : (TT G + TC G).map (Int.cast : ℤ → ZMod 2) =
          (TT G).map (Int.cast : ℤ → ZMod 2) + (TC G).map (Int.cast : ℤ → ZMod 2) := by
        ext i j; simp
      have h7 := rank_add_le' ((TT G).map (Int.cast : ℤ → ZMod 2))
        ((TC G).map (Int.cast : ℤ → ZMod 2))
      rw [← h6, h5, hT, hC] at h7
      exact h7
  have hn : n = 1730 := by rw [hG.card] at hcard; omega
  have hS2 := det_other hG hn k2 k3 hST2 hS2o
  have hS8 : ((S.det : ℤ) : ZMod 8) = 1 := by
    let e : Fin m ⊕ Fin n ≃ V := Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard])
    obtain ⟨z, hz⟩ := det_blocks e X Y S S2
    rw [← h2, ← k2] at hz
    rw [hz, Int.cast_mul, Int.cast_mul, Int.cast_mul, hS2] at hw
    have : ∀ z s : ZMod 8, z * z * (s * -1) = -1 → s = 1 := by decide
    exact this _ _ hw
  have hU8 : ((U.det : ℤ) : ZMod 8) = 1 := by
    have h4 := congrArg (Int.cast : ℤ → ZMod 8) hdet
    rw [Int.cast_mul, hS8, mul_one, Int.cast_pow, show ((975 : ℤ) : ZMod 8) = -1 by decide,
      Even.neg_one_pow (by rw [hm]; decide)] at h4
    exact h4
  -- the primes 3, 5, 13
  have red : ∀ (p : ℕ) [Fact p.Prime], ((975 : ℤ) : ZMod p) = 0 →
      (U.map (Int.cast : ℤ → ZMod p)).rank + (S.map (Int.cast : ℤ → ZMod p)).rank ≤ m :=
    fun p _ hp => by
      have h5 : U.map (Int.cast : ℤ → ZMod p) * S.map (Int.cast : ℤ → ZMod p) = 0 := by
        rw [← map_intCast_mul, h3]
        ext i j
        change (((975 : ℤ) * (1 : Matrix (Fin m) (Fin m) ℤ) i j : ℤ) : ZMod p) = 0
        rw [Int.cast_mul, hp, zero_mul]
      have := rank_add_rank_le_card_of_mul_eq_zero h5
      rwa [Fintype.card_fin] at this
  have r3 := red 3 (by decide)
  have r13 := red 13 (by decide)
  rw [rank_J 5 (by decide) (by decide)] at hT5
  rw [rank_J 13 (by decide) (by decide)] at hT13
  obtain ⟨a3, ha3, da3⟩ := pow_corank_dvd 3 U
  obtain ⟨b3, hb3, db3⟩ := pow_corank_dvd 3 S
  obtain ⟨a13, ha13, da13⟩ := pow_corank_dvd 13 U
  obtain ⟨b13, hb13, db13⟩ := pow_corank_dvd 13 S
  have sq5 : ∀ i j, ((5 : ℕ) : ℤ) ^ 2 ∣ ((975 : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) i j :=
    fun i j => by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact Dvd.dvd.mul_right (by norm_num) _
  obtain ⟨a5, ha5, da5⟩ := pow_corank_dvd_two 5 U S (by rw [h3]; exact sq5)
  obtain ⟨b5, hb5, db5⟩ := pow_corank_dvd_two 5 S U (by rw [h3']; exact sq5)
  have hgram' : (U.map (Int.cast : ℤ → ZMod 5)).rank + (Five.B G).rank = m + 1 := hgram
  obtain ⟨r, hr⟩ : ∃ r, r = (Five.B G).rank := ⟨_, rfl⟩
  rw [← hr] at hgram'
  rw [← hT5] at da5 hb5
  rw [← hT13] at hb13 r13
  have q1 : a5 + 1 = r := by omega
  rw [q1] at da5
  obtain ⟨b5', hb5'⟩ : ∃ b, b = b5 + (U.map (Int.cast : ℤ → ZMod 5)).rank := ⟨_, rfl⟩
  rw [← hb5'] at db5
  have q2 : r + b5' = 2 * m := by omega
  have da3' : (3 : ℤ) ^ (m - b3) ∣ U.det := (pow_dvd_pow _ (by omega)).trans da3
  have da13' : (13 : ℤ) ∣ U.det := (dvd_pow_self _ (by omega)).trans da13
  have db13' : (13 : ℤ) ^ (m - 1) ∣ S.det := (pow_dvd_pow _ (by omega)).trans db13
  have cop : ∀ a b : ℤ, IsCoprime a b → ∀ i j : ℕ, IsCoprime (a ^ i) (b ^ j) :=
    fun a b h i j => h.pow
  have c35 : IsCoprime (3 : ℤ) 5 := by rw [Int.isCoprime_iff_gcd_eq_one]; decide
  have c313 : IsCoprime (3 : ℤ) 13 := by rw [Int.isCoprime_iff_gcd_eq_one]; decide
  have c513 : IsCoprime (5 : ℤ) 13 := by rw [Int.isCoprime_iff_gcd_eq_one]; decide
  have dU : (3 : ℤ) ^ (m - b3) * 5 ^ r * 13 ^ 1 ∣ U.det := by
    refine IsCoprime.mul_dvd (IsCoprime.mul_left (c313.pow) (c513.pow))
      (IsCoprime.mul_dvd c35.pow da3' da5) (by rw [pow_one]; exact da13')
  have dS : (3 : ℤ) ^ b3 * 5 ^ b5' * 13 ^ (m - 1) ∣ S.det :=
    IsCoprime.mul_dvd (IsCoprime.mul_left (c313.pow) (c513.pow))
      (IsCoprime.mul_dvd c35.pow db3 db5) db13'
  have hfin := exact_share hUpos dU dS (by positivity) (by
    rw [hdet, show (975 : ℤ) = 3 * 5 ^ 2 * 13 by norm_num, mul_pow, mul_pow, ← pow_mul, ← q2]
    obtain ⟨t, ht⟩ : ∃ t, t = m - b3 := ⟨_, rfl⟩
    obtain ⟨t', ht'⟩ : ∃ t, t = m - 1 := ⟨_, rfl⟩
    rw [← ht, ← ht']
    have e1 : (3 : ℤ) ^ m = 3 ^ t * 3 ^ b3 := by rw [← pow_add]; congr 1; omega
    have e2 : (13 : ℤ) ^ m = 13 ^ t' * 13 := by rw [← pow_succ]; congr 1; omega
    rw [e1, e2, pow_add]; ring) (by positivity)
  have hb3' : m - b3 = (N G).rank := by
    rw [← TT_mod3, hT3]; omega
  rw [hb3', hr, pow_one] at hfin
  subst hm
  exact ⟨X, S, h2, by rw [hU]; exact h3, by rw [hU]; exact hdet, by rw [hU]; exact hfin,
    by rw [hU]; exact hU8⟩

/-- **The sign step.** The rank of `A - 2 I` modulo five is odd. -/
theorem five_odd (hG : Moore G 57) [Nonempty V] : Odd (Five.B G).rank := by
  obtain ⟨X, S, -, -, -, hfin, hU8⟩ := lattice hG
  rw [hfin] at hU8
  rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_pow] at hU8
  by_contra hr
  obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.1 hr
  have p5 : (((5 : ℤ) : ZMod 8)) ^ (Five.B G).rank = 1 := by
    rw [ht, ← two_mul, pow_mul, show ((5 : ℤ) : ZMod 8) ^ 2 = 1 by decide, one_pow]
  rw [p5] at hU8
  rcases Nat.even_or_odd ((N G).rank) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have p3 : (((3 : ℤ) : ZMod 8)) ^ ((N G).rank) = 1 := by
      rw [ht, ← two_mul, pow_mul, show ((3 : ℤ) : ZMod 8) ^ 2 = 1 by decide, one_pow]
    rw [p3] at hU8; exact absurd hU8 (by decide)
  · have p3 : (((3 : ℤ) : ZMod 8)) ^ ((N G).rank) = 3 := by
      rw [ht, pow_succ, pow_mul, show ((3 : ℤ) : ZMod 8) ^ 2 = 1 by decide, one_pow]; decide
    rw [p3] at hU8; exact absurd hU8 (by decide)

end MooreRank
