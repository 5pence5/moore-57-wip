import Mathlib
/-! # Matrices with an involution, modulo 2 -/
namespace DistanceRegular
open Matrix Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `M² + 65M = 65²·56` then the characteristic polynomial is `(X-455)^u (X+520)^v`. -/
theorem charpoly_two_roots (M : Matrix n n ℤ) (h : M * M + (65 : ℤ) • M = (236600 : ℤ) • 1) :
    ∃ u v : ℕ, u + v = Fintype.card n ∧ 455 * (u : ℤ) - 520 * v = M.trace ∧
      M.charpoly = (X - C 455) ^ u * (X + C 520) ^ v := by
  classical
  let φ := Int.castRingHom ℂ
  have hφ : Function.Injective φ := Int.cast_injective
  let N : Matrix n n ℂ := M.map φ
  have hN : N * N + (65 : ℂ) • N = (236600 : ℂ) • 1 := by
    have := congrArg (fun K : Matrix n n ℤ => K.map φ) h
    ext i j
    have := congrFun (congrFun this i) j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.one_apply, smul_eq_mul, map_add, map_mul, map_sum] at this ⊢
    simp only [N, Matrix.map_apply]
    rw [show (65 : ℂ) = φ 65 by simp [φ], show (236600 : ℂ) = φ 236600 by simp [φ], this]
    split_ifs <;> simp
  have hr : ∀ r ∈ N.charpoly.roots, r = 455 ∨ r = -520 := by
    intro r hr
    have h1 : N.charpoly.eval r = 0 := isRoot_of_mem_roots hr
    rw [Matrix.eval_charpoly] at h1
    obtain ⟨x, hx, h2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    replace h2 : N *ᵥ x = r • x := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at h2
      rw [← h2]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    have h3 := congrArg (· *ᵥ x) hN
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.one_mulVec] at h3
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h4 := congrFun h3 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h4
    have h5 : ((r - 455) * (r + 520)) * x i = 0 := by linear_combination h4
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right hi) with h | h
    · exact .inl (sub_eq_zero.1 h)
    · exact .inr (eq_neg_of_add_eq_zero_left h)
  let s := N.charpoly.roots
  let a := s.filter (· = 455)
  let b := s.filter (¬ · = 455)
  have hs : a + b = s := Multiset.filter_add_not _ _
  have ha : a = Multiset.replicate a.card 455 :=
    Multiset.eq_replicate_card.2 fun x hx => (Multiset.mem_filter.1 hx).2
  have hb : b = Multiset.replicate b.card (-520) :=
    Multiset.eq_replicate_card.2 fun x hx =>
      (hr x (Multiset.mem_filter.1 hx).1).resolve_left (Multiset.mem_filter.1 hx).2
  have hsp := IsAlgClosed.splits N.charpoly
  have hc : N.charpoly = (X - C 455) ^ a.card * (X + C 520) ^ b.card := by
    have := hsp.eq_prod_roots_of_monic N.charpoly_monic
    rw [this]
    change (Multiset.map _ s).prod = _
    rw [← hs, ha, hb]
    simp [sub_neg_eq_add]
  refine ⟨a.card, b.card, ?_, ?_, ?_⟩
  · rw [← Multiset.card_add, hs, ← N.charpoly_natDegree_eq_dim]
    exact (splits_iff_card_roots.1 hsp)
  · have := N.trace_eq_sum_roots_charpoly
    change _ = s.sum at this
    rw [← hs, ha, hb] at this
    have ht : N.trace = φ M.trace := by simp [N, Matrix.trace, φ]
    rw [ht] at this
    apply hφ
    rw [this]; simp [φ]; ring
  · apply Polynomial.map_injective φ hφ
    rw [← Matrix.charpoly_map]
    change N.charpoly = _
    rw [hc]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add, map_X, map_C]
    simp [φ]

variable {F Q : Type*} [Fintype F] [DecidableEq F] [Fintype Q] [DecidableEq Q]

/-- Splitting off the vectors that the swap of the two copies of `Q` negates. -/
theorem charpoly_split (P : Matrix F F ℤ) (B : Matrix F Q ℤ) (B' : Matrix Q F ℤ)
    (K D : Matrix Q Q ℤ) :
    (fromBlocks (fromBlocks P B B' K) (fromRows B D) (fromCols B' D) K).charpoly =
      (fromBlocks P (2 • B) B' (K + D)).charpoly * (K - D).charpoly := by
  let U : Matrix ((F ⊕ Q) ⊕ Q) ((F ⊕ Q) ⊕ Q) ℤ := fromBlocks 1 0 (fromCols 0 1) 1
  rw [← Matrix.charpoly_fromBlocks_zero₂₁ _ (fromRows B D)]
  refine Matrix.charpoly_eq_of_mul_eq_mul (P := U) ?_ ?_
  · simp [U]
  · ext ((i | i) | i) ((j | j) | j) <;>
      simp [U, two_mul, Matrix.one_apply, Matrix.mul_apply, add_comm]

theorem charpoly_mod_two (P : Matrix F F ℤ) (B : Matrix F Q ℤ) (B' : Matrix Q F ℤ)
    (K D : Matrix Q Q ℤ) :
    (fromBlocks (fromBlocks P B B' K) (fromRows B D) (fromCols B' D) K).charpoly.map
      (Int.castRingHom (ZMod 2)) =
      (P.map (Int.castRingHom (ZMod 2))).charpoly *
        ((K - D).charpoly.map (Int.castRingHom (ZMod 2))) ^ 2 := by
  have two : ∀ x : ZMod 2, x + x = 0 := by decide
  have h1 : (fromBlocks P (2 • B) B' (K + D)).map (Int.castRingHom (ZMod 2)) =
      fromBlocks (P.map (Int.castRingHom (ZMod 2))) 0 (B'.map (Int.castRingHom (ZMod 2)))
        ((K - D).map (Int.castRingHom (ZMod 2))) := by
    ext (i | i) (j | j)
    · simp
    · simp [two, two_smul]
    · simp
    · have : ∀ x y : ZMod 2, x + y = x - y := by decide
      simp [this]
  rw [charpoly_split, Polynomial.map_mul, ← Matrix.charpoly_map, h1,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_map, Matrix.charpoly_map, sq, mul_assoc]

/-- Two rows' worth of rank gives a large power of `X`. -/
theorem X_pow_dvd_charpoly (U : Matrix F (Fin 2) (ZMod 2)) (W : Matrix (Fin 2) F (ZMod 2)) :
    (X : (ZMod 2)[X]) ^ (Fintype.card F - 2) ∣ (U * W).charpoly := by
  have h := Matrix.charpoly_mul_comm' U W
  rw [Fintype.card_fin] at h
  by_cases h2 : 2 ≤ Fintype.card F
  · rw [show Fintype.card F = 2 + (Fintype.card F - 2) by omega, pow_add, mul_assoc] at h
    have := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) h
    exact ⟨_, this⟩
  · simp [show Fintype.card F - 2 = 0 by omega]

theorem X_pow_dvd {a b c : ℕ} (h : (X : (ZMod 2)[X]) ^ a ∣ (X + 1) ^ b * X ^ c) : a ≤ c := by
  have hc : IsCoprime ((X : (ZMod 2)[X]) ^ a) ((X + 1) ^ b) :=
    IsCoprime.pow ⟨-1, 1, by ring⟩
  exact (pow_dvd_pow_iff X_ne_zero not_isUnit_X).1 (hc.dvd_of_dvd_mul_left h)

end DistanceRegular
