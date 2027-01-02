import Graph400.FreeInvolution
/-! # Automorphisms of order two with fixed vertices

For a strongly regular graph with `ℓ + μ` odd, the number of vertices adjacent to their image is
determined by the graph induced on the fixed vertices. -/
set_option linter.unusedSectionVars false
namespace Graph400
open Matrix Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V] {α : V → V}

theorem sum_parts (h2 : ∀ v, α (α v) = v) (g : V → ℤ) :
    ∑ v, g v = ∑ x : fixed α, g x + ∑ x : Half α, (g x + g (α x)) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (parts_bij h2)), Fintype.sum_sum_type,
    Fintype.sum_sum_type, Finset.sum_add_distrib, add_assoc]
  simp [parts]

theorem fixed_eq (x : fixed α) : α x = x := (Finset.mem_filter.1 x.2).2

theorem minus_mul' (h2 : ∀ v, α (α v) = v) (M N : Matrix V V ℤ)
    (hN : ∀ x y, N (α x) (α y) = N x y) : minus α M * minus α N = minus α (M * N) := by
  have hN1 : ∀ x y, N (α x) y = N x (α y) := fun x y => by rw [← hN, h2]
  ext x y
  simp only [minus, Matrix.mul_apply]
  rw [sum_parts h2, sum_parts h2]
  have hz : ∀ z : fixed α, N z (α y) = N z y := fun z => by rw [← hN1, fixed_eq (α := α) z]
  simp_rw [hz]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hN, hN1 z y]; ring

/-- The part of a matrix on the fixed points. -/
def fixPart (α : V → V) (M : Matrix V V ℤ) : Matrix (fixed α) (fixed α) ℤ := fun x y => M x y

/-- Modulo 2 the characteristic polynomial is that of the fixed part times a square. -/
theorem charpoly_fixed (h2 : ∀ v, α (α v) = v) (M : Matrix V V ℤ)
    (hM : ∀ x y, M (α x) (α y) = M x y) :
    M.charpoly.map (Int.castRingHom (ZMod 2)) =
      ((fixPart α M).map (Int.castRingHom (ZMod 2))).charpoly *
      ((minus α M).charpoly.map (Int.castRingHom (ZMod 2))) ^ 2 := by
  have hM1 : ∀ x y, M (α x) y = M x (α y) := fun x y => by rw [← hM, h2]
  let e := Equiv.ofBijective _ (parts_bij h2)
  let K : Matrix (Half α) (Half α) ℤ := fun x y => M x y
  let L : Matrix (Half α) (Half α) ℤ := fun x y => M x (α y)
  let B : Matrix (fixed α) (Half α) ℤ := fun x y => M x y
  let B' : Matrix (Half α) (fixed α) ℤ := fun x y => M x y
  have hb : M.submatrix e e =
      fromBlocks (fromBlocks (fixPart α M) B B' K) (fromRows B L) (fromCols B' L) K := by
    ext ((x | x) | x) ((y | y) | y)
    · rfl
    · rfl
    · change M x (α y) = M x y; rw [← hM1, fixed_eq (α := α) x]
    · rfl
    · rfl
    · rfl
    · change M (α x) y = M x y; rw [hM1, fixed_eq (α := α) y]
    · exact hM1 _ _
    · exact hM _ _
  have := charpoly_mod_two (fixPart α M) B B' K L
  rw [← hb, show M.submatrix e e = Matrix.reindex e.symm e.symm M from rfl,
    Matrix.charpoly_reindex] at this
  exact this

/-- Comparing exponents modulo 2, with a further factor. -/
theorem exponents' {a b c d : ℕ} {P : (ZMod 2)[X]}
    (h : ((X + 1) ^ a * X ^ b : (ZMod 2)[X]) = P * ((X + 1) ^ c * X ^ d) ^ 2) :
    2 * c ≤ a ∧ 2 * d ≤ b ∧ P = (X + 1) ^ (a - 2 * c) * X ^ (b - 2 * d) := by
  have e : ((X + 1) ^ c * X ^ d : (ZMod 2)[X]) ^ 2 = (X + 1) ^ (2 * c) * X ^ (2 * d) := by ring
  rw [e] at h
  have h1 : (X + 1 : (ZMod 2)[X]) ≠ 0 := by simpa using X_add_C_ne_zero (1 : ZMod 2)
  have hnu : ¬ IsUnit (X + 1 : (ZMod 2)[X]) := by
    simpa using Polynomial.not_isUnit_X_add_C (1 : ZMod 2)
  have hco : IsCoprime (X + 1 : (ZMod 2)[X]) X := ⟨1, -1, by ring⟩
  have hc : 2 * c ≤ a := by
    have hd : (X + 1 : (ZMod 2)[X]) ^ (2 * c) ∣ (X + 1) ^ a * X ^ b := by
      rw [h]; exact ⟨P * X ^ (2 * d), by ring⟩
    exact (pow_dvd_pow_iff h1 hnu).1 ((hco.pow).dvd_of_dvd_mul_right hd)
  have hd : 2 * d ≤ b := X_pow_dvd (b := a) (by rw [h]; exact ⟨P * (X + 1) ^ (2 * c), by ring⟩)
  refine ⟨hc, hd, ?_⟩
  have h0 : ((X + 1) ^ (2 * c) * X ^ (2 * d) : (ZMod 2)[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ X_ne_zero)
  apply mul_right_cancel₀ h0
  rw [← h]
  conv_lhs => rw [← Nat.sub_add_cancel hc, ← Nat.sub_add_cancel hd, pow_add, pow_add]
  ring

/-- Adding the all-ones matrix does not change the characteristic polynomial, if the all-ones
vector is fixed and the size is zero in the field. -/
theorem charpoly_add_ones {n K : Type*} [Fintype n] [DecidableEq n] [Field K] (A : Matrix n n K)
    (hA : ∀ y, ∑ x, A x y = 1) (hn : (Fintype.card n : K) = 0) :
    (A + of fun _ _ => 1).charpoly = A.charpoly := by
  let J : Matrix n n K := of fun _ _ => 1
  have hJ : J.charpoly = X ^ Fintype.card n := by
    have h := Matrix.charpoly_mul_comm' (of fun (_ : n) (_ : Unit) => (1 : K))
      (of fun (_ : Unit) (_ : n) => (1 : K))
    have e1 : (of fun (_ : n) (_ : Unit) => (1 : K)) * (of fun (_ : Unit) (_ : n) => (1 : K)) = J := by
      ext i j; simp [Matrix.mul_apply, J]
    have e2 : (of fun (_ : Unit) (_ : n) => (1 : K)) * (of fun (_ : n) (_ : Unit) => (1 : K)) = 0 := by
      ext i j; simp [Matrix.mul_apply, hn]
    rw [e1, e2, Matrix.charpoly_zero] at h
    simp only [Fintype.card_unit, pow_one] at h
    exact mul_left_cancel₀ X_ne_zero (by rw [h]; ring)
  have hJ1 : ((X - 1 : K[X]) • (1 : Matrix n n K[X]) - J.map C).det =
      (X - 1) ^ Fintype.card n := by
    have h := congrArg (Polynomial.compRingHom (X - 1 : K[X])) hJ
    rw [Matrix.charpoly, RingHom.map_det] at h
    simp only [map_pow, coe_compRingHom, X_comp] at h
    rw [← h]; congr 1
    ext i j
    by_cases e : i = j
    · subst e; simp [Matrix.charmatrix, Matrix.scalar_apply]
    · simp [Matrix.charmatrix, Matrix.scalar_apply, e]
  have key : ((X - 1 : K[X]) • (1 : Matrix n n K[X]) - J.map C) * A.charmatrix =
      (X - 1 : K[X]) • (A + J).charmatrix := by
    have hJA : J.map C * A.charmatrix = (X - 1 : K[X]) • J.map C := by
      ext i j
      have : ∑ x, (C (A x j) : K[X]) = 1 := by rw [← map_sum, hA]; rfl
      simp only [Matrix.mul_apply, Matrix.charmatrix, Matrix.scalar_apply, J, Matrix.map_apply,
        of_apply, map_one, one_mul, Matrix.sub_apply, Finset.sum_sub_distrib,
        RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul, mul_one, this]
      simp [Matrix.diagonal_apply]
    rw [sub_mul, hJA, smul_mul_assoc, one_mul, ← smul_sub]
    congr 1
    ext i j
    simp only [Matrix.charmatrix, Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.add_apply, map_add]
    ring
  have h := congrArg Matrix.det key
  rw [Matrix.det_mul, hJ1, Matrix.det_smul] at h
  have h1 : (X - 1 : K[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : K)
  exact (mul_left_cancel₀ (pow_ne_zero _ h1) h).symm

set_option maxHeartbeats 2000000 in
/-- **The count with fixed vertices.** Let `o` and `e` be the two eigenvalues other than the degree,
`o` odd and `e` even. Then the characteristic polynomial modulo 2 of the graph on the `f` fixed
vertices is `(X+1)^i X^(f-i)` with `i` even, and `i` gives the number of vertices adjacent to
their image. -/
theorem fixed_count (G : SimpleGraph V) [DecidableRel G.Adj] {n k l m : ℕ}
    (h : G.IsSRGWith n k l m) (o e : ℤ) (ho : Odd o) (he : Even e) (hs : o + e = (l : ℤ) - m)
    (hp : o * e = (m : ℤ) - k) (hV : 0 < n) (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v) :
    ∃ i : ℕ, i ≤ Fintype.card (fixed σ) ∧ Even i ∧
      ((fixPart σ fun x y => ad G x y).map (Int.castRingHom (ZMod 2))).charpoly =
        (X + 1) ^ i * X ^ (Fintype.card (fixed σ) - i) ∧
      ∑ v, ad G v (σ v) = (if Odd k then (k : ℤ) - o else k - e) + o * i +
        e * (Fintype.card (fixed σ) - i) := by
  have hV' : 0 < Fintype.card V := by rw [h.card]; omega
  obtain ⟨v0⟩ := Fintype.card_pos_iff.1 hV'
  have hinv : ∀ x y, ad G (σ x) (σ y) = ad G x y := fun x y => by
    unfold ad; exact if_congr σ.map_rel_iff rfl rfl
  have row := srg_row h
  have col : ∀ y, ∑ z, ad G z y = k := fun y => by
    rw [← row y]; exact Finset.sum_congr rfl fun z _ => ad_comm z y
  let A : Matrix V V ℤ := fun x y => ad G x y
  set f := Fintype.card (fixed σ) with hf
  let q := Fintype.card (Half σ)
  have hq : (n : ℤ) = f + 2 * q := by
    have := sum_parts h2 (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_univ, h.card, nsmul_eq_mul, mul_one] at this
    rw [this]; change (f : ℤ) + (q : ℤ) * (1 + 1) = _; ring
  have hpar : (n : ℤ) * m = (k - o) * (k - e) := by
    have h1 : ∑ y, ∑ z, ad G v0 z * ad G z y = k * k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, row, ← Finset.sum_mul, row]
    simp_rw [srg_sq h, Finset.sum_add_distrib, ← Finset.mul_sum, row] at h1
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      h.card, nsmul_eq_mul] at h1
    linear_combination h1 + k * hs - hp
  have hnk : Even ((n : ℤ) * k) := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    simp only [h.regular.degree_eq, Finset.sum_const, Finset.card_univ, h.card, smul_eq_mul] at h1
    exact ⟨G.edgeFinset.card, by exact_mod_cast (by omega : n * k = G.edgeFinset.card + G.edgeFinset.card)⟩
  have hoe : Even (o * e) := he.mul_left o
  have hmk : Even ((m : ℤ) - k) := hp ▸ hoe
  -- the odd one of `k - o` and `k - e`
  obtain ⟨t, t', ht, htt, htr⟩ : ∃ t t' : ℤ, Odd t ∧ (n : ℤ) * m = t * t' ∧
      ((t' = if Odd k then (k : ℤ) - o else k - e) ∧ ((t = k - e ∧ t' = k - o) ∨
        (t = k - o ∧ t' = k - e))) := by
    by_cases hk : Odd k
    · refine ⟨k - e, k - o, ?_, by rw [hpar]; ring, by simp [hk], .inl ⟨rfl, rfl⟩⟩
      exact (by exact_mod_cast hk : Odd (k : ℤ)).sub_even he
    · refine ⟨k - o, k - e, ?_, hpar, by simp [hk], .inr ⟨rfl, rfl⟩⟩
      exact (by exact_mod_cast Nat.not_odd_iff_even.1 hk : Even (k : ℤ)).sub_odd ho
  obtain ⟨ht', htk⟩ := htr
  let M : Matrix V V ℤ := fun x y => t * ad G x y - m
  have hMinv : ∀ x y, M (σ x) (σ y) = M x y := fun x y => by simp only [M, hinv]
  have hM : M * M + ((t * o) * (t * e)) • 1 = (t * o + t * e) • M := by
    ext x y
    have h6 : (M * M) x y = t ^ 2 * ∑ z, ad G x z * ad G z y - t * m * ∑ z, ad G x z
        - t * m * ∑ z, ad G z y + n * m ^ 2 := by
      rw [Matrix.mul_apply]
      simp only [M, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        show (n : ℤ) * m ^ 2 = ∑ _z : V, (m : ℤ) ^ 2 by simp [h.card], ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    simp only [Matrix.add_apply, Matrix.smul_apply, h6, srg_sq h, row, col, Matrix.one_apply,
      smul_eq_mul, show M x y = t * ad G x y - m from rfl]
    have e1 : (n : ℤ) * m ^ 2 = t * t' * m := by rw [← htt]; ring
    rw [e1, ← hs, show (k : ℤ) - m = -(o * e) by linarith]
    rcases htk with ⟨a, b⟩ | ⟨a, b⟩ <;> split_ifs <;> rw [a, b] <;> ring
  have hNt : minus σ M * minus σ M + ((t * o) * (t * e)) • 1 = (t * o + t * e) • minus σ M := by
    rw [minus_mul' h2 M M hMinv, ← minus_one h2]
    ext x y
    have a1 := congrFun (congrFun hM x) y
    have a2 := congrFun (congrFun hM x) (σ y)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, minus] at a1 a2 ⊢
    linear_combination a1 - a2
  obtain ⟨u, v, c1, c2, c3⟩ := two_roots_int M _ _ hM
  obtain ⟨u', v', c1', c2', c3'⟩ := two_roots_int _ _ _ hNt
  have tr1 : M.trace = -(n * m) := by
    change ∑ x, (t * ad G x x - (m : ℤ)) = _
    simp [ad_self, h.card]
  have tr2 : 2 * (minus σ M).trace = -(t * ∑ v, ad G v (σ v)) := by
    rw [sum_parts h2]
    have z1 : ∀ x : fixed σ, ad G x (σ x) = 0 := fun x => by
      rw [fixed_eq (α := σ) x, ad_self]
    have z2 : ∀ x : Half σ, ad G (σ x) (σ (σ x)) = ad G x (σ x) := fun x => hinv _ _
    simp_rw [z1, z2]
    change 2 * ∑ x : Half σ, (t * ad G x x - m - (t * ad G x (σ x) - m)) = _
    simp_rw [ad_self, ← two_mul]
    rw [Finset.sum_const_zero, zero_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hc := charpoly_fixed h2 M hMinv
  rw [c3, c3'] at hc
  rw [h.card] at c1
  change _ = q at c1'
  have odd1 : ∀ z : ℤ, Odd z → (Int.castRingHom (ZMod 2)) z = 1 := fun z ⟨c, hc⟩ => by
    rw [hc]; simp [show (2 : ZMod 2) = 0 from rfl]
  have even0 : ∀ z : ℤ, Even z → (Int.castRingHom (ZMod 2)) z = 0 := fun z ⟨c, hc⟩ => by
    rw [hc, ← two_mul]; simp [show (2 : ZMod 2) = 0 from rfl]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C] at hc
  rw [odd1 _ (ht.mul ho), even0 _ (he.mul_left t)] at hc
  obtain ⟨b1, b2, b3⟩ := exponents' (a := u) (b := v) (c := u') (d := v')
    (by simpa [sub_eq_add_neg, CharTwo.neg_eq] using hc)
  have hfi : v - 2 * v' = f - (u - 2 * u') := by omega
  refine ⟨u - 2 * u', by omega, ?_, ?_, ?_⟩
  · -- `i` is even
    have h1 : Even (t * (u * o + v * e)) := by
      have e1 : t * (u * o + v * e) = -(n * m) := by rw [← tr1, ← c2]; ring
      rw [e1, even_neg, show (n : ℤ) * m = n * k + n * (m - k) by ring]
      exact hnk.add (hmk.mul_left _)
    have h3 : Even (u * o + v * e) := (Int.even_mul.1 h1).resolve_left (Int.not_even_iff_odd.2 ht)
    have h4 : Even ((u : ℤ) * o) := by
      have := h3.sub (he.mul_left (v : ℤ)); rwa [add_sub_cancel_right] at this
    have h5 : Even (u : ℤ) := (Int.even_mul.1 h4).resolve_right (Int.not_even_iff_odd.2 ho)
    have h6 : Even u := by exact_mod_cast h5
    obtain ⟨c, hc⟩ := h6
    exact ⟨c - u', by omega⟩
  · rw [← hfi, ← b3]
    by_cases hk : Odd k
    · have hkz : Odd (k : ℤ) := by exact_mod_cast hk
      have hm : Odd (m : ℤ) := by have := hkz.add_even hmk; rwa [add_sub_cancel] at this
      have hn : Even (n : ℤ) := (Int.even_mul.1 hnk).resolve_right (Int.not_even_iff_odd.2 hkz)
      have hfe : ((Fintype.card (fixed σ) : ℕ) : ZMod 2) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        have : Even (f : ℤ) := by rw [show (f : ℤ) = n - 2 * q by linarith]; exact hn.sub (even_two_mul _)
        obtain ⟨c, hc⟩ := this; rw [← hf]; omega
      rw [← charpoly_add_ones _ _ hfe]
      · congr 1
        ext x y
        change (Int.castRingHom (ZMod 2)) (ad G x y) + 1 = (Int.castRingHom (ZMod 2)) (t * ad G x y - m)
        rw [map_sub, map_mul, odd1 t ht, odd1 _ hm, one_mul, sub_eq_add_neg, CharTwo.neg_eq]
      · intro y
        have h1 := col y
        rw [sum_parts h2] at h1
        have z : ∀ x : Half σ, ad G (σ x) y = ad G x y := fun x => by
          conv_lhs => rw [← fixed_eq (α := σ) y]
          exact hinv _ _
        simp_rw [z, ← two_mul, ← Finset.mul_sum] at h1
        change ∑ x : fixed σ, (Int.castRingHom (ZMod 2)) (ad G x y) = 1
        rw [← map_sum]
        refine odd1 _ ?_
        rw [show ∑ x : fixed σ, ad G x y = k - 2 * ∑ x : Half σ, ad G x y by linarith]
        exact hkz.sub_even (even_two_mul _)
    · have hkz : Even (k : ℤ) := by exact_mod_cast Nat.not_odd_iff_even.1 hk
      have hm : Even (m : ℤ) := by have := hkz.add hmk; rwa [add_sub_cancel] at this
      congr 1
      ext x y
      change (Int.castRingHom (ZMod 2)) (ad G x y) = (Int.castRingHom (ZMod 2)) (t * ad G x y - m)
      rw [map_sub, map_mul, odd1 t ht, even0 _ hm, one_mul, sub_zero]
  · have ht0 : t ≠ 0 := by rintro h; rw [h] at ht; exact absurd ht (by decide)
    apply mul_left_cancel₀ ht0
    rw [← ht']
    have w1 : ((u - 2 * u' : ℕ) : ℤ) = u - 2 * u' := by omega
    have w2 : (f : ℤ) - ((u - 2 * u' : ℕ) : ℤ) = v - 2 * v' := by omega
    rw [w2, w1]
    linear_combination tr2 + 2 * c2' - c2 - tr1 + htt

end Graph400
