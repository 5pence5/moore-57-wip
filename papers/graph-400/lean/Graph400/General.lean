import Graph400.FixedPoints

/-!
# No symmetry of order two when `k - l - 1` is not a square

**Theorem.** A strongly regular graph with parameters `(n, k, l, 1)`, `l ≥ 2` even and `k - l - 1` not
a square, has no automorphism of order two. This file: the eigenvalue part and the final theorem.
-/

open Finset Polynomial Graph400

namespace MuOneGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem order_eq {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {n k l : ℕ} (h : H.IsSRGWith n k l 1) (hn : 0 < n) :
    (n : ℤ) = 1 + k + k * (k - l - 1) := by
  have hV : 0 < Fintype.card W := by rw [h.card]; exact hn
  obtain ⟨v⟩ := Fintype.card_pos_iff.1 hV
  have row := srg_row h
  have h1 : ∑ y, ∑ z, ad H v z * ad H z y = k * k := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, row, ← Finset.sum_mul, row]
  simp_rw [srg_sq h, Finset.sum_add_distrib, ← Finset.mul_sum, row] at h1
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    h.card, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

/-- the eigenvalues are integers: `k = 1 + l + b (b + 1 + l)` -/
theorem int_eigen {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {n k l : ℕ} (h : H.IsSRGWith n k l 1) (hl : 2 ≤ l) (hk : 1 + l ≤ k) (hn : 0 < n) :
    ∃ b : ℕ, k = 1 + l + b * (b + 1 + l) := by
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hnZ := order_eq h hn
  by_cases hsq : IsSquare ((1 + l) ^ 2 + 4 * T)
  · obtain ⟨c, hc⟩ := hsq
    have hc1 : 1 + l ≤ c := by
      by_contra q; push Not at q
      have := Nat.mul_self_lt_mul_self q; nlinarith
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hc1
    have e : 4 * T = j * (j + 2 * (1 + l)) := by nlinarith
    have hj : Even j := by
      by_contra q
      rw [Nat.not_even_iff_odd] at q
      have : Odd (j * (j + 2 * (1 + l))) := q.mul (q.add_even (even_two_mul _))
      rw [← e] at this
      exact (Nat.not_odd_iff_even.2 ⟨2 * T, by ring⟩) this
    obtain ⟨b, rfl⟩ := hj
    exact ⟨b, by nlinarith⟩
  · exfalso
    have irr := irrational_sqrt_natCast_iff.2 hsq
    set x : ℝ := √((((1 + l) ^ 2 + 4 * T : ℕ)) : ℝ) with hx
    have hxx : x * x = (1 + l) ^ 2 + 4 * T := by
      rw [hx, Real.mul_self_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    let o : ℝ := ((l : ℝ) - 1 + x) / 2
    let e : ℝ := ((l : ℝ) - 1 - x) / 2
    have hs : o + e = l - 1 := by simp only [o, e]; ring
    have hp : o * e = 1 - ((1 + l + T : ℕ) : ℝ) := by
      simp only [o, e]; push_cast; linear_combination (-1 / 4) * hxx
    set K : ℝ := ((1 + l + T : ℕ) : ℝ) with hK
    have hnR : (n : ℝ) = 1 + K + K * (K - l - 1) := by
      rw [hK]; exact_mod_cast hnZ
    have hn2 : (n : ℝ) = (K - o) * (K - e) := by
      rw [hnR]; linear_combination K * hs - hp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hKe : K - e ≠ 0 := by intro q; rw [hn2, q] at hn0; simp at hn0
    have hsC : (o : ℂ) + e = l - 1 := by exact_mod_cast congrArg (Complex.ofReal) hs
    have hpC : (o : ℂ) * e = 1 - (K : ℂ) := by exact_mod_cast congrArg (Complex.ofReal) hp
    have hnC : (n : ℂ) = (K - o) * (K - e) := by exact_mod_cast congrArg (Complex.ofReal) hn2
    have row : ∀ a, ∑ z, (ad H a z : ℂ) = K := fun a => by
      have := congrArg (Int.cast : ℤ → ℂ) (srg_row h a)
      push_cast at this; rw [this, hK]; push_cast; ring
    have col : ∀ a, ∑ z, (ad H z a : ℂ) = K := fun a => by
      rw [← row a]; exact Finset.sum_congr rfl fun z _ => by rw [ad_comm]
    have sq : ∀ a b, ∑ z, (ad H a z : ℂ) * ad H z b =
        (if a = b then (K : ℂ) - 1 else 0) + ((l : ℂ) - 1) * ad H a b + 1 := fun a b => by
      have := congrArg (Int.cast : ℤ → ℂ) (srg_sq h a b)
      push_cast at this; rw [this, hK]; push_cast; ring
    let M : Matrix W W ℂ := fun a b => (K - e) * (ad H a b : ℂ) - 1
    have hM : M * M + (((K - e) * o) * ((K - e) * e) : ℂ) • 1
        = ((K - e) * o + (K - e) * e : ℂ) • M := by
      ext a b
      have h6 : (M * M) a b = (K - e) ^ 2 * ∑ z, (ad H a z : ℂ) * ad H z b
          - (K - e) * ∑ z, (ad H a z : ℂ) - (K - e) * ∑ z, (ad H z b : ℂ) + n := by
        rw [Matrix.mul_apply]
        simp only [M, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          show (n : ℂ) = ∑ _z : W, (1 : ℂ) by simp [h.card], ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      simp only [Matrix.add_apply, Matrix.smul_apply, h6, sq, row, col, Matrix.one_apply,
        smul_eq_mul, show M a b = (K - e) * (ad H a b : ℂ) - 1 from rfl]
      rw [hnC, ← hsC, show (K : ℂ) - 1 = -(o * e) by rw [hpC]; ring]
      split_ifs <;> ring
    obtain ⟨u, v, c1, c2, -⟩ := two_roots M _ _ hM
    have tr : M.trace = -(n : ℂ) := by
      change ∑ a, ((K - e) * (ad H a a : ℂ) - 1) = _
      simp [ad_self, h.card]
    rw [tr] at c2
    have c3 : (u : ℝ) * ((K - e) * o) + v * ((K - e) * e) = -n := by exact_mod_cast c2
    have c4 : (u : ℝ) * o + v * e = -(K - o) := by
      apply mul_left_cancel₀ hKe; rw [hn2] at c3; linear_combination c3
    have c5 : (u : ℝ) + v = n := by rw [← h.card]; exact_mod_cast c1
    have c6 : ((u : ℝ) - v - 1) * x = -(((l : ℝ) - 1) * (n - 1) + 2 * K) := by
      simp only [o, e] at c4
      linear_combination 2 * c4 - ((l : ℝ) - 1) * c5
    have hK0 : 0 < K := by rw [hK]; exact_mod_cast (by omega : 0 < 1 + l + T)
    have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hne : ((u : ℝ) - v - 1) ≠ 0 := by
      intro q; rw [q, zero_mul] at c6
      have : 0 ≤ ((l : ℝ) - 1) * (n - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    apply irr
    refine ⟨(-(((l : ℚ) - 1) * (n - 1) + 2 * ((1 + l + T : ℕ) : ℚ))) / ((u : ℚ) - v - 1), ?_⟩
    rw [Rat.cast_div, div_eq_iff (by push_cast; exact hne)]
    change _ = x * _
    push_cast
    rw [mul_comm x, c6, hK]; push_cast; ring

/-- The characteristic polynomial modulo 2 of a strongly regular graph itself. -/
theorem self_count {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {n k l m : ℕ} (h : H.IsSRGWith n k l m) (o e : ℤ) (ho : Odd o) (he : Even e)
    (hs : o + e = (l : ℤ) - m) (hp : o * e = (m : ℤ) - k) (hn : 0 < n) :
    ∃ i j : ℕ, i + j = n ∧
      (Matrix.map (fun x y : W => ad H x y) (Int.castRingHom (ZMod 2)) : Matrix W W (ZMod 2)).charpoly
        = (X + 1) ^ i * X ^ j ∧
      0 = (if Odd k then (k : ℤ) - o else k - e) + o * i + e * j := by
  obtain ⟨i, h1, -, h3, h4⟩ := fixed_count H h o e ho he hs hp hn (RelIso.refl _) (fun _ => rfl)
  have hc : Fintype.card (fixed (RelIso.refl H.Adj : H ≃g H)) = n := by
    rw [← h.card, Fintype.card_coe]; unfold fixed; simp
  rw [hc] at h1 h3 h4
  refine ⟨i, n - i, by omega, ?_, ?_⟩
  · rw [← h3]
    let E : fixed (RelIso.refl H.Adj : H ≃g H) ≃ W :=
      Equiv.subtypeUnivEquiv (p := fun x => x ∈ fixed (RelIso.refl H.Adj : H ≃g H))
        (fun x => by simp [fixed])
    rw [← Matrix.charpoly_reindex E]
    congr 1
  · have z : ∑ v, ad H v ((RelIso.refl H.Adj : H ≃g H) v) = 0 :=
      Finset.sum_eq_zero fun v _ => ad_self v
    rw [z] at h4
    rw [h4]; push_cast [h1]; ring

theorem exp_eq {a b c d : ℕ} (h : ((X + 1) ^ a * X ^ b : (ZMod 2)[X]) = (X + 1) ^ c * X ^ d) :
    b = d :=
  le_antisymm (X_pow_dvd (b := c) (h ▸ Dvd.intro_left _ rfl))
    (X_pow_dvd (b := a) (h ▸ Dvd.intro_left _ rfl))

/-- adding one vertex joined to everything, to a graph with constant row sum `c` -/
theorem border {W K : Type*} [Fintype W] [DecidableEq W] [Field K] (B : Matrix W W K) (c : K)
    (hB : ∀ x, ∑ y, B x y = c) :
    (Matrix.fromBlocks (0 : Matrix Unit Unit K) (Matrix.of fun _ _ => 1)
      (Matrix.of fun _ _ => 1) B).charpoly * (X - C c)
      = B.charpoly * (X * (X - C c) - C (Fintype.card W : K)) := by
  have hdet : (Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => (X - C c : K[X])) 0
      (Matrix.of fun _ _ => 1) (1 : Matrix W W K[X])).det = X - C c := by
    rw [Matrix.det_fromBlocks_zero₁₂]; simp
  have e21 : (-((Matrix.of fun (_ : W) (_ : Unit) => (1 : K)).map C)) *
      (Matrix.of fun (_ _ : Unit) => (X - C c : K[X])) +
        B.charmatrix * (Matrix.of fun (_ : W) (_ : Unit) => (1 : K[X])) = 0 := by
    ext1 x y
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.charmatrix, Matrix.scalar_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.neg_apply, Finset.sum_sub_distrib, mul_one, Matrix.zero_apply, Matrix.of_apply]
    rw [← map_sum, hB]
    simp
  have hm : ((Matrix.fromBlocks (0 : Matrix Unit Unit K) (Matrix.of fun _ _ => 1)
      (Matrix.of fun _ _ => 1) B).charmatrix * Matrix.fromBlocks
      (Matrix.of fun (_ _ : Unit) => (X - C c : K[X])) 0 (Matrix.of fun _ _ => 1) 1).det
      = (X * (X - C c) - C (Fintype.card W : K)) * B.charpoly := by
    rw [Matrix.charmatrix_fromBlocks, Matrix.fromBlocks_multiply, e21,
      Matrix.det_fromBlocks_zero₂₁, Matrix.mul_zero, zero_add, Matrix.mul_one, Matrix.charpoly]
    congr 1
    simp [Matrix.det_unique, Matrix.add_apply, Matrix.mul_apply, Matrix.charmatrix,
      sub_eq_add_neg]
  rw [Matrix.det_mul, hdet] at hm
  rw [Matrix.charpoly, hm, mul_comm]

omit [DecidableEq V] in
theorem geo_of_isSRG {G : SimpleGraph V} [DecidableRel G.Adj] {n k l : ℕ}
    (h : G.IsSRGWith n k l 1) : Geo G k l where
  mu := by
    intro v w hn ha
    have := h.of_not_adj hn ha
    obtain ⟨⟨c, hc⟩, hu⟩ := Fintype.card_eq_one_iff.1 this
    refine ⟨c, hc, fun y hy => ?_⟩
    exact congrArg Subtype.val (hu ⟨y, hy⟩)
  deg := by
    intro a
    have := h.regular a
    rw [← this, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext x; simp
  lam := by
    intro a b hab
    have := h.of_adj a b hab
    rw [← this, ← Set.toFinset_card]
    congr 1; ext x; simp [SimpleGraph.mem_commonNeighbors]

/-- the graph on a set of vertices -/
abbrev sub (G : SimpleGraph V) (p : V → Prop) : SimpleGraph {x // p x} := G.comap Subtype.val

omit [DecidableEq V] in
/-- strongly regular, from counts in the large graph -/
theorem sub_srg {G : SimpleGraph V} [DecidableRel G.Adj] (p : V → Prop) [DecidablePred p]
    {n k l m : ℕ} (hn : (univ.filter p).card = n)
    (hk : ∀ a, p a → (univ.filter fun x => p x ∧ G.Adj a x).card = k)
    (hl : ∀ a b, p a → p b → G.Adj a b →
      (univ.filter fun x => p x ∧ G.Adj a x ∧ G.Adj b x).card = l)
    (hm : ∀ a b, p a → p b → a ≠ b → ¬ G.Adj a b →
      (univ.filter fun x => p x ∧ G.Adj a x ∧ G.Adj b x).card = m) :
    (sub G p).IsSRGWith n k l m := by
  have tr : ∀ (q : V → Prop) [DecidablePred q],
      (univ.filter fun x : {x // p x} => q x).card = (univ.filter fun x => p x ∧ q x).card := by
    intro q _
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1; ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩
  refine ⟨by rw [Fintype.card_subtype, hn], ?_, ?_, ?_⟩
  · intro a
    rw [← hk a a.2, ← tr (fun x => G.Adj a x), ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext x; simp
  · intro a b hab
    rw [← hl a b a.2 b.2 hab, ← tr (fun x => G.Adj a x ∧ G.Adj b x), ← Set.toFinset_card]
    congr 1; ext x; simp [SimpleGraph.mem_commonNeighbors]
  · intro a b hne hab
    rw [← hm a b a.2 b.2 (fun q => hne (Subtype.ext q)) hab,
      ← tr (fun x => G.Adj a x ∧ G.Adj b x), ← Set.toFinset_card]
    congr 1; ext x; simp [SimpleGraph.mem_commonNeighbors]

/-! ### The numbers -/

theorem num_star_even {b l z i : ℤ} (hb : 2 ≤ b) (hl : 2 ≤ l)
    (hz : (1 + l) * (z + 1) = 1 + l + b * (b + 1 + l)) (hi : i + z = 1 + l + b * (b + 1 + l) + 1)
    (h : 0 = (1 + l + b * (b + 1 + l)) - -(b + 1) + -(b + 1) * i + (b + l) * z) : False := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℤ, 0 ≤ q ∧ b = 2 + q := ⟨b - 2, by linarith, by ring⟩
  obtain ⟨p, hp, rfl⟩ : ∃ p : ℤ, 0 ≤ p ∧ l = 2 + p := ⟨l - 2, by linarith, by ring⟩
  have pos : 0 < p^2*q^2 + 4*p^2*q + 4*p^2 + p*q^3 + 9*p*q^2 + 24*p*q + 20*p + q^3 + 6*q^2 + 12*q + 8 := by positivity
  have e : p^2*q^2 + 4*p^2*q + 4*p^2 + p*q^3 + 9*p*q^2 + 24*p*q + 20*p + q^3 + 6*q^2 + 12*q + 8 = 0 := by
    linear_combination (1) * (1 + (2 + p)) * h + (1) * ((2 + q) + 1 + ((2 + q) + (2 + p))) * hz - (1) * ((2 + q) + 1) * (1 + (2 + p)) * hi
  linarith

theorem num_star_odd {b l z i : ℤ} (hb : 1 ≤ b) (hl : 2 ≤ l)
    (hz : (1 + l) * (z + 1) = 1 + l + b * (b + 1 + l)) (hi : i + z = 1 + l + b * (b + 1 + l) + 1)
    (h : 0 = (1 + l + b * (b + 1 + l)) - (b + l) + (b + l) * i + -(b + 1) * z) : False := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℤ, 0 ≤ q ∧ b = 1 + q := ⟨b - 1, by linarith, by ring⟩
  obtain ⟨p, hp, rfl⟩ : ∃ p : ℤ, 0 ≤ p ∧ l = 2 + p := ⟨l - 2, by linarith, by ring⟩
  have pos : 0 < p^3*q + 2*p^3 + 2*p^2*q^2 + 13*p^2*q + 20*p^2 + p*q^3 + 12*p*q^2 + 48*p*q + 64*p + q^3 + 12*q^2 + 48*q + 64 := by positivity
  have e : p^3*q + 2*p^3 + 2*p^2*q^2 + 13*p^2*q + 20*p^2 + p*q^3 + 12*p*q^2 + 48*p*q + 64*p + q^3 + 12*q^2 + 48*q + 64 = 0 := by
    linear_combination (-1) * (1 + (2 + p)) * h - (-1) * (((1 + q) + (2 + p)) + ((1 + q) + 1)) * hz + (-1) * ((1 + q) + (2 + p)) * (1 + (2 + p)) * hi
  linarith

theorem num_reg_even {c l z i : ℤ} (hc : 2 ≤ c) (hl : 2 ≤ l) {b d k f : ℤ}
    (hb : b = c * (c + 1 + l)) (hd : d = 1 + l + b) (hk : k = 1 + l + b * (b + 1 + l))
    (hf : f = 1 + d + d * b) (hi : i + z = f)
    (h : 0 = k - -(b + 1) + -(b + 1) * i + (b + l) * z)
    (h' : 0 = d - -(c + 1) + -(c + 1) * i + (c + l) * z) : False := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℤ, 0 ≤ q ∧ c = 2 + q := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨p, hp, rfl⟩ : ∃ p : ℤ, 0 ≤ p ∧ l = 2 + p := ⟨l - 2, by linarith, by ring⟩
  obtain rfl : z = f - i := by linarith
  have e1 : (k + b + 1 + (b + (2 + p)) * f) * (2 * (2 + q) + (1 + (2 + p)))
      - (d + (2 + q) + 1 + ((2 + q) + (2 + p)) * f) * (2 * b + (1 + (2 + p))) = 0 := by
    linear_combination (-(2 * (2 + q) + (1 + (2 + p)))) * h + (2 * b + (1 + (2 + p))) * h'
  subst hf hk hd hb
  have pos : 0 < p^4*q^3 + 7*p^4*q^2 + 16*p^4*q + 12*p^4 + 3*p^3*q^4 + 35*p^3*q^3 + 147*p^3*q^2 + 264*p^3*q + 172*p^3 + 3*p^2*q^5 + 50*p^2*q^4 + 320*p^2*q^3 + 986*p^2*q^2 + 1464*p^2*q + 840*p^2 + p*q^6 + 23*p*q^5 + 207*p*q^4 + 946*p*q^3 + 2332*p*q^2 + 2952*p*q + 1504*p + q^6 + 18*q^5 + 132*q^4 + 504*q^3 + 1056*q^2 + 1152*q + 512 := by positivity
  have e : p^4*q^3 + 7*p^4*q^2 + 16*p^4*q + 12*p^4 + 3*p^3*q^4 + 35*p^3*q^3 + 147*p^3*q^2 + 264*p^3*q + 172*p^3 + 3*p^2*q^5 + 50*p^2*q^4 + 320*p^2*q^3 + 986*p^2*q^2 + 1464*p^2*q + 840*p^2 + p*q^6 + 23*p*q^5 + 207*p*q^4 + 946*p*q^3 + 2332*p*q^2 + 2952*p*q + 1504*p + q^6 + 18*q^5 + 132*q^4 + 504*q^3 + 1056*q^2 + 1152*q + 512 = 0 := by linear_combination (-1) * e1
  linarith

theorem num_reg_odd {c l z i : ℤ} (hc : 1 ≤ c) (hl : 2 ≤ l) {b d k f : ℤ}
    (hb : b = c * (c + 1 + l)) (hd : d = 1 + l + b) (hk : k = 1 + l + b * (b + 1 + l))
    (hf : f = 1 + d + d * b) (hi : i + z = f)
    (h : 0 = k - -(b + 1) + -(b + 1) * i + (b + l) * z)
    (h' : 0 = d - (c + l) + (c + l) * i + -(c + 1) * z) : False := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : ℤ, 0 ≤ q ∧ c = 1 + q := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨p, hp, rfl⟩ : ∃ p : ℤ, 0 ≤ p ∧ l = 2 + p := ⟨l - 2, by linarith, by ring⟩
  obtain rfl : z = f - i := by linarith
  have e1 : (k + b + 1 + (b + (2 + p)) * f) * (2 * (1 + q) + (1 + (2 + p)))
      - (((1 + q) + 1) * f - (d - ((1 + q) + (2 + p)))) * (2 * b + (1 + (2 + p))) = 0 := by
    linear_combination (-(2 * (1 + q) + (1 + (2 + p)))) * h - (2 * b + (1 + (2 + p))) * h'
  subst hf hk hd hb
  have pos : 0 < p^4*q^3 + 5*p^4*q^2 + 8*p^4*q + 4*p^4 + 3*p^3*q^4 + 27*p^3*q^3 + 87*p^3*q^2 + 118*p^3*q + 56*p^3 + 3*p^2*q^5 + 40*p^2*q^4 + 208*p^2*q^3 + 524*p^2*q^2 + 632*p^2*q + 288*p^2 + p*q^6 + 19*p*q^5 + 147*p*q^4 + 590*p*q^3 + 1288*p*q^2 + 1440*p*q + 640*p + q^6 + 18*q^5 + 132*q^4 + 504*q^3 + 1056*q^2 + 1152*q + 512 := by positivity
  have e : p^4*q^3 + 5*p^4*q^2 + 8*p^4*q + 4*p^4 + 3*p^3*q^4 + 27*p^3*q^3 + 87*p^3*q^2 + 118*p^3*q + 56*p^3 + 3*p^2*q^5 + 40*p^2*q^4 + 208*p^2*q^3 + 524*p^2*q^2 + 632*p^2*q + 288*p^2 + p*q^6 + 19*p*q^5 + 147*p*q^4 + 590*p*q^3 + 1288*p*q^2 + 1440*p*q + 640*p + q^6 + 18*q^5 + 132*q^4 + 504*q^3 + 1056*q^2 + 1152*q + 512 = 0 := by linear_combination (1) * e1
  linarith

/-- `b (b + 1 + l)` determines `b` -/
theorem root_inj {b c l : ℕ} (h : b * (b + 1 + l) = c * (c + 1 + l)) : b = c := by
  rcases lt_trichotomy b c with q | q | q
  · exact absurd h (by nlinarith)
  · exact q
  · exact absurd h (by nlinarith)

/-! ### The theorem -/

theorem nums_of {k l b : ℕ} (h2 : 2 ≤ l) (hl : Even l) (hsq : ¬ IsSquare (k - l - 1))
    (hb : k = 1 + l + b * (b + 1 + l)) : Nums k l where
  two := h2
  ev := hl
  sq := fun g hg => hsq ⟨g, by omega⟩
  mix := by
    intro g hg
    have e : g * (g + l) = b * (b + 1 + l) := by omega
    have hb0 : b ≠ 0 := by rintro rfl; exact hsq ⟨0, by omega⟩
    rcases Nat.lt_or_ge b g with q | q
    · have := Nat.mul_le_mul (show b + 1 ≤ g from q) (show b + 1 + l ≤ g + l by omega)
      have : 0 < b + 1 + l := by omega
      nlinarith
    · have := Nat.mul_le_mul q (show g + l ≤ b + l by omega)
      have : 0 < b := Nat.pos_of_ne_zero hb0
      nlinarith

theorem star_case {G : SimpleGraph V} [DecidableRel G.Adj] {n k l b : ℕ}
    (h : G.IsSRGWith n k l 1) (hl : Even l) (h2 : 2 ≤ l) (hb0 : 1 ≤ b)
    (hb : k = 1 + l + b * (b + 1 + l)) (hn : 0 < n) (φ : G ≃g G) (hφ : ∀ v, φ (φ v) = v)
    (hadj : ∀ v, ¬ G.Adj v (φ v)) {w : V} (hw : ∀ x, φ x = x ↔ x = w ∨ G.Adj w x) : False := by
  have g := geo_of_isSRG h
  have hTe : Even (b * (b + 1 + l)) := by
    rw [show b * (b + 1 + l) = b * (b + 1) + b * l by ring]
    exact (Nat.even_mul_succ_self b).add (hl.mul_left b)
  have hkodd : Odd k := by
    rw [hb, add_assoc]; exact odd_one.add_even (hl.add hTe)
  have hlZ : Even (l : ℤ) := by exact_mod_cast hl
  have hkZ : (k : ℤ) = 1 + l + b * (b + 1 + l) := by exact_mod_cast hb
  -- the neighbourhood of `w`
  have hH : (sub G (fun x => G.Adj w x)).IsSRGWith k l (l - 1) 0 := by
    refine sub_srg _ (g.deg w) (fun a ha => g.lam w a ha) ?_ ?_
    · intro x y hx hy hxy
      have e : (univ.filter fun z => G.Adj w z ∧ G.Adj x z ∧ G.Adj y z) =
          (univ.filter fun z => G.Adj x z ∧ G.Adj y z).erase w := by
        ext z
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · rintro ⟨z1, z2⟩; exact ⟨z1.ne', z2⟩
        · rintro ⟨z1, z2, z3⟩
          exact ⟨g.mu.clique hxy hx.symm hy.symm z2 z3 (Ne.symm z1), z2, z3⟩
      rw [e, Finset.card_erase_of_mem (by simp [hx.symm, hy.symm]), g.lam x y hxy]
    · intro x y hx hy hne hxy
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro z - ⟨z1, z2, z3⟩
      exact z1.ne (g.mu.uq hne hxy hx.symm hy.symm z2 z3)
  obtain ⟨i', j', c1, c2, c3⟩ := self_count hH (-1) l (by decide) hlZ
    (by push_cast [show 1 ≤ l by omega]; ring) (by ring) (by omega)
  rw [ite_eq_right (Nat.not_odd_iff_even.2 hl)] at c3
  -- the fixed points
  have hfix : ∀ x, x ∈ fixed φ ↔ x = w ∨ G.Adj w x := fun x => by
    rw [← hw]; unfold fixed; simp
  let E : Unit ⊕ {x // G.Adj w x} → fixed φ := Sum.elim (fun _ => ⟨w, (hfix w).2 (Or.inl rfl)⟩)
    (fun x => ⟨x, (hfix x).2 (Or.inr x.2)⟩)
  have hE : Function.Bijective E := by
    constructor
    · rintro (x | x) (y | y) hxy
      · rfl
      · exact absurd (congrArg Subtype.val hxy) (fun q => y.2.ne q)
      · exact absurd (congrArg Subtype.val hxy) (fun q => x.2.ne q.symm)
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : fixed φ => (z : V)) hxy))
    · rintro ⟨x, hx⟩
      rcases (hfix x).1 hx with rfl | q
      · exact ⟨Sum.inl (), rfl⟩
      · exact ⟨Sum.inr ⟨x, q⟩, rfl⟩
  let E' := Equiv.ofBijective E hE
  have hcard : Fintype.card (fixed φ) = k + 1 := by
    rw [← Fintype.card_congr E', Fintype.card_sum, Fintype.card_unit, hH.card, add_comm]
  let B : Matrix {x // G.Adj w x} {x // G.Adj w x} (ZMod 2) :=
    Matrix.map (fun x y => ad (sub G fun x => G.Adj w x) x y) (Int.castRingHom (ZMod 2))
  have hmat : Matrix.reindex E'.symm E'.symm
      ((fixPart φ fun x y => ad G x y).map (Int.castRingHom (ZMod 2))) =
      Matrix.fromBlocks (0 : Matrix Unit Unit (ZMod 2)) (Matrix.of fun _ _ => 1)
        (Matrix.of fun _ _ => 1) B := by
    ext (x | x) (y | y)
    · change (Int.castRingHom (ZMod 2)) (ad G w w) = 0
      rw [ad_self, map_zero]
    · change (Int.castRingHom (ZMod 2)) (ad G w y) = 1
      simp [ad, y.2]
    · change (Int.castRingHom (ZMod 2)) (ad G x w) = 1
      simp [ad, x.2.symm]
    · rfl
  have lz : ((l : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hl.two_dvd
  have kz : ((k : ℕ) : ZMod 2) = 1 := (ZMod.natCast_eq_one_iff_odd).2 hkodd
  have hbor := border B 0 (fun x => by
    change ∑ y, (Int.castRingHom (ZMod 2)) (ad (sub G fun x => G.Adj w x) x y) = 0
    rw [← map_sum, srg_row hH]; simpa using lz)
  have cp : ∀ i z : ℕ, ((fixPart φ fun x y => ad G x y).map (Int.castRingHom (ZMod 2))).charpoly
      = (X + 1) ^ i * X ^ z → z + 1 = j' := by
    intro i z hz
    rw [← Matrix.charpoly_reindex E'.symm, hmat] at hz
    rw [hz, hH.card, kz, show B.charpoly = (X + 1) ^ i' * X ^ j' from c2] at hbor
    have sq : (X * (X - C 0) - C 1 : (ZMod 2)[X]) = (X + 1) ^ 2 := by
      have : (2 : (ZMod 2)[X]) = 0 := by exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2
      simp only [map_zero, map_one]; linear_combination (-X - 1) * this
    rw [sq, map_zero, sub_zero] at hbor
    refine exp_eq (a := i) (b := z + 1) (c := i' + 2) (d := j') ?_
    linear_combination hbor
  have hzero : ∑ v, ad G v (φ v) = 0 := Finset.sum_eq_zero fun v _ => by simp [ad, hadj v]
  have hj : (1 + (l : ℤ)) * j' = 1 + l + b * (b + 1 + l) := by
    have : (i' : ℤ) + j' = k := by exact_mod_cast c1
    rw [← hkZ]; linear_combination this - c3
  rcases Nat.even_or_odd b with he | ho
  · have heZ : Even (b : ℤ) := by exact_mod_cast he
    obtain ⟨i, d1, -, d3, d4⟩ := fixed_count G h (-((b : ℤ) + 1)) (b + l) (heZ.add_one.neg)
      (heZ.add hlZ) (by push_cast; ring) (by push_cast; rw [hkZ]; ring) hn φ hφ
    have hz := cp _ _ d3
    rw [hzero, ite_eq_left hkodd, hkZ] at d4
    have b2 : 2 ≤ b := by obtain ⟨c, rfl⟩ := he; omega
    refine num_star_even (b := b) (l := l) (i := i) (z := (Fintype.card (fixed φ) : ℤ) - i)
      (by exact_mod_cast b2) (by exact_mod_cast h2) ?_ ?_ d4
    · rw [← hj]; congr 1; rw [← hz]; push_cast [d1]; ring
    · rw [hcard]; push_cast; rw [hkZ]; ring
  · have hoZ : Odd (b : ℤ) := by exact_mod_cast ho
    obtain ⟨i, d1, -, d3, d4⟩ := fixed_count G h (b + l) (-((b : ℤ) + 1)) (hoZ.add_even hlZ)
      (hoZ.add_one.neg) (by push_cast; ring) (by push_cast; rw [hkZ]; ring) hn φ hφ
    have hz := cp _ _ d3
    rw [hzero, ite_eq_left hkodd, hkZ] at d4
    refine num_star_odd (b := b) (l := l) (i := i) (z := (Fintype.card (fixed φ) : ℤ) - i)
      (by exact_mod_cast hb0) (by exact_mod_cast h2) ?_ ?_ d4
    · rw [← hj]; congr 1; rw [← hz]; push_cast [d1]; ring
    · rw [hcard]; push_cast; rw [hkZ]; ring

theorem regular_case {G : SimpleGraph V} [DecidableRel G.Adj] {n k l b : ℕ}
    (h : G.IsSRGWith n k l 1) (hl : Even l) (h2 : 2 ≤ l) (hb0 : 1 ≤ b) (N : Nums k l)
    (hb : k = 1 + l + b * (b + 1 + l)) (hn : 0 < n) (φ : G ≃g G) (hφ : ∀ v, φ (φ v) = v)
    (hadj : ∀ v, ¬ G.Adj v (φ v)) {d : ℕ} (hd : ∀ p, φ p = p → dF G φ p = d) (hsd : (1 + l) ∣ d)
    (hf : (Fix φ).card + l * d = 1 + d * d)
    (hm : (Fix φ).card * (k - d) + (Fix φ).card = n) (hdk : d ≤ k) (hlt : (Fix φ).card < n) :
    False := by
  have g := geo_of_isSRG h
  have t : Sym G φ := ⟨hφ, fun _ _ e => φ.map_adj_iff.2 e⟩
  have hnZ := order_eq h hn
  have hkZ : (k : ℤ) = 1 + l + b * (b + 1 + l) := by exact_mod_cast hb
  have hTpos : 0 < b * (b + 1 + l) := by positivity
  have hd0 : d ≠ 0 := by
    rintro rfl
    have f1 : (Fix φ).card = 1 := by omega
    rw [f1, Nat.sub_zero] at hm
    have : (n : ℤ) = k + 1 := by rw [← hm]; push_cast; ring
    have h3 : (k : ℤ) * (k - l - 1) = 0 := by linarith
    have h4 : (0 : ℤ) < b * (b + 1 + l) := by exact_mod_cast hTpos
    rcases mul_eq_zero.1 h3 with q | q <;> linarith
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hsd)
  have hcZ : (d : ℤ) = 1 + l + c := by exact_mod_cast hc
  have hfZ : ((Fix φ).card : ℤ) = 1 + d + d * c := by
    have : ((Fix φ).card : ℤ) + l * d = 1 + d * d := by exact_mod_cast hf
    linear_combination this + (d : ℤ) * hcZ
  have hmZ : ((Fix φ).card : ℤ) * (k - d) + (Fix φ).card = n := by
    rw [← hm]; push_cast [hdk]; ring
  have hfac : ((b : ℤ) * (b + 1 + l) - c) * (b * (b + 1 + l) - c * (c + 1 + l)) = 0 := by
    rw [hnZ, hfZ, hcZ, hkZ] at hmZ
    linear_combination -hmZ
  have hbc : b = c * 1 := by
    rcases mul_eq_zero.1 hfac with q | q
    · exfalso
      have : k = d := by
        have : (k : ℤ) = d := by linarith
        exact_mod_cast this
      rw [this, Nat.sub_self] at hm; omega
    · rw [mul_one]; apply root_inj (l := l)
      have : (b : ℤ) * (b + 1 + l) = c * (c + 1 + l) := by linarith
      exact_mod_cast this
  rw [mul_one] at hbc
  subst hbc
  -- the graph on the fixed points is strongly regular
  have mem : ∀ x, x ∈ fixed φ ↔ φ x = x := fun x => by unfold fixed; simp
  have hH : (sub G (fun x => x ∈ fixed φ)).IsSRGWith (Fix φ).card d l 1 := by
    have tr : ∀ (q : V → Prop) [DecidablePred q], (univ.filter fun x => x ∈ fixed φ ∧ q x)
        = (Fix φ).filter q := by
      intro q _; ext x; simp [mem, mem_Fix]
    convert sub_srg (G := G) (k := d) (l := l) (m := 1) (n := (Fix φ).card) (fun x => x ∈ fixed φ) ?_ ?_ ?_ ?_
    · congr 1; ext x; simp [mem, mem_Fix]
    · intro a ha; rw [tr]; exact hd a ((mem a).1 ha)
    · intro x y hx hy hxy
      rw [← g.lam x y hxy]; congr 1; ext z
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro ⟨z1, z2⟩
      exact gline_full g t N hxy ((mem x).1 hx) ((mem y).1 hy) z1 z2
    · intro x y hx hy hne hxy
      have s := cn_spec g.mu hne hxy
      rw [Finset.card_eq_one]
      refine ⟨cn G x y, ?_⟩
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨-, z1, z2⟩; exact (cn_eq g.mu hne hxy z1 z2).symm
      · rintro rfl
        exact ⟨gcn_fix g t hne hxy ((mem x).1 hx) ((mem y).1 hy), s⟩
  have hfpos : 0 < (Fix φ).card := by
    have : (0 : ℤ) < (Fix φ).card := by rw [hfZ]; positivity
    exact_mod_cast this
  obtain ⟨a, ha⟩ := int_eigen hH h2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hsd) hfpos
  have hba : b = a * (a + 1 + l) := by omega
  have ha0 : 1 ≤ a := by
    by_contra q
    have : a = 0 := by omega
    subst this; omega
  have hbe : Even b := by
    rw [hba, show a * (a + 1 + l) = a * (a + 1) + a * l by ring]
    exact (Nat.even_mul_succ_self a).add (hl.mul_left a)
  have hkodd : Odd k := by
    rw [hb, add_assoc]; exact odd_one.add_even (hl.add (hbe.mul_right _))
  have hdodd : Odd d := by rw [hc, add_assoc]; exact odd_one.add_even (hl.add hbe)
  have hlZ : Even (l : ℤ) := by exact_mod_cast hl
  have hbZ : Even (b : ℤ) := by exact_mod_cast hbe
  have hbaZ : (b : ℤ) = a * (a + 1 + l) := by exact_mod_cast hba
  have hzero : ∑ v, ad G v (φ v) = 0 := Finset.sum_eq_zero fun v _ => by simp [ad, hadj v]
  obtain ⟨i, d1, -, d3, d4⟩ := fixed_count G h (-((b : ℤ) + 1)) (b + l) (hbZ.add_one.neg)
    (hbZ.add hlZ) (by push_cast; ring) (by push_cast; rw [hkZ]; ring) hn φ hφ
  rw [hzero, ite_eq_left hkodd] at d4
  have hcf : Fintype.card (fixed φ) = (Fix φ).card := by
    rw [Fintype.card_coe]; congr 1
  rw [hcf] at d1 d3 d4
  have same : (fixPart φ fun x y => ad G x y).map (Int.castRingHom (ZMod 2)) =
      Matrix.map (fun x y => ad (sub G fun x => x ∈ fixed φ) x y) (Int.castRingHom (ZMod 2)) := rfl
  have fin : ∀ i' j' : ℕ, i' + j' = (Fix φ).card →
      (Matrix.map (fun x y => ad (sub G fun x => x ∈ fixed φ) x y) (Int.castRingHom (ZMod 2))
        : Matrix _ _ (ZMod 2)).charpoly = (X + 1) ^ i' * X ^ j' → i' = i := by
    intro i' j' h1 h3
    have := exp_eq (d3.symm.trans ((congrArg Matrix.charpoly same).trans h3))
    omega
  rcases Nat.even_or_odd a with he | ho
  · have heZ : Even (a : ℤ) := by exact_mod_cast he
    obtain ⟨i', j', c1, c2, c3⟩ := self_count hH (-((a : ℤ) + 1)) (a + l) (heZ.add_one.neg)
      (heZ.add hlZ) (by push_cast; ring) (by push_cast; rw [hcZ, hbaZ]; ring) hfpos
    have hi := fin i' j' c1 c2
    subst hi
    rw [ite_eq_left hdodd] at c3
    have c1Z : (i' : ℤ) + j' = (Fix φ).card := by exact_mod_cast c1
    have a2 : 2 ≤ a := by obtain ⟨e, rfl⟩ := he; omega
    refine num_reg_even (c := a) (l := l) (by exact_mod_cast a2) (by exact_mod_cast h2)
      hbaZ hcZ hkZ hfZ c1Z ?_ c3
    rw [d4, ← c1Z]; ring
  · have hoZ : Odd (a : ℤ) := by exact_mod_cast ho
    obtain ⟨i', j', c1, c2, c3⟩ := self_count hH (a + l) (-((a : ℤ) + 1)) (hoZ.add_even hlZ)
      (hoZ.add_one.neg) (by push_cast; ring) (by push_cast; rw [hcZ, hbaZ]; ring) hfpos
    have hi := fin i' j' c1 c2
    subst hi
    rw [ite_eq_left hdodd] at c3
    have c1Z : (i' : ℤ) + j' = (Fix φ).card := by exact_mod_cast c1
    refine num_reg_odd (c := a) (l := l) (by exact_mod_cast ha0) (by exact_mod_cast h2)
      hbaZ hcZ hkZ hfZ c1Z ?_ c3
    rw [d4, ← c1Z]; ring

/-- **Theorem.** Let `G` be strongly regular with parameters `(n, k, l, 1)`, with `l ≥ 2` even. If
`k - l - 1` is not a square, then `G` has no automorphism of order two. -/
theorem no_order_two {G : SimpleGraph V} [DecidableRel G.Adj] {n k l : ℕ}
    (h : G.IsSRGWith n k l 1) (hl : Even l) (h2 : 2 ≤ l) (hsq : ¬ IsSquare (k - l - 1))
    (φ : G ≃g G) (hφ : ∀ v, φ (φ v) = v) : ∀ v, φ v = v := by
  by_contra hnt
  push Not at hnt
  obtain ⟨v, hv⟩ := id hnt
  have hn : 0 < n := by rw [← h.card]; exact Fintype.card_pos_iff.2 ⟨v⟩
  have hk : 1 + l ≤ k := by
    by_contra q; exact hsq ⟨0, by omega⟩
  obtain ⟨b, hb⟩ := int_eigen h h2 hk hn
  have hb0 : 1 ≤ b := by
    by_contra q
    have : b = 0 := by omega
    subst this; exact hsq ⟨0, by omega⟩
  have N := nums_of h2 hl hsq hb
  have g := geo_of_isSRG h
  have t : Sym G φ := ⟨hφ, fun _ _ e => φ.map_adj_iff.2 e⟩
  have hna := Gen.not_adj g t N
  have hcard : Fintype.card V = 1 + k + k * (k - l - 1) := by
    rw [h.card]; zify [show l ≤ k by omega, show 1 ≤ k - l by omega]; exact order_eq h hn
  rcases Gen.shape g t N hcard hnt with ⟨w, -, hw⟩ | ⟨d, q1, q2, q3, q4, q5, q6, -⟩
  · exact star_case h hl h2 hb0 hb hn φ hφ hna hw
  · rw [h.card] at q4 q6
    exact regular_case h hl h2 hb0 N hb hn φ hφ hna q1 q2 q3 q4 q5 q6

/-- its automorphism group has odd order -/
theorem aut_odd {G : SimpleGraph V} [DecidableRel G.Adj] {n k l : ℕ}
    (h : G.IsSRGWith n k l 1) (hl : Even l) (h2 : 2 ≤ l) (hsq : ¬ IsSquare (k - l - 1)) :
    Odd (Nat.card (G ≃g G)) := by
  have : Finite (G ≃g G) := Finite.of_injective (fun φ => (φ : V → V)) DFunLike.coe_injective
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro hd
  obtain ⟨φ, hφ⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have h2' : φ * φ = 1 := by rw [← sq, ← hφ]; exact pow_orderOf_eq_one φ
  have h1 : φ = 1 := by
    ext v; exact no_order_two h hl h2 hsq φ (fun v => by
      have := congrArg (fun ψ : G ≃g G => ψ v) h2'; exact this) v
  rw [h1, orderOf_one] at hφ
  omega

/-- and it is not vertex-transitive: the number of vertices is even -/
theorem not_transitive {G : SimpleGraph V} [DecidableRel G.Adj] {n k l : ℕ}
    (h : G.IsSRGWith n k l 1) (hl : Even l) (h2 : 2 ≤ l) (hsq : ¬ IsSquare (k - l - 1))
    (hn : 0 < n) : Even n ∧ ¬ ∀ v w : V, ∃ φ : G ≃g G, φ v = w := by
  have hk : 1 + l ≤ k := by
    by_contra q; exact hsq ⟨0, by omega⟩
  obtain ⟨b, hb⟩ := int_eigen h h2 hk hn
  have hTe : Even (b * (b + 1 + l)) := by
    rw [show b * (b + 1 + l) = b * (b + 1) + b * l by ring]
    exact (Nat.even_mul_succ_self b).add (hl.mul_left b)
  have hkodd : Odd k := by rw [hb, add_assoc]; exact odd_one.add_even (hl.add hTe)
  have hcard : n = 1 + k + k * (b * (b + 1 + l)) := by
    have := order_eq h hn
    have hkZ : (k : ℤ) = 1 + l + b * (b + 1 + l) := by exact_mod_cast hb
    have e : (k : ℤ) - l - 1 = b * (b + 1 + l) := by linarith
    rw [e] at this; exact_mod_cast this
  have hne : Even n := by rw [hcard]; exact (odd_one.add_odd hkodd).add (hTe.mul_left k)
  refine ⟨hne, fun ht => ?_⟩
  have : Finite (G ≃g G) := Finite.of_injective (fun φ => (φ : V → V)) DFunLike.coe_injective
  have : Nonempty V := Fintype.card_pos_iff.1 (by rw [h.card]; exact hn)
  let v : V := Classical.arbitrary V
  let _ : MulAction (G ≃g G) V :=
    { smul := fun φ x => φ x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have horb : MulAction.orbit (G ≃g G) v = Set.univ :=
    Set.eq_univ_of_forall fun w => (ht v w)
  have h1 := Subgroup.index_dvd_card (MulAction.stabilizer (G ≃g G) v)
  rw [MulAction.index_stabilizer, horb, Set.ncard_univ, Nat.card_eq_fintype_card, h.card] at h1
  have h3 := aut_odd h hl h2 hsq
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd] at h3
  exact h3 (hne.two_dvd.trans h1)

end MuOneGraph
