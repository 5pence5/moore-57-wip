import DistanceRegular.Involution
/-! # Strongly regular graphs with `ℓ + μ` odd have no fixed-point-free automorphism of order two -/
set_option linter.unusedSectionVars false
namespace DistanceRegular
open Matrix Polynomial

section two_roots
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem two_roots (N : Matrix n n ℂ) (r s : ℂ) (h : N * N + (r * s) • 1 = (r + s) • N) :
    ∃ u v : ℕ, u + v = Fintype.card n ∧ u * r + v * s = N.trace ∧
      N.charpoly = (X - C r) ^ u * (X - C s) ^ v := by
  classical
  have hr : ∀ t ∈ N.charpoly.roots, t = r ∨ t = s := by
    intro t ht
    have h1 : N.charpoly.eval t = 0 := isRoot_of_mem_roots ht
    rw [Matrix.eval_charpoly] at h1
    obtain ⟨x, hx, h2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    replace h2 : N *ᵥ x = t • x := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at h2
      rw [← h2]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    have h3 := congrArg (· *ᵥ x) h
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.one_mulVec] at h3
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have h4 := congrFun h3 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h4
    have h5 : ((t - r) * (t - s)) * x i = 0 := by linear_combination h4
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right hi) with h | h
    · exact .inl (sub_eq_zero.1 h)
    · exact .inr (sub_eq_zero.1 h)
  let R := N.charpoly.roots
  let a := R.filter (· = r)
  let b := R.filter (¬ · = r)
  have hs : a + b = R := Multiset.filter_add_not _ _
  have ha : a = Multiset.replicate a.card r :=
    Multiset.eq_replicate_card.2 fun x hx => (Multiset.mem_filter.1 hx).2
  have hb : b = Multiset.replicate b.card s :=
    Multiset.eq_replicate_card.2 fun x hx =>
      (hr x (Multiset.mem_filter.1 hx).1).resolve_left (Multiset.mem_filter.1 hx).2
  have hsp := IsAlgClosed.splits N.charpoly
  refine ⟨a.card, b.card, ?_, ?_, ?_⟩
  · rw [← Multiset.card_add, hs, ← N.charpoly_natDegree_eq_dim]
    exact (splits_iff_card_roots.1 hsp)
  · have := N.trace_eq_sum_roots_charpoly
    change _ = R.sum at this
    rw [this, ← hs, Multiset.sum_add]
    conv_rhs => rw [ha, hb]
    simp
  · have := hsp.eq_prod_roots_of_monic N.charpoly_monic
    rw [this]
    change (Multiset.map _ R).prod = _
    rw [← hs, Multiset.map_add, Multiset.prod_add]
    conv_lhs => rw [ha, hb]
    simp

theorem map_eqn (M : Matrix n n ℤ) (p q : ℤ) (h : M * M + p • 1 = q • M) :
    M.map (Int.castRingHom ℂ) * M.map (Int.castRingHom ℂ) + (p : ℂ) • 1 =
      (q : ℂ) • M.map (Int.castRingHom ℂ) := by
  ext i j
  have := congrArg (Int.cast : ℤ → ℂ) (congrFun (congrFun h i) j)
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.one_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_sum] at this ⊢
  simp only [eq_intCast]
  rw [← this]
  split_ifs <;> simp

theorem two_roots_int (M : Matrix n n ℤ) (r s : ℤ) (h : M * M + (r * s) • 1 = (r + s) • M) :
    ∃ u v : ℕ, u + v = Fintype.card n ∧ u * r + v * s = M.trace ∧
      M.charpoly = (X - C r) ^ u * (X - C s) ^ v := by
  have h' := map_eqn M _ _ h
  push_cast at h'
  obtain ⟨u, v, h1, h2, h3⟩ := two_roots _ _ _ h'
  refine ⟨u, v, h1, ?_, ?_⟩
  · have ht : (M.map (Int.castRingHom ℂ)).trace = (M.trace : ℂ) := by simp [Matrix.trace]
    rw [ht] at h2; exact_mod_cast h2
  · apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [← Matrix.charpoly_map, h3]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]
    rfl
end two_roots

variable {V : Type*} [Fintype V] [DecidableEq V] {α : V → V}

/-- the action of an invariant matrix on the vectors negated by the involution -/
def minus (α : V → V) (M : Matrix V V ℤ) : Matrix (Half α) (Half α) ℤ :=
  fun x y => M x y - M x (α y)

theorem sum_half (h2 : ∀ v, α (α v) = v) (h0 : ∀ v, α v ≠ v) (g : V → ℤ) :
    ∑ v, g v = ∑ x : Half α, (g x + g (α x)) := by
  have hF : IsEmpty (fixed α) := ⟨fun x => h0 x (Finset.mem_filter.1 x.2).2⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (parts_bij h2)), Fintype.sum_sum_type,
    Fintype.sum_sum_type, Finset.sum_add_distrib, Finset.univ_eq_empty (α := fixed α)]
  simp [parts]

theorem minus_mul (h2 : ∀ v, α (α v) = v) (h0 : ∀ v, α v ≠ v) (M N : Matrix V V ℤ)
    (hN : ∀ x y, N (α x) (α y) = N x y) : minus α M * minus α N = minus α (M * N) := by
  have hN1 : ∀ x y, N (α x) y = N x (α y) := fun x y => by rw [← hN, h2]
  ext x y
  simp only [minus, Matrix.mul_apply]
  rw [sum_half h2 h0, sum_half h2 h0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hN, hN1 z y]; ring

theorem minus_one (h2 : ∀ v, α (α v) = v) : minus α 1 = 1 := by
  ext x y
  have hxy : (x : V) ≠ α y := by
    intro h; have hx := x.2; have hy := y.2
    rw [h, h2] at hx; exact lt_asymm hx hy
  simp [minus, Matrix.one_apply, hxy, Subtype.val_inj]

/-- Modulo 2 the characteristic polynomial of an invariant symmetric matrix is a square. -/
theorem charpoly_minus (h2 : ∀ v, α (α v) = v) (h0 : ∀ v, α v ≠ v) (M : Matrix V V ℤ)
    (hM : ∀ x y, M (α x) (α y) = M x y) :
    M.charpoly.map (Int.castRingHom (ZMod 2)) =
      ((minus α M).charpoly.map (Int.castRingHom (ZMod 2))) ^ 2 := by
  have hF : IsEmpty (fixed α) := ⟨fun x => h0 x (Finset.mem_filter.1 x.2).2⟩
  have hM1 : ∀ x y, M (α x) y = M x (α y) := fun x y => by rw [← hM, h2]
  let e := Equiv.ofBijective _ (parts_bij h2)
  let K : Matrix (Half α) (Half α) ℤ := fun x y => M x y
  let L : Matrix (Half α) (Half α) ℤ := fun x y => M x (α y)
  have hb : M.submatrix e e =
      fromBlocks (fromBlocks (0 : Matrix (fixed α) (fixed α) ℤ) 0 0 K) (fromRows 0 L)
        (fromCols 0 L) K := by
    ext ((x | x) | x) ((y | y) | y)
    all_goals first | exact hF.elim x | exact hF.elim y | rfl | exact hM1 _ _ | exact hM _ _
  have := charpoly_mod_two (0 : Matrix (fixed α) (fixed α) ℤ) 0 0 K L
  rw [← hb, show M.submatrix e e = Matrix.reindex e.symm e.symm M from rfl,
    Matrix.charpoly_reindex, Matrix.charpoly_isEmpty (n := fixed α), one_mul] at this
  exact this

/-- Comparing exponents modulo 2. -/
theorem exponents {a b c d : ℕ} (h : ((X + 1) ^ a * X ^ b : (ZMod 2)[X]) =
    ((X + 1) ^ c * X ^ d) ^ 2) : b = 2 * d := by
  have e : ((X + 1) ^ c * X ^ d : (ZMod 2)[X]) ^ 2 = (X + 1) ^ (2 * c) * X ^ (2 * d) := by ring
  rw [e] at h
  exact le_antisymm (X_pow_dvd (b := 2 * c) (h ▸ Dvd.intro_left _ rfl))
    (X_pow_dvd (b := a) (h ▸ Dvd.intro_left _ rfl))

/-- the number of common neighbours, as a matrix identity -/
theorem srg_sq {G : SimpleGraph V} [DecidableRel G.Adj] {n k l m : ℕ} (h : G.IsSRGWith n k l m)
    (x y : V) : ∑ z, ad G x z * ad G z y =
      (if x = y then (k : ℤ) - m else 0) + ((l : ℤ) - m) * ad G x y + m := by
  have h1 := congrFun (congrFun (h.matrix_eq (α := ℤ)) x) y
  rw [pow_two, Matrix.mul_apply] at h1
  simp only [SimpleGraph.adjMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    SimpleGraph.compl_adj] at h1
  change ∑ z, ad G x z * ad G z y = _ at h1
  rw [h1]
  by_cases e : x = y
  · subst e; simp [ad]
  · by_cases a : G.Adj x y <;> simp [ad, e, a]

theorem srg_row {G : SimpleGraph V} [DecidableRel G.Adj] {n k l m : ℕ} (h : G.IsSRGWith n k l m)
    (x : V) : ∑ z, ad G x z = k := by
  have := h.regular x
  rw [← this, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp [ad]

set_option maxHeartbeats 2000000 in
/-- **A strongly regular graph with `ℓ + μ` odd has no fixed-point-free automorphism of order two**,
unless it is complete, or complete multipartite (`μ = k`), or a union of complete graphs (`μ = 0`). -/
theorem no_free_involution (G : SimpleGraph V) [DecidableRel G.Adj] {n k l m : ℕ}
    (h : G.IsSRGWith n k l m) (hodd : Odd (l + m)) (hm : 0 < m) (hmk : m < k) (hn : k + 1 < n)
    (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v) (h0 : ∀ v, σ v ≠ v) : False := by
  have hV : 0 < Fintype.card V := by rw [h.card]; omega
  obtain ⟨v0⟩ := Fintype.card_pos_iff.1 hV
  have hinv : ∀ x y, ad G (σ x) (σ y) = ad G x y := fun x y => by
    unfold ad; exact if_congr σ.map_rel_iff rfl rfl
  have row := srg_row h
  have col : ∀ y, ∑ z, ad G z y = k := fun y => by
    rw [← row y]; exact Finset.sum_congr rfl fun z _ => ad_comm z y
  let A : Matrix V V ℤ := fun x y => ad G x y
  let q := Fintype.card (Half σ)
  have hq : (n : ℤ) = 2 * q := by
    have := sum_half h2 h0 (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_univ, h.card, nsmul_eq_mul, mul_one] at this
    rw [this]; change (q : ℤ) * (1 + 1) = _; ring
  -- the parameter equation
  have hpar : (n : ℤ) * m = k * k - k * (l - m) + m - k := by
    have h1 : ∑ y, ∑ z, ad G v0 z * ad G z y = k * k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, row, ← Finset.sum_mul, row]
    simp_rw [srg_sq h, Finset.sum_add_distrib, ← Finset.mul_sum, row] at h1
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      h.card, nsmul_eq_mul] at h1
    linarith
  -- each vertex and its image have an even number of common neighbours
  obtain ⟨e, he, hpair⟩ : ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ ∀ v, ad G v (σ v) = e := by
    refine ⟨(m : ℤ) % 2, by omega, fun v => ?_⟩
    have h1 := srg_sq h v (σ v)
    rw [sum_half h2 h0, ite_eq_right (h0 v).symm] at h1
    have h3 : ∀ z : Half σ, ad G v z * ad G z (σ v) + ad G v (σ z) * ad G (σ z) (σ v) =
        2 * (ad G v z * ad G z (σ v)) := fun z => by
      have e1 : ad G v (σ z) = ad G z (σ v) := by rw [← hinv, h2, ad_comm]
      rw [hinv, e1, ad_comm (z : V) v]; ring
    simp_rw [h3, ← Finset.mul_sum] at h1
    have h01 : ad G v (σ v) = 0 ∨ ad G v (σ v) = 1 := by unfold ad; split_ifs <;> simp
    obtain ⟨j, hj⟩ := hodd
    rcases h01 with e | e <;> rw [e] at h1 ⊢ <;> omega
  -- the part negated by the involution
  let N := minus σ A
  have hJ : ∀ c : ℤ, minus σ (fun _ _ => c : Matrix V V ℤ) = 0 := fun c => by
    ext x y; simp [minus]
  have hN : N * N + ((m : ℤ) - k) • 1 = ((l : ℤ) - m) • N := by
    have h1 : N * N = minus σ (A * A) := minus_mul h2 h0 A A hinv
    have h3 : ∀ x y, (A * A) x y = _ := srg_sq h
    rw [h1, ← minus_one h2]
    ext x y
    simp only [minus, N, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, h3, A]
    split_ifs <;> ring
  have htr : N.trace = -(q * e) := by
    simp only [Matrix.trace, Matrix.diag, N, minus, A, ad_self, hpair]
    simp [q]
  have hq0 : 0 < q := by omega
  -- the eigenvalues are integers
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d * d = ((l : ℤ) - m) ^ 2 + 4 * (k - m) := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((((l : ℤ) - m) ^ 2 + 4 * (k - m) : ℤ) : ℂ)
      (n := 2) (by norm_num)
    have hN' := map_eqn _ _ _ hN
    obtain ⟨u, v, h1, h3, -⟩ := two_roots (N.map (Int.castRingHom ℂ))
      ((((l : ℤ) - m : ℤ) + w) / 2) ((((l : ℤ) - m : ℤ) - w) / 2) (by
        convert hN' using 2
        · congr 1; push_cast at hw ⊢; linear_combination (-1 / 4 : ℂ) * hw
        · ring)
    have ht : (N.map (Int.castRingHom ℂ)).trace = (N.trace : ℂ) := by simp [Matrix.trace]
    have h1' : (u : ℂ) + v = q := by exact_mod_cast h1
    rw [ht, htr] at h3
    have h4 : ((u : ℤ) - v) * ((u : ℤ) - v) * (((l : ℤ) - m) ^ 2 + 4 * (k - m)) =
        (2 * (q * e) + q * ((l : ℤ) - m)) ^ 2 := by
      have h5 : ((u : ℂ) - v) * w = -(2 * (q * e) + q * ((l : ℂ) - m)) := by
        push_cast at h3 ⊢; linear_combination 2 * h3 - ((l : ℂ) - m) * h1'
      have h6 : ((u : ℂ) - v) * ((u : ℂ) - v) * w ^ 2 =
          (2 * (q * e) + q * ((l : ℂ) - m)) ^ 2 := by
        linear_combination (((u : ℂ) - v) * w - (2 * (q * e) + q * ((l : ℂ) - m))) * h5
      rw [hw] at h6
      apply Int.cast_injective (α := ℂ)
      push_cast at h6 ⊢
      exact h6
    have h7 : (u : ℤ) - v ≠ 0 := by
      intro h8
      rw [h8] at h4
      have h9 : (q : ℤ) * (2 * e + ((l : ℤ) - m)) = 0 := by
        have : (2 * (q * e) + q * ((l : ℤ) - m)) = 0 := by
          apply pow_eq_zero_iff (two_ne_zero) |>.1; rw [← h4]; ring
        linarith
      rcases mul_eq_zero.1 h9 with h | h
      · omega
      · obtain ⟨j, hj⟩ := hodd; omega
    have h8 : ((u : ℤ) - v) ∣ (2 * (q * e) + q * ((l : ℤ) - m)) := by
      rw [← Int.pow_dvd_pow_iff (n := 2) two_ne_zero]; exact Dvd.intro (((l : ℤ) - m) ^ 2 + 4 * (k - m)) (by rw [← h4]; ring)
    obtain ⟨d, hd⟩ := h8
    refine ⟨d, ?_⟩
    rw [hd] at h4
    exact mul_left_cancel₀ (mul_ne_zero h7 h7) (by rw [h4]; ring)
  -- choose the eigenvalue `s` with `k - s` odd
  obtain ⟨r, s, hrs, hrs', ht⟩ : ∃ r s : ℤ, r + s = l - m ∧ r * s = m - k ∧ Odd (k - s) := by
    have hlm : Odd ((l : ℤ) - m) := by obtain ⟨j, hj⟩ := hodd; exact ⟨j - m, by omega⟩
    have hdo : Odd d := by
      by_contra h
      rw [Int.not_odd_iff_even] at h
      have h1 : Even (d * d) := h.mul_left _
      rw [hd] at h1
      have h3 : Odd (((l : ℤ) - m) ^ 2 + 4 * (k - m)) :=
        (hlm.pow).add_even ⟨2 * (k - m), by ring⟩
      exact Int.not_even_iff_odd.2 h3 h1
    obtain ⟨a, ha⟩ := hlm
    obtain ⟨b, hb⟩ := hdo
    have h1 : (a + b + 1) * (a - b) = m - k := by
      rw [ha, hb] at hd; linarith
    rcases Int.even_or_odd (k - (a - b)) with h | h
    · refine ⟨a - b, a + b + 1, by omega, by linarith, ?_⟩
      obtain ⟨c, hc⟩ := h; exact ⟨c - b - 1, by omega⟩
    · exact ⟨a + b + 1, a - b, by omega, h1, h⟩
  set t : ℤ := k - s with htdef
  have hnm : (n : ℤ) * m = t * (k - r) := by rw [hpar, htdef]; linear_combination k * hrs - hrs'
  let M : Matrix V V ℤ := fun x y => t * ad G x y - m
  have hMinv : ∀ x y, M (σ x) (σ y) = M x y := fun x y => by simp only [M, hinv]
  have hM : M * M + ((t * r) * (t * s)) • 1 = (t * r + t * s) • M := by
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
    have e1 : (n : ℤ) * m ^ 2 = t * (k - r) * m := by rw [← hnm]; ring
    rw [e1, ← hrs, show (k : ℤ) - m = -(r * s) by linarith]
    split_ifs <;> rw [htdef] <;> ring
  have hMt : minus σ M = fun x y => t * N x y := by
    ext x y; simp only [minus, M, N, A]; ring
  have hNt : minus σ M * minus σ M + ((t * r) * (t * s)) • 1 = (t * r + t * s) • minus σ M := by
    rw [minus_mul h2 h0 M M hMinv, ← minus_one h2]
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
  have tr2 : (minus σ M).trace = -(t * (q * e)) := by
    rw [hMt]
    have : (Matrix.trace fun x y => t * N x y) = t * N.trace := by
      change ∑ i, t * N i i = t * ∑ i, N i i
      rw [Finset.mul_sum]
    rw [this, htr]; ring
  have hc := charpoly_minus h2 h0 M hMinv
  rw [c3, c3'] at hc
  rw [h.card] at c1
  change _ = q at c1'
  have huv : u = 2 * u' ∧ v = 2 * v' := by
    have odd1 : ∀ z : ℤ, Odd z → (Int.castRingHom (ZMod 2)) z = 1 := fun z ⟨c, hc⟩ => by
      rw [hc]; simp [show (2 : ZMod 2) = 0 from rfl]
    have even0 : ∀ z : ℤ, Even z → (Int.castRingHom (ZMod 2)) z = 0 := fun z ⟨c, hc⟩ => by
      rw [hc, ← two_mul]; simp [show (2 : ZMod 2) = 0 from rfl]
    have hlm : Odd (r + s) := by rw [hrs]; obtain ⟨j, hj⟩ := hodd; exact ⟨j - m, by omega⟩
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C] at hc
    rcases Int.even_or_odd r with hr | hr
    · have hs : Odd s := by rcases Int.even_or_odd s with h | h; exact absurd (hr.add h) (Int.not_even_iff_odd.2 hlm); exact h
      rw [even0 _ (hr.mul_left t), odd1 _ (ht.mul hs)] at hc
      have : u = 2 * u' := by
        apply exponents (a := v) (c := v')
        simpa [sub_eq_add_neg, CharTwo.neg_eq, mul_comm] using hc
      omega
    · have hs : Even s := by rcases Int.even_or_odd s with h | h; exact h; exact absurd (hr.add_odd h) (Int.not_even_iff_odd.2 hlm)
      rw [even0 _ (hs.mul_left t), odd1 _ (ht.mul hr)] at hc
      have : v = 2 * v' := by
        apply exponents (a := u) (c := u')
        simpa [sub_eq_add_neg, CharTwo.neg_eq, mul_comm] using hc
      omega
  -- twice one trace is the other
  have ht0 : t ≠ 0 := by rintro h; rw [h] at ht; exact absurd ht (by decide)
  have key : (q : ℤ) * (m - t * e) = 0 := by
    rw [tr1, huv.1, huv.2] at c2
    rw [tr2] at c2'
    rw [hq] at c2
    push_cast at c2 c2' ⊢
    linarith
  have hmt := (mul_eq_zero.1 key).resolve_left (by omega)
  have hmt' : (m : ℤ) = t := by
    rcases he with h | h <;> rw [h] at hmt
    · have : (m : ℤ) = 0 := by linarith
      omega
    · linarith
  have h5 : s * (r + 1) = 0 := by rw [htdef] at hmt'; linear_combination hrs' + hmt'
  rcases mul_eq_zero.1 h5 with h | h
  · rw [htdef, h] at hmt'; omega
  · have hr : r = -1 := by linarith
    rw [← hmt', hr, mul_comm] at hnm
    have := mul_left_cancel₀ (by omega : (m : ℤ) ≠ 0) hnm
    omega

/-- A group of automorphisms in which only the identity fixes a vertex has odd order.
In particular such a graph is not a Cayley graph of a group of even order. -/
theorem free_group_odd (G : SimpleGraph V) [DecidableRel G.Adj] {n k l m : ℕ}
    (h : G.IsSRGWith n k l m) (hodd : Odd (l + m)) (hm : 0 < m) (hmk : m < k) (hn : k + 1 < n)
    (H : Subgroup (G ≃g G)) (hH : ∀ g ∈ H, g ≠ 1 → ∀ v, g v ≠ v) : Odd (Nat.card H) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro hd
  have : Finite (G ≃g G) :=
    Finite.of_injective (fun σ : G ≃g G => (σ : V → V)) DFunLike.coe_injective
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have h1 : (g : G ≃g G) ^ 2 = 1 := by
    rw [← Subgroup.coe_pow, ← hg, pow_orderOf_eq_one]; rfl
  refine no_free_involution G h hodd hm hmk hn g (fun v => ?_) (hH g g.2 fun e => ?_)
  · have := DFunLike.congr_fun h1 v; rwa [pow_two] at this
  · rw [Subtype.ext (a1 := g) (a2 := 1) e, orderOf_one] at hg
    exact absurd hg (by decide)

end DistanceRegular
