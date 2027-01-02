import CloseGraphs.Core

/-!
# When the trace bound is attained
-/

namespace CloseGraphs

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {k c e μ : ℤ} {A B : Matrix V V ℤ}

/-- In the extreme case every pair contributes exactly `D²`. -/
theorem term_eq (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (ht : tot A B = 2 * e + 2) (x y : V) :
    w A B y x * w B A x y + (A x y - B x y) ^ 2 = p A B x * p A B y := by
  have h1 := trace_identity hA hB
  have h3 : ∑ y, ∑ x, p A B x * p A B y = tot A B * tot A B := by
    rw [sum_comm, tot, sum_mul_sum]
  have h4 : ∑ y, ∑ x, (A x y - B x y) ^ 2 = 2 * tot A B := by
    rw [sum_comm, tot, mul_sum]; exact sum_congr rfl fun x _ => sum_sq hA hB x
  have h5 : ∑ y, ∑ x, (w A B y x * w B A x y + (A x y - B x y) ^ 2) =
      ∑ y, ∑ x, p A B x * p A B y := by
    simp only [sum_add_distrib]
    rw [h1, h3, h4, ht]; ring
  have h6 := (sum_eq_sum_iff_of_le fun y _ => sum_le_sum fun x _ => term_le hA hB x y).1 h5 y
    (mem_univ y)
  exact (sum_eq_sum_iff_of_le fun x _ => term_le hA hB x y).1 h6 x (mem_univ x)

theorem w_abs (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (y x : V) :
    -p A B x ≤ w A B y x ∧ w A B y x ≤ p A B x := by
  have a1 := w_le hA hB y x
  have a2 := le_w hA hB y x
  constructor <;> rcases hA.zo y x with h | h <;> rcases hB.zo y x with h' | h' <;>
    rw [h, h'] at a1 a2 <;> linarith

/-- changed rows that are not changed at each other have equally many changes -/
theorem eq_of_same (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (ht : tot A B = 2 * e + 2) {x y : V}
    (hx : 1 ≤ p A B x) (hy : 1 ≤ p A B y) (hD : A x y = B x y) :
    p A B x = p A B y ∧ (w A B y x = p A B x ∨ w A B y x = -p A B x) := by
  have h1 := term_eq hA hB ht x y
  have h2 := w_add hA hB x y
  rw [hA.symm y x, hB.symm y x, hD, sub_self, mul_zero, sub_eq_zero] at h2
  rw [hD, sub_self, zero_pow two_ne_zero, add_zero, ← h2] at h1
  have h3 := w_abs hA hB y x
  have h4 := w_abs hB hA x y
  rw [p_swap hA hB, ← h2] at h4
  generalize w A B y x = t at *
  generalize p A B x = P at *
  generalize p A B y = Q at *
  have hPQ : P = Q := by
    rcases lt_trichotomy P Q with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  subst hPQ
  exact ⟨rfl, mul_self_eq_mul_self_iff.1 h1⟩

theorem edge_aux {P Q a b c : ℤ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (h1 : -P ≤ a) (h2 : a ≤ P - 1)
    (h3 : -Q + 1 ≤ b) (h4 : b ≤ Q) (h5 : a - b = c) (h6 : a * b + 1 = P * Q) :
    (P = 1 ∧ Q = c + 2) ∨ (Q = 1 ∧ P = c + 2) ∨ (c = 0 ∧ P = 1 ∧ Q = 1) := by
  have hor : P = 1 ∨ Q = 1 := by
    by_contra hcon
    push Not at hcon
    have hP2 : 2 ≤ P := by omega
    have hQ2 : 2 ≤ Q := by omega
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;> nlinarith
  rcases hor with rfl | rfl
  · have : a = -1 ∨ a = 0 := by omega
    rcases this with rfl | rfl <;> omega
  · have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl <;> omega

theorem edge (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (ht : tot A B = 2 * e + 2) {x y : V}
    (hD : A x y ≠ B x y) : (p A B x = 1 ∧ p A B y = c + 2) ∨ (p A B y = 1 ∧ p A B x = c + 2) ∨
      (c = 0 ∧ p A B x = 1 ∧ p A B y = 1) := by
  have hx := p_pos hA hB hD
  have hy := p_pos hA hB (x := y) (y := x) (by rw [hA.symm, hB.symm y x]; exact hD)
  have h1 := term_eq hA hB ht x y
  have h2 := w_add hA hB x y
  have a1 := w_le hA hB y x
  have a2 := le_w hA hB y x
  have b1 := w_le hB hA x y
  have b2 := le_w hB hA x y
  rw [p_swap hA hB] at b1 b2
  rw [hA.symm y x, hB.symm y x] at a1 a2 h2
  rcases hA.zo x y with h3 | h3 <;> rcases hB.zo x y with h4 | h4
  · exact absurd (h3.trans h4.symm) hD
  · rw [h3, h4] at a1 a2 b1 b2 h1 h2
    norm_num at a1 a2 b1 b2 h1 h2
    exact edge_aux (a := -w A B y x) (b := -w B A x y) hx hy (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [h3, h4] at a1 a2 b1 b2 h1 h2
    norm_num at a1 a2 b1 b2 h1 h2
    exact edge_aux (a := w A B y x) (b := w B A x y) hx hy (by omega) (by omega) (by omega)
      (by omega) (by omega) (by linarith)
  · exact absurd (h3.trans h4.symm) hD

theorem card_changes (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (x : V) :
    ((univ.filter fun y => A x y ≠ B x y).card : ℤ) = 2 * p A B x := by
  rw [← sum_sq hA hB, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun y _ => ?_
  rcases hA.zo x y with h | h <;> rcases hB.zo x y with h' | h' <;> simp [h, h']

theorem exists_change (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) {x : V} (hx : 1 ≤ p A B x) :
    ∃ y, A x y ≠ B x y := by
  have h := card_changes hA hB x
  have : 0 < (univ.filter fun y => A x y ≠ B x y).card := by omega
  obtain ⟨y, hy⟩ := card_pos.1 this
  exact ⟨y, (mem_filter.1 hy).2⟩

theorem exists_p_pos (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (hne : A ≠ B) :
    ∃ x y, A x y ≠ B x y := by
  by_contra h; push Not at h; exact hne (Matrix.ext h)

/-! ### The case `c ≥ 1` -/

/-- If `c ≥ 1`, the extreme case needs `e = 2 c + 3`. -/
theorem e_of_tight (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (hne : A ≠ B)
    (ht : tot A B = 2 * e + 2) (hc : 1 ≤ c) : e = 2 * c + 3 := by
  have hval : ∀ x, p A B x = 0 ∨ p A B x = 1 ∨ p A B x = c + 2 := fun x => by
    by_cases hx : 1 ≤ p A B x
    · obtain ⟨y, hy⟩ := exists_change hA hB hx
      rcases edge hA hB ht hy with h | h | h <;> omega
    · left; have := p_nonneg hA hB x; omega
  obtain ⟨x, y, hxy⟩ := exists_p_pos hA hB hne
  have hex : ∃ x y, p A B x = c + 2 ∧ p A B y = 1 := by
    rcases edge hA hB ht hxy with h | h | h
    · exact ⟨y, x, h.2, h.1⟩
    · exact ⟨x, y, h.2, h.1⟩
    · omega
  obtain ⟨x, y, hx, hy⟩ := hex
  have hS1 : (univ.filter fun z => A x z ≠ B x z) = univ.filter fun z => p A B z = 1 := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; rcases edge hA hB ht h with h | h | h <;> omega
    · intro h h'
      have := (eq_of_same hA hB ht (by omega) (by omega) h').1
      omega
  have hS2 : (univ.filter fun z => A y z ≠ B y z) = univ.filter fun z => p A B z = c + 2 := by
    ext z
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; rcases edge hA hB ht h with h | h | h <;> omega
    · intro h h'
      have := (eq_of_same hA hB ht (by omega) (by omega) h').1
      omega
  have c1 := card_changes hA hB x
  have c2 := card_changes hA hB y
  rw [hS1] at c1
  rw [hS2] at c2
  have hsum : tot A B = ((univ.filter fun z => p A B z = 1).card : ℤ) +
      (c + 2) * ((univ.filter fun z => p A B z = c + 2).card : ℤ) := by
    rw [card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_add_distrib, tot]
    refine sum_congr rfl fun z _ => ?_
    rcases hval z with h | h | h <;> rw [h]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    · rw [ite_eq_left rfl, ite_eq_right (by omega)]; simp
    · rw [ite_eq_right (by omega), ite_eq_left rfl]; simp
  rw [c1, c2, hx, hy] at hsum
  linarith

/-- The eigenvalues other than `k` are roots of `x² = c x + e`. If `c ≥ 0` and `k ≥ 1`, trace zero
forces `c² + 4 e` to be a square. -/
theorem isSquare_disc (hA : IsSRG k c e μ A) [Nonempty V] (hk : 0 < k) (hc : 0 ≤ c) (he : 0 ≤ e) :
    IsSquare (c ^ 2 + 4 * e) := by
  by_contra hns
  let R : Matrix V V ℝ := A.map (Int.cast : ℤ → ℝ)
  have hR : R.IsHermitian := Matrix.ext fun x y => by simp [R, hA.symm x y]
  have hd0 : (0 : ℝ) ≤ ((c ^ 2 + 4 * e : ℤ) : ℝ) := by exact_mod_cast (by positivity)
  let s : ℝ := √((c ^ 2 + 4 * e : ℤ) : ℝ)
  have hs2 : s * s = (c : ℝ) ^ 2 + 4 * e := by
    simp only [s]; rw [Real.mul_self_sqrt hd0]; push_cast; ring
  have hirr : Irrational s := by
    have h1 : ((c ^ 2 + 4 * e : ℤ) : ℝ) = (((c ^ 2 + 4 * e).toNat : ℕ) : ℝ) := by
      have h2 : ((c ^ 2 + 4 * e).toNat : ℤ) = c ^ 2 + 4 * e := Int.toNat_of_nonneg (by positivity)
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h2.symm
    simp only [s]
    rw [h1, irrational_sqrt_natCast_iff]
    rintro ⟨r, hr⟩
    apply hns
    refine ⟨r, ?_⟩
    have h2 : ((c ^ 2 + 4 * e).toNat : ℤ) = c ^ 2 + 4 * e := Int.toNat_of_nonneg (by positivity)
    rw [← h2, hr]; push_cast; rfl
  have hev : ∀ i, hR.eigenvalues i = k ∨ hR.eigenvalues i = (c + s) / 2 ∨
      hR.eigenvalues i = (c - s) / 2 := by
    intro i
    obtain ⟨t, htdef⟩ : ∃ t, t = hR.eigenvalues i := ⟨_, rfl⟩
    obtain ⟨v, hv0, hv⟩ : ∃ v : V → ℝ, v ≠ 0 ∧ R *ᵥ v = t • v := by
      refine ⟨hR.eigenvectorBasis i, ?_, by rw [htdef]; exact hR.mulVec_eigenvectorBasis i⟩
      intro h0
      have := hR.eigenvectorBasis.orthonormal.ne_zero i
      exact this (by ext x; exact congrFun h0 x)
    rw [← htdef]
    have hcol : ∑ x, (R *ᵥ v) x = k * ∑ x, v x := by
      simp only [mulVec, dotProduct]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul]
      congr 1
      rw [← hA.row y]; push_cast
      exact sum_congr rfl fun x _ => by simp [R, hA.symm x y]
    rw [hv] at hcol
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at hcol
    by_cases htk : t = k
    · exact Or.inl htk
    right
    have hsum0 : ∑ x, v x = 0 := by
      have : (t - k) * ∑ x, v x = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 htk)
    have h2 : ∀ x, t * t * v x = c * (t * v x) + e * v x := by
      intro x
      have e1 : (R *ᵥ (R *ᵥ v)) x = t * t * v x := by
        rw [hv, mulVec_smul, hv]; simp; ring
      have e2 : (R *ᵥ (R *ᵥ v)) x = ∑ y, (c * R x y + (if x = y then (e : ℝ) else 0) + μ) * v y := by
        rw [mulVec_mulVec]
        refine sum_congr rfl fun y _ => ?_
        congr 1
        have := congrArg (Int.cast : ℤ → ℝ) (hA.sq x y)
        change (R * R) x y = _
        rw [Matrix.mul_apply]
        push_cast at this
        simpa [R] using this
      have e3 : ∑ y, R x y * v y = t * v x := by have := congrFun hv x; simpa [mulVec, dotProduct] using this
      rw [← e1, e2]
      simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum, hsum0, e3, ite_mul, zero_mul]
      simp
    obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    have h3 : t * t = c * t + e := by
      have := h2 x
      have h4 : (t * t - (c * t + e)) * v x = 0 := by linarith
      have := (mul_eq_zero.1 h4).resolve_right hx
      linarith
    have h5 : (2 * t - c - s) * (2 * t - c + s) = 0 := by nlinarith
    rcases mul_eq_zero.1 h5 with h | h
    · left; linarith
    · right; linarith
  have hk1 : ∃ i, hR.eigenvalues i = k := by
    have h1 : (k : ℝ) ∈ spectrum ℝ R := by
      rw [← Matrix.spectrum_toLin']
      refine (Module.End.hasEigenvalue_of_hasEigenvector (x := fun _ => (1 : ℝ)) ⟨?_, ?_⟩).mem_spectrum
      · rw [Module.End.mem_eigenspace_iff]
        ext x
        have := congrArg (Int.cast : ℤ → ℝ) (hA.row x)
        push_cast at this
        simpa [R, mulVec, dotProduct] using this
      · intro h
        obtain ⟨x⟩ := ‹Nonempty V›
        exact one_ne_zero (congrFun h x)
    rw [hR.spectrum_real_eq_range_eigenvalues] at h1
    exact h1
  have hint : ∀ i, ∃ a b : ℤ, 0 ≤ a ∧ (hR.eigenvalues i = k → 0 < a) ∧
      hR.eigenvalues i = a / 2 + b * (s / 2) := fun i => by
    by_cases hik : hR.eigenvalues i = k
    · exact ⟨2 * k, 0, by omega, fun _ => by omega, by rw [hik]; push_cast; ring⟩
    rcases hev i with h | h | h
    · exact absurd h hik
    · exact ⟨c, 1, hc, fun h => absurd h hik, by rw [h]; push_cast; ring⟩
    · exact ⟨c, -1, hc, fun h => absurd h hik, by rw [h]; push_cast; ring⟩
  choose a b ha hak hab using hint
  have htr : ∑ i, hR.eigenvalues i = 0 := by
    have h1 := hR.trace_eq_sum_eigenvalues
    have h2 : R.trace = 0 := by simp [trace, R, hA.diag]
    rw [h2] at h1
    exact_mod_cast h1.symm
  rw [sum_congr rfl fun i _ => hab i, sum_add_distrib, ← sum_div, ← sum_mul] at htr
  have hpos : 0 < ∑ i, a i := by
    obtain ⟨i, hi⟩ := hk1
    exact sum_pos' (fun i _ => ha i) ⟨i, mem_univ i, hak i hi⟩
  have h1 : ((∑ i, a i : ℤ) : ℝ) + ((∑ i, b i : ℤ) : ℝ) * s = 0 := by push_cast; linarith
  by_cases hb : (∑ i, b i) = 0
  · rw [hb] at h1
    have : ((∑ i, a i : ℤ) : ℝ) = 0 := by simpa using h1
    have : (∑ i, a i) = 0 := by exact_mod_cast this
    omega
  · apply hirr
    have hb' : ((∑ i, b i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hb
    refine ⟨-(∑ i, a i : ℤ) / (∑ i, b i : ℤ), ?_⟩
    push_cast at hb' h1 ⊢
    field_simp
    linarith

theorem k_pos (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) {x y : V} (hxy : A x y ≠ B x y) :
    0 < k := by
  have h1 := p_pos hA hB hxy
  have h2 : p A B x ≤ k := by
    rw [← hA.row x]
    refine sum_le_sum fun y _ => ?_
    rcases hA.zo x y with h | h <;> rcases hB.zo x y with h' | h' <;> simp [h, h']
  omega

/-- **The sharp bound for `c ≥ 1`.** -/
theorem tot_ge_of_pos (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (hne : A ≠ B) (hc : 1 ≤ c)  :
    2 * e + 3 ≤ tot A B := by
  rcases (tot_ge hA hB hne).eq_or_lt with h | h
  · exfalso
    have he := e_of_tight hA hB hne h.symm hc
    obtain ⟨x, y, hxy⟩ := exists_p_pos hA hB hne
    haveI : Nonempty V := ⟨x⟩
    have hk := k_pos hA hB hxy
    obtain ⟨r, hr⟩ := isSquare_disc hA hk (by omega) (by omega)
    rw [he] at hr
    have h1 : |r| * |r| = c ^ 2 + 8 * c + 12 := by rw [abs_mul_abs_self, ← hr]; ring
    have h2 := abs_nonneg r
    rcases le_or_gt |r| (c + 3) with h3 | h3
    · nlinarith
    · nlinarith [Int.add_one_le_iff.2 h3]
  · omega

end CloseGraphs
