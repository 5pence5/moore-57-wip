import TwoSided.Odd
open Polynomial
namespace TwoSided

/-- The values at `c+1` of two complementary factors are coprime. -/
lemma coprime_factors (c : ℤ) (s : ℕ) (g h : ℤ[X]) (e : g * h = Q c (s+1)) :
    Nat.Coprime (g.eval (c+1)).natAbs (h.eval (c+1)).natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have := Fact.mk hp
  have h1 : (p:ℤ) ∣ g.eval (c+1) := Int.natCast_dvd.2 (hpd.trans (Nat.gcd_dvd_left _ _))
  have h2 : (p:ℤ) ∣ h.eval (c+1) := Int.natCast_dvd.2 (hpd.trans (Nat.gcd_dvd_right _ _))
  have h3 : g.eval (c+1) * h.eval (c+1) = c^(s+1) := by
    rw [← eval_mul, e]; exact (Q_eval c s).2
  have hpc : (p:ℤ) ∣ c := (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow
    (h3 ▸ Dvd.dvd.mul_right h1 _)
  have hm := Q_mod c p hpc s
  rw [← e, Polynomial.map_mul] at hm
  have hc : ((c:ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).2 hpc
  have key : ∀ f : ℤ[X], (p:ℤ) ∣ f.eval (c+1) → (X - C (1:ZMod p)) ∣ f.map (Int.castRingHom (ZMod p)) := by
    intro f hf
    rw [dvd_iff_isRoot, IsRoot.def, eval_map]
    have h0 : ((f.eval (c+1) : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hf
    have := Polynomial.hom_eval₂ f (RingHom.id ℤ) (Int.castRingHom (ZMod p)) (c+1)
    simp only [RingHom.comp_id] at this
    have e1 : (Int.castRingHom (ZMod p)) (c+1) = 1 := by simp [hc]
    rw [e1] at this; rw [← this]; exact h0
  have hd := mul_dvd_mul (key g h1) (key h h2)
  rw [hm, show (X - 1 : (ZMod p)[X]) = X - C 1 by simp] at hd
  have hd2 := (mul_dvd_mul_iff_right (X_sub_C_ne_zero (1:ZMod p))).1 hd
  rw [dvd_iff_isRoot] at hd2
  simp at hd2

/-- A factor of degree 1 or 2 takes an `s`-th power value. -/
lemma power_value (c : ℤ) (hc : 4 ≤ c) (r : ℝ) (hr0 : 0 ≤ r) (hrc : r^2 = c) (s : ℕ) (g h : ℤ[X])
    (e : g * h = Q c (s+1)) (hg : g.Monic) (hd : g.natDegree = 1 ∨ g.natDegree = 2) :
    ∃ A : ℕ, 2 ≤ A ∧ g.eval (c+1) = (A:ℤ)^(s+1) ∧
      (r-1)^(2*g.natDegree) < (A:ℝ)^(s+1) ∧ (A:ℝ)^(s+1) < (r+1)^(2*g.natDegree) := by
  have hr : 2 ≤ r := by
    have : (4:ℝ) ≤ c := by exact_mod_cast hc
    nlinarith
  have hw := window c r (by linarith) hrc (s+1) g hg hd ⟨h, e.symm⟩
  have hcop := coprime_factors c s g h e
  have h3 : g.eval (c+1) * h.eval (c+1) = c^(s+1) := by
    rw [← eval_mul, e]; exact (Q_eval c s).2
  have h1 : (1:ℝ) ≤ (r-1)^(2*g.natDegree) := one_le_pow₀ (by linarith)
  have hpos : 1 < g.eval (c+1) := by
    have : (1:ℝ) < ((g.eval (c+1) : ℤ) : ℝ) := lt_of_le_of_lt h1 hw.1
    exact_mod_cast this
  have h4 : (g.eval (c+1)).natAbs * (h.eval (c+1)).natAbs = c.natAbs^(s+1) := by
    rw [← Int.natAbs_mul, h3, Int.natAbs_pow]
  obtain ⟨A, hA⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [Nat.isUnit_iff]; exact hcop) h4
  have hA' : g.eval (c+1) = (A:ℤ)^(s+1) := by
    have : ((g.eval (c+1)).natAbs : ℤ) = g.eval (c+1) := Int.natAbs_of_nonneg (by omega)
    rw [← this, hA]; push_cast; ring
  refine ⟨A, ?_, hA', ?_, ?_⟩
  · by_contra hlt
    have : A = 0 ∨ A = 1 := by omega
    rcases this with rfl | rfl <;> simp at hA' <;> omega
  · have := hw.1; rw [hA'] at this; exact_mod_cast this
  · have := hw.2; rw [hA'] at this; exact_mod_cast this

lemma cop_pow {A B s : ℕ} {x y : ℤ} (h : Nat.Coprime x.natAbs y.natAbs)
    (hx : x = (A:ℤ)^(s+1)) (hy : y = (B:ℤ)^(s+1)) : Nat.Coprime A B := by
  rw [hx, hy, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at h
  exact (Nat.coprime_pow_right_iff (by omega) _ _).1 ((Nat.coprime_pow_left_iff (by omega) _ _).1 h)

/-- `v³ - u³ ≥ 2` when `v² ≥ u² + 1`, `u² ≥ 2`. -/
lemma cube_gap {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h2 : 2 ≤ u^2) (h : u^2 + 1 ≤ v^2) :
    u^3 + 2 ≤ v^3 := by
  have h1 : 1 ≤ u := by nlinarith
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
  have : (u^2+1)^3 ≤ (v^2)^3 := pow_le_pow_left₀ (by positivity) h 3
  have e : (v^3)^2 = (v^2)^3 := by ring
  rw [e]; refine le_trans ?_ this
  nlinarith [mul_nonneg (sq_nonneg (u-1)) (sq_nonneg u), sq_nonneg (u-1), mul_nonneg hu (sq_nonneg (u-1))]

lemma pow_gap {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) {m s : ℕ} (hms : m ≤ s) :
    y^m - x^m ≤ y^s - x^s := by
  induction s, hms using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih =>
    have h1 : x^s ≤ y^s := pow_le_pow_left₀ (by linarith) hxy s
    have h2 : (0:ℝ) ≤ x^s := by positivity
    have : x^s * (x-1) ≤ y^s * (y-1) := mul_le_mul h1 (by linarith) (by linarith) (by linarith)
    have e1 : y^(s+1) - x^(s+1) = (y^s - x^s) + (y^s * (y-1) - x^s*(x-1)) := by ring
    linarith

lemma two_linear {r : ℝ} (hr : 2 ≤ r) {A B s : ℕ} (hA : 2 ≤ A) (hAB : A < B) (hs : 3 ≤ s)
    (h1 : (r-1)^2 < (A:ℝ)^s) (h2 : (B:ℝ)^s < (r+1)^2) : False := by
  set u := √(A:ℝ); set v := √(B:ℝ)
  have hu : u^2 = A := Real.sq_sqrt (by positivity)
  have hv : v^2 = B := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hA' : (2:ℝ) ≤ A := by exact_mod_cast hA
  have hB' : (A:ℝ) + 1 ≤ B := by exact_mod_cast hAB
  have hc := cube_gap hu0 hv0 (by rw [hu]; exact hA') (by rw [hu, hv]; exact hB')
  have hu1 : 1 ≤ u := by nlinarith
  have huv : u ≤ v := by nlinarith
  have hg := pow_gap hu1 huv hs
  have e1 : r - 1 < u^s := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [← pow_mul, mul_comm, pow_mul, hu]; exact h1
  have e2 : v^s < r + 1 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    rw [← pow_mul, mul_comm, pow_mul, hv]; exact h2
  linarith

lemma two_quadratic {r : ℝ} (hr : 2 ≤ r) {A B s : ℕ} (hA : 2 ≤ A) (hAB : A < B) (hs : 6 ≤ s)
    (h1 : (r-1)^4 < (A:ℝ)^s) (h2 : (B:ℝ)^s < (r+1)^4) : False := by
  set x := √√(A:ℝ); set y := √√(B:ℝ)
  have hx : x^2 = √(A:ℝ) := Real.sq_sqrt (by positivity)
  have hy : y^2 = √(B:ℝ) := Real.sq_sqrt (by positivity)
  have hx4 : x^4 = A := by rw [show x^4 = (x^2)^2 by ring, hx]; exact Real.sq_sqrt (by positivity)
  have hy4 : y^4 = B := by rw [show y^4 = (y^2)^2 by ring, hy]; exact Real.sq_sqrt (by positivity)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hA' : (2:ℝ) ≤ A := by exact_mod_cast hA
  have hB' : (A:ℝ) + 1 ≤ B := by exact_mod_cast hAB
  have hc := cube_gap (u := x^2) (v := y^2) (by positivity) (by positivity)
    (by rw [← pow_mul, hx4]; exact hA') (by rw [← pow_mul, ← pow_mul, hx4, hy4]; exact hB')
  have hx1 : 1 ≤ x := by
    by_contra h; push Not at h
    have := pow_le_one₀ (n := 4) hx0 h.le
    linarith
  have hxy : x ≤ y := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hy0 (by rw [hx4, hy4]; linarith)
  have hg := pow_gap hx1 hxy hs
  have e1 : r - 1 < x^s := by
    refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    rw [← pow_mul, mul_comm, pow_mul, hx4]; exact h1
  have e2 : y^s < r + 1 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by linarith) ?_
    rw [← pow_mul, mul_comm, pow_mul, hy4]; exact h2
  nlinarith

/-- Two quadratic factors at `s = 5`: the smaller value is at most 6. -/
lemma two_quadratic_five {r : ℝ} (hr : 2 ≤ r) {A B : ℕ} (hAB : A < B)
    (h1 : (r-1)^4 < (A:ℝ)^5) (h2 : (B:ℝ)^5 < (r+1)^4) : A ≤ 6 := by
  by_contra hA
  have hA' : (7:ℝ) ≤ A := by exact_mod_cast (by omega : 7 ≤ A)
  have hB' : (A:ℝ) + 1 ≤ B := by exact_mod_cast hAB
  set x := √√(A:ℝ); set y := √√(B:ℝ)
  have hx : x^2 = √(A:ℝ) := Real.sq_sqrt (by positivity)
  have hy : y^2 = √(B:ℝ) := Real.sq_sqrt (by positivity)
  have hx4 : x^4 = A := by rw [show x^4 = (x^2)^2 by ring, hx]; exact Real.sq_sqrt (by positivity)
  have hy4 : y^4 = B := by rw [show y^4 = (y^2)^2 by ring, hy]; exact Real.sq_sqrt (by positivity)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hx1 : 1.6 ≤ x := by
    by_contra h; push Not at h
    have := pow_le_pow_left₀ hx0 h.le 4
    norm_num at this; linarith
  have key : 0 ≤ (y-x)^2 * (4*y^3+3*y^2*x+2*y*x^2+x^3) := by positivity
  have e : (y-x)^2 * (4*y^3+3*y^2*x+2*y*x^2+x^3) = 4*y^5 - 5*x*y^4 + x^5 := by ring
  rw [e] at key
  have e1 : r - 1 < x^5 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    rw [← pow_mul, mul_comm, pow_mul, hx4]; exact h1
  have e2 : y^5 < r + 1 := by
    refine lt_of_pow_lt_pow_left₀ 4 (by linarith) ?_
    rw [← pow_mul, mul_comm, pow_mul, hy4]; exact h2
  have : x * y^4 ≥ x * (x^4 + 1) := mul_le_mul_of_nonneg_left (by rw [hx4, hy4]; exact hB') hx0
  nlinarith

lemma finite_five {r : ℝ} (hr : 2 ≤ r) {D A B : ℕ} (hD : 2 ≤ D) (hA : 2 ≤ A) (hAB : A < B)
    (hrc : r^2 = (D*A*B : ℕ)) (c1 : Nat.Coprime D A) (c2 : Nat.Coprime D B) (c3 : Nat.Coprime A B)
    (h1 : (r-1)^4 < (A:ℝ)^5) (h2 : (B:ℝ)^5 < (r+1)^4) : False := by
  have hA6 := two_quadratic_five hr hAB h1 h2
  have bd : ∀ t : ℝ, 0 ≤ t → ∀ N : ℕ, (A:ℝ)^5 ≤ t^4 → (t+1)^2 ≤ N → D*A*B ≤ N := by
    intro t ht N h3 h4
    have h5 : r - 1 < t := lt_of_pow_lt_pow_left₀ 4 ht (lt_of_lt_of_le h1 h3)
    have h6 : r^2 ≤ (t+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have : ((D*A*B : ℕ):ℝ) ≤ N := by rw [← hrc]; linarith
    exact_mod_cast this
  interval_cases A
  · have := bd 2.4 (by norm_num) 12 (by norm_num) (by norm_num)
    have hD2 : D ≤ 2 := by nlinarith
    have hDe : D = 2 := by omega
    subst hDe; revert c1; decide
  · have := bd 3.96 (by norm_num) 25 (by norm_num) (by norm_num)
    have hD2 : D ≤ 2 := by nlinarith
    have hDe : D = 2 := by omega
    subst hDe
    have : B = 4 := by omega
    subst this; revert c2; decide
  · have := bd 5.66 (by norm_num) 45 (by norm_num) (by norm_num)
    have hD2 : D ≤ 2 := by nlinarith
    have hDe : D = 2 := by omega
    subst hDe; revert c1; decide
  · have := bd 7.5 (by norm_num) 73 (by norm_num) (by norm_num)
    have hD2 : D ≤ 2 := by nlinarith
    have hDe : D = 2 := by omega
    subst hDe
    have : B = 6 ∨ B = 7 := by omega
    rcases this with rfl | rfl
    · revert c2; decide
    · have : r ≤ 9 := by push_cast at hrc; nlinarith
      have h3 : (r+1)^4 ≤ 10^4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      norm_num at h2 h3; linarith
  · have := bd 9.4 (by norm_num) 109 (by norm_num) (by norm_num)
    have hD2 : D ≤ 2 := by nlinarith
    have hDe : D = 2 := by omega
    subst hDe; revert c1; decide

/-- Two linear factors cannot occur when `s ≥ 3`. -/
lemma no_two_linear (c : ℤ) (hc : 4 ≤ c) (s : ℕ) (hs : 3 ≤ s+1) (g h k : ℤ[X])
    (e : g * h * k = Q c (s+1)) (hg : g.Monic) (hh : h.Monic)
    (dg : g.natDegree = 1) (dh : h.natDegree = 1) : False := by
  have hc' : (4:ℝ) ≤ c := by exact_mod_cast hc
  set r := √(c:ℝ)
  have hrc : r^2 = c := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : 2 ≤ r := by nlinarith
  obtain ⟨A, hA, eA, a1, a2⟩ := power_value c hc r hr0 hrc s g (h*k) (by rw [← e]; ring) hg (.inl dg)
  obtain ⟨B, hB, eB, b1, b2⟩ := power_value c hc r hr0 hrc s h (g*k) (by rw [← e]; ring) hh (.inl dh)
  have hcop := coprime_factors c s g (h*k) (by rw [← e]; ring)
  rw [eval_mul, Int.natAbs_mul] at hcop
  have hAB := cop_pow (Nat.Coprime.coprime_mul_right_right hcop) eA eB
  rw [dg] at a1 a2; rw [dh] at b1 b2
  rcases lt_trichotomy A B with h' | h' | h'
  · exact two_linear hr hA h' hs (by simpa using a1) (by simpa using b2)
  · subst h'; simp at hAB; omega
  · exact two_linear hr hB h' hs (by simpa using b1) (by simpa using a2)

/-- Two quadratic factors cannot occur when `s ≥ 6`. -/
lemma no_two_quadratic (c : ℤ) (hc : 4 ≤ c) (s : ℕ) (hs : 6 ≤ s+1) (g h k : ℤ[X])
    (e : g * h * k = Q c (s+1)) (hg : g.Monic) (hh : h.Monic)
    (dg : g.natDegree = 2) (dh : h.natDegree = 2) : False := by
  have hc' : (4:ℝ) ≤ c := by exact_mod_cast hc
  set r := √(c:ℝ)
  have hrc : r^2 = c := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : 2 ≤ r := by nlinarith
  obtain ⟨A, hA, eA, a1, a2⟩ := power_value c hc r hr0 hrc s g (h*k) (by rw [← e]; ring) hg (.inr dg)
  obtain ⟨B, hB, eB, b1, b2⟩ := power_value c hc r hr0 hrc s h (g*k) (by rw [← e]; ring) hh (.inr dh)
  have hcop := coprime_factors c s g (h*k) (by rw [← e]; ring)
  rw [eval_mul, Int.natAbs_mul] at hcop
  have hAB := cop_pow (Nat.Coprime.coprime_mul_right_right hcop) eA eB
  rw [dg] at a1 a2; rw [dh] at b1 b2
  rcases lt_trichotomy A B with h' | h' | h'
  · exact two_quadratic hr hA h' hs (by simpa using a1) (by simpa using b2)
  · subst h'; simp at hAB; omega
  · exact two_quadratic hr hB h' hs (by simpa using b1) (by simpa using a2)

/-- `s = 3`: no integer root. -/
lemma three (c : ℤ) (hc : 4 ≤ c) (g h : ℤ[X]) (e : g * h = Q c 3) (hg : g.Monic)
    (dg : g.natDegree = 1) : False := by
  have hge := hg.eq_X_add_C dg
  have h0 : (Q c 3).eval (-(g.coeff 0)) = 0 := by
    rw [← e, eval_mul, hge]; simp
  set n := -(g.coeff 0)
  have h1 : n^3 - n^2 - 2*c*n + c = 0 := by
    have : (Q c 3).eval n = n^3 - n^2 - 2*c*n + c := by
      simp [Q]; ring
    rw [← this, h0]
  have h2 : (2*n-1) ∣ n^2*(n-1) := ⟨c, by linear_combination h1⟩
  have h3 : IsCoprime (2*n-1) n := ⟨-1, 2, by ring⟩
  have h4 : (2*n-1) ∣ n-1 := (h3.pow_right (n := 2)).dvd_of_dvd_mul_left h2
  have h5 : (2*n-1) ∣ 1 := by
    have := (h4.mul_left 2).sub (dvd_refl (2*n-1))
    have e : 2*(n-1) - (2*n-1) = -1 := by ring
    rw [e] at this; simpa using this
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_one h5) with h6 | h6
  · have : n = 1 := by omega
    rw [this] at h1; omega
  · have : n = 0 := by omega
    rw [this] at h1; omega

lemma quad_eval (g : ℤ[X]) (hg : g.Monic) (hd : g.natDegree = 2) (y : ℤ) :
    g.eval y = y^2 + g.coeff 1 * y + g.coeff 0 := by
  have hge : g = X^2 + C (g.coeff 1) * X + C (g.coeff 0) := by
    conv_lhs => rw [g.as_sum_range_C_mul_X_pow, hd]
    have : g.coeff 2 = 1 := by rw [← hd]; exact hg
    simp [Finset.sum_range_succ, this]; ring
  conv_lhs => rw [hge]
  simp

lemma four_core (c A u v u' v' : ℤ) (hc : c = A*(A+1)) (hc0 : 0 < c)
    (h1 : u + u' = -1) (h2 : v * v' = c^2)
    (h3 : (c+1)^2 + u*(c+1) + v = A^4) (h4 : (c+1)^2 + u'*(c+1) + v' = (A+1)^4) : False := by
  have h5 : v + v' = c := by
    have : A^4 + (A+1)^4 = 2*c^2 + 4*c + 1 := by rw [hc]; ring
    linear_combination h3 + h4 - (c+1)*h1 + this
  have : v' = c - v := by linarith
  subst this
  nlinarith [sq_nonneg (2*v - c)]

/-- `s = 4`. -/
lemma four (c : ℤ) (hc : 4 ≤ c) (g h : ℤ[X]) (e : g * h = Q c 4) (hg : g.Monic) (hh : h.Monic)
    (dg : g.natDegree = 2) (dh : h.natDegree = 2) : False := by
  have hc' : (4:ℝ) ≤ c := by exact_mod_cast hc
  set r := √(c:ℝ)
  have hrc : r^2 = c := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : 2 ≤ r := by nlinarith
  obtain ⟨A, hA, eA, a1, a2⟩ := power_value c hc r hr0 hrc 3 g h e hg (.inr dg)
  obtain ⟨B, hB, eB, b1, b2⟩ := power_value c hc r hr0 hrc 3 h g (by rw [← e]; ring) hh (.inr dh)
  have hAB := cop_pow (coprime_factors c 3 g h e) eA eB
  rw [dg] at a1 a2; rw [dh] at b1 b2
  have a1' : r - 1 < A := lt_of_pow_lt_pow_left₀ 4 (by positivity) (by simpa using a1)
  have a2' : (A:ℝ) < r + 1 := lt_of_pow_lt_pow_left₀ 4 (by positivity) (by simpa using a2)
  have b1' : r - 1 < B := lt_of_pow_lt_pow_left₀ 4 (by positivity) (by simpa using b1)
  have b2' : (B:ℝ) < r + 1 := lt_of_pow_lt_pow_left₀ 4 (by positivity) (by simpa using b2)
  have l1 : A < B + 2 := by
    have : (A:ℝ) < B + 2 := by linarith
    exact_mod_cast this
  have l2 : B < A + 2 := by
    have : (B:ℝ) < A + 2 := by linarith
    exact_mod_cast this
  have hne : A ≠ B := by rintro rfl; simp at hAB; omega
  have hcAB : c = A * B := by
    have h3 : g.eval (c+1) * h.eval (c+1) = c^4 := by rw [← eval_mul, e]; exact (Q_eval c 4).1
    rw [eA, eB, ← mul_pow] at h3
    exact ((pow_left_inj₀ (by positivity) (by omega) (by norm_num : (3+1) ≠ 0)).1 h3).symm
  have ev : ∀ y : ℤ, (y^2 + g.coeff 1 * y + g.coeff 0) * (y^2 + h.coeff 1 * y + h.coeff 0)
      = y^4 - y^3 - 3*c*y^2 + 2*c*y + c^2 := by
    intro y
    rw [← quad_eval g hg dg, ← quad_eval h hh dh, ← eval_mul, e]
    simp [Q]; ring
  rw [quad_eval g hg dg] at eA; rw [quad_eval h hh dh] at eB
  have u1 : g.coeff 1 + h.coeff 1 = -1 := by
    have := ev 2; have := ev 1; have := ev (-1); have := ev (-2); linarith
  have v1 : g.coeff 0 * h.coeff 0 = c^2 := by have := ev 0; linarith
  rcases (by omega : B = A + 1 ∨ A = B + 1) with h' | h'
  · refine four_core c A _ _ _ _ (by rw [hcAB, h']; push_cast; ring) (by omega) u1 v1 eA ?_
    rw [eB, h']; push_cast; ring
  · refine four_core c B _ _ _ _ (by rw [hcAB, h']; push_cast; ring) (by omega)
      (by linarith : h.coeff 1 + g.coeff 1 = -1) (by linarith : h.coeff 0 * g.coeff 0 = c^2) eB ?_
    rw [eA, h']; push_cast; ring

/-- `s = 5`. -/
lemma five (c : ℤ) (hc : 4 ≤ c) (d g h : ℤ[X]) (e : d * g * h = Q c 5) (hd : d.Monic)
    (hg : g.Monic) (hh : h.Monic)
    (dd : d.natDegree = 1) (dg : g.natDegree = 2) (dh : h.natDegree = 2) : False := by
  have hc' : (4:ℝ) ≤ c := by exact_mod_cast hc
  set r := √(c:ℝ)
  have hrc : r^2 = c := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : 2 ≤ r := by nlinarith
  obtain ⟨D, hD, eD, -, -⟩ := power_value c hc r hr0 hrc 4 d (g*h) (by rw [← e]; ring) hd (.inl dd)
  obtain ⟨A, hA, eA, a1, a2⟩ := power_value c hc r hr0 hrc 4 g (d*h) (by rw [← e]; ring) hg (.inr dg)
  obtain ⟨B, hB, eB, b1, b2⟩ := power_value c hc r hr0 hrc 4 h (d*g) (by rw [← e]; ring) hh (.inr dh)
  have k1 := coprime_factors c 4 d (g*h) (by rw [← e]; ring)
  have k2 := coprime_factors c 4 g (d*h) (by rw [← e]; ring)
  rw [eval_mul, Int.natAbs_mul] at k1 k2
  have cDA := cop_pow (Nat.Coprime.coprime_mul_right_right k1) eD eA
  have cDB := cop_pow (Nat.Coprime.coprime_mul_left_right k1) eD eB
  have cAB := cop_pow (Nat.Coprime.coprime_mul_left_right k2) eA eB
  have hcAB : c = D * A * B := by
    have h3 : d.eval (c+1) * g.eval (c+1) * h.eval (c+1) = c^5 := by
      rw [← eval_mul, ← eval_mul, e]; exact (Q_eval c 5).1
    rw [eD, eA, eB, ← mul_pow, ← mul_pow] at h3
    exact ((pow_left_inj₀ (by positivity) (by omega) (by norm_num : (4+1) ≠ 0)).1 h3).symm
  have hcR : (c:ℝ) = D * A * B := by rw [hcAB]; push_cast; ring
  rw [dg] at a1 a2; rw [dh] at b1 b2
  rcases lt_trichotomy A B with h' | h' | h'
  · exact finite_five hr hD hA h' (by rw [hrc, hcR]; push_cast; ring) cDA cDB cAB
      (by simpa using a1) (by simpa using b2)
  · subst h'; simp at cAB; omega
  · exact finite_five hr hD hB h' (by rw [hrc, hcR]; push_cast; ring) cDB cDA cAB.symm
      (by simpa using b1) (by simpa using a2)

lemma natDegree_list (l : List ℤ[X]) (h : ∀ g ∈ l, g.Monic) :
    l.prod.Monic ∧ l.prod.natDegree = (l.map natDegree).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (fun g hg => h g (by simp [hg]))
    have ha := h a (by simp)
    exact ⟨by simpa using ha.mul h1, by simp [ha.natDegree_mul h1, h2]⟩

/-- `Q c s` is never a product of monic integer polynomials of degree 1 and 2. -/
theorem no_small_factors (c : ℤ) (hc : 4 ≤ c) (s : ℕ) (hs : 3 ≤ s) (l : List ℤ[X])
    (hl : ∀ g ∈ l, g.Monic ∧ (g.natDegree = 1 ∨ g.natDegree = 2)) (e : l.prod = Q c s) : False := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t+1 := ⟨s-1, by omega⟩
  have hdeg : (l.map natDegree).sum = t+1 := by
    rw [← Q_deg c (t+1), ← e]
    exact (natDegree_list l (fun g hg => (hl g hg).1)).2.symm
  match l, hl, e, hdeg with
  | [], _, _, h => simp at h
  | [a], hl, _, h => simp at h; have := (hl a (by simp)).2; omega
  | [a, b], hl, e, h =>
    obtain ⟨ma, da⟩ := hl a (by simp); obtain ⟨mb, db⟩ := hl b (by simp)
    simp at h e
    rcases da with da | da <;> rcases db with db | db
    · omega
    · obtain rfl : t = 2 := by omega
      exact three c hc a b e ma da
    · obtain rfl : t = 2 := by omega
      exact three c hc b a (by rw [← e]; ring) mb db
    · obtain rfl : t = 3 := by omega
      exact four c hc a b e ma mb da db
  | a :: b :: d :: l', hl, e, h =>
    obtain ⟨ma, da⟩ := hl a (by simp); obtain ⟨mb, db⟩ := hl b (by simp)
    obtain ⟨md, dd⟩ := hl d (by simp)
    simp only [List.prod_cons] at e
    have n1 := no_two_linear c hc t hs a b (d * l'.prod) (by rw [← e]; ring) ma mb
    have n2 := no_two_linear c hc t hs a d (b * l'.prod) (by rw [← e]; ring) ma md
    have n3 := no_two_linear c hc t hs b d (a * l'.prod) (by rw [← e]; ring) mb md
    by_cases h6 : 6 ≤ t+1
    · have q1 := no_two_quadratic c hc t h6 a b (d * l'.prod) (by rw [← e]; ring) ma mb
      have q2 := no_two_quadratic c hc t h6 a d (b * l'.prod) (by rw [← e]; ring) ma md
      have q3 := no_two_quadratic c hc t h6 b d (a * l'.prod) (by rw [← e]; ring) mb md
      rcases da with da | da <;> rcases db with db | db <;> rcases dd with dd | dd <;> tauto
    · match l', hl, e, h with
      | [], _, e, h =>
        simp at e h
        rcases da with da | da <;> rcases db with db | db <;> rcases dd with dd | dd <;>
          first
          | exact n1 da db
          | exact n2 da dd
          | exact n3 db dd
          | (obtain rfl : t = 4 := by omega
             first
             | exact five c hc a b d (by rw [← e]; ring) ma mb md da db dd
             | exact five c hc b a d (by rw [← e]; ring) mb ma md db da dd
             | exact five c hc d a b (by rw [← e]; ring) md ma mb dd da db)
          | omega
      | f :: l'', hl, _, h =>
        have df := (hl f (by simp)).2
        simp at h
        rcases da with da | da <;> rcases db with db | db <;> rcases dd with dd | dd <;>
          first
          | exact n1 da db
          | exact n2 da dd
          | exact n3 db dd
          | omega

/-- Every monic integer polynomial is a product of monic irreducible ones. -/
lemma monic_factor : ∀ (n : ℕ) (f : ℤ[X]), f.Monic → f.natDegree ≤ n →
    ∃ l : List ℤ[X], (∀ g ∈ l, g.Monic ∧ Irreducible g) ∧ l.prod = f
  | 0, f, hf, hd => ⟨[], by simp, by
      simp [hf.natDegree_eq_zero.1 (by omega)]⟩
  | (n+1), f, hf, hd => by
    by_cases h1 : f = 1
    · exact ⟨[], by simp, by simp [h1]⟩
    by_cases hi : Irreducible f
    · exact ⟨[f], by simp [hf, hi], by simp⟩
    rw [hf.irreducible_iff_natDegree] at hi
    push Not at hi
    obtain ⟨a, b, ma, mb, hab, ha, hb⟩ := hi h1
    have hdg : a.natDegree + b.natDegree = f.natDegree := by rw [← hab, ma.natDegree_mul mb]
    obtain ⟨la, h2, h3⟩ := monic_factor n a ma (by omega)
    obtain ⟨lb, h4, h5⟩ := monic_factor n b mb (by omega)
    refine ⟨la ++ lb, ?_, by rw [List.prod_append, h3, h5, hab]⟩
    intro g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h2 g hg
    · exact h4 g hg

/-- **Odd levels from 7 up.** For `c = (k-1)(l-1) ≥ 4` and `s ≥ 3` the level `2s+1` polynomial has
an irreducible factor of degree at least 3 over `ℤ` (hence over `ℚ`, by Gauss's lemma). -/
theorem odd_level_factor (c : ℤ) (hc : 4 ≤ c) (s : ℕ) (hs : 3 ≤ s) :
    ∃ g : ℤ[X], g.Monic ∧ Irreducible g ∧ g ∣ Q c s ∧ 3 ≤ g.natDegree := by
  obtain ⟨l, h1, h2⟩ := monic_factor _ (Q c s) (Q_monic c s) le_rfl
  by_contra hno
  push Not at hno
  refine no_small_factors c hc s hs l (fun g hg => ⟨(h1 g hg).1, ?_⟩) h2
  have h3 := hno g (h1 g hg).1 (h1 g hg).2 (h2 ▸ List.dvd_prod hg)
  have h4 : g.natDegree ≠ 0 := fun h0 =>
    (h1 g hg).2.ne_one ((h1 g hg).1.natDegree_eq_zero.1 h0)
  omega

end TwoSided
