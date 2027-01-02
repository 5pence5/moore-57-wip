import Mathlib

/-!
# The polynomials of a Moore graph and their roots

`q` is the degree minus one. `W` is the (shifted) Chebyshev sequence, `P` the
sum of the non-backtracking polynomials.
-/

open Finset Real

namespace LargeDiameter

variable {R : Type*} [CommRing R]

def W (q x : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => x * W q x (n + 1) - q * W q x n

lemma W_succ (q x : R) (n : ℕ) : W q x (n + 2) = x * W q x (n + 1) - q * W q x n := rfl

def P (q x : R) : ℕ → R
  | 0 => 1
  | 1 => x + 1
  | n + 2 => x * P q x (n + 1) - q * P q x n

lemma P_eq (q x : R) (n : ℕ) : P q x n = W q x (n + 1) + W q x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P, W]
  | one => simp [P, W]
  | more n h1 h2 => rw [P, h1, h2, W_succ q x (n + 1), W_succ q x n]; ring

lemma map_P {S : Type*} [CommRing S] (f : R →+* S) (q x : R) (n : ℕ) :
    f (P q x n) = P (f q) (f x) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P]
  | more n h1 h2 => simp [P, h1, h2]

/-- `T q x y n * (y - x) = P q y n - P q x n`, expanded in `P q y j`. -/
def T (q x y : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => x * T q x y (n + 1) - q * T q x y n + P q y (n + 1)

lemma T_mul (q x y : R) (n : ℕ) : (y - x) * T q x y n = P q y n - P q x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P, T]
  | one => simp [P, T]
  | more n h1 h2 =>
    have : (y - x) * T q x y (n + 2) = x * ((y - x) * T q x y (n + 1))
        - q * ((y - x) * T q x y n) + (y - x) * P q y (n + 1) := by rw [T]; ring
    rw [this, h1, h2, P, P]; ring

lemma map_T {S : Type*} [CommRing S] (f : R →+* S) (q x y : R) (n : ℕ) :
    f (T q x y n) = T (f q) (f x) (f y) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T]
  | more n h1 h2 => simp [T, h1, h2, map_P]

/-- The trace sequence. -/
def Vs (q x : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => x * Vs q x (n + 1) - q * Vs q x n + 1

lemma Vs_mul (q x : R) (n : ℕ) :
    (q + 1 - x) * Vs q x n = 1 + q * W q x n - W q x (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Vs, W]
  | one => simp [Vs, W]; ring
  | more n h1 h2 =>
    have : (q + 1 - x) * Vs q x (n + 2) = x * ((q + 1 - x) * Vs q x (n + 1))
        - q * ((q + 1 - x) * Vs q x n) + (q + 1 - x) := by rw [Vs]; ring
    rw [this, h1, h2, W_succ q x (n + 1), W_succ q x n]; ring

lemma T_diag (q x : R) (n : ℕ) :
    (4 * q - x ^ 2) * T q x x n
      = W q x (n + 1) * (-(n * x) - 2 * n) + W q x n * (2 * (n + 1) * q + (n + 1) * x) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [T, W]
  | one => simp [T, W]; ring
  | more n h1 h2 =>
    have : (4 * q - x ^ 2) * T q x x (n + 2) = x * ((4 * q - x ^ 2) * T q x x (n + 1))
        - q * ((4 * q - x ^ 2) * T q x x n) + (4 * q - x ^ 2) * P q x (n + 1) := by rw [T]; ring
    rw [this, h1, h2, P_eq, W_succ q x (n + 1), W_succ q x n]; push_cast; ring

lemma W_ne {q x : ℝ} (hq : q ≠ 0) (n : ℕ) (h : P q x n = 0) : W q x n ≠ 0 := by
  intro h0
  have h1 : W q x (n + 1) = 0 := by rw [P_eq] at h; linarith
  clear h
  induction n with
  | zero => simp [W] at h1
  | succ n ih =>
    have h2 : W q x n = 0 := by
      have : W q x (n + 2) = x * W q x (n + 1) - q * W q x n := rfl
      rw [h1, h0] at this
      have : q * W q x n = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hq
    exact ih h2 h0

/-! ### Trigonometric form -/

lemma W_trig (r t : ℝ) (n : ℕ) :
    r * (W (r ^ 2) (2 * r * cos t) n * sin t) = r ^ n * sin (n * t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [W]
  | one => simp [W]
  | more n h1 h2 =>
    have e : sin ((n + 2 : ℕ) * t) = 2 * cos t * sin ((n + 1 : ℕ) * t) - sin (n * t) := by
      have a : ((n + 2 : ℕ) : ℝ) * t = (n + 1 : ℕ) * t + t := by push_cast; ring
      have b : (n : ℝ) * t = (n + 1 : ℕ) * t - t := by push_cast; ring
      rw [a, b, sin_add, sin_sub]; ring
    have : r * (W (r ^ 2) (2 * r * cos t) (n + 2) * sin t)
        = 2 * r * cos t * (r * (W (r ^ 2) (2 * r * cos t) (n + 1) * sin t))
          - r ^ 2 * (r * (W (r ^ 2) (2 * r * cos t) n * sin t)) := by rw [W]; ring
    rw [this, h1, h2, e]; ring

lemma exists_root {r : ℝ} (hr : 1 < r) {d i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d) :
    ∃ t, i * π / (d + 1) < t ∧ t < 2 * i * π / (2 * d + 1) ∧
      P (r ^ 2) (2 * r * cos t) d = 0 := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hid' : (i : ℝ) ≤ d := by exact_mod_cast hid
  have hp := pi_pos
  have hab : i * π / (d + 1) < 2 * i * π / (2 * d + 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < i) hp]
  have hbp : 2 * i * π / (2 * d + 1) < π := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have ha0 : 0 < i * π / (d + 1) := by positivity
  set h : ℝ → ℝ := fun t => (-1) ^ i * (r * sin ((d + 1) * t) + sin (d * t)) with hh
  have hc : Continuous h := by fun_prop
  have sq : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  have h1 : h (i * π / (d + 1)) < 0 := by
    have e1 : (d + 1) * (i * π / (d + 1)) = i * π := by field_simp
    have e2 : d * (i * π / (d + 1)) = i * π - i * π / (d + 1) := by field_simp; ring
    have : 0 < sin (i * π / (d + 1)) := sin_pos_of_pos_of_lt_pi ha0 (hab.trans hbp)
    simp only [hh]
    rw [e1, e2, sin_sub, sin_nat_mul_pi, cos_nat_mul_pi]
    have : (-1 : ℝ) ^ i * (r * 0 + (0 * cos (i * π / (d + 1)) - (-1) ^ i * sin (i * π / (d + 1))))
       = - (((-1 : ℝ) ^ i) * (-1) ^ i * sin (i * π / (d + 1))) := by ring
    rw [this, sq]; linarith
  have h2 : 0 < h (2 * i * π / (2 * d + 1)) := by
    set c := i * π / (2 * d + 1) with hcdef
    have hc2 : 2 * i * π / (2 * d + 1) = 2 * c := by rw [hcdef]; ring
    have e0 : (2 * d + 1) * c = i * π := by rw [hcdef]; field_simp
    have e1 : (d + 1) * (2 * c) = i * π + c := by linarith
    have e2 : d * (2 * c) = i * π - c := by linarith
    have hc0 : 0 < c := by positivity
    have : 0 < sin c := sin_pos_of_pos_of_lt_pi hc0 (by linarith [hc2 ▸ hbp])
    simp only [hh]
    rw [hc2, e1, e2, sin_sub, sin_add, sin_nat_mul_pi, cos_nat_mul_pi]
    have : (-1 : ℝ) ^ i * (r * (0 * cos c + (-1) ^ i * sin c) + (0 * cos c - (-1) ^ i * sin c))
       = ((-1 : ℝ) ^ i) * (-1) ^ i * ((r - 1) * sin c) := by ring
    rw [this, sq, one_mul]; exact mul_pos (by linarith) ‹_›
  obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo hab.le hc.continuousOn ⟨h1, h2⟩
  refine ⟨t, ht.1, ht.2, ?_⟩
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi (ha0.trans ht.1) (ht.2.trans hbp)
  have h3 : r * sin ((d + 1) * t) + sin (d * t) = 0 := by
    have := h0
    simp only [hh] at this
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have w1 := W_trig r t (d + 1)
  have w2 := W_trig r t d
  have : r * sin t * P (r ^ 2) (2 * r * cos t) d = 0 := by
    rw [P_eq]
    push_cast at w1
    linear_combination w1 + w2 + r ^ d * h3
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

/-! ### Coefficients -/

open Polynomial in
lemma P_coeff (q : ℤ) (n : ℕ) :
    (∀ m, n < m → (P (C q) X n).coeff m = 0) ∧ (P (C q) X n).coeff n = 1 ∧
      (P (C q) X (n + 1)).coeff n = 1 := by
  have key : ∀ n, (∀ m, n < m → (P (C q) X n).coeff m = 0) ∧ (P (C q) X n).coeff n = 1 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [P, coeff_one]; omega
    | one =>
      refine ⟨fun m hm => ?_, by simp [P, coeff_one]⟩
      simp [P, coeff_X, coeff_one]; omega
    | more n h1 h2 =>
      constructor
      · intro m hm
        obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
        rw [P, coeff_sub, coeff_X_mul, coeff_C_mul, h2.1 _ (by omega), h1.1 _ (by omega)]; simp
      · rw [P, coeff_sub, coeff_X_mul, coeff_C_mul, h2.2, h1.1 _ (by omega)]; simp
  refine ⟨(key n).1, (key n).2, ?_⟩
  induction n with
  | zero => simp [P, coeff_X]
  | succ n ih => rw [P, coeff_sub, coeff_X_mul, coeff_C_mul, ih, (key n).1 _ (by omega)]; simp

open Polynomial in
lemma P_monic (q : ℤ) (n : ℕ) : (P (C q) X n).Monic ∧ (P (C q) X n).natDegree = n := by
  have h := P_coeff q n
  have hd : (P (C q) X n).natDegree = n :=
    le_antisymm (natDegree_le_iff_coeff_eq_zero.2 h.1)
      (le_natDegree_of_ne_zero (by rw [h.2.1]; simp))
  exact ⟨by rw [Monic, leadingCoeff, hd, h.2.1], hd⟩

open Polynomial in
lemma eval_P (q : ℤ) (x : ℝ) (n : ℕ) : aeval x (P (C q) X n) = P (q : ℝ) x n := by
  have := map_P (aeval (R := ℤ) x).toRingHom (C q) X n
  simpa using this

/-- The `d` roots, all of them real, with sum `-1`; opposite ones have negative sum. -/
theorem roots_exist {q : ℕ} (hq : 2 ≤ q) {d : ℕ} (hd : 1 ≤ d) :
    ∃ x : ℕ → ℝ, (∀ i < d, P (q : ℝ) (x i) d = 0 ∧ x i ^ 2 < 4 * q) ∧
      (∀ i < d, x i + x (d - 1 - i) < 0) ∧ ∑ i ∈ range d, x i = -1 ∧
      ∀ y, P (q : ℝ) y d = 0 → ∃ i < d, y = x i := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set r := √(q : ℝ) with hr
  have hr2 : r ^ 2 = q := sq_sqrt (by linarith)
  have hr1 : 1 < r := by rw [hr, lt_sqrt] <;> linarith
  have hp := pi_pos
  have ex : ∀ i, ∃ t, i < d → ((i + 1 : ℕ) * π / (d + 1) < t ∧ t < 2 * (i + 1 : ℕ) * π / (2 * d + 1) ∧
      P (r ^ 2) (2 * r * cos t) d = 0) := by
    intro i
    by_cases hi : i < d
    · obtain ⟨t, h⟩ := exists_root hr1 (Nat.le_add_left 1 i) (show i + 1 ≤ d by omega)
      exact ⟨t, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose t ht using ex
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have tpos : ∀ i < d, 0 < t i := fun i hi => lt_trans (by positivity) (ht i hi).1
  have tlt : ∀ i < d, t i < π := fun i hi => (ht i hi).2.1.trans_le (by
    rw [div_le_iff₀ (by linarith)]
    have : ((i + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hi
    nlinarith)
  have tmono : ∀ i j, i < j → j < d → t i < t j := by
    intro i j hij hj
    refine (ht i (by omega)).2.1.trans_le (le_trans ?_ (ht j hj).1.le)
    have h1 : ((i + 1 : ℕ) : ℝ) + 1 ≤ (j + 1 : ℕ) := by exact_mod_cast (by omega)
    have h2 : ((j + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast hj
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : 2 * ((i + 1 : ℕ) : ℝ) * (d + 1) ≤ (j + 1 : ℕ) * (2 * d + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hp.le]
  have hinj : Set.InjOn (fun i => 2 * r * cos (t i)) (range d : Set ℕ) := by
    intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj
    have h' : cos (t i) = cos (t j) := by
      have : 2 * r ≠ 0 := by positivity
      exact mul_left_cancel₀ this h
    have := injOn_cos ⟨(tpos i hi).le, (tlt i hi).le⟩ ⟨(tpos j hj).le, (tlt j hj).le⟩ h'
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd this (tmono i j h1 hj).ne
    · exact h1
    · exact absurd this (tmono j i h1 hi).ne'
  refine ⟨fun i => 2 * r * cos (t i), ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨by rw [← hr2]; exact (ht i hi).2.2, ?_⟩
    have hs : 0 < sin (t i) := sin_pos_of_pos_of_lt_pi (tpos i hi) (tlt i hi)
    have := sin_sq_add_cos_sq (t i)
    have h3 : cos (t i) ^ 2 < 1 := by nlinarith
    calc (2 * r * cos (t i)) ^ 2 = 4 * (q : ℝ) * cos (t i) ^ 2 := by rw [← hr2]; ring
      _ < 4 * (q : ℝ) * 1 := by gcongr
      _ = _ := by ring
  · intro i hi
    have h1 := (ht i hi).1
    have h2 := (ht (d - 1 - i) (by omega)).1
    have e : ((d - 1 - i + 1 : ℕ) : ℝ) = d - i := by
      have : d - 1 - i + 1 = d - i := by omega
      rw [this, Nat.cast_sub hi.le]
    rw [e] at h2
    have h3 : π < t i + t (d - 1 - i) := by
      have : (i + 1 : ℕ) * π / (d + 1) + (d - i) * π / (d + 1) = π := by
        push_cast; field_simp; ring
      linarith
    have h4 : cos (t (d - 1 - i)) < cos (π - t i) :=
      cos_lt_cos_of_nonneg_of_le_pi (by linarith [tlt i hi]) (tlt _ (by omega)).le (by linarith)
    rw [cos_pi_sub] at h4
    show 2 * r * cos (t i) + 2 * r * cos (t (d - 1 - i)) < 0
    nlinarith
  · open Polynomial in
    set p : ℝ[X] := (P (C (q : ℤ)) X d).map (Int.castRingHom ℝ) with hpdef
    have hm : p.Monic := (P_monic (q : ℤ) d).1.map _
    have hdeg : p.natDegree = d := by rw [hpdef, (P_monic (q : ℤ) d).1.natDegree_map, (P_monic (q : ℤ) d).2]
    have hroot : ∀ i < d, p.IsRoot (2 * r * cos (t i)) := by
      intro i hi
      have := eval_P (q : ℤ) (2 * r * cos (t i)) d
      rw [IsRoot.def, hpdef, eval_map]
      rw [aeval_def] at this
      have h0 := (ht i hi).2.2
      rw [hr2] at h0
      simpa [h0] using this
    have hs : (range d).val.map (fun i => 2 * r * cos (t i)) ≤ p.roots := by
      rw [Multiset.le_iff_subset]
      · intro y hy
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hy
        exact (mem_roots hm.ne_zero).2 (hroot i (by simpa using hi))
      · exact Multiset.Nodup.map_on (fun i hi j hj h => hinj (by simpa using hi) (by simpa using hj) h)
          (range d).nodup
    have hs' : (range d).val.map (fun i => 2 * r * cos (t i)) = p.roots :=
      Multiset.eq_of_le_of_card_le hs (by simpa [hdeg] using p.card_roots')
    have hsplit : p.Splits := by
      rw [splits_iff_card_roots, ← hs', hdeg]; simp
    refine ⟨?_, fun y hy => ?_⟩
    swap
    · have h0 : y ∈ p.roots := by
        refine (mem_roots hm.ne_zero).2 ?_
        have := eval_P (q : ℤ) y d
        rw [aeval_def] at this
        rw [IsRoot.def, hpdef, eval_map]
        simpa [hy] using this
      rw [← hs'] at h0
      obtain ⟨i, hi, h⟩ := Multiset.mem_map.1 h0
      exact ⟨i, by simpa using hi, h.symm⟩
    have := hsplit.nextCoeff_eq_neg_sum_roots_of_monic hm
    rw [← hs'] at this
    have hn : p.nextCoeff = 1 := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      rw [nextCoeff_of_natDegree_pos (by omega), hdeg, hpdef, coeff_map, Nat.add_sub_cancel,
        (P_coeff (q : ℤ) e).2.2]
      simp
    rw [hn] at this
    change ((range d).val.map (fun i => 2 * r * cos (t i))).sum = -1
    linarith

/-- If all roots are whole numbers then `d ≤ 2`. -/
theorem le_two {d : ℕ} (x : ℕ → ℝ) (h1 : ∀ i < d, x i + x (d - 1 - i) < 0)
    (h2 : ∑ i ∈ range d, x i = -1) (h3 : ∀ i < d, ∃ z : ℤ, x i = z) : d ≤ 2 := by
  have h4 : ∀ i ∈ range d, x i + x (d - 1 - i) ≤ -1 := by
    intro i hi
    rw [mem_range] at hi
    obtain ⟨a, ha⟩ := h3 i hi
    obtain ⟨b, hb⟩ := h3 (d - 1 - i) (by omega)
    have := h1 i hi
    rw [ha, hb] at this ⊢
    have : a + b < 0 := by exact_mod_cast this
    exact_mod_cast (by omega : a + b ≤ -1)
  have h5 := sum_le_sum h4
  rw [sum_add_distrib, sum_range_reflect (fun i => x i) d, h2] at h5
  simp at h5
  have : (d : ℝ) ≤ 2 := by linarith
  exact_mod_cast this

/-- Two different values with the same multiplicity formula. -/
theorem same_mult {q d x y : ℝ} (hq : 1 < q) (hxy : x ≠ y)
    (h : (q + 1 - x) * ((2 * d + 1) * x + 2 * (d + 1) * q + 2 * d) * (4 * q - y ^ 2)
       = (q + 1 - y) * ((2 * d + 1) * y + 2 * (d + 1) * q + 2 * d) * (4 * q - x ^ 2)) :
    (2 * d * (q - 1) + 2 * q) * (x + y) = 4 * q + x * y := by
  have : (x - y) * (q - 1) * ((2 * d * (q - 1) + 2 * q) * (x + y) - (4 * q + x * y)) = 0 := by
    linear_combination h
  have h2 := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (sub_ne_zero.2 hxy) (by linarith))
  linarith

/-- Such a pair cannot have a whole number as its sum once `d ≥ 3`. -/
theorem no_pair {q d x y : ℝ} (hq : 2 ≤ q) (hd : 3 ≤ d) (hx : x ^ 2 < 4 * q) (hy : y ^ 2 < 4 * q)
    (h : (2 * d * (q - 1) + 2 * q) * (x + y) = 4 * q + x * y) (s : ℤ) (hs : x + y = s) : False := by
  have h0 : 0 < 4 * q + x * y := by nlinarith [sq_nonneg (x + y)]
  have hN : 8 * q - 6 ≤ 2 * d * (q - 1) + 2 * q := by nlinarith
  have hpos : 0 < x + y := by
    by_contra hc
    push Not at hc
    nlinarith
  have h1 : (1 : ℝ) ≤ s := by
    rw [hs] at hpos
    exact_mod_cast (by exact_mod_cast hpos : (0 : ℤ) < s)
  rw [← hs] at h1
  have h2 : (x + y) ^ 2 < 16 * q := by nlinarith [sq_nonneg (x - y)]
  have h3 : x + y < 16 * q := by nlinarith
  have h4 : (8 * q - 6) * (x + y) ≤ 4 * q + x * y := by rw [← h]; gcongr
  nlinarith [sq_nonneg (x - y), mul_nonneg (by linarith : (0 : ℝ) ≤ x + y - 1) (by linarith : (0 : ℝ) ≤ 16 * q - (x + y))]

end LargeDiameter
