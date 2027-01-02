import ExtremalCovers.NoHigh

/-! **Theorem 2.** Which levels occur. -/

open Real Polynomial

namespace ExtremalCovers

/-- `S` behaves like the new part of a covering that is extremal at level `m`, over the field `K`:
`F_m(S) = 0`, and the traces of `F_1(S), …, F_{m-1}(S)` vanish (no short closed walks). -/
def ExtremalMatrix {K : Type*} [Field K] [Algebra ℝ K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (m : ℕ) (S : Matrix ι ι K) : Prop :=
  aeval S (treeP q m) = 0 ∧ ∀ j, 1 ≤ j → j < m → (aeval S (treeP q j)).trace = 0

/-- the square of each root is rational -/
lemma sq_rat {K : Type*} [Field K] [Algebra ℝ K] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q m : ℕ} (hq : 2 ≤ q) (S : Matrix ι ι K) (h : ExtremalMatrix (q : ℝ) (m + 2) S) {x : ℝ}
    (hx : ev q x (m + 2) = 0) : ∃ a : ℚ, x ^ 2 = a := by
  have q0 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨r, hr⟩ := multiplicity (by linarith) S h.1 (fun j a b => h.2 j a (by omega)) hx
  have h1 := root_sq (by linarith) hx
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  generalize (ker (q : ℝ) x (m + 1 + 1)).eval x = κ at *
  have hr0 : (r : ℝ) ≠ 0 := by rintro h; rw [h, zero_mul] at hr; linarith
  have hk : κ = Fintype.card ι / r := by rw [← hr]; field_simp
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd : 2 * ((m : ℝ) + 2) - (q + 1) * κ ≠ 0 := by
    intro h2
    have : 0 < (m + 2) * ((q : ℝ) - 1) ^ 2 + (q + 1) * (q - 1) := by
      have : 0 < (q : ℝ) - 1 := by linarith
      positivity
    nlinarith
  refine ⟨(2 * ((m + 2) * (q + 1) ^ 2 + (q + 1) * (q - 1)) - 4 * q * (q + 1) * (Fintype.card ι / r))
    / (2 * (m + 2) - (q + 1) * (Fintype.card ι / r)), ?_⟩
  push_cast
  rw [← hk, eq_div_iff hd]
  linear_combination h1

/-- a rational root of the reduced polynomial is an integer -/
lemma int_root {q α β : ℤ} {j : ℕ} {a : ℚ} (h : aeval (a : ℝ) (AA q α β j) = 0) :
    ∃ t : ℤ, (a : ℝ) = t ∧ (AA q α β j).eval t = 0 := by
  have h1 : aeval a (AA q α β j) = 0 := by
    have : aeval (algebraMap ℚ ℝ a) (AA q α β j) = 0 := h
    rw [aeval_algebraMap_apply] at this
    exact (algebraMap ℚ ℝ).injective (by rw [this, map_zero])
  obtain ⟨t, ht⟩ := isInteger_of_is_root_of_monic (AA_monic q α β j).1 h1
  have ht' : a = t := by rw [← ht]; rfl
  refine ⟨t, by rw [ht']; push_cast; rfl, ?_⟩
  rw [ht', show ((t : ℤ) : ℚ) = algebraMap ℤ ℚ t from rfl, aeval_algebraMap_apply] at h1
  have := (algebraMap ℤ ℚ).injective_int (by rw [h1, map_zero] : algebraMap ℤ ℚ _ = algebraMap ℤ ℚ 0)
  simpa [aeval_def] using this

/-- for every level: a uniform reduced polynomial -/
lemma reduced (q : ℤ) (m : ℕ) : ∃ α β' : ℤ, ∃ j : ℕ, (q ∣ α - 1) ∧ ∀ x : ℝ, x ≠ 0 →
    ev q x (m + 2) = 0 → aeval (x ^ 2) (AA q α (q * β') (j + 1)) = 0 := by
  rcases Nat.even_or_odd' m with ⟨j, h | h⟩
  · refine ⟨q + 1, q + 1, j, ⟨1, by ring⟩, fun x _ hx => ?_⟩
    rw [← AA_even, ← hx, h]; ring_nf
  · refine ⟨2 * q + 1, q, j, ⟨2, by ring⟩, fun x hx0 hx => ?_⟩
    have := AA_odd q x j
    rw [show 2 * (j + 1) + 1 = m + 2 by omega, hx, sq q] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hx0

/-- coprime denominators -/
lemma den_coprime {q : ℕ} (hq : 0 < q) {α β' : ℤ} (hα : (q : ℤ) ∣ α - 1) {j : ℕ} {t t' : ℕ}
    (hne : t ≠ t') (h : (AA q α (q * β') (j + 1)).eval (t : ℤ) = 0)
    (h' : (AA q α (q * β') (j + 1)).eval (t' : ℤ) = 0) : Nat.Coprime (den q t) (den q t') := by
  have main : ∀ p : ℕ, p.Prime → p ∣ q → ∀ s : ℕ, (AA q α (q * β') (j + 1)).eval (s : ℤ) = 0 → p ∣ s →
      ¬ p ∣ den q s := by
    intro p hp hpq s hs hps hd
    obtain ⟨v, hv1, hv2⟩ : ∃ v, p ^ v ∣ q ∧ ¬ p ^ (v + 1) ∣ q :=
      ⟨q.factorization p, Nat.ordProj_dvd q p, Nat.pow_succ_factorization_not_dvd hq.ne' hp⟩
    have h1 : p ^ v ∣ s := by
      have := root_val (Nat.prime_iff_prime_int.1 hp)
        ((Int.natCast_dvd_natCast.2 hpq).trans hα) hs (Int.natCast_dvd_natCast.2 hps) v
        (by exact_mod_cast hv1)
      exact_mod_cast this
    have h2 : p ^ v ∣ Nat.gcd s q := Nat.dvd_gcd h1 hv1
    apply hv2
    rw [pow_succ, ← Nat.mul_div_cancel' (Nat.gcd_dvd_right s q)]
    exact mul_dvd_mul h2 hd
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  haveI := Fact.mk hp
  have hpq : p ∣ q := h2.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
  have hpq' : (p : ℤ) ∣ q := Int.natCast_dvd_natCast.2 hpq
  rcases unit_root_unique hpq' (hpq'.trans hα) (by exact_mod_cast hne : (t : ℤ) ≠ t') h h' with h3 | h3
  · exact main p hp hpq t h (Int.natCast_dvd_natCast.1 h3) h2
  · exact main p hp hpq t' h' (Int.natCast_dvd_natCast.1 h3) h1

/-- all the located roots at once -/
lemma all_roots {K : Type*} [Field K] [Algebra ℝ K] {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q m : ℕ} (hq : 2 ≤ q) (S : Matrix ι ι K) (h : ExtremalMatrix (q : ℝ) (m + 2) S) :
    ∃ (φ : ℕ → ℝ) (t : ℕ → ℕ), ∀ i, 1 ≤ i → 2 * i < m + 3 → 0 < φ i ∧ φ i < π / 2 ∧
      Loc q (m + 3) i (φ i) ∧ (t i : ℝ) = q * (2 + 2 * cos (2 * φ i)) ∧
      ∃ x : ℝ, x ≠ 0 ∧ x ^ 2 = t i ∧ ev q x (m + 2) = 0 := by
  have q0 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi := pi_pos
  obtain ⟨α, β', j, -, hred⟩ := reduced q m
  have each : ∀ i, ∃ (φ : ℝ) (t : ℕ), 1 ≤ i → 2 * i < m + 3 → 0 < φ ∧ φ < π / 2 ∧
      Loc q (m + 3) i φ ∧ (t : ℝ) = q * (2 + 2 * cos (2 * φ)) ∧
      ∃ x : ℝ, x ≠ 0 ∧ x ^ 2 = t ∧ ev q x (m + 2) = 0 := by
    intro i
    by_cases hi : 1 ≤ i ∧ 2 * i < m + 3
    swap
    · exact ⟨0, 0, fun a b => absurd ⟨a, b⟩ hi⟩
    obtain ⟨φ, h1, h2, h3⟩ := locate q0 hi.1 hi.2
    have n0 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
    have i0 : (1 : ℝ) ≤ i := by exact_mod_cast hi.1
    have h4 : 0 < φ := by
      refine lt_of_le_of_lt ?_ h1
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) n0]
      have : (1 : ℝ) * 1 ≤ i * (2 * q) := mul_le_mul i0 (by linarith) (by norm_num) (by linarith)
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ π * ((m + 3 : ℕ) : ℝ))
      linarith
    have h5 : φ < π / 2 := by
      refine h2.trans ?_
      rw [div_lt_div_iff₀ n0 (by norm_num)]
      have : (2 : ℝ) * i < ((m + 3 : ℕ) : ℝ) := by exact_mod_cast hi.2
      nlinarith
    have h6 := root_of_angle (by linarith : (0 : ℝ) < q) (m := m + 1) h4 h5 h3
    set x := 2 * √(q : ℝ) * cos φ with hx
    have x0 : 0 < x := by
      have := cos_pos_of_mem_Ioo ⟨by linarith, h5⟩
      have : 0 < √(q : ℝ) := sqrt_pos.2 (by linarith)
      positivity
    have hx2 : x ^ 2 = q * (2 + 2 * cos (2 * φ)) := by
      rw [hx, mul_pow, mul_pow, sq_sqrt (by linarith), cos_two_mul]; ring
    obtain ⟨a, ha⟩ := sq_rat hq S h h6
    have h7 := hred x x0.ne' (by exact_mod_cast h6)
    rw [ha] at h7
    obtain ⟨t, ht, -⟩ := int_root h7
    have t0 : 0 ≤ t := by
      have : (0 : ℝ) ≤ t := by rw [← ht, ← ha]; positivity
      exact_mod_cast this
    obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le t0
    have e : x ^ 2 = (t' : ℝ) := by rw [ha, ht]; simp
    exact ⟨φ, t', fun _ _ => ⟨h4, h5, ⟨h1, h2⟩, by rw [← e, hx2], x, x0.ne', e, h6⟩⟩
  choose φ t H using each
  exact ⟨φ, t, H⟩

/-- **Theorem 2, first half.** With degree `q + 1 ≥ 3`, no level above 4 occurs. -/
theorem level_le_four {K : Type*} [Field K] [Algebra ℝ K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {q m : ℕ} (hq : 2 ≤ q) (S : Matrix ι ι K) (h : ExtremalMatrix (q : ℝ) m S) :
    m ≤ 4 := by
  by_contra hm
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hpi := pi_pos
  have q0 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨φ, t, H⟩ := all_roots hq S h
  have anti : ∀ i j, 1 ≤ i → i < j → 2 * j < m + 3 → t j < t i := by
    intro i j a b c
    obtain ⟨i1, i2, i3, i4, -⟩ := H i a (by omega)
    obtain ⟨j1, j2, j3, j4, -⟩ := H j (by omega) c
    have hlt : φ i < φ j := by
      refine i3.2.trans (lt_of_le_of_lt ?_ j3.1)
      have n0 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
      have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast b
      have e : (j : ℝ) * π / (m + 3 : ℕ) - π / (2 * (m + 3 : ℕ) * q)
          = (j - 1 / (2 * q)) * π / (m + 3 : ℕ) := by field_simp
      rw [e]
      have : 1 / (2 * (q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      gcongr
      linarith
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ 2 * φ i) (by linarith) (by linarith : 2 * φ i < 2 * φ j)
    have : (t j : ℝ) < t i := by rw [i4, j4]; nlinarith
    exact_mod_cast this
  by_cases h8 : 8 ≤ m + 3
  · obtain ⟨α, β', j, hα, hred⟩ := reduced q m
    have hroot : ∀ i, 1 ≤ i → 2 * i < m + 3 → (AA q α (q * β') (j + 1)).eval (t i : ℤ) = 0 := by
      intro i a b
      obtain ⟨-, -, -, -, x, x0, x1, x2⟩ := H i a b
      have := hred x x0 (by exact_mod_cast x2)
      rw [x1] at this
      obtain ⟨s, hs, hs'⟩ := int_root (a := (t i : ℚ)) (by simpa using this)
      have : (t i : ℤ) = s := by
        have : ((t i : ℤ) : ℝ) = s := by rw [← hs]; simp
        exact_mod_cast this
      rw [this]; exact hs'
    refine core (n := m + 3) hq (by omega) (fun i a b => (H i a b).1) (fun i a b => (H i a b).2.1)
      (fun i a b => (H i a b).2.2.1) (fun i a b => (H i a b).2.2.2.1) ?_
    intro i j' a b c d e
    refine den_coprime (by omega) hα ?_ (hroot i a b) (hroot j' c d)
    rcases lt_or_gt_of_ne e with e | e
    · exact (anti i j' a e d).ne'
    · exact (anti j' i c e b).ne
  have hcase : m = 3 ∨ m = 4 := by omega
  rcases hcase with rfl | rfl
  · obtain ⟨-, -, -, -, x, x0, x1, x2⟩ := H 1 (by omega) (by omega)
    have e := AA_odd q x 1
    rw [show 2 * (1 + 1) + 1 = 3 + 2 from rfl, show 1 + 1 = 2 from rfl, AA_two, x1] at e
    rw [show (((q : ℤ) : ℝ)) = (q : ℝ) from by simp, x2] at e
    have e := (mul_eq_zero.1 e.symm).resolve_left x0
    push_cast at e
    have e' : ((2 * (t 1 : ℤ) - 4 * q - 1) ^ 2 : ℤ) = (2 * q) ^ 2 + 1 := by
      have : ((2 * (t 1 : ℝ) - 4 * q - 1) ^ 2) = (2 * q) ^ 2 + 1 := by linear_combination 4 * e
      exact_mod_cast this
    have a1 : |2 * (q : ℤ)| < |2 * (t 1 : ℤ) - 4 * q - 1| := by
      rw [← sq_lt_sq, e']; linarith
    have a2 : |2 * (t 1 : ℤ) - 4 * q - 1| < |2 * (q : ℤ) + 1| := by
      rw [← sq_lt_sq, e']; nlinarith
    rw [abs_of_nonneg (by omega)] at a1
    rw [abs_of_nonneg (by omega : 0 ≤ 2 * (q : ℤ) + 1)] at a2
    omega
  · have cub : ∀ i, 1 ≤ i → 2 * i < 4 + 3 → ((t i : ℤ) ^ 3 - (5 * q + 1) * t i ^ 2
        + (6 * q ^ 2 + 3 * q) * t i - q ^ 2 * (q + 1) : ℤ) = 0 := by
      intro i a b
      obtain ⟨-, -, -, -, x, x0, x1, x2⟩ := H i a b
      have e := AA_even q x 2
      rw [show 2 * (2 + 1) = 4 + 2 from rfl, show 2 + 1 = 0 + 3 from rfl, AA_rec,
        show 0 + 2 = 2 from rfl, show 0 + 1 = 1 from rfl, AA_two, AA_one, x1,
        show (((q : ℤ) : ℝ)) = (q : ℝ) from by simp, x2] at e
      push_cast at e
      have : ((t i : ℝ) ^ 3 - (5 * q + 1) * t i ^ 2
        + (6 * q ^ 2 + 3 * q) * t i - q ^ 2 * (q + 1) : ℝ) = 0 := by linear_combination -e
      exact_mod_cast this
    have l12 := anti 1 2 (by omega) (by omega) (by omega)
    have l23 := anti 2 3 (by omega) (by omega) (by omega)
    have c1 := cub 1 (by omega) (by omega)
    have c2 := cub 2 (by omega) (by omega)
    have c3 := cub 3 (by omega) (by omega)
    obtain ⟨a, ha⟩ : ∃ a : ℤ, a = t 1 := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ a : ℤ, a = t 2 := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ a : ℤ, a = t 3 := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ a : ℤ, a = q := ⟨_, rfl⟩
    rw [← ha, ← hQ] at c1
    rw [← hb, ← hQ] at c2
    rw [← hc, ← hQ] at c3
    have hab : a - b ≠ 0 := by omega
    have hbc : b - c ≠ 0 := by omega
    have hac : a - c ≠ 0 := by omega
    have s1 : a ^ 2 + a * b + b ^ 2 - (5 * Q + 1) * (a + b) + (6 * Q ^ 2 + 3 * Q) = 0 :=
      mul_left_cancel₀ hab (by linear_combination c1 - c2)
    have s2 : a ^ 2 + a * c + c ^ 2 - (5 * Q + 1) * (a + c) + (6 * Q ^ 2 + 3 * Q) = 0 :=
      mul_left_cancel₀ hac (by linear_combination c1 - c3)
    have s3 : a + b + c - (5 * Q + 1) = 0 :=
      mul_left_cancel₀ hbc (by linear_combination s1 - s2)
    have v1 : c = 5 * Q + 1 - a - b := by linarith
    have disc : ((a - b) * (b - c) * (a - c)) ^ 2
        = Q ^ 2 * (49 * Q ^ 4 + 28 * Q ^ 3 + 18 * Q ^ 2 + 8 * Q + 5) := by
      have v2 : a * b + b * c + c * a = 6 * Q ^ 2 + 3 * Q := by rw [v1]; linear_combination -s1
      have v3 : a * b * c = Q ^ 2 * (Q + 1) := by linear_combination a * v2 - a ^ 2 * s3 * 1 + c1 * 1 - 0 * s1
      have gen : ((a - b) * (b - c) * (a - c)) ^ 2
          = (a + b + c) ^ 2 * (a * b + b * c + c * a) ^ 2 - 4 * (a * b + b * c + c * a) ^ 3
            - 4 * (a + b + c) ^ 3 * (a * b * c) + 18 * (a + b + c) * (a * b + b * c + c * a) * (a * b * c)
            - 27 * (a * b * c) ^ 2 := by ring
      rw [gen, v2, v3, show a + b + c = 5 * Q + 1 by linarith]; ring
    have Q2 : 2 ≤ Q := by omega
    obtain ⟨d, hd⟩ : Q ∣ (a - b) * (b - c) * (a - c) := by
      rw [← Int.pow_dvd_pow_iff (two_ne_zero)]; exact ⟨_, disc⟩
    rw [hd, mul_pow] at disc
    have disc := mul_left_cancel₀ (by positivity : Q ^ 2 ≠ 0) disc
    have a1 : |7 * Q ^ 2 + 2 * Q + 1| < |d| := by rw [← sq_lt_sq, disc]; nlinarith
    have a2 : |d| < |7 * Q ^ 2 + 2 * Q + 2| := by rw [← sq_lt_sq, disc]; nlinarith
    rw [abs_of_nonneg (by nlinarith)] at a1
    rw [abs_of_nonneg (by nlinarith : 0 ≤ 7 * Q ^ 2 + 2 * Q + 2)] at a2
    omega

/-- **Theorem 2, second half.** Level 4 needs `5q^2+2q+1` to be a square. -/
theorem level_four_square {K : Type*} [Field K] [Algebra ℝ K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {q : ℕ} (hq : 2 ≤ q) (S : Matrix ι ι K) (h : ExtremalMatrix (q : ℝ) 4 S) :
    ∃ s : ℕ, 5 * q ^ 2 + 2 * q + 1 = s ^ 2 := by
  obtain ⟨φ, t, H⟩ := all_roots (m := 2) hq S h
  obtain ⟨-, -, -, -, x, x0, x1, x2⟩ := H 1 (by omega) (by omega)
  have e := AA_even q x 1
  rw [show 2 * (1 + 1) = 2 + 2 from rfl, show 1 + 1 = 2 from rfl, AA_two, x1,
    show (((q : ℤ) : ℝ)) = (q : ℝ) from by simp, x2] at e
  push_cast at e
  refine ⟨(2 * (t 1 : ℤ) - 3 * q - 1).natAbs, ?_⟩
  zify
  rw [sq_abs]
  have : (5 * (q : ℝ) ^ 2 + 2 * q + 1) = (2 * t 1 - 3 * q - 1) ^ 2 := by linear_combination 4 * e
  exact_mod_cast this

end ExtremalCovers
