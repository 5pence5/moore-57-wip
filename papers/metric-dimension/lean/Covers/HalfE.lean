import Mathlib

/-! # Diameter three beats the square root: whole and non-whole eigenvalues -/

open Polynomial

namespace Half

/-- a rational root of a monic cubic with whole coefficients is whole -/
lemma whole_root {E₁ E₂ E₃ : ℤ} {q : ℚ} (h : q ^ 3 - E₁ * q ^ 2 + E₂ * q - E₃ = 0) : ∃ e : ℤ, (e : ℚ) = q := by
  have : IsIntegral ℤ q := by
    refine ⟨X ^ 3 - C E₁ * X ^ 2 + C E₂ * X - C E₃, by monicity!, ?_⟩
    simpa [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, -eq_intCast, -map_intCast] using h
  obtain ⟨e, he⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  exact ⟨e, by simpa using he⟩

/-- a polynomial of degree two with rational coefficients that vanishes at a root of a cubic
without rational roots is zero; only the first coefficient is needed -/
lemma lead_zero {E₁ E₂ E₃ : ℤ} (hno : ∀ e : ℤ, e ^ 3 - E₁ * e ^ 2 + E₂ * e - E₃ ≠ 0) {θ : ℝ}
    (hθ : θ ^ 3 - E₁ * θ ^ 2 + E₂ * θ - E₃ = 0) {A B D : ℤ}
    (hq : (A : ℝ) * θ ^ 2 + B * θ + D = 0) : A = 0 := by
  set p : ℚ[X] := X ^ 3 - C (E₁:ℚ) * X ^ 2 + C (E₂:ℚ) * X - C (E₃:ℚ) with hp
  have hm : p.Monic := by rw [hp]; monicity!
  have hd : p.natDegree = 3 := by rw [hp]; compute_degree!
  have hirr : Irreducible p := by
    refine (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr ?_
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    have h1 : q ^ 3 - E₁ * q ^ 2 + E₂ * q - E₃ = 0 := by
      have := (mem_roots'.mp hq).2
      simpa [hp, IsRoot] using this
    obtain ⟨e, rfl⟩ := whole_root h1
    exact hno e (by exact_mod_cast h1)
  have hmin : p = minpoly ℚ θ := minpoly.eq_of_irreducible_of_monic hirr (by simpa [hp] using hθ) hm
  have hdvd : p ∣ C (A:ℚ) * X ^ 2 + C (B:ℚ) * X + C (D:ℚ) := by
    rw [hmin]; apply minpoly.dvd; simpa using hq
  have h0 : C (A:ℚ) * X ^ 2 + C (B:ℚ) * X + C (D:ℚ) = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt hdvd
    rw [hd]
    have : (C (A:ℚ) * X ^ 2 + C (B:ℚ) * X + C (D:ℚ)).natDegree ≤ 2 := by compute_degree
    omega
  have := congrArg (fun r => r.coeff 2) h0
  simpa [coeff_X, coeff_C, -eq_intCast, -map_intCast] using this

/-- Three real numbers with whole elementary symmetric functions, with multiplicities whose power sums
are whole: all three are whole, or exactly one is whole and the other two have the same
multiplicity, or all three multiplicities agree. -/
lemma trichotomy {E₁ E₂ E₃ t₀ t₁ t₂ : ℤ} {x y z : ℝ} {m₁ m₂ m₃ : ℕ}
    (s1 : x + y + z = E₁) (s2 : x * y + x * z + y * z = E₂) (s3 : x * y * z = E₃)
    (h0 : (m₁:ℝ) + m₂ + m₃ = t₀) (h1 : (m₁:ℝ) * x + m₂ * y + m₃ * z = t₁)
    (h2 : (m₁:ℝ) * x ^ 2 + m₂ * y ^ 2 + m₃ * z ^ 2 = t₂) :
    (∃ e₁ e₂ e₃ n₁ n₂ n₃ : ℤ, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ 0 ≤ n₃ ∧ e₁ + e₂ + e₃ = E₁ ∧
      e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = E₂ ∧ e₁ * e₂ * e₃ = E₃ ∧ n₁ + n₂ + n₃ = t₀ ∧
      n₁ * e₁ + n₂ * e₂ + n₃ * e₃ = t₁ ∧ n₁ * e₁ ^ 2 + n₂ * e₂ ^ 2 + n₃ * e₃ ^ 2 = t₂) ∨
    (∃ e S P m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ e + S = E₁ ∧ P + e * S = E₂ ∧ P * e = E₃ ∧ 2 * m + n = t₀ ∧
      m * S + n * e = t₁ ∧ m * (S ^ 2 - 2 * P) + n * e ^ 2 = t₂ ∧ ∀ u : ℤ, u ^ 2 - S * u + P ≠ 0) ∨
    (∃ m : ℤ, 3 * m = t₀ ∧ m * E₁ = t₁) := by
  -- one whole root
  have one : ∀ {e : ℤ} {y z : ℝ} {m₁ m₂ m₃ : ℕ}, (e:ℝ) + y + z = E₁ → e * y + e * z + y * z = E₂ →
      e * y * z = E₃ → (m₁:ℝ) + m₂ + m₃ = t₀ → (m₁:ℝ) * e + m₂ * y + m₃ * z = t₁ →
      (m₁:ℝ) * e ^ 2 + m₂ * y ^ 2 + m₃ * z ^ 2 = t₂ →
    (∃ e₁ e₂ e₃ n₁ n₂ n₃ : ℤ, 0 ≤ n₁ ∧ 0 ≤ n₂ ∧ 0 ≤ n₃ ∧ e₁ + e₂ + e₃ = E₁ ∧
      e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = E₂ ∧ e₁ * e₂ * e₃ = E₃ ∧ n₁ + n₂ + n₃ = t₀ ∧
      n₁ * e₁ + n₂ * e₂ + n₃ * e₃ = t₁ ∧ n₁ * e₁ ^ 2 + n₂ * e₂ ^ 2 + n₃ * e₃ ^ 2 = t₂) ∨
    (∃ e S P m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ e + S = E₁ ∧ P + e * S = E₂ ∧ P * e = E₃ ∧ 2 * m + n = t₀ ∧
      m * S + n * e = t₁ ∧ m * (S ^ 2 - 2 * P) + n * e ^ 2 = t₂ ∧ ∀ u : ℤ, u ^ 2 - S * u + P ≠ 0) := by
    intro e y z m₁ m₂ m₃ s1 s2 s3 h0 h1 h2
    obtain ⟨S, hS⟩ : ∃ S : ℤ, S = E₁ - e := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : ℤ, P = E₂ - e * S := ⟨_, rfl⟩
    have hSr : y + z = S := by rw [hS]; push_cast; linarith
    have hPr : y * z = P := by rw [hP]; push_cast; rw [← hSr]; linarith
    by_cases hu : ∃ u : ℤ, u ^ 2 - S * u + P = 0
    · obtain ⟨u, hu⟩ := hu
      left
      have hu' : ((u:ℝ) - y) * (u - z) = 0 := by
        have : ((u:ℝ) ^ 2 - S * u + P) = 0 := by exact_mod_cast hu
        rw [← hSr, ← hPr] at this; linear_combination this
      rcases mul_eq_zero.mp hu' with h | h
      · have hy : y = (u:ℝ) := by linarith
        have hz : z = ((S - u : ℤ):ℝ) := by push_cast; linarith
        subst hy; subst hz
        exact ⟨e, u, S - u, m₁, m₂, m₃, by positivity, by positivity, by positivity,
          by exact_mod_cast s1, by exact_mod_cast s2, by exact_mod_cast s3, by exact_mod_cast h0,
          by exact_mod_cast h1, by exact_mod_cast h2⟩
      · have hz : z = (u:ℝ) := by linarith
        have hy : y = ((S - u : ℤ):ℝ) := by push_cast; linarith
        subst hy; subst hz
        exact ⟨e, S - u, u, m₁, m₂, m₃, by positivity, by positivity, by positivity,
          by exact_mod_cast s1, by exact_mod_cast s2, by exact_mod_cast s3, by exact_mod_cast h0,
          by exact_mod_cast h1, by exact_mod_cast h2⟩
    · push Not at hu
      right
      have hmm : m₂ = m₃ := by
        by_contra hne
        have hne' : ((m₂:ℚ) - m₃) ≠ 0 := by
          intro h; apply hne; have : (m₂:ℚ) = m₃ := by linarith
          exact_mod_cast this
        have hneR : ((m₂:ℝ) - m₃) ≠ 0 := by exact_mod_cast hne'
        set q : ℚ := (t₁ - m₁ * e - m₃ * S) / (m₂ - m₃) with hq
        have hy : y = (q:ℝ) := by
          rw [hq]; push_cast; rw [eq_div_iff hneR, ← h1, ← hSr]; ring
        have h3 : q ^ 2 - S * q + P = 0 := by
          have : (q:ℝ) ^ 2 - S * q + P = 0 := by rw [← hy, ← hSr, ← hPr]; ring
          exact_mod_cast this
        obtain ⟨u, hu'⟩ := whole_root (E₁ := S) (E₂ := P) (E₃ := 0) (q := q)
          (by push_cast; linear_combination q * h3)
        rw [← hu'] at h3
        exact hu u (by exact_mod_cast h3)
      subst hmm
      refine ⟨e, S, P, m₂, m₁, by positivity, by positivity, by rw [hS]; ring, by rw [hP]; ring, ?_, ?_, ?_, ?_, hu⟩
      · have : (P:ℝ) * e = E₃ := by rw [← hPr]; linarith
        exact_mod_cast this
      · have : 2 * (m₂:ℝ) + m₁ = t₀ := by linarith
        exact_mod_cast this
      · have : (m₂:ℝ) * S + m₁ * e = t₁ := by rw [← hSr]; linarith
        exact_mod_cast this
      · have : (m₂:ℝ) * (S ^ 2 - 2 * P) + m₁ * e ^ 2 = t₂ := by rw [← hSr, ← hPr, ← h2]; ring
        exact_mod_cast this
  by_cases hno : ∃ e : ℤ, e ^ 3 - E₁ * e ^ 2 + E₂ * e - E₃ = 0
  · obtain ⟨e, he⟩ := hno
    have he' : ((e:ℝ) - x) * ((e - y) * (e - z)) = 0 := by
      have : (e:ℝ) ^ 3 - E₁ * e ^ 2 + E₂ * e - E₃ = 0 := by exact_mod_cast he
      rw [← s1, ← s2, ← s3] at this; linear_combination this
    rw [← or_assoc]; left
    rcases mul_eq_zero.mp he' with h | h
    · obtain rfl : x = e := by linarith
      exact one s1 s2 s3 h0 h1 h2
    rcases mul_eq_zero.mp h with h | h
    · obtain rfl : y = e := by linarith
      exact one (e := e) (m₁ := m₂) (m₂ := m₁) (m₃ := m₃) (y := x) (z := z) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
    · obtain rfl : z = e := by linarith
      exact one (e := e) (m₁ := m₃) (m₂ := m₁) (m₃ := m₂) (y := x) (z := y) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
  · push Not at hno
    right; right
    have key : ∀ {x y z : ℝ} {m₁ m₂ m₃ : ℕ}, x + y + z = E₁ → x * y + x * z + y * z = E₂ →
        x * y * z = E₃ → (m₁:ℝ) + m₂ + m₃ = t₀ → (m₁:ℝ) * x + m₂ * y + m₃ * z = t₁ →
        (m₁:ℝ) * x ^ 2 + m₂ * y ^ 2 + m₃ * z ^ 2 = t₂ → t₀ = 3 * m₁ := by
      intro x y z m₁ m₂ m₃ s1 s2 s3 h0 h1 h2
      have := lead_zero hno (θ := x) (by rw [← s1, ← s2, ← s3]; ring) (A := t₀ - 3 * m₁)
        (B := t₁ - E₁ * t₀ + 2 * m₁ * E₁) (D := t₂ - E₁ * t₁ + E₂ * t₀ - m₁ * E₂) (by
          push_cast; rw [← s1, ← s2, ← h0, ← h1, ← h2]; ring)
      linarith
    have a1 := key s1 s2 s3 h0 h1 h2
    have a2 := key (x := y) (y := x) (z := z) (m₁ := m₂) (m₂ := m₁) (m₃ := m₃) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have a3 := key (x := z) (y := x) (z := y) (m₁ := m₃) (m₂ := m₁) (m₃ := m₂) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨m₁, a1.symm, ?_⟩
    have b2 : m₂ = m₁ := by omega
    have b3 : m₃ = m₁ := by omega
    have : (m₁:ℝ) * E₁ = t₁ := by rw [← h1, b2, b3, ← s1]; ring
    exact_mod_cast this

/-- a cubic with the signs `-, +, -, +` at four points has three distinct roots -/
lemma three_roots {f : ℝ → ℝ} (hf : Continuous f) {E₁ E₂ E₃ : ℝ}
    (hE : ∀ x, f x = x ^ 3 - E₁ * x ^ 2 + E₂ * x - E₃) {p₀ p₁ p₂ p₃ : ℝ} (h01 : p₀ < p₁) (h12 : p₁ < p₂)
    (h23 : p₂ < p₃) (f0 : f p₀ < 0) (f1 : 0 < f p₁) (f2 : f p₂ < 0) (f3 : 0 < f p₃) :
    ∃ x y z : ℝ, x < y ∧ y < z ∧ x + y + z = E₁ ∧ x * y + x * z + y * z = E₂ ∧ x * y * z = E₃ := by
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo h01.le hf.continuousOn ⟨f0, f1⟩
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo' h12.le hf.continuousOn ⟨f2, f1⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo h23.le hf.continuousOn ⟨f2, f3⟩
  have xy : x < y := hx.2.trans hy.1
  have yz : y < z := hy.2.trans hz.1
  rw [hE] at hx0 hy0 hz0
  have a1 : x ^ 2 + x * y + y ^ 2 - E₁ * (x + y) + E₂ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xy.ne); linear_combination hx0 - hy0
  have a2 : y ^ 2 + y * z + z ^ 2 - E₁ * (y + z) + E₂ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr yz.ne); linear_combination hy0 - hz0
  have a3 : x + y + z = E₁ := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (xy.trans yz).ne); linear_combination a1 - a2
  have a4 : x * y + x * z + y * z = E₂ := by rw [← a3] at a1; linear_combination (-1) * a1
  refine ⟨x, y, z, xy, yz, a3, a4, ?_⟩
  rw [← a3, ← a4] at hx0; linear_combination hx0

lemma far_neg (E₁ E₂ E₃ b : ℝ) : ∃ p < b, p ^ 3 - E₁ * p ^ 2 + E₂ * p - E₃ < 0 := by
  set B := |E₁| + |E₂| + |E₃| + |b| + 1 with hB
  have e1 := abs_nonneg E₁; have e2 := abs_nonneg E₂; have e3 := abs_nonneg E₃; have e4 := abs_nonneg b
  have hB1 : 1 ≤ B := by linarith
  refine ⟨-B, by linarith [neg_abs_le b], ?_⟩
  have a1 : -(E₁ * (-B) ^ 2) ≤ |E₁| * B ^ 2 := by nlinarith [neg_abs_le E₁, sq_nonneg B]
  have a2 : E₂ * (-B) ≤ |E₂| * B ^ 2 := by nlinarith [neg_abs_le E₂, mul_nonneg e2 (by nlinarith : 0 ≤ B ^ 2 - B)]
  have a3 : -E₃ ≤ |E₃| * B ^ 2 := by nlinarith [neg_abs_le E₃, mul_nonneg e3 (by nlinarith : 0 ≤ B ^ 2 - 1)]
  have : B ^ 3 = (|E₁| + |E₂| + |E₃| + |b| + 1) * B ^ 2 := by rw [← hB]; ring
  nlinarith [mul_nonneg e4 (sq_nonneg B), sq_nonneg B]

end Half
