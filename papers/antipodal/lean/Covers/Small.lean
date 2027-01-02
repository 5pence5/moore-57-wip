import Covers.Ineq

/-!
# The finitely many small cases
-/

namespace Covers

/-- The test of `edge_cut'` for given numbers. -/
def Test (k a c m₀ : ℕ) (θ : ℝ) : Prop :=
  ∀ m : ℕ, m₀ ≤ m → 3 * k ≤ m + (2 * k - 3 - a) + 2 * a + max a c →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ θ → δ ≤ m - 1 →
    ((2 * k - 3 - a : ℕ) : ℝ) * (k + δ * (a - c) - δ ^ 2 + (m - 1) * c) < m * (k - δ) ^ 2

/-- From the discriminant at one size. -/
lemma of_gen {k a c θ g m s : ℕ} {δ : ℝ} (hs : s = 2 * k - 3 - a) (hA : 0 < g + s)
    (hD : (0 : ℤ) < 4 * (g + s) * (g * (k ^ 2 - s * c) - s * (k - c)) - (2 * g * k + s * (a - c)) ^ 2)
    (h1 : (s * c : ℤ) ≤ (k - θ) ^ 2) (hk : θ ≤ k) (h2 : δ ≤ θ) (hm : g ≤ m) :
    ((2 * k - 3 - a : ℕ) : ℝ) * (k + δ * (a - c) - δ ^ 2 + (m - 1) * c) < m * (k - δ) ^ 2 := by
  rw [← hs]
  exact gen (g := g) (θ := θ) (by exact_mod_cast hA) (by exact_mod_cast hD) (by exact_mod_cast h1)
    (by exact_mod_cast hk) h2 (by exact_mod_cast hm)

lemma t_8_3_1 : Test 8 3 1 3 4 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 5 ≤ m := by omega
  exact of_gen (g := 5) (θ := 4) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_14_7_2 : Test 14 7 2 4 7 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 4 ≤ m := by omega
  rcases Nat.lt_or_ge m 5 with h7 | h7
  · interval_cases m <;> norm_num at h5 ⊢ <;>
      nlinarith [mul_nonneg h3 (sub_nonneg.mpr h5), mul_nonneg h3 (sub_nonneg.mpr h4)]
  exact of_gen (g := 5) (θ := 7) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h7

lemma t_20_9_1 : Test 20 9 1 3 10 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 5 ≤ m := by omega
  rcases Nat.lt_or_ge m 6 with h7 | h7
  · interval_cases m <;> norm_num at h5 ⊢ <;>
      nlinarith [mul_nonneg h3 (sub_nonneg.mpr h5), mul_nonneg h3 (sub_nonneg.mpr h4)]
  exact of_gen (g := 6) (θ := 10) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h7

lemma t_68_37_5 : Test 68 37 5 4 34 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 4 ≤ m := by omega
  rcases Nat.lt_or_ge m 17 with h7 | h7
  · interval_cases m <;> norm_num at h5 ⊢ <;>
      nlinarith [mul_nonneg h3 (sub_nonneg.mpr h5), mul_nonneg h3 (sub_nonneg.mpr h4)]
  exact of_gen (g := 17) (θ := 34) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h7

lemma t_15_6_4 : Test 15 6 4 3 5 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 6 ≤ m := by omega
  exact of_gen (g := 6) (θ := 5) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_15_5_3 : Test 15 5 3 3 5 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 8 ≤ m := by omega
  exact of_gen (g := 8) (θ := 5) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_27_11_5 : Test 27 11 5 3 9 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 8 ≤ m := by omega
  exact of_gen (g := 8) (θ := 9) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_27_10_4 : Test 27 10 4 3 9 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 10 ≤ m := by omega
  exact of_gen (g := 10) (θ := 9) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_45_20_8 : Test 45 20 8 3 15 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 8 ≤ m := by omega
  exact of_gen (g := 8) (θ := 15) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_63_29_11 : Test 63 29 11 3 21 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 8 ≤ m := by omega
  exact of_gen (g := 8) (θ := 21) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_87_38_12 : Test 87 38 12 3 29 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 14 ≤ m := by omega
  exact of_gen (g := 14) (θ := 29) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_99_47_17 : Test 99 47 17 3 33 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 8 ≤ m := by omega
  rcases Nat.lt_or_ge m 12 with h7 | h7
  · interval_cases m <;> norm_num at h5 ⊢ <;>
      nlinarith [mul_nonneg h3 (sub_nonneg.mpr h5), mul_nonneg h3 (sub_nonneg.mpr h4)]
  exact of_gen (g := 12) (θ := 33) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h7

lemma t_207_101_35 : Test 207 101 35 3 69 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 8 ≤ m := by omega
  rcases Nat.lt_or_ge m 23 with h7 | h7
  · interval_cases m <;> norm_num at h5 ⊢ <;>
      nlinarith [mul_nonneg h3 (sub_nonneg.mpr h5), mul_nonneg h3 (sub_nonneg.mpr h4)]
  exact of_gen (g := 23) (θ := 69) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h7

lemma t_24_9_7 : Test 24 9 7 3 6 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 9 ≤ m := by omega
  exact of_gen (g := 9) (θ := 6) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_32_13_9 : Test 32 13 9 3 8 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 9 ≤ m := by omega
  exact of_gen (g := 9) (θ := 8) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_44_19_12 : Test 44 19 12 3 11 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 9 ≤ m := by omega
  exact of_gen (g := 9) (θ := 11) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_64_29_17 : Test 64 29 17 3 16 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 9 ≤ m := by omega
  exact of_gen (g := 9) (θ := 16) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_80_37_21 : Test 80 37 21 3 20 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 9 ≤ m := by omega
  exact of_gen (g := 9) (θ := 20) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_104_49_27 : Test 104 49 27 3 26 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 9 ≤ m := by omega
  exact of_gen (g := 9) (θ := 26) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h6

lemma t_144_69_37 : Test 144 69 37 3 36 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 9 ≤ m := by omega
  rcases Nat.lt_or_ge m 11 with h7 | h7
  · interval_cases m <;> norm_num at h5 ⊢ <;>
      nlinarith [mul_nonneg h3 (sub_nonneg.mpr h5), mul_nonneg h3 (sub_nonneg.mpr h4)]
  exact of_gen (g := 11) (θ := 36) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h7

lemma t_224_109_57 : Test 224 109 57 3 56 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 9 ≤ m := by omega
  rcases Nat.lt_or_ge m 16 with h7 | h7
  · interval_cases m <;> norm_num at h5 ⊢ <;>
      nlinarith [mul_nonneg h3 (sub_nonneg.mpr h5), mul_nonneg h3 (sub_nonneg.mpr h4)]
  exact of_gen (g := 16) (θ := 56) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h7

lemma t_464_229_117 : Test 464 229 117 3 116 := by
  intro m h1 h2 δ h3 h4 h5
  have h6 : 9 ≤ m := by omega
  rcases Nat.lt_or_ge m 32 with h7 | h7
  · interval_cases m <;> norm_num at h5 ⊢ <;>
      nlinarith [mul_nonneg h3 (sub_nonneg.mpr h5), mul_nonneg h3 (sub_nonneg.mpr h4)]
  exact of_gen (g := 32) (θ := 116) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by exact_mod_cast h4) h7

end Covers
