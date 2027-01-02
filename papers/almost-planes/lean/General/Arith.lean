import Mathlib

/-! # The arithmetic behind the plane theorem -/
namespace General

lemma arith_f {n u p S : ℤ} (hn : 2 ≤ n) (hu : 1 ≤ u) (hp : 1 ≤ p)
    (hs : u + p ≤ n - 2 ∨ (u + p - (n - 2)) ^ 2 ≤ n - 2)
    (hF1 : p ≤ n → u ≤ n → u * (n - p) ^ 2 + p * (n - u) ^ 2 ≤ S)
    (hF2 : u ≤ n → p * (n - u) ^ 2 ≤ S) (hF3 : p ≤ n → u * (n - p) ^ 2 ≤ S)
    (hS : S ≤ (2 * n - 1) * (n - 2)) : False := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s - u := ⟨u + p, by ring⟩
  have hs' : s ≤ n - 2 ∨ (s - (n - 2)) ^ 2 ≤ n - 2 := by
    rcases hs with h | h
    · left; linarith
    · right; convert h using 2; ring
  have big : ∀ a b : ℤ, 1 ≤ b → n < a → a + b = s → a * (n - b) ^ 2 ≤ S → False := by
    intro a b hb ha hab h
    obtain ⟨e, rfl⟩ : ∃ e, s = n - 2 + e := ⟨s - (n - 2), by ring⟩
    have he : 4 ≤ e := by linarith
    have he2 : e ^ 2 ≤ n - 2 := by
      rcases hs' with h | h
      · linarith
      · convert h using 2; ring
    have h1 : n + 3 - e ≤ n - b := by linarith
    have h2 : 4 * e ≤ n - 2 := by nlinarith
    have h3 : 0 ≤ n - 2 - 4 * e := by linarith
    have h4 : (n + 3 - e) ^ 2 ≤ (n - b) ^ 2 := by
      apply pow_le_pow_left₀ <;> linarith
    have h5 : 2 * n ≤ (n + 3 - e) ^ 2 := by nlinarith
    have h6 : a * (2 * n) ≤ a * (n - b) ^ 2 := mul_le_mul_of_nonneg_left (h5.trans h4) (by linarith)
    nlinarith
  by_cases h1 : s - u ≤ n
  swap
  · by_cases h : u ≤ n
    · exact big (s - u) u hu (by linarith) (by ring) (hF2 h)
    · rcases hs' with h' | h'
      · linarith
      · nlinarith
  by_cases h2 : u ≤ n
  swap
  · exact big u (s - u) hp (by linarith) (by ring) (hF3 h1)
  have hF := hF1 h1 h2
  have h2s : 2 ≤ s := by linarith
  -- s < 2n
  have hs3 : s ≤ 2 * n - 2 := by
    rcases hs' with h | h
    · linarith
    · nlinarith
  have hG : s * (2 * n - s) ^ 2 ≤ 4 * S := by
    have e : 4 * (u * (n - (s - u)) ^ 2 + (s - u) * (n - u) ^ 2) - s * (2 * n - s) ^ 2
        = (4 * n - s) * (2 * u - s) ^ 2 := by ring
    have : 0 ≤ (4 * n - s) * (2 * u - s) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hG' : s * (2 * n - s) ^ 2 ≤ 4 * ((2 * n - 1) * (n - 2)) := hG.trans (by linarith)
  rcases eq_or_lt_of_le h2s with h | h
  · rw [← h] at hG'; nlinarith
  rcases eq_or_lt_of_le (show 3 ≤ s by linarith) with h | h
  · rw [← h] at hG'; nlinarith [sq_nonneg (n - 4)]
  have h4 : 4 ≤ s := by linarith
  by_cases hsn : s ≤ n
  · have k1 : 4 * (2 * n - 4) ≤ s * (2 * n - s) := by nlinarith
    have k2 : n ≤ 2 * n - s := by linarith
    have k3 : 4 * (2 * n - 4) * n ≤ s * (2 * n - s) * (2 * n - s) :=
      mul_le_mul k1 k2 (by linarith) (by nlinarith)
    nlinarith
  · obtain ⟨e, rfl⟩ : ∃ e, s = n - 2 + e := ⟨s - (n - 2), by ring⟩
    have he2 : e ^ 2 ≤ n - 2 := by
      rcases hs' with h | h
      · linarith
      · convert h using 2; ring
    have he : 3 ≤ e := by linarith
    have k1 : n ^ 2 - n ≤ (n - 2 + e) * (2 * n - (n - 2 + e)) := by nlinarith
    have k2 : 8 ≤ 2 * n - (n - 2 + e) := by nlinarith
    have k3 : (n ^ 2 - n) * 8 ≤ (n - 2 + e) * (2 * n - (n - 2 + e)) * (2 * n - (n - 2 + e)) :=
      mul_le_mul k1 k2 (by norm_num) (by nlinarith)
    nlinarith

lemma arith {n w1 w2 D S u p : ℤ} (hn : 2 ≤ n) (hu : 1 ≤ u) (hp : 1 ≤ p) (h2 : 0 ≤ w2)
    (h21 : w2 ≤ w1) (h1 : w1 ≤ 2 * n - 1) (h0 : 1 ≤ w1)
    (hS : S ≤ w2 ^ 2 - (n + 2) * w2 + w1) (hC : (D - w1) ^ 2 ≤ w1 * S)
    (hm : w1 * (u + p) ≤ w1 ^ 2 - (n + 2) * w1 + D)
    (hF1 : p ≤ n → u ≤ n → u * (n - p) ^ 2 + p * (n - u) ^ 2 ≤ S)
    (hF2 : u ≤ n → p * (n - u) ^ 2 ≤ S) (hF3 : p ≤ n → u * (n - p) ^ 2 ≤ S) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, w1 = m + n + 1 := ⟨w1 - n - 1, by ring⟩
  have k1 : (m + n + 1) * (u + p - m) ≤ D - (m + n + 1) := by nlinarith
  have k2 : m < u + p → (m + n + 1) * (u + p - m) ^ 2 ≤ S := by
    intro h
    have : ((m + n + 1) * (u + p - m)) ^ 2 ≤ (m + n + 1) * S :=
      (pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) k1 2).trans hC
    have h' : (m + n + 1) * ((m + n + 1) * (u + p - m) ^ 2) ≤ (m + n + 1) * S := by
      calc _ = ((m + n + 1) * (u + p - m)) ^ 2 := by ring
        _ ≤ _ := this
    exact le_of_mul_le_mul_left h' (by linarith)
  by_cases hm0 : m ≤ 0
  · have k3 := k2 (by linarith)
    have k4 : 4 ≤ (u + p - m) ^ 2 := by nlinarith
    have k5 : w2 ^ 2 - (n + 2) * w2 ≤ 0 := by nlinarith
    nlinarith
  push Not at hm0
  have k3 : S ≤ (m + n + 1) * m := by
    have : w2 ^ 2 - (n + 2) * w2 ≤ (m + n + 1) * (m - 1) := by
      have : 0 ≤ (m + n + 1 - w2) * (w2 + m - 1) ∨ w2 = 0 := by
        rcases eq_or_lt_of_le h2 with h | h
        · right; exact h.symm
        · left; exact mul_nonneg (by linarith) (by linarith)
      rcases this with h | h
      · nlinarith
      · rw [h]; nlinarith
    linarith
  refine arith_f hn hu hp ?_ hF1 hF2 hF3 (k3.trans (by nlinarith))
  by_cases h : u + p ≤ n - 2
  · exact Or.inl h
  right
  have k4 := (k2 (by linarith)).trans k3
  have k5 : (u + p - m) ^ 2 ≤ m := le_of_mul_le_mul_left k4 (by linarith)
  have : (u + p - (n - 2)) ^ 2 ≤ (u + p - m) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  linarith
end General
