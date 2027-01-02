import Completing.More

/-!
# About `4k/3` vertices, for every degree

The conditions of `fill_more` hold for every `k ≥ 17` up to `(4k-1)/3` vertices.
-/

namespace Finished

open Finset SimpleGraph Classical

private theorem condA {k j A B c : ℕ} (hj : 3 * j + 4 ≤ k) (h : A + B + c = k + 1 + j) (hc : c ≤ 2 * j + 1) :
    (k + 1 + j) * (2 * j + 1) + A + B < A * (A + c) + B * (B + c) + c * (A + B) := by
  zify at *
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = A + B := ⟨_, rfl⟩
  have h1 : m * m ≤ 2 * ((A : ℤ) * A + B * B) := by rw [hm]; nlinarith [sq_nonneg ((A : ℤ) - B)]
  have h2 : m = k + 1 + j - c := by rw [hm]; linarith
  have h3 : 2 * (((k : ℤ) + 1 + j) * (2 * j + 1)) + 2 * m < m * m + 4 * (c * m) := by
    obtain ⟨d, hd, hd0⟩ : ∃ d : ℤ, (k : ℤ) = 3 * j + 4 + d ∧ 0 ≤ d := ⟨k - (3 * j + 4), by ring, by linarith⟩
    obtain ⟨t, ht, ht0⟩ : ∃ t : ℤ, (c : ℤ) = 2 * j + 1 - t ∧ 0 ≤ t := ⟨2 * j + 1 - c, by ring, by linarith⟩
    have hc0 : (0 : ℤ) ≤ c := by positivity
    have hj0 : (0 : ℤ) ≤ j := by positivity
    have e1 : 0 ≤ (c : ℤ) * t := mul_nonneg hc0 ht0
    have e2 := mul_nonneg hc0 hj0
    have e3 := mul_nonneg hc0 hd0
    have e4 := mul_nonneg hj0 hd0
    have e5 := mul_nonneg hd0 hd0
    rw [h2, hd]
    have hcc : (c : ℤ) * c = (2 * j + 1) * c - c * t := by rw [ht]; ring
    nlinarith
  rw [hm] at h3
  nlinarith

private theorem condY {k j E y : ℕ} (hk : 80 ≤ k) (hj : 3 * j + 4 ≤ k) (hE : 2 * (4 * E + 2) ≤ k)
    (h1 : 1 ≤ y) (h2 : y ≤ 4 * E + 2) : y ≤ k ∧ (k + 1 + j) * j < y * ((k + 1 - y) * (k - y)) := by
  have hy : y ≤ k := by lia
  refine ⟨hy, ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = y + d := ⟨k - y, by lia⟩
  rw [show y + d + 1 - y = d + 1 by lia, show y + d - y = d by lia]
  have hd : y ≤ d := by lia
  rcases Nat.lt_or_ge y 2 with h | h
  · obtain rfl : y = 1 := by lia
    nlinarith
  · have a1 : 9 * ((y + d + 1 + j) * j) ≤ (4 * (y + d)) * (y + d) := by nlinarith
    have a2 : 2 * (d * d) ≤ y * ((d + 1) * d) := by nlinarith
    have a3 : (y + d) * (y + d) ≤ 4 * (d * d) := by nlinarith
    nlinarith

/-- **Every degree `k ≥ 17`.** A graph on `k^2+1` vertices in which everything is right outside at most
`(4k-1)/3` vertices becomes a Moore graph after changing edges among those vertices. -/
theorem fill_third {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 17 ≤ k)
    (hn : Fintype.card V = k ^ 2 + 1) (G : SimpleGraph V) (Q : Finset V) (hQ : 3 * Q.card + 1 ≤ 4 * k)
    (hM : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  obtain ⟨J, hJ, hQJ⟩ : ∃ J, 3 * J + 4 ≤ k ∧ Q.card ≤ k + 1 + J := ⟨(k - 4) / 3, by lia, by lia⟩
  obtain ⟨E, hE, hY⟩ : ∃ E : ℕ, (∀ j ≤ J, ∀ m : ℕ, k ≤ m + j → (k + 1 + j) * j < m * ((E + 1) * E)) ∧
      ∀ j ≤ J, ∀ y : ℕ, 1 ≤ y → y ≤ 4 * E + 2 → y ≤ k ∧ (k + 1 + j) * j < y * ((k + 1 - y) * (k - y)) := by
    by_cases hb : 80 ≤ k
    · obtain ⟨s, s1, s2⟩ : ∃ s : ℕ, s * s ≤ 2 * k / 3 ∧ 2 * k / 3 < (s + 1) * (s + 1) :=
        ⟨Nat.sqrt (2 * k / 3), Nat.sqrt_le _, Nat.lt_succ_sqrt _⟩
      refine ⟨s + 1, fun j hj m hm => ?_, fun j hj y h1 h2 => condY hb (by lia) ?_ h1 h2⟩
      · have a1 : 2 * k ≤ 3 * ((s + 1 + 1) * (s + 1)) := by
          have : (s + 1) * (s + 1) ≤ (s + 1 + 1) * (s + 1) := Nat.mul_le_mul_right _ (by lia)
          lia
        have a2 : 3 * ((k + 1 + j) * j) < (k - j) * (2 * k) := by
          obtain ⟨d, rfl⟩ : ∃ d, k = 3 * j + 4 + d := ⟨k - (3 * j + 4), by lia⟩
          rw [show 3 * j + 4 + d - j = 2 * j + 4 + d by lia]; nlinarith
        have a3 : (k - j) * (2 * k) ≤ m * (3 * ((s + 1 + 1) * (s + 1))) := Nat.mul_le_mul (by lia) a1
        nlinarith
      · have : 3 * (s * s) ≤ 2 * k := by lia
        by_contra c
        nlinarith
    · have key : ∀ k ∈ Finset.Ico 17 80, ∃ E ∈ Finset.range 9, (∀ j ∈ Finset.range ((k - 4) / 3 + 1),
          (k + 1 + j) * j < (k - j) * ((E + 1) * E) ∧ ∀ y ∈ Finset.Icc 1 (4 * E + 2),
            y ≤ k ∧ (k + 1 + j) * j < y * ((k + 1 - y) * (k - y))) := by decide +kernel
      obtain ⟨E, -, h⟩ := key k (Finset.mem_Ico.2 ⟨hk, by lia⟩)
      refine ⟨E, fun j hj m hm => ?_, fun j hj y h1 h2 => ?_⟩
      · exact (h j (Finset.mem_range.2 (by lia))).1.trans_le (Nat.mul_le_mul_right _ (by lia))
      · exact (h j (Finset.mem_range.2 (by lia))).2 y (Finset.mem_Icc.2 ⟨h1, h2⟩)
  exact fill_more (by lia) hn J E (fun j hj A B c => condA (by lia)) hE hY Q.card G Q rfl hQJ hM

end Finished
