import Mathlib

/-!
# The count over the guesses

`a k j` is what is not known about target `j` at stage `k`. An attempt with parameter `b` guesses target
`b - k` at stage `k`, and stops at stage `b h / (B + h)`. Added up over `b`, each target is paid for
at most once from the start, and once more from stage `K j` on.
-/

open Finset

namespace Cops

/-- The cost of the attempt with parameter `b`. -/
def costB (a : ℕ → ℕ → ℝ) (κ : ℕ → ℕ) (b : ℕ) : ℝ :=
  ∑ k ∈ range (κ b), (a k (b - k) - a (k + 1) (b - k)) + a (κ b) (b - κ b)

lemma reindex (J : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ b ∈ range J, ∑ k ∈ (range J).filter (fun k => k ≤ b), f (b - k) k =
      ∑ j ∈ range J, ∑ k ∈ (range J).filter (fun k => j + k < J), f j k := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.1 - x.2, x.2⟩) (fun x => ⟨x.1 + x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b, k⟩ h
    simp only [mem_sigma, mem_range, mem_filter] at h ⊢; omega
  · rintro ⟨j, k⟩ h
    simp only [mem_sigma, mem_range, mem_filter] at h ⊢; omega
  · rintro ⟨b, k⟩ h
    simp only [mem_sigma, mem_range, mem_filter] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
  · rintro ⟨j, k⟩ _
    simp
  · rintro ⟨b, k⟩ _
    rfl

/-- The count, for any stopping rule `κ` under which target `j` is paid for before stage `K j` only, and can
be the last target only at the stages `K j` and `K j + 1`. -/
theorem count_gen {a : ℕ → ℕ → ℝ} (h0 : ∀ k j, 0 ≤ a k j) (hanti : ∀ j, Antitone fun k => a k j)
    {M J : ℕ} (κ K : ℕ → ℕ) (hM : M < J) (hκb : ∀ b, κ b ≤ b) (hJ : ∀ b < J, b - κ b ≤ M)
    (c1 : ∀ j k, k < κ (j + k) → k < K j) (c2 : ∀ j k, k = κ (j + k) → k = K j ∨ k = K j + 1) :
    ∑ b ∈ range J, costB a κ b ≤
      ∑ j ∈ range J, a 0 j + ∑ j ∈ range (M + 1), a (K j + 1) j := by
  -- what one attempt pays, as one sum over `k`
  set f : ℕ → ℕ → ℝ := fun j k => if k < κ (j + k) then a k j - a (k + 1) j
    else if k = κ (j + k) then a k j else 0 with hf
  have e1 : ∀ b ∈ range J, costB a κ b =
      ∑ k ∈ (range J).filter (fun k => k ≤ b), f (b - k) k := by
    intro b hb
    rw [mem_range] at hb
    have hs : range (κ b + 1) ⊆ (range J).filter fun k => k ≤ b := by
      intro k hk
      have := hκb b
      simp only [mem_range, mem_filter] at hk ⊢; omega
    rw [← sum_subset hs, sum_range_succ, costB]
    · congr 1
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_range] at hk
        have := hκb b
        rw [hf]; dsimp only
        rw [show b - k + k = b by omega, ite_eq_left hk]
      · have := hκb b
        rw [hf]; dsimp only
        rw [show b - κ b + κ b = b by omega]; simp
    · intro k hk hk'
      simp only [mem_range, mem_filter] at hk hk'
      rw [hf]; dsimp only
      rw [show b - k + k = b by omega, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [sum_congr rfl e1, reindex]
  have e2 : ∑ j ∈ range (M + 1), a (K j + 1) j =
      ∑ j ∈ range J, if j ≤ M then a (K j + 1) j else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp only [mem_range, mem_filter]; omega
  rw [e2, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hd : ∀ k, 0 ≤ a k j - a (k + 1) j := fun k => sub_nonneg.2 (hanti j (Nat.le_succ k))
  have s1 : ∑ k ∈ (range J).filter (fun k => j + k < J), (if k < κ (j + k) then a k j - a (k + 1) j else 0) ≤
      a 0 j - a (K j) j := by
    rw [← sum_range_sub' (fun k => a k j) (K j), ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hd k
    exact mem_range.2 (c1 j k (mem_filter.1 hk).2)
  have s2 : ∑ k ∈ (range J).filter (fun k => j + k < J), (if k = κ (j + k) then a k j else 0) ≤
      if j ≤ M then a (K j) j + a (K j + 1) j else 0 := by
    split_ifs with hj
    · rw [← sum_filter]
      calc _ ≤ ∑ k ∈ ({K j, K j + 1} : Finset ℕ), a k j := by
            refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => h0 k j
            have := c2 j k (mem_filter.1 hk).2
            simpa using this
        _ = _ := by rw [sum_pair (by omega)]
    · refine le_of_eq (sum_eq_zero fun k hk => ite_eq_right fun h1 => ?_)
      have := hJ (j + k) (mem_filter.1 hk).2
      change j + k - κ (j + k) ≤ M at this
      omega
  have s3 : ∑ k ∈ (range J).filter (fun k => j + k < J), f j k =
      ∑ k ∈ (range J).filter (fun k => j + k < J), (if k < κ (j + k) then a k j - a (k + 1) j else 0) +
      ∑ k ∈ (range J).filter (fun k => j + k < J), (if k = κ (j + k) then a k j else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [hf]; dsimp only
    split_ifs with h1 h2 <;> first | omega | simp
  rw [s3]
  have := h0 (K j) j
  split_ifs at s2 ⊢ <;> linarith

theorem count {a : ℕ → ℕ → ℝ} (h0 : ∀ k j, 0 ≤ a k j) (hanti : ∀ j, Antitone fun k => a k j)
    {B h M J : ℕ} (hh : 0 < h) (hB : h ≤ B) (hM : M < J)
    (hJ : ∀ b < J, b - b * h / (B + h) ≤ M) :
    ∑ b ∈ range J, costB a (fun b => b * h / (B + h)) b ≤
      ∑ j ∈ range J, a 0 j + ∑ j ∈ range (M + 1), a ((j * h - h) / B) j := by
  set κ : ℕ → ℕ := fun b => b * h / (B + h) with hκ
  have hBh : 0 < B + h := by omega
  have hB0 : 0 < B := by omega
  have hκb : ∀ b, κ b ≤ b := fun b => by
    rw [hκ]; dsimp only
    exact Nat.div_le_of_le_mul (by nlinarith)
  have hk1 : ∀ j k, k < κ (j + k) ↔ (k + 1) * B + h ≤ j * h := by
    intro j k
    rw [hκ]; dsimp only
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hBh]
    constructor <;> intro H <;> nlinarith
  have hk2 : ∀ j k, k ≤ κ (j + k) ↔ k * B ≤ j * h := by
    intro j k
    rw [hκ]; dsimp only
    rw [Nat.le_div_iff_mul_le hBh]
    constructor <;> intro H <;> nlinarith
  have hc : ∀ j, (∀ k, k < κ (j + k) → k < (j * h - h) / B) ∧
      ∀ k, k = κ (j + k) → k = (j * h - h) / B ∨ k = (j * h - h) / B + 1 := by
    intro j
    set K := (j * h - h) / B with hK
    have hKl : K * B ≤ j * h - h := Nat.div_mul_le_self _ _
    have hKu : j * h - h < (K + 1) * B := by
      have := Nat.lt_mul_div_succ (j * h - h) hB0
      rw [mul_comm B] at this; exact this
    have c1 : ∀ k, k < κ (j + k) → k < K := by
      intro k hk
      rw [hk1] at hk
      by_contra h1
      have : (K + 1) * B ≤ (k + 1) * B := Nat.mul_le_mul_right _ (by omega)
      omega
    have c2 : ∀ k, k = κ (j + k) → k = K ∨ k = K + 1 := by
      intro k hk
      have a1 : ¬ k < κ (j + k) := by omega
      have a2 := (hk2 j k).1 (by omega)
      rw [hk1] at a1
      by_contra h1
      rcases Nat.lt_or_ge k K with h2 | h2
      · have : (k + 1) * B ≤ K * B := Nat.mul_le_mul_right _ (by omega)
        have : 0 < (k + 1) * B := by positivity
        omega
      · have : (K + 2) * B ≤ k * B := Nat.mul_le_mul_right _ (by omega)
        have : (K + 2) * B = (K + 1) * B + B := by ring
        omega
    exact ⟨c1, c2⟩
  refine (count_gen h0 hanti κ (fun j => (j * h - h) / B) hM hκb hJ (fun j => (hc j).1)
    fun j => (hc j).2).trans (add_le_add le_rfl (sum_le_sum fun j _ => hanti j (Nat.le_succ _)))

end Cops
