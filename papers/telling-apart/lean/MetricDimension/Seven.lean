import Mathlib

/-! Explicit probe sets for the last round in a cyclic group. The circle is cut into `7 ^ k` blocks, and the
colour of block `i` is the last digit of `i` in base `7` that is not zero, up to sign. Multiplication by `2`
permutes the three colours. -/

open Finset

namespace MetricDimension.Seven

/-- The colour of a nonzero digit. -/
def dig (r : ℤ) : Fin 4 := if r = 1 ∨ r = 6 then 1 else if r = 2 ∨ r = 5 then 2 else if r = 3 ∨ r = 4 then 3 else 0

/-- The colour of block `i` of `7 ^ k`. The blocks that are `0` have colour `0`. -/
def lead : ℕ → ℤ → Fin 4
  | 0, _ => 0
  | k + 1, i => if i % 7 = 0 then lead k (i / 7) else dig (i % 7)

/-- The effect of multiplication by two. -/
def nxt (c : Fin 4) : Fin 4 := ![0, 2, 3, 1] c

lemma lead_add (k : ℕ) : ∀ i a : ℤ, lead k (i + 7 ^ k * a) = lead k i := by
  induction k with
  | zero => intro i a; rfl
  | succ k ih =>
    intro i a
    have e : i + 7 ^ (k + 1) * a = i + 7 * (7 ^ k * a) := by ring
    have e1 : (i + 7 * (7 ^ k * a)) % 7 = i % 7 := by omega
    have e2 : (i + 7 * (7 ^ k * a)) / 7 = i / 7 + 7 ^ k * a := by omega
    simp only [lead, e, e1, e2, ih]

lemma lead_two (k : ℕ) : ∀ i : ℤ, lead k (2 * i) = nxt (lead k i) := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    by_cases h : i % 7 = 0
    · have e1 : 2 * i % 7 = 0 := by omega
      have e2 : 2 * i / 7 = 2 * (i / 7) := by omega
      simp only [lead, h, e1, e2, ih, if_true]
    · have e1 : 2 * i % 7 ≠ 0 := by omega
      simp only [lead, h, e1, if_false]
      have : i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
      rcases this with q | q | q | q | q | q
      · rw [show 2 * i % 7 = 2 by omega, q]; decide
      · rw [show 2 * i % 7 = 4 by omega, q]; decide
      · rw [show 2 * i % 7 = 6 by omega, q]; decide
      · rw [show 2 * i % 7 = 1 by omega, q]; decide
      · rw [show 2 * i % 7 = 3 by omega, q]; decide
      · rw [show 2 * i % 7 = 5 by omega, q]; decide

lemma lead_neg (k : ℕ) : ∀ i : ℤ, lead k (-i) = lead k i := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    by_cases h : i % 7 = 0
    · have e1 : -i % 7 = 0 := by omega
      have e2 : -i / 7 = -(i / 7) := by omega
      simp only [lead, h, e1, e2, ih, if_true]
    · have e1 : -i % 7 ≠ 0 := by omega
      simp only [lead, h, e1, if_false]
      have : i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
      rcases this with q | q | q | q | q | q
      · rw [show -i % 7 = 6 by omega, q]; decide
      · rw [show -i % 7 = 5 by omega, q]; decide
      · rw [show -i % 7 = 4 by omega, q]; decide
      · rw [show -i % 7 = 3 by omega, q]; decide
      · rw [show -i % 7 = 2 by omega, q]; decide
      · rw [show -i % 7 = 1 by omega, q]; decide

lemma lead_three (k : ℕ) : ∀ i : ℤ, lead k (3 * i) = nxt (nxt (lead k i)) := by
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    by_cases h : i % 7 = 0
    · have e1 : 3 * i % 7 = 0 := by omega
      have e2 : 3 * i / 7 = 3 * (i / 7) := by omega
      simp only [lead, h, e1, e2, ih, if_true]
    · have e1 : 3 * i % 7 ≠ 0 := by omega
      simp only [lead, h, e1, if_false]
      have : i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
      rcases this with q | q | q | q | q | q
      · rw [show 3 * i % 7 = 3 by omega, q]; decide
      · rw [show 3 * i % 7 = 6 by omega, q]; decide
      · rw [show 3 * i % 7 = 2 by omega, q]; decide
      · rw [show 3 * i % 7 = 5 by omega, q]; decide
      · rw [show 3 * i % 7 = 1 by omega, q]; decide
      · rw [show 3 * i % 7 = 4 by omega, q]; decide

lemma lead_zero (k : ℕ) : ∀ i : ℤ, lead k i = 0 → (7 : ℤ) ^ k ∣ i := by
  induction k with
  | zero => intro i _; simp
  | succ k ih =>
    intro i h
    by_cases q : i % 7 = 0
    · simp only [lead, q, if_true] at h
      obtain ⟨a, ha⟩ := ih _ h
      exact ⟨a, by rw [pow_succ]; have : i = 7 * (i / 7) := by omega
                   rw [this, ha]; ring⟩
    · simp only [lead, q, if_false] at h
      have : i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
      rcases this with r | r | r | r | r | r <;> rw [r] at h <;> exact absurd h (by decide)

/-- The blocks of one colour. -/
def blk (k : ℕ) (c : Fin 4) : Finset ℕ := (range (7 ^ k)).filter fun i => lead k i = c

lemma cop (k : ℕ) : IsCoprime (2 : ℤ) (7 ^ k) ∧ IsCoprime (3 : ℤ) (7 ^ k) :=
  ⟨IsCoprime.pow_right ⟨-3, 1, by norm_num⟩, IsCoprime.pow_right ⟨-2, 1, by norm_num⟩⟩

lemma eq_of_dvd {k i j : ℕ} (hi : i < 7 ^ k) (hj : j < 7 ^ k) (h : (7 : ℤ) ^ k ∣ (i : ℤ) - j) : i = j := by
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> push_cast [← Nat.cast_lt (α := ℤ)] at * <;> omega)
  omega

lemma blk_le (k : ℕ) (c : Fin 4) : (blk k c).card ≤ (blk k (nxt c)).card := by
  refine card_le_card_of_injOn (fun i => 2 * i % 7 ^ k) (fun i hi => ?_) fun i hi j hj e => ?_
  · obtain ⟨_, h⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    have e : ((2 * i % 7 ^ k : ℕ) : ℤ) = 2 * i + 7 ^ k * (-(2 * i / 7 ^ k)) := by
      push_cast; have := Int.emod_add_mul_ediv (2 * (i : ℤ)) (7 ^ k); linarith
    rw [e, lead_add, lead_two, h]
  · have hi := mem_range.mp (mem_filter.mp hi).1
    have hj := mem_range.mp (mem_filter.mp hj).1
    have : (7 : ℤ) ^ k ∣ 2 * ((i : ℤ) - j) := by
      have := (Nat.modEq_iff_dvd.mp (e : 2 * i ≡ 2 * j [MOD 7 ^ k]))
      push_cast at this
      exact (dvd_neg.mpr this).trans (dvd_of_eq (by ring))
    exact eq_of_dvd hi hj ((cop k).1.symm.dvd_of_dvd_mul_left this)

/-- Each of the three colours has a third of the blocks other than block `0`. -/
lemma blk_card (k : ℕ) : 3 * (blk k 1).card ≤ 7 ^ k ∧ 7 ^ k ≤ 3 * (blk k 1).card + 1 := by
  have h1 := blk_le k 1
  have h2 := blk_le k 2
  have h3 := blk_le k 3
  have n1 : nxt 1 = 2 := rfl
  have n2 : nxt 2 = 3 := rfl
  have n3 : nxt 3 = 1 := rfl
  rw [n1] at h1; rw [n2] at h2; rw [n3] at h3
  have h0 : (blk k 0).card ≤ 1 := card_le_one.mpr fun i hi j hj => by
    obtain ⟨a1, a2⟩ := mem_filter.mp hi
    obtain ⟨b1, b2⟩ := mem_filter.mp hj
    exact eq_of_dvd (mem_range.mp a1) (mem_range.mp b1) (dvd_sub (lead_zero k _ a2) (lead_zero k _ b2))
  have s : (range (7 ^ k)).card = ∑ c : Fin 4, (blk k c).card :=
    card_eq_sum_card_fiberwise fun i _ => mem_univ (lead k i)
  rw [card_range, Fin.sum_univ_four] at s
  omega

end MetricDimension.Seven
