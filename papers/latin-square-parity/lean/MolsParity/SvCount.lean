/-
Counting in intervals: residue conditions modulo several primes.
-/
import Mathlib

open Finset

namespace MolsParity.Sv

/-- Number of `n` in `[x, x + L)` with `Q n`. -/
def cnt (Q : ℕ → Prop) [DecidablePred Q] (x L : ℕ) : ℕ := ((Ico x (x + L)).filter Q).card

variable {Q : ℕ → Prop} [DecidablePred Q]

theorem cnt_add (x a b : ℕ) : cnt Q x (a + b) = cnt Q x a + cnt Q (x + a) b := by
  unfold cnt
  rw [← card_union_of_disjoint, ← filter_union, ← add_assoc, Ico_union_Ico_eq_Ico (by omega) (by omega)]
  exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)

theorem cnt_one (x : ℕ) : cnt Q x 1 = if Q x then 1 else 0 := by
  unfold cnt; rw [Nat.Ico_succ_singleton, filter_singleton]; split <;> simp

theorem cnt_le (x L : ℕ) : cnt Q x L ≤ L := by
  unfold cnt; exact (card_filter_le _ _).trans (by simp)

theorem cnt_mono (x : ℕ) {a b : ℕ} (h : a ≤ b) : cnt Q x a ≤ cnt Q x b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cnt_add]; omega

variable {m : ℕ} (hQ : ∀ n, Q (n + m) ↔ Q n)
include hQ

theorem cnt_shift (x : ℕ) : cnt Q x m = cnt Q 0 m := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [← ih]
    have h1 := cnt_add (Q := Q) x 1 m
    have h2 := cnt_add (Q := Q) x m 1
    rw [add_comm 1 m, h2, cnt_one, cnt_one] at h1
    have : (if Q (x + m) then 1 else 0) = (if Q x then 1 else 0) := by
      by_cases h : Q x
      · rw [ite_eq_left ((hQ x).2 h), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h ((hQ x).1 h')), ite_eq_right h]
    omega

theorem cnt_mul (x q : ℕ) : cnt Q x (q * m) = q * cnt Q 0 m := by
  induction q generalizing x with
  | zero => simp [cnt]
  | succ q ih => rw [add_mul, one_mul, cnt_add, ih, cnt_shift hQ (x + q * m), add_mul, one_mul]

/-- The count in any interval differs from its mean value by at most one period's count. -/
theorem cnt_near (hm : 0 < m) (x L : ℕ) :
    |(cnt Q x L : ℝ) - L * (cnt Q 0 m : ℝ) / m| ≤ cnt Q 0 m := by
  set c := cnt Q 0 m
  have hL : L = L / m * m + L % m := (Nat.div_add_mod' L m).symm
  have h1 : cnt Q x L = L / m * c + cnt Q (x + L / m * m) (L % m) := by
    conv_lhs => rw [hL]
    rw [cnt_add, cnt_mul hQ]
  have h2 : cnt Q (x + L / m * m) (L % m) ≤ c := by
    have := cnt_shift hQ (x + L / m * m)
    have h := cnt_mono (Q := Q) (x + L / m * m) (Nat.mod_lt L hm).le
    omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h3 : (L : ℝ) = (L / m : ℕ) * m + (L % m : ℕ) := by exact_mod_cast hL
  have h4 : ((L % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt _ hm
  have h5 : (0 : ℝ) ≤ (L % m : ℕ) := by positivity
  rw [h1, abs_le]
  push_cast
  have e : (L : ℝ) * c / m = (L / m : ℕ) * c + (L % m : ℕ) * c / m := by
    rw [h3]; field_simp
  have h6 : ((L % m : ℕ) : ℝ) * c / m ≤ c := by
    rw [div_le_iff₀ hm']; nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have h7 : 0 ≤ ((L % m : ℕ) : ℝ) * c / m := by positivity
  have h8 : ((cnt Q (x + L / m * m) (L % m) : ℕ) : ℝ) ≤ c := by exact_mod_cast h2
  constructor <;> rw [e] <;> nlinarith [(Nat.cast_nonneg (cnt Q (x + L / m * m) (L % m)) : (0 : ℝ) ≤ _)]

omit hQ in
/-- Two coprime periods. -/
theorem cnt_crt {Q₁ Q₂ : ℕ → Prop} [DecidablePred Q₁] [DecidablePred Q₂] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (h1 : ∀ n, Q₁ n ↔ Q₁ (n % a)) (h2 : ∀ n, Q₂ n ↔ Q₂ (n % b)) :
    cnt (fun n => Q₁ n ∧ Q₂ n) 0 (a * b) = cnt Q₁ 0 a * cnt Q₂ 0 b := by
  unfold cnt
  simp only [zero_add, ← Finset.range_eq_Ico]
  rw [← card_product, ← filter_product]
  refine card_bij (fun n _ => (n % a, n % b)) ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_range, mem_product] at hn ⊢
    exact ⟨⟨Nat.mod_lt _ ha, Nat.mod_lt _ hb⟩, (h1 n).1 hn.2.1, (h2 n).1 hn.2.2⟩
  · intro n hn n' hn' e
    simp only [mem_filter, mem_range, Prod.mk.injEq] at hn hn' e
    have := (Nat.modEq_and_modEq_iff_modEq_mul hab).1 ⟨e.1, e.2⟩
    exact Nat.ModEq.eq_of_lt_of_lt this hn.1 hn'.1
  · rintro ⟨u, v⟩ h
    simp only [mem_filter, mem_range, mem_product] at h
    let k := Nat.chineseRemainder hab u v
    have hk : (k : ℕ) < a * b := Nat.chineseRemainder_lt_mul hab u v ha.ne' hb.ne'
    have e1 : (k : ℕ) % a = u := by rw [k.2.1]; exact Nat.mod_eq_of_lt h.1.1
    have e2 : (k : ℕ) % b = v := by rw [k.2.2]; exact Nat.mod_eq_of_lt h.1.2
    refine ⟨k, ?_, by simp [e1, e2]⟩
    simp only [mem_filter, mem_range]
    exact ⟨hk, (h1 k).2 (by rw [e1]; exact h.2.1), (h2 k).2 (by rw [e2]; exact h.2.2)⟩

end MolsParity.Sv
