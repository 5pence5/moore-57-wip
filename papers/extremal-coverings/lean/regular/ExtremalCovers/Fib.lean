import Mathlib

/-! The degrees at level 4 are products of Fibonacci numbers. -/

namespace ExtremalCovers
open Nat (fib)

lemma lucas_sol : ∀ s y : ℕ, y ^ 2 + 4 = 5 * s ^ 2 →
    ∃ j, s = fib (2 * j + 1) ∧ y = 2 * fib (2 * j) + fib (2 * j + 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro y h
    by_cases hs : s ≤ 1
    · interval_cases s
      · omega
      · have : y = 1 := by nlinarith
        exact ⟨0, by simp, by simp [this]⟩
    push_neg at hs
    have a1 : s < y := by nlinarith
    have a2 : y < 3 * s := by nlinarith
    have a3 : 5 * s ≤ 3 * y := by nlinarith
    have par : y % 2 = s % 2 := by
      have := congrArg (· % 2) h
      rcases Nat.mod_two_eq_zero_or_one y with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one s with h2 | h2 <;>
        simp [Nat.pow_mod, Nat.add_mod, Nat.mul_mod, h1, h2] at this ⊢
    obtain ⟨s', hs'⟩ : ∃ s', 3 * s = y + 2 * s' := ⟨(3 * s - y) / 2, by omega⟩
    obtain ⟨y', hy'⟩ : ∃ y', 3 * y = 5 * s + 2 * y' := ⟨(3 * y - 5 * s) / 2, by omega⟩
    have h' : y' ^ 2 + 4 = 5 * s' ^ 2 := by
      zify at *
      have e1 : (y : ℤ) = 3 * s - 2 * s' := by linarith
      have e2 : (y' : ℤ) = 2 * s - 3 * s' := by linarith
      rw [e1] at h; rw [e2]; linarith
    obtain ⟨j, hj1, hj2⟩ := ih s' (by omega) y' h'
    refine ⟨j + 1, ?_, ?_⟩
    · rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, Nat.fib_add_two,
        show 2 * j + 1 + 1 = 2 * j + 2 by ring, Nat.fib_add_two]; omega
    · rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, Nat.fib_add_two,
        show 2 * j + 1 + 1 = 2 * j + 2 by ring, show 2 * (j + 1) = 2 * j + 2 by ring, Nat.fib_add_two]
      omega

lemma cassini (i : ℕ) : fib (2 * i + 1) ^ 2 = fib (2 * i) * fib (2 * i + 1) + fib (2 * i) ^ 2 + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by ring, Nat.fib_add_two,
      show 2 * i + 1 + 1 = 2 * i + 2 by ring, show 2 * (i + 1) = 2 * i + 2 by ring, Nat.fib_add_two]
    nlinarith

/-- `5q^2+2q+1` is a square exactly for `q = F_{2i} F_{2i+1}` -/
theorem square_iff_fib (q : ℕ) :
    (∃ s : ℕ, 5 * q ^ 2 + 2 * q + 1 = s ^ 2) ↔ ∃ i, q = fib (2 * i) * fib (2 * i + 1) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨j, -, hj⟩ := lucas_sol s (5 * q + 1) (by nlinarith)
    have f1 := Nat.fib_two_mul_add_one j
    have f2 : fib (2 * j) + fib j ^ 2 = 2 * (fib j * fib (j + 1)) := by
      have := Nat.fib_two_mul j
      have hle : fib j ≤ 2 * fib (j + 1) := (Nat.fib_le_fib_succ).trans (by omega)
      rw [this]; zify [hle]; ring
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · have c := cassini i
      refine ⟨i, ?_⟩
      generalize fib (2 * i) * fib (2 * i + 1) = w at *
      omega
    · exfalso
      have c := cassini i
      have e : fib (2 * i + 1 + 1) = fib (2 * i) + fib (2 * i + 1) := Nat.fib_add_two
      rw [e] at f1 f2
      generalize fib (2 * i) = u at *
      generalize fib (2 * i + 1) = v at *
      have : 5 * q + 1 + 1 = 5 * (v * (u + v)) := by nlinarith
      omega
  · rintro ⟨i, rfl⟩
    have c := cassini i
    generalize fib (2 * i) = u at *
    generalize fib (2 * i + 1) = v at *
    refine ⟨u ^ 2 + v ^ 2, ?_⟩
    zify at *
    have c' : (1 : ℤ) = v ^ 2 - u * v - u ^ 2 := by linarith
    have : (5 * (u * v) ^ 2 + 2 * (u * v) * (v ^ 2 - u * v - u ^ 2) + (v ^ 2 - u * v - u ^ 2) ^ 2 : ℤ)
      = (u ^ 2 + v ^ 2) ^ 2 := by ring
    rw [← c'] at this; linarith

/-- the degree `k = q + 1` is then `F_{2i-1} F_{2i+2}` -/
theorem degree_fib (i : ℕ) :
    fib (2 * (i + 1)) * fib (2 * (i + 1) + 1) + 1 = fib (2 * i + 1) * fib (2 * i + 4) := by
  have c := cassini i
  have e2 : fib (2 * i + 2) = fib (2 * i) + fib (2 * i + 1) := Nat.fib_add_two
  have e3 : fib (2 * i + 3) = fib (2 * i + 1) + fib (2 * i + 2) := Nat.fib_add_two
  have e4 : fib (2 * i + 4) = fib (2 * i + 2) + fib (2 * i + 3) := Nat.fib_add_two
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * i + 2 + 1 = 2 * i + 3 by ring, e4, e3, e2]
  nlinarith

end ExtremalCovers
