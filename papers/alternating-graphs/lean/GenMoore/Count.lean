import Mathlib

/-!
# The number of vertices

Abreu, Funk, Labbate and Napolitano (arXiv 1002.1032, section 1) put `δ(κ) = n - κ² + κ - 1` and
conjecture that the only integer solutions of `δ^m(κ) = κ` are `n = κ² + 1` and, for even `m`,
`n = (κ - 1)² + 2`.
-/

namespace GenMoore

/-- the change of the row sum under `Θ` -/
def delta (n κ : ℤ) : ℤ := n - κ ^ 2 + κ - 1

theorem delta_sub (n x y : ℤ) : delta n x - delta n y = (x - y) * (1 - (x + y)) := by
  unfold delta; ring

/-- **The conjecture of Abreu, Funk, Labbate and Napolitano.** -/
theorem iterate_delta_eq_iff (n κ : ℤ) (m : ℕ) (hm : 0 < m) :
    (delta n)^[m] κ = κ ↔ n = κ ^ 2 + 1 ∨ (n = (κ - 1) ^ 2 + 2 ∧ Even m) := by
  constructor
  · intro h
    -- the consecutive differences divide each other, and come back after `m` steps
    let e : ℕ → ℤ := fun i => (delta n)^[i + 1] κ - (delta n)^[i] κ
    have he : ∀ i, e i ∣ e (i + 1) := fun i => by
      simp only [e, Function.iterate_succ_apply']
      rw [delta_sub]
      exact Dvd.intro _ rfl
    have hmono : ∀ i j, e i ∣ e (i + j) := fun i j => by
      induction j with
      | zero => exact dvd_rfl
      | succ j ih => exact ih.trans (he _)
    have hper : ∀ i, e (i + m) = e i := fun i => by
      simp only [e]
      rw [show i + m + 1 = (i + 1) + m by ring, Function.iterate_add_apply _ (i + 1) m, h,
        Function.iterate_add_apply _ i m, h]
    have back : ∀ i, e (i + 1) ∣ e i := fun i => by
      have := hmono (i + 1) (m - 1)
      rwa [show i + 1 + (m - 1) = i + m by omega, hper] at this
    obtain ⟨l, hl⟩ : ∃ l, l = delta n κ := ⟨_, rfl⟩
    have e0 : e 0 = l - κ := by simp [e, hl]
    have e1 : e 1 = (l - κ) * (1 - (l + κ)) := by
      simp only [e, Function.iterate_succ_apply', Function.iterate_zero, id, ← hl]
      rw [← delta_sub n, ← hl]
    have e2 : e 2 = e 1 * (1 - (delta n l + l)) := by
      have : e 1 = delta n l - l := by
        simp only [e, Function.iterate_succ_apply', Function.iterate_zero, id, ← hl]
      rw [this, ← delta_sub n]
      simp only [e, Function.iterate_succ_apply', Function.iterate_zero, id, ← hl]
    by_cases h0 : l = κ
    · left; rw [hl] at h0; unfold delta at h0; linarith
    have hne : l - κ ≠ 0 := sub_ne_zero.2 h0
    have unit : ∀ x y : ℤ, x ≠ 0 → x * y ∣ x → y = 1 ∨ y = -1 := fun x y hx hd => by
      refine Int.isUnit_iff.1 (isUnit_of_dvd_one ?_)
      exact (mul_dvd_mul_iff_left hx).1 (by simpa using hd)
    have u1 := unit _ _ hne (by rw [← e1, ← e0]; exact back 0)
    have h1 : e 1 ≠ 0 := by
      rw [e1]; refine mul_ne_zero hne ?_
      rcases u1 with h | h <;> rw [h] <;> decide
    have u2 := unit _ _ h1 (by rw [← e2]; exact back 1)
    have hd := delta_sub n l κ
    rw [← hl] at hd
    have hsum : l + κ = 2 := by
      rcases u1 with h | h
      · exfalso
        rw [h] at hd
        rcases u2 with h' | h' <;> omega
      · omega
    have hn : n = (κ - 1) ^ 2 + 2 := by unfold delta at hl; nlinarith
    refine Or.inr ⟨hn, ?_⟩
    have h2 : (delta n)^[2] κ = κ := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id, ← hl]
      rw [show l = 2 - κ by omega, hn]; unfold delta; ring
    by_contra hodd
    obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.1 hodd
    rw [add_comm, Function.iterate_add_apply, Function.iterate_mul,
      Function.iterate_fixed h2, Function.iterate_one, ← hl] at h
    exact h0 h
  · rintro (h | ⟨h, t, rfl⟩)
    · exact Function.iterate_fixed (by rw [h]; unfold delta; ring) m
    · rw [← two_mul, Function.iterate_mul]
      refine Function.iterate_fixed ?_ t
      change delta n (delta n κ) = κ
      rw [h]; unfold delta; ring

end GenMoore
