import General.Sharp

/-!
# Not a plane: at least `n + 2` wrong points and at least `n + 2` wrong lines

Every wrong point lies on at least two wrong lines. With the count of squares this bounds both
numbers from below.
-/

namespace General
open Finset Classical
set_option linter.unusedSectionVars false

variable {P Λ : Type*} [Fintype P] [Fintype Λ] {I : P → Λ → Prop} {n : ℕ}

/-- a wrong point has another point joined to it at least twice -/
lemma Reg.exists_pos (h : Reg I n) {x : P} (hx : x ∈ WP I) : ∃ y, 0 < M I n x y := by
  by_contra c
  push Not at c
  obtain ⟨y, hy⟩ := h.mem_WP.1 hx
  exact hy ((sum_eq_zero_iff_of_nonpos fun z _ => c z).1 (h.row (n := n) x) y (mem_univ _))

/-- **Every wrong point lies on at least two wrong lines.** -/
lemma Reg.two_le (h : Reg I n) {x : P} (hx : x ∈ WP I) : 2 ≤ t (fun β x => I x β) x := by
  obtain ⟨y, hy⟩ := h.exists_pos hx
  have hne : x ≠ y := fun e => by rw [e, h.M_self] at hy; exact lt_irrefl _ hy
  have h1 : ({β | I x β ∧ I y β} : Finset Λ) ⊆ {β ∈ WL I | I x β} := by
    intro β hβ
    simp only [mem_filter, mem_univ, true_and] at hβ ⊢
    refine ⟨?_, hβ.1⟩
    by_contra c
    exact hy.ne' (h.on_right c hβ.1 hβ.2)
  have h2 := card_le_card h1
  rw [M_ne hne] at hy
  have h3 : t (fun β x => I x β) x = #{β ∈ WL I | I x β} := by
    rw [t_flip]; unfold b; rw [sum_boole]
  rw [h3]; lia

lemma Reg.lines_ge (h : Reg I n) (h0 : (WP I).Nonempty) : n + 2 ≤ #(WL I) := by
  have h1 := h.flip.squares
  rw [WP_flip, WL_flip] at h1
  have h2 : 0 ≤ ∑ x ∈ WP I, (t (fun β x => I x β) x * t (fun β x => I x β) x
      - 2 * t (fun β x => I x β) x) :=
    sum_nonneg fun x hx => by nlinarith [h.two_le hx]
  obtain ⟨x, hx⟩ := h0
  have h3 : 0 < #(WL I) := by
    by_contra c
    have h4 := h.two_le hx
    rw [t_flip, card_eq_zero.1 (by lia : #(WL I) = 0), sum_empty] at h4
    lia
  have h5 : (0 : ℤ) < #(WL I) := by exact_mod_cast h3
  have h6 : (0 : ℤ) ≤ #(WL I) * (#(WL I) - (n + 2)) := by linarith
  have := nonneg_of_mul_nonneg_right h6 h5
  lia

/-- **Main theorem.** `n² + n + 1` points and as many lines, `n + 1` points on every line and
`n + 1` lines on every point, `n ≥ 2`. Either this is a projective plane, or at least `n + 2` points
and at least `n + 2` lines are wrong, and at least `2n` of one of the two kinds. -/
theorem plane_or_many (h : Reg I n) (hn : 2 ≤ n) : IsPlane I n ∨
    n + 2 ≤ #(WP I) ∧ n + 2 ≤ #(WL I) ∧ 2 * n ≤ max #(WP I) #(WL I) := by
  by_cases c : IsPlane I n
  · exact Or.inl c
  right
  have h1 : (WP I).Nonempty ∨ (WL I).Nonempty := by
    by_contra d
    push Not at d
    refine c ⟨h, fun x y hxy => ?_, fun x y hxy => ?_⟩ <;> by_contra e
    · have : x ∈ WP I := by simp only [WP, mem_filter, mem_univ, true_and]; exact ⟨y, hxy.symm, e⟩
      simp [d.1] at this
    · have : x ∈ WL I := by simp only [WL, mem_filter, mem_univ, true_and]; exact ⟨y, hxy.symm, e⟩
      simp [d.2] at this
  have h2 : n + 2 ≤ #(WP I) ∧ n + 2 ≤ #(WL I) := by
    rcases h1 with h1 | h1
    · have k := h.lines_ge h1
      exact ⟨by simpa [WP_flip, WL_flip] using h.flip.lines_ge (by rw [WP_flip]; exact card_pos.1 (by lia)), k⟩
    · have k : n + 2 ≤ #(WP I) := by simpa [WL_flip] using h.flip.lines_ge (by rw [WP_flip]; exact h1)
      exact ⟨k, h.lines_ge (card_pos.1 (by lia))⟩
  exact ⟨h2.1, h2.2, (plane_or_many_wrong h hn).resolve_left fun e => c ⟨h, e⟩⟩

end General
