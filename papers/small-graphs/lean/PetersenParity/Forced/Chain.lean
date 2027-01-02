import PetersenParity.Forced.Small
/-! # A long list of case analyses, each starting from a pattern settled before -/
namespace PetersenParity.Forced
open PetersenParity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- `R` holds the known patterns. Each step `(T, j, c)` shows by the case analysis `c` that the pattern `(t, T)` follows from the
`j`-th known one, and puts `(t, T)` in front of the list. -/
def chain (t : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × Tree) → Bool
  | _, [] => true
  | R, (T, j, c) :: l => (match R[j]? with
    | some r => wf r.1 r.2 (compl r.1 r.2) && check t T c r.1 r.2 (compl r.1 r.2)
    | none => false) && chain t ((t, T) :: R) l

/-- The known patterns after the steps `l`. -/
def pass (t : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ × Tree) → List (ℕ × ℕ)
  | R, [] => R
  | R, s :: l => pass t ((t, s.1) :: R) l

theorem pass_sound (hG : Moore G k) {t : ℕ} {l : List (ℕ × ℕ × Tree)} : ∀ {R : List (ℕ × ℕ)}, (∀ r ∈ R, Occ G (pat r.1 r.2)) →
    chain t R l = true → ∀ r ∈ pass t R l, Occ G (pat r.1 r.2) := by
  induction l with
  | nil => intro R hR _; exact hR
  | cons s l ih =>
    obtain ⟨T, j, c⟩ := s
    intro R hR h
    rw [chain, Bool.and_eq_true] at h
    refine ih (fun r hr => ?_) h.2
    rcases List.mem_cons.1 hr with rfl | hr
    · cases hr : R[j]? with
      | none => rw [hr] at h; exact Bool.noConfusion h.1
      | some r =>
        rw [hr] at h
        have h2 := Bool.and_eq_true _ _ |>.mp h.1
        exact derive hG _ c h2.1 h2.2 (hR r (List.mem_of_getElem? hr))
    · exact hR r hr
end PetersenParity.Forced
