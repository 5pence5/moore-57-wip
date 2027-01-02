import HSUnique.Basic
/-! # The Hoffman–Singleton graph, by Robertson's rule -/
namespace HSUnique

/-- `(false, a, i)` is place `i` of pentagon `a`; `(true, l, i)` is place `i` of pentagram `l`. -/
abbrev W := Bool × ZMod 5 × ZMod 5

def hsAdj (x y : W) : Prop :=
  match x, y with
  | (false, a, i), (false, a', i') => a = a' ∧ (i' = i + 1 ∨ i = i' + 1)
  | (true, l, i), (true, l', i') => l = l' ∧ (i' = i + 2 ∨ i = i' + 2)
  | (false, a, i), (true, l, j) => j = i + l * a
  | (true, l, j), (false, a, i) => j = i + l * a

instance : DecidableRel hsAdj := fun x y => by
  unfold hsAdj; rcases x with ⟨_ | _, a, i⟩ <;> rcases y with ⟨_ | _, a', i'⟩ <;> infer_instance

def HS : SimpleGraph W where
  Adj := hsAdj
  symm := ⟨by
    rintro ⟨_ | _, a, i⟩ ⟨_ | _, a', i'⟩ h <;> simp only [hsAdj] at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro ⟨_ | _, a, i⟩ h <;> simp only [hsAdj, true_and] at h <;> revert i <;> decide⟩

instance : DecidableRel HS.Adj := fun x y => inferInstanceAs (Decidable (hsAdj x y))

set_option maxRecDepth 10000 in
/-- Any two different nonadjacent vertices have exactly one common neighbour; adjacent vertices have
none; all degrees are 7. -/
theorem hs_moore : Moore HS 7 := by
  have h1 : ∀ x, HS.degree x = 7 := by decide +kernel
  have h2 : ∀ x y, HS.Adj x y → ∀ z, HS.Adj y z → ¬ HS.Adj z x := by decide +kernel
  have h3 : ∀ x y, x ≠ y → ¬ HS.Adj x y → ∃ w, HS.Adj w x ∧ HS.Adj w y := by decide +kernel
  have h4 : ∀ x y, x ≠ y → (Finset.univ.filter fun w => HS.Adj w x ∧ HS.Adj w y).card ≤ 1 := by
    decide +kernel
  exact ⟨h1, fun a b c => h2 _ _ a _ b c, fun a b => h3 _ _ a b, fun a b c d e =>
    Finset.card_le_one.1 (h4 _ _ a) _ (by simp [b, c]) _ (by simp [d, e])⟩

end HSUnique
