import Kept.Sound

/-! Boxes of size vectors, and trees of cuts which show that boxes cover everything. -/

namespace Kept.Form

structure Bx where
  (l h : Lin) (c : Cert)

inductive Tree
  | lf (i : ℕ)
  | nd (j : ℕ) (c : ℤ) (a b : Tree)

def Tree.ok (bs : List Bx) : Tree → Lin → Lin → Bool
  | .lf i, l, h => match bs[i]? with
    | none => false
    | some b => (List.range 8).all fun j => decide (b.l.getD j 0 ≤ l.getD j 0 ∧ h.getD j 0 ≤ b.h.getD j 0)
  | .nd j c a b, l, h => a.ok bs l (h.set j c) && b.ok bs (l.set j (c + 1)) h

def InB (l h v : Lin) : Prop := ∀ j < 8, l.getD j 0 ≤ v.getD j 0 ∧ v.getD j 0 ≤ h.getD j 0

theorem getD_set (l : Lin) (j i : ℕ) (c : ℤ) : (l.set j c).getD i 0 = l.getD i 0 ∨
    (i = j ∧ (l.set j c).getD i 0 = c) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2
  · exact .inr ⟨h1.symm, rfl⟩
  · left; subst h1; rw [List.getElem?_eq_none (by omega)]
  · exact .inl rfl

theorem Tree.sound (bs : List Bx) (t : Tree) (l h v : Lin) (ht : t.ok bs l h = true) (hv : InB l h v) :
    ∃ b ∈ bs, InB b.l b.h v := by
  induction t generalizing l h with
  | lf i =>
    simp only [Tree.ok] at ht
    split at ht
    · exact absurd ht (by simp)
    · rename_i b hb
      simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at ht
      exact ⟨b, List.mem_of_getElem? hb, fun j hj =>
        ⟨(ht j hj).1.trans (hv j hj).1, (hv j hj).2.trans (ht j hj).2⟩⟩
  | nd j c a b iha ihb =>
    simp only [Tree.ok, Bool.and_eq_true] at ht
    by_cases h1 : v.getD j 0 ≤ c
    · refine iha _ _ ht.1 fun i hi => ⟨(hv i hi).1, ?_⟩
      rcases getD_set h j i c with h2 | ⟨rfl, h2⟩
      · rw [h2]; exact (hv i hi).2
      · rw [h2]; exact h1
    · refine ihb _ _ ht.2 fun i hi => ⟨?_, (hv i hi).2⟩
      rcases getD_set l j i (c + 1) with h2 | ⟨rfl, h2⟩
      · rw [h2]; exact (hv i hi).1
      · rw [h2]; omega

end Kept.Form
