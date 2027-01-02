import PentagonSystems.Triple

/-!
# How little of "every path in exactly `l` members" is used

Only the paths that cross one split of the vertices matter, and only modulo 3.
-/

open Finset

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pentagons

variable {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]

/-- Paths `u - v - w`, with a direction, whose two edges both cross from one half to the other. -/
def crossing (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Bool) : Finset (V × V × V) :=
  univ.filter fun p =>
    (G.Adj p.2.1 p.1 ∧ s p.1 ≠ s p.2.1) ∧ (G.Adj p.2.1 p.2.2 ∧ s p.2.2 ≠ s p.2.1) ∧ p.1 ≠ p.2.2

theorem card_crossing (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Bool) :
    #(crossing G s) = ∑ v, across G s v * (across G s v - 1) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun p : V × V × V => p.2.1) (t := univ) (by simp)]
  refine sum_congr rfl fun v _ => ?_
  rw [Nat.mul_sub, mul_one]
  unfold across
  rw [← offDiag_card]
  refine card_bij (fun p _ => (p.1, p.2.2)) ?_ ?_ ?_
  · rintro ⟨u, v', w⟩ hp
    simp only [crossing, mem_filter, mem_univ, true_and] at hp
    obtain ⟨⟨h1, h2, h3⟩, rfl⟩ := hp
    simp only [mem_offDiag, mem_filter, mem_univ, true_and]
    exact ⟨h1, h2, h3⟩
  · rintro ⟨u, v', w⟩ hp ⟨u', v'', w'⟩ hp' e
    simp only [crossing, mem_filter, mem_univ, true_and] at hp hp'
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, hp.2.trans hp'.2.symm, e.2⟩
  · rintro ⟨u, w⟩ hp
    simp only [mem_offDiag, mem_filter, mem_univ, true_and] at hp
    exact ⟨(u, v, w), by simp only [crossing, mem_filter, mem_univ, true_and]; exact ⟨hp, trivial⟩, rfl⟩

/-- **The count modulo 3, for any collection of 5-cycles.** The multiplicities of the crossing
paths add up to a multiple of 6 (each path is counted in both directions). -/
theorem six_dvd_sum (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Bool) (hs : NoSingle G s)
    (c : ι → ZMod 5 → V) (h : ∀ i, IsPentagon G (c i)) :
    6 ∣ ∑ p ∈ crossing G s, #{i | Contains (c i) p.1 p.2.1 p.2.2} := by
  classical
  let P := crossing G s
  have e2 : ∑ p ∈ P, #{i | Contains (c i) p.1 p.2.1 p.2.2}
      = ∑ i, #{p ∈ P | Contains (c i) p.1 p.2.1 p.2.2} := by
    simp only [card_filter]
    rw [sum_comm]
  change 6 ∣ ∑ p ∈ P, _
  rw [e2]
  refine dvd_sum fun i _ => ?_
  have hp := h i
  have n2 : ∀ j : ZMod 5, j - 1 ≠ j + 1 := by decide
  let J : Finset (ZMod 5) := {j | s (c i (j - 1)) ≠ s (c i j) ∧ s (c i (j + 1)) ≠ s (c i j)}
  let g : ZMod 5 × Bool → V × V × V := fun q =>
    if q.2 then (c i (q.1 - 1), c i q.1, c i (q.1 + 1)) else (c i (q.1 + 1), c i q.1, c i (q.1 - 1))
  have gi : Function.Injective g := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ e
    have m : ∀ q, (g q).2.1 = c i q.1 := by rintro ⟨j, _ | _⟩ <;> rfl
    have e3 : j = j' := hp.inj (by have := congrArg (fun p => p.2.1) e; simpa only [m] using this)
    subst e3
    have e4 := congrArg Prod.fst e
    cases b <;> cases b'
    · rfl
    · exact absurd (hp.inj e4).symm (n2 j)
    · exact absurd (hp.inj e4) (n2 j)
    · rfl
  have back : ∀ j, G.Adj (c i j) (c i (j - 1)) := fun j => by
    have := hp.adj (j - 1); rw [sub_add_cancel] at this; exact this.symm
  have e3 : ({p ∈ P | Contains (c i) p.1 p.2.1 p.2.2} : Finset _) = (J ×ˢ univ).image g := by
    ext ⟨u, v, w⟩
    simp only [P, crossing, J, mem_filter, mem_univ, true_and, mem_image, mem_product, and_true, Prod.exists]
    constructor
    · rintro ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩, j, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨j, true, ⟨a2, a4⟩, rfl⟩
      · exact ⟨j, false, ⟨a4, a2⟩, rfl⟩
    · rintro ⟨j, b, ⟨a1, a2⟩, e⟩
      cases b
      · simp only [g, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨⟨⟨hp.adj j, a2⟩, ⟨back j, a1⟩, fun e => n2 j (hp.inj e).symm⟩, j, rfl, .inr ⟨rfl, rfl⟩⟩
      · simp only [g, ↓reduceIte, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl⟩ := e
        exact ⟨⟨⟨back j, a1⟩, ⟨hp.adj j, a2⟩, fun e => n2 j (hp.inj e)⟩, j, rfl, .inl ⟨rfl, rfl⟩⟩
  rw [e3, card_image_of_injective _ gi, card_product, card_univ, Fintype.card_bool]
  rcases none_or_three (fun j => s (c i j)) (hs _ hp) with e | e
  · have : #J = 0 := e
    rw [this]; norm_num
  · have : #J = 3 := e
    rw [this]

/-- Congruent summands give congruent sums. -/
theorem sum_modEq {α : Type} (S : Finset α) (f g : α → ℕ) (h : ∀ p ∈ S, f p ≡ g p [MOD 3]) :
    ∑ p ∈ S, f p ≡ ∑ p ∈ S, g p [MOD 3] := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun p hp => h p (mem_insert_of_mem hp))

/-- **Hoffman–Singleton graph: one split, modulo 3.** If every path that crosses between the two
halves lies in a number of members that is `l` modulo 3, then 3 divides `l`. Nothing is asked of the
other paths. -/
theorem hs_three_dvd_of_crossing (c : ι → ZMod 5 → HV) (h : ∀ i, IsPentagon hs (c i)) (l : ℕ)
    (hl : ∀ p ∈ crossing hs Prod.fst, #{i | Contains (c i) p.1 p.2.1 p.2.2} ≡ l [MOD 3]) :
    3 ∣ l := by
  have h1 := six_dvd_sum hs Prod.fst hs_noSingle c h
  have h2 : ∑ p ∈ crossing hs Prod.fst, #{i | Contains (c i) p.1 p.2.1 p.2.2} ≡
      ∑ p ∈ crossing hs Prod.fst, l [MOD 3] := by
    exact sum_modEq _ _ _ hl
  rw [sum_const, card_crossing, hs_across, smul_eq_mul] at h2
  unfold Nat.ModEq at h2
  omega

theorem sum_add_zeros {α : Type} (S : Finset α) (f : α → ℕ) (h : ∀ p ∈ S, f p ≤ 1) :
    ∑ p ∈ S, f p + #{p ∈ S | f p = 0} = #S := by
  rw [card_filter, ← sum_add_distrib, card_eq_sum_ones]
  refine sum_congr rfl fun p hp => ?_
  have := h p hp
  split_ifs <;> omega

/-- **Packings.** If no crossing path lies in two members, then at least two crossing paths (four,
counted with direction) lie in none. -/
theorem hs_packing (c : ι → ZMod 5 → HV) (h : ∀ i, IsPentagon hs (c i))
    (h1 : ∀ p ∈ crossing hs Prod.fst, #{i | Contains (c i) p.1 p.2.1 p.2.2} ≤ 1) :
    4 ≤ #{p ∈ crossing hs Prod.fst | #{i | Contains (c i) p.1 p.2.1 p.2.2} = 0} := by
  have h2 := six_dvd_sum hs Prod.fst hs_noSingle c h
  have h3 : ∑ p ∈ crossing hs Prod.fst, #{i | Contains (c i) p.1 p.2.1 p.2.2} +
      #{p ∈ crossing hs Prod.fst | #{i | Contains (c i) p.1 p.2.1 p.2.2} = 0} = 1000 := by
    rw [← hs_across, ← card_crossing]; exact sum_add_zeros _ _ h1
  omega

end Pentagons
