import Mathlib

/-! # A map that is additive at nearly all pairs agrees nearly everywhere with a homomorphism -/

open Finset

namespace NearProjective

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem hom99 (F : G → G)
    (h : 100 * #{p : G × G | F (p.1 + p.2) ≠ F p.1 + F p.2} ≤ Fintype.card G ^ 2) :
    ∃ l : G →+ G, 10 * #{b | l b ≠ F b} ≤ Fintype.card G := by
  classical
  set n := Fintype.card G with hn
  have hn0 : 0 < n := Fintype.card_pos
  have key : ∀ g, ∃ c, 50 * #{b | F (g + b) - F b ≠ c} ≤ n := by
    intro g
    let B : Finset (G × G) := {p | F (p.1 + p.2) ≠ F p.1 + F p.2}
    let R : Finset (G × G) := {p | F (g + p.1) - F p.1 ≠ F (g + p.2) - F p.2}
    have hR : #R ≤ 2 * #B := by
      have hs : R ⊆ ({p : G × G | (g + p.1, p.2) ∈ B} : Finset _) ∪
          ({p : G × G | (p.1, g + p.2) ∈ B} : Finset _) := by
        intro p hp
        simp only [R, B, mem_filter, mem_univ, true_and, mem_union] at hp ⊢
        by_contra hc; push Not at hc
        apply hp
        have e1 : g + p.1 + p.2 = p.1 + (g + p.2) := by abel
        rw [e1, hc.2] at hc
        have := hc.1
        rw [sub_eq_sub_iff_add_eq_add, ← this]; abel
      refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
      have a1 : #({p : G × G | (g + p.1, p.2) ∈ B} : Finset _) ≤ #B :=
        card_le_card_of_injOn (fun p => (g + p.1, p.2)) (fun p hp => by simpa using hp)
          (fun p _ q _ hh => by simpa [Prod.ext_iff] using hh)
      have a2 : #({p : G × G | (p.1, g + p.2) ∈ B} : Finset _) ≤ #B :=
        card_le_card_of_injOn (fun p => (p.1, g + p.2)) (fun p hp => by simpa using hp)
          (fun p _ q _ hh => by simpa [Prod.ext_iff] using hh)
      omega
    have hsum : #R = ∑ b', #{b | F (g + b) - F b ≠ F (g + b') - F b'} := by
      simp only [R, card_filter]
      rw [Fintype.sum_prod_type, sum_comm]
    obtain ⟨b', -, hb'⟩ : ∃ b' ∈ (univ : Finset G),
        50 * #{b | F (g + b) - F b ≠ F (g + b') - F b'} ≤ n := by
      by_contra hc; push Not at hc
      have := sum_lt_sum_of_nonempty univ_nonempty hc
      rw [sum_const, ← mul_sum, ← hsum, smul_eq_mul, card_univ, ← hn] at this
      have h' : 100 * #B ≤ n ^ 2 := h
      nlinarith
    exact ⟨_, hb'⟩
  choose l hl using key
  have hadd : ∀ g g', l (g + g') = l g + l g' := by
    intro g g'
    let S1 : Finset G := {b | F (g + g' + b) - F b ≠ l (g + g')}
    let S2 : Finset G := {b | F (g + (g' + b)) - F (g' + b) ≠ l g}
    let S3 : Finset G := {b | F (g' + b) - F b ≠ l g'}
    have h1 : 50 * #S1 ≤ n := hl _
    have h3 : 50 * #S3 ≤ n := hl _
    have h2 : 50 * #S2 ≤ n := by
      refine le_trans (Nat.mul_le_mul_left _ ?_) (hl g)
      exact card_le_card_of_injOn (fun b => g' + b) (fun b hb => by simpa [S2] using hb)
        (fun a _ b _ hh => by simpa using hh)
    have : ∃ b, b ∉ S1 ∪ S2 ∪ S3 := by
      by_contra hc; push Not at hc
      have : (univ : Finset G) ⊆ S1 ∪ S2 ∪ S3 := fun b _ => hc b
      have := card_le_card this
      have a1 := card_union_le (S1 ∪ S2) S3
      have a2 := card_union_le S1 S2
      rw [card_univ] at this
      omega
    obtain ⟨b, hb⟩ := this
    simp only [S1, S2, S3, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hb
    obtain ⟨⟨b1, b2⟩, b3⟩ := hb
    rw [← b1, ← b2, ← b3, ← add_assoc]; abel
  refine ⟨AddMonoidHom.mk' l hadd, ?_⟩
  -- l g = F g for most g
  let B : Finset (G × G) := {p | F (p.1 + p.2) ≠ F p.1 + F p.2}
  have h' : 100 * #B ≤ n ^ 2 := h
  let W : Finset G := {b | l b ≠ F b}
  change 10 * #W ≤ n
  have h1 : ∀ g ∈ W, 49 * n ≤ 50 * #{b | F (g + b) ≠ F g + F b} := by
    intro g hg
    have hg' : l g ≠ F g := (mem_filter.1 hg).2
    have hs : (univ : Finset G) ⊆ ({b | F (g + b) - F b ≠ l g} : Finset G) ∪
        ({b | F (g + b) ≠ F g + F b} : Finset G) := by
      intro b _
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_contra hc; push Not at hc
      apply hg'; rw [← hc.1, hc.2]; abel
    have := (card_le_card hs).trans (card_union_le _ _)
    rw [card_univ] at this
    have := hl g
    omega
  have h2 : #B = ∑ g, #{b | F (g + b) ≠ F g + F b} := by
    simp only [B, card_filter]; rw [Fintype.sum_prod_type]
  have h3 : #W * (49 * n) ≤ 50 * #B := by
    rw [h2, mul_sum, ← smul_eq_mul, ← sum_const]
    exact (sum_le_sum h1).trans (sum_le_sum_of_subset (subset_univ _))
  have : (10 * #W) * n ≤ n * n := by nlinarith
  exact Nat.le_of_mul_le_mul_right this hn0

end NearProjective
