import Kept.Cases
import Kept.Graph

/-!
# From two completions to a pattern

`S` and `S'` complete the same kept graph with 48 branches, and `b` is a trace of `S` only. The facts that
the certificates use are proved here.
-/

namespace Kept

open Finset
open scoped Classical

variable {L X E X' E' : Type*} [Fintype L] [Fintype X] [Fintype E] [Fintype X'] [Fintype E']
  {J N : L → L → Prop} {t : ℕ}

namespace Sys

theorem card_one {α : Type*} {s : Finset α} {a : α} (ha : a ∈ s) (h : ∀ b ∈ s, b = a) : #s = 1 :=
  card_eq_one.2 ⟨a, eq_singleton_iff_unique_mem.2 ⟨ha, h⟩⟩

/-- Exactly one of: adjacent, a common erased neighbour, a common kept leaf. -/
theorem one (S : Sys L X E J N t) (T : S.Tight) {x y : X} (h : S.br x ≠ S.br y) :
    #{p | S.I x p ∧ S.I y p} + #{z | S.M x z ∧ S.M y z} + (if S.M x y then 1 else 0) = 1 := by
  have hxy : x ≠ y := by rintro rfl; exact h rfl
  by_cases hM : S.M x y
  · rw [if_pos hM, card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ h1 => S.disj x y p hM h1.1 h1.2),
      card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ h1 => T.tri x y z hM h1.1 h1.2)]
  rw [if_neg hM]
  rcases S.diam x y h hM with ⟨p, h1, h2⟩ | ⟨z, h1, h2⟩
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ h3 => T.mix x y p z hxy h1 h2 h3.1 h3.2 :
      ({z | S.M x z ∧ S.M y z} : Finset X) = ∅),
      card_one (a := p) (by simp [h1, h2]) fun q hq => by
        simp only [mem_filter, mem_univ, true_and] at hq
        by_contra hne
        exact hxy (S.lin x y q p hne hq.1 h1 hq.2 h2)]
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ h3 => T.mix x y p z hxy h3.1 h3.2 h1 h2 :
      ({p | S.I x p ∧ S.I y p} : Finset L) = ∅),
      card_one (a := z) (by simp [h1, h2]) fun q hq => by
        simp only [mem_filter, mem_univ, true_and] at hq
        exact T.sqr x y q z hxy hq.1 hq.2 h1 h2]

theorem no_common (S : Sys L X E J N t) {x y z : X} (hxy : x ≠ y) (h : S.br x = S.br y) (h1 : S.M x z) :
    ¬ S.M y z := fun h2 => hxy (S.mate_unique z x y (S.symm _ _ h1) (S.symm _ _ h2) h)

/-- One erased neighbour in every other branch. -/
theorem card_mate (S : Sys L X E J N t) {x : X} {e : E} (h : S.br x ≠ e) : #{y | S.br y = e ∧ S.M x y} = 1 := by
  obtain ⟨y, h1, h2⟩ := S.mate x e h
  exact card_one (a := y) (by simp [h1, h2]) fun z hz => by
    simp only [mem_filter, mem_univ, true_and] at hz
    exact S.mate_unique x z y hz.2 h2 (hz.1.trans h1.symm)

theorem degM (S : Sys L X E J N t) (x : X) : #{y | S.M x y} + 1 = Fintype.card E := by
  have h : #{y | S.M x y} = #((univ : Finset E).erase (S.br x)) := by
    refine card_bij (fun y _ => S.br y) ?_ ?_ ?_
    · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy
      exact mem_erase.2 ⟨(S.ne_br x y hy).symm, mem_univ _⟩
    · intro y hy z hz e; simp only [mem_filter, mem_univ, true_and] at hy hz
      exact S.mate_unique x y z hy hz e
    · intro e he
      obtain ⟨y, h1, h2⟩ := S.mate x e (Ne.symm (mem_erase.1 he).1)
      exact ⟨y, by simpa using h2, h1⟩
  rw [h, card_erase_of_mem (mem_univ _), card_univ]
  have : 0 < Fintype.card E := Fintype.card_pos_iff.2 ⟨S.br x⟩
  omega

theorem through (S : Sys L X E J N t) (p : L) : #{x | S.I x p} = Fintype.card E := by
  rw [← card_univ]
  refine card_bij (fun x _ => S.br x) (fun _ _ => mem_univ _) ?_ ?_
  · intro x hx y hy e; simp only [mem_filter, mem_univ, true_and] at hx hy
    exact S.cover_unique p x y e hx hy
  · intro e _
    obtain ⟨x, h1, h2⟩ := S.cover p e
    exact ⟨x, by simpa using h2, h1⟩

theorem through_br (S : Sys L X E J N t) (p : L) (e : E) : #{x | S.I x p ∧ S.br x = e} = 1 := by
  obtain ⟨x, h1, h2⟩ := S.cover p e
  exact card_one (a := x) (by simp [h1, h2]) fun z hz => by
    simp only [mem_filter, mem_univ, true_and] at hz
    exact S.cover_unique p z x (hz.2.trans h1.symm) hz.1 h2

theorem two_leaves (S : Sys L X E J N t) {p q : L} (h : p ≠ q) : #{x | S.I x p ∧ S.I x q} = if J p q then 1 else 0 := by
  split_ifs with hJ
  · obtain ⟨_, x, h1, h2⟩ := (S.joined p q).1 hJ
    exact card_one (a := x) (by simp [h1, h2]) fun z hz => by
      simp only [mem_filter, mem_univ, true_and] at hz
      exact S.lin z x p q h hz.1 hz.2 h1 h2
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h1 => hJ ((S.joined p q).2 ⟨h, x, h1⟩))

theorem swap {α β : Type*} (s : Finset α) (A : Finset β) (R : α → β → Prop) :
    ∑ x ∈ s, #{q ∈ A | R x q} = ∑ q ∈ A, #{x ∈ s | R x q} := by
  simp_rw [card_filter]; exact sum_comm

theorem sq_pairs {ι : Type*} [Fintype ι] (z : X → ℤ) (R : ι → X → Prop) : ∑ i, (∑ x with R i x, z x) ^ 2 =
    ∑ x, ∑ y, z x * z y * (#{i | R i x ∧ R i y} : ℤ) := by
  have h : ∀ i, (∑ x with R i x, z x) ^ 2 = ∑ x, ∑ y, z x * z y * (if R i x ∧ R i y then 1 else 0) := by
    intro i
    rw [sq, sum_filter, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h1 : R i x <;> by_cases h2 : R i y <;> simp [h1, h2]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum]; simp

/-- Double counting of pairs (trace through `p`, leaf in `A`). -/
theorem sum_meet (S : Sys L X E J N t) (A : Finset L) (p : L) :
    ∑ x with S.I x p, #{q ∈ A | S.I x q} = ∑ q ∈ A, #{x | S.I x p ∧ S.I x q} := by
  rw [swap]; simp_rw [filter_filter]

theorem sum_meet_off (S : Sys L X E J N t) {A : Finset L} {p : L} (hp : p ∉ A) :
    ∑ x with S.I x p, #{q ∈ A | S.I x q} = #{q ∈ A | J p q} := by
  rw [S.sum_meet, card_filter]
  exact sum_congr rfl fun q hq => S.two_leaves (by rintro rfl; exact hp hq)

theorem sum_meet_in (S : Sys L X E J N t) {A : Finset L} {p : L} (hp : p ∈ A) (hA : ∀ q ∈ A, q ≠ p → J p q) :
    ∑ x with S.I x p, #{q ∈ A | S.I x q} + 1 = Fintype.card E + #A := by
  rw [S.sum_meet, ← add_sum_erase _ _ hp, sum_congr rfl (g := fun _ => 1) fun q hq => by
    rw [S.two_leaves (mem_erase.1 hq).1.symm, if_pos (hA q (mem_erase.1 hq).2 (mem_erase.1 hq).1)]]
  simp only [and_self, S.through, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hp]
  have := card_pos.2 ⟨p, hp⟩; omega

theorem card_br (S : Sys L X E J N t) (e : E) : t * #{x | S.br x = e} = Fintype.card L := by
  have h : ∑ x with S.br x = e, #{p | S.I x p} = ∑ p : L, #{x | S.br x = e ∧ S.I x p} := by
    rw [swap]; simp_rw [filter_filter]
  simp_rw [S.size, and_comm, S.through_br] at h
  simp at h; rw [mul_comm]; exact h

/-! ### The eigenvalue bound -/

theorem spec (S : Sys L X E J N 48) (T : S.Tight) (hE : Fintype.card E = 9)
    (hL : Fintype.card L = 2688) (z : X → ℤ) : 224 * ∑ p, (∑ x with S.I x p, z x) ^ 2 ≤
      12600 * ∑ x, z x ^ 2 + 192 * (∑ x, z x) ^ 2 - 225 * ∑ e, (∑ x with S.br x = e, z x) ^ 2 := by
  have hB : ∀ e, #{x | S.br x = e} = 56 := fun e => by have := S.card_br e; omega
  let a : X → ℤ := fun w => ∑ y with S.M w y, z y
  have h1 := sq_pairs z fun (p : L) x => S.I x p
  have h2 := sq_pairs z fun (w : X) x => S.M w x
  have h3 := sq_pairs z fun (e : E) x => S.br x = e
  have h4 : ∑ x, z x * a x = ∑ x, ∑ y, z x * z y * (if S.M x y then 1 else 0) := by
    refine sum_congr rfl fun x _ => ?_
    simp only [a]; rw [sum_filter, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have h5 : (∑ x, z x) ^ 2 = ∑ x, ∑ y, z x * z y := by rw [sq, sum_mul_sum]
  have h6 : 56 * ∑ x, z x ^ 2 = ∑ x, ∑ y, z x * z y * (if x = y then 56 else 0) := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    simp; ring
  have key : ∑ p, (∑ x with S.I x p, z x) ^ 2 + ∑ w, a w ^ 2 + ∑ x, z x * a x =
      (∑ x, z x) ^ 2 - ∑ e, (∑ x with S.br x = e, z x) ^ 2 + 56 * ∑ x, z x ^ 2 := by
    simp only [a]
    rw [h1, h2, h3, h5, h6]
    simp only [a] at h4
    rw [h4]
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have hsw : (#{w | S.M w x ∧ S.M w y} : ℤ) = #{w | S.M x w ∧ S.M y w} := by
      congr 2; ext w; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨S.symm _ _ h.1, S.symm _ _ h.2⟩, fun h => ⟨S.symm _ _ h.1, S.symm _ _ h.2⟩⟩
    rw [hsw]
    have hbr : (#{e | S.br x = e ∧ S.br y = e} : ℤ) = if S.br x = S.br y then 1 else 0 := by
      split_ifs with h
      · rw [h]; simp [filter_eq]
      · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
        exact fun e _ h7 => h (h7.1.trans h7.2.symm)
    rw [hbr]
    by_cases hxy : x = y
    · subst hxy
      have h7 := S.degM x
      have h8 : ¬ S.M x x := fun h => S.ne_br x x h rfl
      have h9 : #{w | S.M x w} = 8 := by omega
      simp only [and_self, S.size, h9, h8, if_true, if_false]; push_cast; ring
    · rw [if_neg hxy]
      by_cases hb : S.br x = S.br y
      · rw [if_pos hb, if_neg fun h => S.ne_br x y h hb,
          card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ h => hxy (S.cover_unique p x y hb h.1 h.2)),
          card_eq_zero.2 (filter_eq_empty_iff.2 fun w _ h => S.no_common hxy hb h.1 h.2)]
        push_cast; ring
      · have h7 := S.one T hb
        rw [if_neg hb]
        have h8 : (#{p | S.I x p ∧ S.I y p} : ℤ) + #{w | S.M x w ∧ S.M y w} + (if S.M x y then 1 else 0) = 1 := by
          exact_mod_cast h7
        linear_combination (z x * z y) * h8
  have hs : ∀ e, ∑ w with S.br w = e, (2 * a w + z w) = 2 * ∑ x, z x - ∑ x with S.br x = e, z x := by
    intro e
    have h7 : ∑ w with S.br w = e, a w = ∑ x, z x - ∑ x with S.br x = e, z x := by
      simp only [a]
      simp_rw [sum_filter _ z]
      rw [sum_comm, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul]
      by_cases h : S.br y = e
      · rw [if_pos h, card_eq_zero.2 (filter_eq_empty_iff.2 fun w _ h8 => S.ne_br w y h8.2 (h8.1.trans h.symm))]
        simp
      · have h8 : #{w | S.br w = e ∧ S.M w y} = 1 := by
          rw [← S.card_mate h]; congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => ⟨h.1, S.symm _ _ h.2⟩, fun h => ⟨h.1, S.symm _ _ h.2⟩⟩
        rw [if_neg h, h8]; simp
    rw [sum_add_distrib, ← mul_sum, h7]; ring
  have hfw : ∀ g : X → ℤ, ∑ e, ∑ x with S.br x = e, g x = ∑ x, g x := fun g => by
    simp_rw [sum_filter]; rw [sum_comm]; simp
  have hc : ∑ e, (2 * ∑ x, z x - ∑ x with S.br x = e, z x) ^ 2 ≤ 56 * ∑ w, (2 * a w + z w) ^ 2 := by
    refine (sum_le_sum (g := fun e => 56 * ∑ w with S.br w = e, (2 * a w + z w) ^ 2) fun e _ => ?_).trans_eq
      (by rw [← mul_sum, hfw])
    have := sq_sum_le_card_mul_sum_sq (s := ({w | S.br w = e} : Finset X)) (f := fun w => 2 * a w + z w)
    rw [hs, hB] at this; exact_mod_cast this
  have hc2 : ∑ e, (2 * ∑ x, z x - ∑ x with S.br x = e, z x) ^ 2 =
      32 * (∑ x, z x) ^ 2 + ∑ e, (∑ x with S.br x = e, z x) ^ 2 := by
    have h7 : ∀ e, (2 * ∑ x, z x - ∑ x with S.br x = e, z x) ^ 2 = 4 * (∑ x, z x) ^ 2 -
        4 * (∑ x, z x) * (∑ x with S.br x = e, z x) + (∑ x with S.br x = e, z x) ^ 2 := fun e => by ring
    simp_rw [h7]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hfw, sum_const, card_univ, hE]; simp; ring
  have h8 : ∑ w, (2 * a w + z w) ^ 2 = 4 * ∑ w, a w ^ 2 + 4 * ∑ x, z x * a x + ∑ x, z x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [hc2, h8] at hc
  linarith

end Sys
end Kept
