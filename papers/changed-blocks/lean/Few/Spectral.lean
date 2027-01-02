import Few.Kept47

/-!
# The eigenvalue bound with ten erased branches

`spec47` is a slightly stronger form of Lemma 4.2. It uses the edges between erased vertices.
-/

namespace Kept.Sys

open Finset
open scoped Classical

variable {L X E X' E' : Type*} [Fintype L] [Fintype X] [Fintype E] [Fintype X'] [Fintype E']
  {J N : L → L → Prop} {t : ℕ}

/-- A leaf on a changed trace of `S` lies on many changed traces of `S'`. -/
theorem many (S : Sys L X E J N t) (S' : Sys L X' E' J N t) {b : X} {p : L} (hb : S'.New S b) (hp : S.I b p) :
    t + Fintype.card E' ≤ (Fintype.card E' - 2) * #{x | S'.I x p ∧ S.New S' x} + Fintype.card E' + 1 := by
  have h := S'.sum_meet_in (A := S.tr b) (by simpa using hp) fun q hq h =>
    (S.joined p q).2 ⟨h.symm, b, hp, by simpa using hq⟩
  rw [S.card_tr] at h
  have h1 : ∑ x with S'.I x p, #{q ∈ S.tr b | S'.I x q} ≤
      ∑ x with S'.I x p, (1 + (Fintype.card E' - 2) * if S.New S' x then 1 else 0) := by
    refine sum_le_sum fun x _ => ?_
    have e : ({q ∈ S.tr b | S'.I x q} : Finset L) = S.tr b ∩ S'.tr x := by ext q; simp
    rw [e]
    split_ifs with hx
    · have := S.overlap S' (hb x); omega
    · simp only [New, not_forall, not_not] at hx
      obtain ⟨y, hy⟩ := hx
      rw [← hy]
      have := S.meet_one (b := b) (y := y) (by rintro rfl; exact hb x hy.symm)
      omega
  rw [sum_add_distrib, ← mul_sum, ← card_filter, filter_filter, sum_const, smul_eq_mul, mul_one, S'.through] at h1
  omega

/-- With 47 kept and ten erased branches: no changed trace through a leaf, or at least six. -/
theorem six (S : Sys L X E J N 47) (S' : Sys L X' E' J N 47) (hE : Fintype.card E = 10)
    (hE' : Fintype.card E' = 10) (p : L) :
    #{x | S'.I x p ∧ S.New S' x} = 0 ∨ 6 ≤ #{x | S'.I x p ∧ S.New S' x} := by
  rcases Nat.eq_zero_or_pos (#{x | S'.I x p ∧ S.New S' x}) with h | h
  · exact .inl h
  · right
    obtain ⟨x, hx⟩ := card_pos.1 h
    simp only [mem_filter, mem_univ, true_and] at hx
    have h1 := S'.many S hx.2 hx.1
    have h2 : 0 < #{y | S.I y p ∧ S'.New S y} := by
      by_contra h3
      rw [Nat.eq_zero_of_not_pos h3, hE] at h1; omega
    obtain ⟨b, hb⟩ := card_pos.1 h2
    simp only [mem_filter, mem_univ, true_and] at hb
    have h3 := S.many S' hb.2 hb.1
    rw [hE'] at h3; omega

/-- The eigenvalue bound with ten erased branches. -/
theorem spec47 (S : Sys L X E J N 47) (T : S.Tight) (hE : Fintype.card E = 10)
    (hL : Fintype.card L = 2632) (z : X → ℤ) : 224 * ∑ p, (∑ x with S.I x p, z x) ^ 2 ≤
      12600 * ∑ x, z x ^ 2 + 188 * (∑ x, z x) ^ 2 - 225 * ∑ e, (∑ x with S.br x = e, z x) ^ 2 := by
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
      have h9 : #{w | S.M x w} = 9 := by omega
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
      36 * (∑ x, z x) ^ 2 + ∑ e, (∑ x with S.br x = e, z x) ^ 2 := by
    have h7 : ∀ e, (2 * ∑ x, z x - ∑ x with S.br x = e, z x) ^ 2 = 4 * (∑ x, z x) ^ 2 -
        4 * (∑ x, z x) * (∑ x with S.br x = e, z x) + (∑ x with S.br x = e, z x) ^ 2 := fun e => by ring
    simp_rw [h7]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hfw, sum_const, card_univ, hE]; simp; ring
  have h8 : ∑ w, (2 * a w + z w) ^ 2 = 4 * ∑ w, a w ^ 2 + 4 * ∑ x, z x * a x + ∑ x, z x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring
  rw [hc2, h8] at hc
  linarith


end Kept.Sys
