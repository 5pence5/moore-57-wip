import Kept.Facts2

/-!
# Traces that miss a trace, with 47 kept branches

The sharper form of fact 3: 4916 where the first count gives 5112. The neighbours counted by `nb` also have
to go somewhere.
-/

namespace Kept

open Finset
open scoped Classical

variable {L X E : Type*} [Fintype L] [Fintype X] [Fintype E] {J N : L → L → Prop}

namespace Sys

theorem miss47 (S : Sys L X E J N 47) (T : S.Tight) (hE : Fintype.card E = 10) (hL : Fintype.card L = 2632) (b : X) :
    ∑ p ∈ (S.tr b)ᶜ, (9 - (#{q ∈ S.tr b | J p q} : ℤ)) * (8 - (#{q ∈ S.tr b | J p q} : ℤ)) ≤ 4916 := by
  have hB : ∀ e, #{x | S.br x = e} = 56 := fun e => by have := S.card_br e; omega
  let K : Finset X := {y | S.br y ≠ S.br b ∧ ∀ q, S.I b q → ¬ S.I y q}
  have mK : ∀ {y}, y ∈ K ↔ S.br y ≠ S.br b ∧ ∀ q, S.I b q → ¬ S.I y q := by simp [K]
  -- the number of them through a leaf
  have h1 : ∀ p ∈ (S.tr b)ᶜ, (#{y ∈ K | S.I y p} : ℤ) = 9 - #{q ∈ S.tr b | J p q} := by
    intro p hp
    have hp : p ∉ S.tr b := by simpa using hp
    have h2 := S.sum_meet_off hp
    have h3 : ∑ y with S.I y p, (#{q ∈ S.tr b | S.I y q} + (if S.br y = S.br b then 1 else 0) +
        (if y ∈ K then 1 else 0)) = ∑ y with S.I y p, 1 := by
      refine sum_congr rfl fun y hy => ?_
      have hy : S.I y p := by simpa using hy
      have hyb : y ≠ b := by rintro rfl; exact hp (by simpa using hy)
      by_cases h4 : S.br y = S.br b
      · rw [if_pos h4, if_neg (fun h => (mK.1 h).1 h4), card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq h5 =>
          hyb (S.cover_unique q y b h4 h5 (by simpa using hq)))]
      · rw [if_neg h4]
        by_cases h5 : y ∈ K
        · rw [if_pos h5, card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq h6 => (mK.1 h5).2 q (by simpa using hq) h6)]
        · rw [if_neg h5]
          rw [mK] at h5; push Not at h5
          obtain ⟨q, h6, h7⟩ := h5 h4
          rw [card_one (a := q) (by simp [h6, h7]) fun r hr => by
            simp only [mem_filter, mem_tr] at hr
            by_contra hne
            exact hyb (S.lin y b r q hne hr.2 h7 hr.1 h6)]
    rw [sum_add_distrib, sum_add_distrib, h2, ← card_filter, ← card_filter, filter_filter, filter_filter,
      S.through_br, ← card_eq_sum_ones, S.through, hE] at h3
    have h4 : #{y | S.I y p ∧ y ∈ K} = #{y ∈ K | S.I y p} := by
      congr 1; ext y; simp only [mem_filter, mem_univ, true_and]; exact and_comm
    rw [h4] at h3; omega
  have hsplit : ∀ p, ((#{y ∈ K | S.I y p} : ℤ)) * (#{y ∈ K | S.I y p} - 1) =
      ∑ y ∈ K, ∑ z ∈ K, if y ≠ z ∧ S.I y p ∧ S.I z p then 1 else 0 := by
    intro p
    have h5 : (#{y ∈ K | S.I y p} : ℤ) * #{y ∈ K | S.I y p} = ∑ y ∈ K, ∑ z ∈ K, if S.I y p ∧ S.I z p then 1 else 0 := by
      rw [← sum_boole, sum_mul_sum]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      by_cases h1 : S.I y p <;> by_cases h2 : S.I z p <;> simp [h1, h2]
    have h6 : (#{y ∈ K | S.I y p} : ℤ) = ∑ y ∈ K, ∑ z ∈ K, if y = z ∧ S.I y p then 1 else 0 := by
      rw [← sum_boole]
      refine sum_congr rfl fun y hy => ?_
      simp_rw [ite_and]; rw [sum_ite_eq]; simp [hy]
    rw [mul_sub, h5, mul_one, h6, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : y = z
    · subst h; by_cases h1 : S.I y p <;> simp [h1]
    · simp [h]
  have h2 : ∑ p ∈ (S.tr b)ᶜ, (9 - (#{q ∈ S.tr b | J p q} : ℤ)) * (8 - (#{q ∈ S.tr b | J p q} : ℤ)) ≤
      ∑ y ∈ K, ∑ z ∈ K, if S.br y ≠ S.br z then (#{p | S.I y p ∧ S.I z p} : ℤ) else 0 := by
    rw [sum_congr rfl (g := fun p => ((#{y ∈ K | S.I y p} : ℤ)) * (#{y ∈ K | S.I y p} - 1)) fun p hp => by
      rw [h1 p hp]; ring]
    simp_rw [hsplit]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => sum_nonneg fun y _ => sum_nonneg
      fun z _ => by split_ifs <;> norm_num).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    by_cases h : S.br y = S.br z
    · rw [if_neg (by simpa using h)]
      refine sum_nonpos fun p _ => ?_
      rw [if_neg fun h3 => h3.1 (S.cover_unique p y z h h3.2.1 h3.2.2)]
    · have hne : y ≠ z := by rintro rfl; exact h rfl
      rw [if_pos h]; simp [hne]
  refine h2.trans ?_
  -- neighbours of a vertex inside the set
  let nb : X → ℤ := fun w => #{y ∈ K | S.M w y}
  have hdeg : ∀ w, #{y | S.M w y} = 9 := fun w => by have := S.degM w; omega
  have hcK : ∀ {c}, S.M b c → c ∈ K := fun {c} h => mK.2 ⟨(S.ne_br b c h).symm, fun q h1 h2 => S.disj b c q h h1 h2⟩
  have nb_b : nb b = 9 := by
    have h3 : #{y ∈ K | S.M b y} = 9 := by
      rw [← hdeg b]
      congr 1; ext y; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨hcK h, h⟩⟩
    simp only [nb]; rw [h3]; rfl
  have nb_c : ∀ c, S.M b c → nb c = 8 := by
    intro c hc
    have h3 : ({y ∈ K | S.M c y} : Finset X) = ({y | S.M c y} : Finset X).erase b := by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨h4, h5⟩; exact ⟨by rintro rfl; exact (mK.1 h4).1 rfl, h5⟩
      · rintro ⟨h4, h5⟩
        refine ⟨mK.2 ⟨fun h6 => h4 (S.mate_unique c y b h5 (S.symm _ _ hc) h6), fun q h6 h7 => ?_⟩, h5⟩
        exact T.mix b y q c h4.symm h6 h7 hc (S.symm _ _ h5)
    simp only [nb]; rw [h3, card_erase_of_mem (by simpa using S.symm _ _ hc), hdeg]; rfl
  have nb_d : ∀ y ∈ K, 1 ≤ nb y := by
    intro y hy
    by_cases h3 : S.M b y
    · rw [nb_c y h3]; norm_num
    · rcases S.diam b y (mK.1 hy).1.symm h3 with ⟨p, h4, h5⟩ | ⟨z, h4, h5⟩
      · exact absurd h5 ((mK.1 hy).2 p h4)
      · simp only [nb]
        exact_mod_cast card_pos.2 ⟨z, mem_filter.2 ⟨hcK h4, h5⟩⟩
  have hKe : ∀ e, e ≠ S.br b → #{y ∈ K | S.br y = e} = 9 := by
    intro e he
    have h3 := S.sum_meet_br (S.tr b) e
    have h4 : ∑ y with S.br y = e, (#{q ∈ S.tr b | S.I y q} + if y ∈ K then 1 else 0) = ∑ y with S.br y = e, 1 := by
      refine sum_congr rfl fun y hy => ?_
      have hy : S.br y = e := by simpa using hy
      have hyb : y ≠ b := by rintro rfl; exact he hy.symm
      by_cases h5 : y ∈ K
      · rw [if_pos h5, card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq h6 => (mK.1 h5).2 q (by simpa using hq) h6)]
      · rw [if_neg h5]
        rw [mK] at h5; push Not at h5
        obtain ⟨q, h6, h7⟩ := h5 (hy ▸ he)
        rw [card_one (a := q) (by simp [h6, h7]) fun r hr => by
          simp only [mem_filter, mem_tr] at hr
          by_contra hne
          exact hyb (S.lin y b r q hne hr.2 h7 hr.1 h6)]
    rw [sum_add_distrib, h3, S.card_tr, ← card_filter, filter_filter, ← card_eq_sum_ones, hB] at h4
    have h5 : #{y | S.br y = e ∧ y ∈ K} = #{y ∈ K | S.br y = e} := by
      congr 1; ext y; simp only [mem_filter, mem_univ, true_and]; exact and_comm
    omega
  have hKc : #K = 81 := by
    rw [card_eq_sum_card_fiberwise (f := S.br) (t := univ.erase (S.br b))
      (fun y hy => by simpa using (mK.1 hy).1), sum_congr rfl fun e he => hKe e (mem_erase.1 he).1]
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, hE]; rfl
  have hpt : ∀ y ∈ K, ∀ z ∈ K, (if S.br y ≠ S.br z then (#{p | S.I y p ∧ S.I z p} : ℤ) else 0) =
      1 - (if S.br z = S.br y then 1 else 0) - (if S.M y z then 1 else 0)
        - (∑ w, if y ≠ z ∧ S.M w y ∧ S.M w z then 1 else 0) := by
    intro y _ z _
    by_cases h : S.br y = S.br z
    · rw [if_neg (by simpa using h), if_pos h.symm, if_neg fun h3 => S.ne_br y z h3 h, sum_eq_zero]
      · ring
      · intro w _
        exact if_neg fun h3 => h3.1 (S.mate_unique w y z h3.2.1 h3.2.2 h)
    · have hne : y ≠ z := by rintro rfl; exact h rfl
      have h3 := S.one T h
      rw [if_pos h, if_neg (Ne.symm h)]
      have h4 : (∑ w, if y ≠ z ∧ S.M w y ∧ S.M w z then (1 : ℤ) else 0) = #{w | S.M y w ∧ S.M z w} := by
        rw [sum_boole]; congr 2; ext w; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨S.symm _ _ h.2.1, S.symm _ _ h.2.2⟩, fun h => ⟨hne, S.symm _ _ h.1, S.symm _ _ h.2⟩⟩
      rw [h4]
      have h5 : (#{p | S.I y p ∧ S.I z p} : ℤ) + #{w | S.M y w ∧ S.M z w} + (if S.M y z then 1 else 0) = 1 := by
        exact_mod_cast h3
      linarith
  rw [sum_congr rfl fun y hy => sum_congr rfl fun z hz => hpt y hy z hz]
  simp only [sum_sub_distrib]
  have s1 : ∑ y ∈ K, ∑ z ∈ K, (1 : ℤ) = 6561 := by simp [hKc]
  have s2 : ∑ y ∈ K, ∑ z ∈ K, (if S.br z = S.br y then (1 : ℤ) else 0) = 729 := by
    rw [sum_congr rfl (g := fun _ => (9 : ℤ)) fun y hy => by rw [sum_boole, hKe _ (mK.1 hy).1]; rfl]
    simp [hKc]
  have s3 : ∑ y ∈ K, ∑ z ∈ K, (if S.M y z then (1 : ℤ) else 0) = ∑ y ∈ K, nb y :=
    sum_congr rfl fun y _ => by rw [sum_boole]
  have s4 : ∑ y ∈ K, ∑ z ∈ K, ∑ w, (if y ≠ z ∧ S.M w y ∧ S.M w z then (1 : ℤ) else 0) =
      ∑ w, nb w * (nb w - 1) := by
    have h3 : ∀ w, ∑ y ∈ K, ∑ z ∈ K, (if y ≠ z ∧ S.M w y ∧ S.M w z then (1 : ℤ) else 0) = nb w * (nb w - 1) := by
      intro w
      have h5 : nb w * nb w = ∑ y ∈ K, ∑ z ∈ K, if S.M w y ∧ S.M w z then 1 else 0 := by
        simp only [nb]
        rw [← sum_boole, sum_mul_sum]
        refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
        by_cases h1 : S.M w y <;> by_cases h2 : S.M w z <;> simp [h1, h2]
      have h6 : nb w = ∑ y ∈ K, ∑ z ∈ K, if y = z ∧ S.M w y then 1 else 0 := by
        simp only [nb]
        rw [← sum_boole]
        refine sum_congr rfl fun y hy => ?_
        simp_rw [ite_and]; rw [sum_ite_eq]; simp [hy]
      rw [mul_sub, h5, mul_one, h6, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      by_cases h : y = z
      · subst h; by_cases h1 : S.M w y <;> simp [h1]
      · simp [h]
    have h4 : ∑ y ∈ K, ∑ z ∈ K, ∑ w, (if y ≠ z ∧ S.M w y ∧ S.M w z then (1 : ℤ) else 0) =
        ∑ w, nb w * (nb w - 1) := by
      simp_rw [← h3]
      rw [sum_comm (s := (univ : Finset X))]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
    exact h4
  have hbn : ¬ S.M b b := fun h => S.ne_br b b h rfl
  have hX : (Fintype.card X : ℤ) = 560 := by
    have h := card_eq_sum_card_fiberwise (f := S.br) (s := (univ : Finset X)) (t := univ) (by simp)
    rw [sum_congr rfl (fun e _ => hB e), card_univ] at h
    simp [hE] at h; exact_mod_cast h
  have s5 : ∑ w, nb w = 729 := by
    simp only [nb]
    have h := swap (univ : Finset X) K fun w y => S.M w y
    have h7 : ∑ q ∈ K, #{x ∈ (univ : Finset X) | S.M x q} = 729 := by
      rw [sum_congr rfl (g := fun _ => 9) fun q _ => by
        rw [← hdeg q]; congr 1; ext w; simp only [mem_filter, mem_univ, true_and]
        exact ⟨S.symm _ _, S.symm _ _⟩]
      simp [hKc]
    rw [h7] at h; exact_mod_cast h
  have pt : ∀ w, 2 * nb w - 2 + (if w ∈ K then 1 else 0) + (if w = b then 56 else 0) + (if S.M b w then 49 else 0) ≤
      (if w ∈ K then nb w else 0) + nb w * (nb w - 1) := by
    intro w
    by_cases h1 : w = b
    · subst h1
      have : w ∉ K := fun h => (mK.1 h).1 rfl
      rw [if_neg this, if_pos rfl, if_neg hbn, if_neg this, nb_b]; norm_num
    · rw [if_neg h1]
      by_cases h2 : S.M b w
      · rw [if_pos (hcK h2), if_pos h2, if_pos (hcK h2), nb_c w h2]; norm_num
      · rw [if_neg h2]
        have h0 : 0 ≤ nb w := by simp only [nb]; positivity
        split_ifs
        · nlinarith [sq_nonneg (nb w - 1)]
        · rcases h0.eq_or_lt with h | h
          · rw [← h]; norm_num
          · have h3 : 0 ≤ (nb w - 1) := by omega
            rcases h3.eq_or_lt with h4 | h4
            · nlinarith
            · nlinarith [mul_nonneg h3 (by omega : 0 ≤ nb w - 2)]
  have s6 := sum_le_sum fun w (_ : w ∈ (univ : Finset X)) => pt w
  have s7 : ∑ w : X, (if w ∈ K then nb w else 0) = ∑ y ∈ K, nb y := by rw [← sum_filter]; simp
  have s8 : ∑ w : X, (if w ∈ K then (1 : ℤ) else 0) = 81 := by rw [sum_boole]; simp [hKc]
  have s9 : ∑ w : X, (if S.M b w then (49 : ℤ) else 0) = 441 := by rw [← sum_filter, sum_const, hdeg]; norm_num
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, s5, s7, s8, s9, sum_const, card_univ, nsmul_eq_mul, hX,
    sum_ite_eq', mem_univ, if_true] at s6
  linarith

end Sys
end Kept
