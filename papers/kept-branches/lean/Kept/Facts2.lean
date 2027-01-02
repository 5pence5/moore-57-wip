import Kept.Facts

/-! # From two completions to a pattern: the counts at `b` -/

namespace Kept

open Finset
open scoped Classical

variable {L X E X' E' : Type*} [Fintype L] [Fintype X] [Fintype E] [Fintype X'] [Fintype E']
  {J N : L → L → Prop} {t : ℕ}

namespace Sys

theorem sum_meet_br (S : Sys L X E J N t) (A : Finset L) (e : E) : ∑ x with S.br x = e, #{q ∈ A | S.I x q} = #A := by
  rw [swap]; simp_rw [filter_filter, and_comm, S.through_br]; simp

/-- Sums over pairs (leaf of `A`, trace through it). -/
theorem swapz (S : Sys L X E J N t) (A : Finset L) (f : L → ℤ) (g : X → ℤ) :
    ∑ x, g x * ∑ p ∈ A with S.I x p, f p = ∑ p ∈ A, f p * ∑ x with S.I x p, g x := by
  simp_rw [mul_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem fibz (S : Sys L X E J N t) (z g : X → ℤ) : ∑ x, (∑ y with S.br y = S.br x, z y) * g x =
    ∑ e, (∑ y with S.br y = e, z y) * ∑ x with S.br x = e, g x := by
  simp_rw [mul_sum, sum_filter _ (fun x => _ * g x)]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp

section
variable (S : Sys L X E J N 48) (hE : Fintype.card E = 9) (hL : Fintype.card L = 2688) {b : Finset L}
  (hb : #b = 48) (hJ : ∀ p ∈ b, ∀ q ∈ b, q ≠ p → J p q)
include hE hL hb hJ

/-- The count inside `b`. -/
theorem gram (z : X → ℤ) : 56784 * ∑ p ∈ b, (∑ x with S.I x p, z x) ^ 2 ≤
    1183 * (∑ x, (#{p ∈ b | S.I x p} : ℤ) * z x) ^ 2 + 454272 * ∑ x, z x ^ 2
      - 8112 * ∑ e, (∑ x with S.br x = e, z x) ^ 2
      - 4 * (∑ x, (7 * (#{p ∈ b | S.I x p} : ℤ) - 6) * z x) ^ 2 := by
  have hB : ∀ e, #{x | S.br x = e} = 56 := fun e => by have := S.card_br e; omega
  have hX : (Fintype.card X : ℤ) = 504 := by
    have h := card_eq_sum_card_fiberwise (f := S.br) (s := (univ : Finset X)) (t := univ) (by simp)
    rw [sum_congr rfl (fun e _ => hB e), card_univ] at h
    simp [hE] at h; exact_mod_cast h
  let o : X → ℤ := fun x => #{p ∈ b | S.I x p}
  let F : L → ℤ := fun p => ∑ x with S.I x p, z x
  set W := ∑ x, (#{p ∈ b | S.I x p} : ℤ) * z x with hW
  set Q := ∑ x, (7 * (#{p ∈ b | S.I x p} : ℤ) - 6) * z x with hQ
  let f : L → ℤ := fun p => 48 * F p - W
  let w : X → ℤ := fun x => ∑ p ∈ b with S.I x p, f p
  let s : X → ℤ := fun x => ∑ y with S.br y = S.br x, z y
  have hFW : ∑ p ∈ b, F p = W := by
    have h := S.swapz b (fun _ => 1) z
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
    rw [← h]; exact sum_congr rfl fun x _ => mul_comm _ _
  have hf0 : ∑ p ∈ b, f p = 0 := by
    simp only [f]; rw [sum_sub_distrib, ← mul_sum, hFW, sum_const, hb]; simp
  have hin : ∀ p ∈ b, ∑ x with S.I x p, o x = 56 := fun p hp => by
    have := S.sum_meet_in hp (hJ p hp)
    rw [hE, hb] at this
    have h2 : ∑ x with S.I x p, #{q ∈ b | S.I x q} = 56 := by omega
    simp only [o]; exact_mod_cast h2
  have h9 : ∀ p, (#{x | S.I x p} : ℤ) = 9 := fun p => by rw [S.through, hE]; rfl
  have hob : ∀ e, ∑ x with S.br x = e, o x = 48 := fun e => by
    have := S.sum_meet_br b e; rw [hb] at this; simp only [o]; exact_mod_cast this
  have ho1 : ∑ x, o x = 432 := by
    have h := S.swapz b (fun _ => 1) fun _ => 1
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, h9, hb] at h
    rw [show (432 : ℤ) = (48 : ℕ) * 9 by norm_num, ← h]
  have ho2 : ∑ x, o x ^ 2 = 2688 := by
    have h := S.swapz b (fun _ => 1) o
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
    rw [sum_congr rfl hin, sum_const, hb] at h
    rw [show (2688 : ℤ) = 48 • (56 : ℤ) by norm_num, ← h]
    exact sum_congr rfl fun x _ => sq _
  -- the sums
  have e1 : ∑ x, z x * s x = ∑ e, (∑ x with S.br x = e, z x) ^ 2 := by
    have := S.fibz z z
    simp only [s]; simp_rw [mul_comm (z _), this, sq]
  have e2 : ∑ x, s x ^ 2 = 56 * ∑ e, (∑ x with S.br x = e, z x) ^ 2 := by
    have := S.fibz z s
    simp_rw [sq]; rw [this, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    have : ∑ x with S.br x = e, s x = ∑ x with S.br x = e, ∑ x with S.br x = e, z x :=
      sum_congr rfl fun x hx => by simp only [s, (mem_filter.1 hx).2]
    rw [this, sum_const, hB]; simp; ring
  have e3 : ∑ x, s x * (7 * o x - 6) = 0 := by
    have := S.fibz z fun x => 7 * o x - 6
    simp only [s]; rw [this]
    refine sum_eq_zero fun e _ => ?_
    rw [sum_sub_distrib, ← mul_sum, hob, sum_const, hB]; simp
  have hwb : ∀ e, ∑ x with S.br x = e, w x = 0 := fun e => by
    have h := S.swapz b f fun x => if S.br x = e then 1 else 0
    have h2 : ∀ p, ∑ x with S.I x p, (if S.br x = e then (1 : ℤ) else 0) = 1 := fun p => by
      rw [sum_boole, filter_filter, S.through_br]; rfl
    simp_rw [h2, mul_one, hf0] at h
    rw [sum_filter]
    refine Eq.trans (sum_congr rfl fun x _ => ?_) h
    split_ifs <;> simp [w]
  have e4 : ∑ x, s x * w x = 0 := by
    have := S.fibz z w
    simp only [s]; rw [this]; simp [hwb]
  have e5 : ∑ x, (7 * o x - 6) * w x = 0 := by
    have h := S.swapz b f fun x => 7 * o x - 6
    simp only [w]; rw [h]
    rw [sum_congr rfl (g := fun p => f p * 338) fun p hp => by
      rw [sum_sub_distrib, ← mul_sum, hin p hp, sum_const, nsmul_eq_mul, h9]; norm_num]
    rw [← sum_mul, hf0]; simp
  have e6 : ∑ x, z x * w x = ∑ p ∈ b, f p * F p := S.swapz b f z
  have e7 : ∑ x, w x ^ 2 = 8 * ∑ p ∈ b, f p ^ 2 := by
    have h := S.swapz b f w
    simp_rw [sq]
    simp only [w] at h ⊢
    rw [h, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have h2 : ∑ x with S.I x p, ∑ q ∈ b with S.I x q, f q = ∑ q ∈ b, f q * (#{x | S.I x p ∧ S.I x q} : ℤ) := by
      simp_rw [sum_filter _ f]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
    have h3 : ∀ q ∈ b, f q * (#{x | S.I x p ∧ S.I x q} : ℤ) = f q + if q = p then 8 * f q else 0 := by
      intro q hq
      by_cases hqp : q = p
      · subst hqp; simp only [and_self, h9, if_true]; ring
      · rw [S.two_leaves (Ne.symm hqp), if_pos (hJ p hp q hq hqp)]; simp [hqp]
    rw [h2, sum_congr rfl h3, sum_add_distrib, hf0, sum_ite_eq' b p]
    simp only [hp, if_true]; ring
  have e8 : ∑ p ∈ b, f p ^ 2 = 48 * ∑ p ∈ b, f p * F p := by
    have : ∀ p ∈ b, f p ^ 2 = 48 * (f p * F p) - W * f p := fun p _ => by simp only [f]; ring
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum, hf0]; ring
  have e9 : ∑ p ∈ b, f p * F p = 48 * ∑ p ∈ b, F p ^ 2 - W ^ 2 := by
    have : ∀ p ∈ b, f p * F p = 48 * F p ^ 2 - W * F p := fun p _ => by simp only [f]; ring
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum, hFW]; ring
  have e10 : ∑ x, (7 * o x - 6) ^ 2 = 113568 := by
    have : ∀ x, (7 * o x - 6) ^ 2 = 49 * o x ^ 2 - 84 * o x + 36 := fun x => by ring
    simp_rw [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ho1, ho2, sum_const, card_univ, nsmul_eq_mul, hX]
    norm_num
  have e11 : ∑ x, z x * (7 * o x - 6) = Q := by rw [hQ]; exact sum_congr rfl fun x _ => mul_comm _ _
  have hr : 0 ≤ ∑ x, (454272 * z x - 8112 * s x - 4 * Q * (7 * o x - 6) - 1183 * w x) ^ 2 :=
    sum_nonneg fun x _ => sq_nonneg _
  have hex : ∀ x, (454272 * z x - 8112 * s x - 4 * Q * (7 * o x - 6) - 1183 * w x) ^ 2 =
      454272 ^ 2 * z x ^ 2 + 8112 ^ 2 * s x ^ 2 + (4 * Q) ^ 2 * (7 * o x - 6) ^ 2 + 1183 ^ 2 * w x ^ 2
      - 2 * 454272 * 8112 * (z x * s x) - 2 * 454272 * (4 * Q) * (z x * (7 * o x - 6))
      - 2 * 454272 * 1183 * (z x * w x) + 2 * 8112 * (4 * Q) * (s x * (7 * o x - 6))
      + 2 * 8112 * 1183 * (s x * w x) + 2 * (4 * Q) * 1183 * ((7 * o x - 6) * w x) := fun x => by ring
  simp_rw [hex] at hr
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hr
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11] at hr
  have : ∑ p ∈ b, (∑ x with S.I x p, z x) ^ 2 = ∑ p ∈ b, F p ^ 2 := rfl
  rw [this]
  nlinarith

/-- Every trace meeting `b` shares a leaf of `b` with each trace of size 8 in another branch. -/
theorem meet8 (x y : X) (hx : #{p ∈ b | S.I x p} = 8) (hy : S.br y ≠ S.br x) (h1 : 1 ≤ #{p ∈ b | S.I y p}) :
    ∃ p ∈ b, S.I x p ∧ S.I y p := by
  obtain ⟨q, hq⟩ := card_pos.1 h1
  rw [mem_filter] at hq
  by_contra hn
  push Not at hn
  have hqx : ¬ S.I x q := fun h => hn q hq.1 h hq.2
  have h2 := S.sum_meet_off (A := {p ∈ b | S.I x p}) (p := q) (by simp [hqx])
  rw [filter_true_of_mem (s := {p ∈ b | S.I x p}) (p := fun r => J q r) fun r hr =>
    hJ q hq.1 r (mem_filter.1 hr).1 (by rintro rfl; exact hqx (mem_filter.1 hr).2), hx] at h2
  obtain ⟨x', h3, h4⟩ := S.cover q (S.br x)
  have h5 : ∑ v with S.I v q, #{p ∈ {p ∈ b | S.I x p} | S.I v p} ≤
      ∑ v with S.I v q, (if v = x' ∨ v = y then 0 else 1) := by
    refine sum_le_sum fun v hv => ?_
    have hv : S.I v q := by simpa using hv
    have hvx : v ≠ x := by rintro rfl; exact hqx hv
    split_ifs with h6
    · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp h7 => ?_)).le
      rw [mem_filter] at hp
      rcases h6 with rfl | rfl
      · exact hvx (S.cover_unique p _ _ h3 h7 hp.2)
      · exact hn p hp.1 hp.2 h7
    · refine card_le_one.2 fun p hp r hr => ?_
      simp only [mem_filter] at hp hr
      by_contra hne
      exact hvx (S.lin v x p r hne hp.2 hr.2 hp.1.2 hr.1.2)
  have hne : x' ≠ y := by rintro rfl; exact hy h3
  have h6 : ∑ v with S.I v q, (if v = x' ∨ v = y then 0 else 1) + 2 = 9 := by
    have h7 : ({v ∈ ({v | S.I v q} : Finset X) | v = x' ∨ v = y} : Finset X) = {x', y} := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases h with rfl | rfl
      · exact h4
      · exact hq.2
    rw [← hE, ← S.through q, ← card_pair hne, ← h7, card_filter, ← sum_add_distrib, card_eq_sum_ones]
    exact sum_congr rfl fun v _ => by split_ifs <;> rfl
  omega

theorem eight8 (x : X) (e : E) (hx : #{p ∈ b | S.I x p} = 8) (he : e ≠ S.br x) :
    #{y | S.br y = e ∧ 1 ≤ #{p ∈ b | S.I y p}} = 8 := by
  have h1 := S.sum_meet_br {p ∈ b | S.I x p} e
  rw [hx] at h1
  rw [← h1, ← filter_filter, card_filter]
  refine sum_congr rfl fun y hy => ?_
  have hy : S.br y = e := by simpa using hy
  have hyx : y ≠ x := by rintro rfl; exact he hy.symm
  split_ifs with h2
  · obtain ⟨p, hp, h3, h4⟩ := S.meet8 hE hL hb hJ x y hx (hy ▸ he) h2
    exact (card_one (a := p) (by simp [hp, h3, h4]) fun r hr => by
      simp only [mem_filter] at hr
      by_contra hne
      exact hyx (S.lin y x r p hne hr.2 h4 hr.1.2 h3)).symm
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp h3 => h2 ?_)).symm
    exact card_pos.2 ⟨p, by simp only [mem_filter] at hp ⊢; exact ⟨hp.1, h3⟩⟩
end

/-! ### Traces that miss `b` -/

theorem miss (S : Sys L X E J N 48) (T : S.Tight) (hE : Fintype.card E = 9) (hL : Fintype.card L = 2688) (b : X) :
    ∑ p ∈ (S.tr b)ᶜ, (8 - (#{q ∈ S.tr b | J p q} : ℤ)) * (7 - (#{q ∈ S.tr b | J p q} : ℤ)) ≤ 3080 := by
  have hB : ∀ e, #{x | S.br x = e} = 56 := fun e => by have := S.card_br e; omega
  let K : Finset X := {y | S.br y ≠ S.br b ∧ ∀ q, S.I b q → ¬ S.I y q}
  have mK : ∀ {y}, y ∈ K ↔ S.br y ≠ S.br b ∧ ∀ q, S.I b q → ¬ S.I y q := by simp [K]
  -- the number of them through a leaf
  have h1 : ∀ p ∈ (S.tr b)ᶜ, (#{y ∈ K | S.I y p} : ℤ) = 8 - #{q ∈ S.tr b | J p q} := by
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
  have h2 : ∑ p ∈ (S.tr b)ᶜ, (8 - (#{q ∈ S.tr b | J p q} : ℤ)) * (7 - (#{q ∈ S.tr b | J p q} : ℤ)) ≤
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
  have hdeg : ∀ w, #{y | S.M w y} = 8 := fun w => by have := S.degM w; omega
  have hcK : ∀ {c}, S.M b c → c ∈ K := fun {c} h => mK.2 ⟨(S.ne_br b c h).symm, fun q h1 h2 => S.disj b c q h h1 h2⟩
  have nb_b : nb b = 8 := by
    have h3 : #{y ∈ K | S.M b y} = 8 := by
      rw [← hdeg b]
      congr 1; ext y; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨hcK h, h⟩⟩
    simp only [nb]; rw [h3]; rfl
  have nb_c : ∀ c, S.M b c → nb c = 7 := by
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
  have hKe : ∀ e, e ≠ S.br b → #{y ∈ K | S.br y = e} = 8 := by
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
  have hKc : #K = 64 := by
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
  have s1 : ∑ y ∈ K, ∑ z ∈ K, (1 : ℤ) = 4096 := by simp [hKc]
  have s2 : ∑ y ∈ K, ∑ z ∈ K, (if S.br z = S.br y then (1 : ℤ) else 0) = 512 := by
    rw [sum_congr rfl (g := fun _ => (8 : ℤ)) fun y hy => by rw [sum_boole, hKe _ (mK.1 hy).1]; rfl]
    simp [hKc]
  have s3 : 112 ≤ ∑ y ∈ K, ∑ z ∈ K, (if S.M y z then (1 : ℤ) else 0) := by
    have h3 : ∀ y ∈ K, 1 + (if S.M b y then 6 else 0) ≤ ∑ z ∈ K, (if S.M y z then (1 : ℤ) else 0) := by
      intro y hy
      rw [sum_boole]
      split_ifs with h4
      · exact (nb_c y h4).ge
      · rw [add_zero]; exact nb_d y hy
    refine le_trans ?_ (sum_le_sum h3)
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, hKc]
    have : #{y ∈ K | S.M b y} = 8 := by
      have h5 := nb_b
      simp only [nb] at h5; exact_mod_cast h5
    rw [this]; norm_num
  have s4 : 392 ≤ ∑ y ∈ K, ∑ z ∈ K, ∑ w, (if y ≠ z ∧ S.M w y ∧ S.M w z then (1 : ℤ) else 0) := by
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
    rw [h4]
    have hnn : ∀ w, 0 ≤ nb w * (nb w - 1) := fun w => by
      have : 0 ≤ nb w := by simp only [nb]; positivity
      rcases this.eq_or_lt with h | h
      · rw [← h]; simp
      · exact mul_nonneg this (by omega)
    have hbn : b ∉ ({c | S.M b c} : Finset X) := by
      simp only [mem_filter, mem_univ, true_and]; exact fun h => S.ne_br b b h rfl
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (insert b ({c | S.M b c} : Finset X)))
      fun w _ _ => hnn w)
    rw [sum_insert hbn, nb_b, sum_congr rfl (g := fun _ => (42 : ℤ)) fun c hc => by
      rw [nb_c c (by simpa using hc)]; norm_num]
    rw [sum_const, hdeg]; norm_num
  linarith

end Sys
end Kept
