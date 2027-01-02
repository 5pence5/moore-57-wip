import Kept.Profiles

/-!
# The certificates are right

`Pat` lists what is known about one false trace `b` when 48 branches are kept. Every certificate that passes
the check excludes its box.
-/

namespace Kept.Form

open Finset
open scoped Classical

/-- A false trace `b`, and the 504 traces of the other completion. `o x` is the size of `x`. -/
structure Pat (X L E : Type*) [Fintype X] [Fintype L] [Fintype E] where
  I : X → L → Prop
  br : X → E
  b : Finset L
  o : X → ℕ
  o_eq : ∀ x, o x = #{p ∈ b | I x p}
  o_le : ∀ x, o x ≤ 8
  cardE : Fintype.card E = 9
  cardBr : ∀ e, #{x | br x = e} = 56
  size : ∀ x, #{p | I x p} = 48
  cardb : #b = 48
  cardL : Fintype.card L = 2688
  cov : ∀ p e, ∃ x, br x = e ∧ I x p
  cov' : ∀ p x y, br x = br y → I x p → I y p → x = y
  lin : ∀ x y p q, p ≠ q → I x p → I x q → I y p → I y q → x = y
  inb : ∀ p ∈ b, ∑ x with I x p, o x = 56
  offb : ∀ p ∉ b, ∑ x with I x p, o x ≤ 8
  miss : ∑ p ∈ bᶜ, (8 - ((∑ x with I x p, o x : ℕ) : ℤ)) * (7 - ((∑ x with I x p, o x : ℕ) : ℤ)) ≤ 3080
  spec : ∀ z : X → ℤ, 224 * ∑ p, (∑ x with I x p, z x) ^ 2 ≤
    12600 * ∑ x, z x ^ 2 + 192 * (∑ x, z x) ^ 2 - 225 * ∑ e, (∑ x with br x = e, z x) ^ 2
  gram : ∀ z : X → ℤ, 56784 * ∑ p ∈ b, (∑ x with I x p, z x) ^ 2 ≤
    1183 * (∑ x, (o x : ℤ) * z x) ^ 2 + 454272 * ∑ x, z x ^ 2 - 8112 * ∑ e, (∑ x with br x = e, z x) ^ 2
      - 4 * (∑ x, (7 * (o x : ℤ) - 6) * z x) ^ 2

variable {X L E : Type*} [Fintype X] [Fintype L] [Fintype E] (S : Pat X L E)

namespace Pat

/-- The number of traces of size `a`. -/
noncomputable def x (a : ℕ) : ℤ := #{x | S.o x = a}
/-- The number of traces of size `a` through `p`. -/
noncomputable def n (p : L) (a : ℕ) : ℤ := #{x | S.I x p ∧ S.o x = a}
noncomputable def xs (ex : Lin) : Lin := S.x 1 :: S.x 2 :: S.x 3 :: S.x 4 :: S.x 5 :: S.x 6 :: S.x 7 :: S.x 8 :: ex
noncomputable def y (ex : Lin) : Lin := 1 :: S.xs ex
noncomputable def pr (p : L) : Lin := [1, S.n p 0, S.n p 1, S.n p 2, S.n p 3, S.n p 4, S.n p 5, S.n p 6, S.n p 7, S.n p 8]

theorem fib (s : Finset X) (g : ℕ → ℤ) :
    ∑ x ∈ s, g (S.o x) = ∑ a ∈ range 9, (#{x ∈ s | S.o x = a} : ℤ) * g a := by
  rw [← sum_fiberwise_of_maps_to (g := S.o) (t := range 9)
    (fun x _ => mem_range.2 (Nat.lt_succ_of_le (S.o_le x)))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2] : ∀ x ∈ {x ∈ s | S.o x = a}, g (S.o x) = g a)]
  simp

include S in
theorem cardX : (Fintype.card X : ℤ) = 504 := by
  have h := card_eq_sum_card_fiberwise (f := S.br) (s := (univ : Finset X)) (t := univ) (by simp)
  rw [sum_congr rfl (fun e _ => S.cardBr e), card_univ] at h
  simp [S.cardE] at h
  exact_mod_cast h

theorem sumh (p : L) (f : V9) : ∑ x with S.I x p, f.at' (S.o x) = dot f.hat (S.pr p) := by
  rw [S.fib]
  simp only [sum_range_succ, sum_range_zero, filter_filter, V9.hat, pr, dot_cons, dot_nil_left, V9.at', n]
  ring

theorem x0 : S.x 0 = 504 - (S.x 1 + S.x 2 + S.x 3 + S.x 4 + S.x 5 + S.x 6 + S.x 7 + S.x 8) := by
  have h := S.fib univ fun _ => 1
  simp only [sum_range_succ, sum_range_zero, sum_const, card_univ, nsmul_eq_mul, mul_one, S.cardX] at h
  simp only [x]; linarith

theorem sumf (ex : Lin) (f : V9) : ∑ x, f.at' (S.o x) = dot f.tot (S.y ex) := by
  have h := S.x0
  rw [S.fib]
  simp only [x] at h
  simp only [sum_range_succ, sum_range_zero, V9.tot, y, xs, x, dot_cons, dot_nil_left, V9.at', h]
  ring

theorem at_sq (f : V9) (a : ℕ) : f.sq.at' a = f.at' a ^ 2 := by
  unfold V9.at' V9.sq; split <;> ring

theorem at_mul (c d : ℤ) (f : V9) (a : ℕ) : (f.mul c d).at' a = (c + d * a) * f.at' a := by
  unfold V9.at' V9.mul
  split <;> push_cast <;> ring

/-- Sums over pairs (trace, leaf of `b`). -/
theorem sum_in (z : X → ℤ) : ∑ p ∈ S.b, ∑ x with S.I x p, z x = ∑ x, (S.o x : ℤ) * z x := by
  simp_rw [sum_filter]; rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, ← S.o_eq, nsmul_eq_mul]

theorem sum_all (z : X → ℤ) : ∑ p, ∑ x with S.I x p, z x = ∑ x, 48 * z x := by
  simp_rw [sum_filter]; rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, S.size, nsmul_eq_mul]; norm_num

theorem sum_off (z : X → ℤ) : ∑ p ∈ S.bᶜ, ∑ x with S.I x p, z x = ∑ x, (48 - (S.o x : ℤ)) * z x := by
  have h := sum_compl_add_sum S.b fun p => ∑ x with S.I x p, z x
  rw [S.sum_all, S.sum_in] at h
  simp_rw [sub_mul, sum_sub_distrib]; linarith

theorem dbl (z w : X → ℤ) : ∑ p, (∑ x with S.I x p, z x) * (∑ x with S.I x p, w x) =
    ∑ x, ∑ y, z x * w y * (#{p | S.I x p ∧ S.I y p} : ℤ) := by
  have h : ∀ p, (∑ x with S.I x p, z x) * (∑ x with S.I x p, w x) =
      ∑ x, ∑ y, z x * w y * (if S.I x p ∧ S.I y p then 1 else 0) := by
    intro p
    rw [sum_filter, sum_filter, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h1 : S.I x p <;> by_cases h2 : S.I y p <;> simp [h1, h2]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum]; simp

theorem br_sq (z : X → ℤ) : ∑ e, (∑ x with S.br x = e, z x) ^ 2 =
    ∑ x, ∑ y, z x * z y * (if S.br x = S.br y then 1 else 0) := by
  have h : ∀ e, (∑ x with S.br x = e, z x) ^ 2 =
      ∑ x, ∑ y, z x * z y * (if S.br x = e ∧ S.br y = e then 1 else 0) := by
    intro e
    rw [sq, sum_filter, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h1 : S.br x = e <;> by_cases h2 : S.br y = e <;> simp [h1, h2]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum]
  congr 1
  by_cases h1 : S.br x = S.br y
  · simp [h1]
  · rw [if_neg h1]
    refine sum_eq_zero fun e _ => if_neg fun h2 => h1 (h2.1.trans h2.2.symm)

theorem meet_le {x y : X} (h : x ≠ y) : #{p | S.I x p ∧ S.I y p} ≤ 1 := by
  refine card_le_one.2 fun p hp q hq => ?_
  simp only [mem_filter, mem_univ, true_and] at hp hq
  by_contra hne
  exact h (S.lin x y p q hne hp.1 hq.1 hp.2 hq.2)

/-- Two traces share at most one leaf. -/
theorem pairs (z w : X → ℤ) (hz : ∀ x, 0 ≤ z x) (hw : ∀ x, 0 ≤ w x) (h : ∀ x, z x * w x = 0) :
    ∑ p, (∑ x with S.I x p, z x) * (∑ x with S.I x p, w x) ≤ (∑ x, z x) * ∑ x, w x := by
  rw [S.dbl, sum_mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy; simp [h]
  · have := S.meet_le hxy
    exact mul_le_of_le_one_right (mul_nonneg (hz x) (hw y)) (by exact_mod_cast this)

theorem pairs_self (z : X → ℤ) (hz : ∀ x, 0 ≤ z x) : ∑ p, (∑ x with S.I x p, z x) ^ 2 ≤
    48 * ∑ x, z x ^ 2 + (∑ x, z x) ^ 2 - ∑ e, (∑ x with S.br x = e, z x) ^ 2 := by
  have h1 : 48 * ∑ x, z x ^ 2 = ∑ x, ∑ y, z x * z y * (if x = y then 48 else 0) := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    simp; ring
  simp_rw [sq (∑ x with S.I x _, z x)]
  rw [S.dbl, S.br_sq, h1, sq, sum_mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  have h2 := mul_nonneg (hz x) (hz y)
  have h3 : (#{p | S.I x p ∧ S.I y p} : ℤ) ≤ (if x = y then 48 else 0) + 1 - (if S.br x = S.br y then 1 else 0) := by
    by_cases hxy : x = y
    · subst hxy; simp [S.size]
    · by_cases hb : S.br x = S.br y
      · have : #{p | S.I x p ∧ S.I y p} = 0 := card_eq_zero.2 (filter_eq_empty_iff.2
          fun p _ h => hxy (S.cov' p x y hb h.1 h.2))
        simp [this, hxy, hb]
      · have := S.meet_le hxy
        simp only [hxy, hb, if_false]; norm_num; exact_mod_cast this
  nlinarith

/-- What the sum of a list of true statements says. -/
def Ok (ex : Lin) (c : Out) : Prop := 0 ≤ mev c.T (S.y ex) (S.y ex) +
  ∑ p ∈ S.bᶜ, mev c.R (S.pr p) (S.pr p) + ∑ p ∈ S.b, mev c.Q (S.pr p) (S.pr p)

theorem Ok.add {ex : Lin} {c d : Out} (h : S.Ok ex c) (h' : S.Ok ex d) : S.Ok ex (c.add d) := by
  unfold Ok Out.add at *
  simp only [mev_add, sum_add_distrib]; linarith

theorem ok_sum {ex : Lin} {α : Type} (g : α → Out) (l : List α) (h : ∀ a ∈ l, S.Ok ex (g a)) :
    S.Ok ex (sum' g l) := by
  induction l with
  | nil => simp [sum', Ok]
  | cons a l ih => exact Ok.add S (h a (by simp)) (ih fun a ha => h a (by simp [ha]))

/-- What a case has to satisfy. -/
structure Good (ex : Lin) (m : Mode) : Prop where
  ssl : ∀ f p q, mev (m.ssl f p q) (S.y ex) (S.y ex) ≤
    144 * ∑ e, (∑ x with S.br x = e, f.at' (S.o x)) ^ 2
  nonneg : ∀ l ∈ m.nonneg, 0 ≤ dot l (S.y ex)
  zero : ∀ l ∈ m.zero, dot l (S.y ex) = 0
  eight : ∀ f, S.Ok ex (m.eight f)

variable {ex : Lin} {m : Mode}

theorem one_y : dot [1] (S.y ex) = 1 := by simp [y]
theorem one_pr (p : L) : dot [1] (S.pr p) = 1 := by simp [pr]

theorem ok5 (h : S.Good ex m) (a : V9 × ℤ × ℤ) : S.Ok ex (sq5 m a) := by
  have h1 := h.ssl a.1 a.2.1 a.2.2
  have h2 := S.spec fun x => a.1.at' (S.o x)
  have h3 := sum_compl_add_sum S.b fun p => (∑ x with S.I x p, a.1.at' (S.o x)) ^ 2
  simp_rw [← at_sq] at h2
  rw [S.sumf ex, S.sumf ex, ← h3] at h2
  simp_rw [S.sumh] at h2
  unfold Ok sq5
  simp only [mev_add, mev_sy, mev_mscale, mev_outer, S.one_y, mul_assoc, ← mul_sum, ← sq]
  linarith

theorem ok6 (h : S.Good ex m) (a : V9 × ℤ × ℤ) : S.Ok ex (sq6 m a) := by
  have h1 := h.ssl a.1 a.2.1 a.2.2
  have h2 := S.gram fun x => a.1.at' (S.o x)
  have h4 : ∀ x, (S.o x : ℤ) * a.1.at' (S.o x) = (a.1.mul 0 1).at' (S.o x) := fun x => by rw [at_mul]; ring
  have h5 : ∀ x, (7 * (S.o x : ℤ) - 6) * a.1.at' (S.o x) = (a.1.mul (-6) 7).at' (S.o x) := fun x => by
    rw [at_mul]; ring
  simp_rw [h4, h5, ← at_sq] at h2
  rw [S.sumf ex, S.sumf ex, S.sumf ex] at h2
  simp_rw [S.sumh] at h2
  unfold Ok sq6
  simp only [mev_add, mev_sy, mev_mscale, mev_outer, S.one_y, mul_assoc, ← mul_sum, ← sq, mev_nil, sum_const_zero]
  linarith

theorem dl_cases (a i : ℕ) : (dl a).at' i = 0 ∨ ((dl a).at' i = 1 ∧ a = i) := by
  unfold dl V9.at'
  split <;> (try split) <;> simp

theorem okP (h : S.Good ex m) (a : ℕ × ℕ × ℤ × ℤ × ℤ) (ha : 0 ≤ a.2.2.1) : S.Ok ex (pair m a) := by
  obtain ⟨i, j, w, p, q⟩ := a
  simp only at ha
  have hn : ∀ i x, 0 ≤ (dl i).at' (S.o x) := fun i x => by
    rcases dl_cases i (S.o x) with h | h
    · simp [h]
    · simp [h.1]
  unfold pair
  by_cases hij : i = j
  · subst hij
    have h1 := h.ssl ((dl i).mul 1024 0) p q
    have h2 := S.pairs_self (fun x => (dl i).at' (S.o x)) (hn i)
    have h3 := sum_compl_add_sum S.b fun p => (∑ x with S.I x p, (dl i).at' (S.o x)) ^ 2
    have h4 : ∀ x, (dl i).at' (S.o x) ^ 2 = (dl i).at' (S.o x) := fun x => by
      rcases dl_cases i (S.o x) with h | h
      · simp [h]
      · simp [h.1]
    simp_rw [h4] at h2
    rw [← h3, S.sumf ex] at h2
    simp_rw [S.sumh] at h2
    simp_rw [at_mul, zero_mul, add_zero, ← mul_sum, mul_pow, ← mul_sum] at h1
    rw [if_pos rfl]
    unfold Ok
    simp only [mev_add, mev_sy, mev_mscale, mev_outer, S.one_y, mul_assoc, ← mul_sum, ← sq]
    have h5 := mul_le_mul_of_nonneg_left h1 ha
    have h6 := mul_le_mul_of_nonneg_left h2 ha
    linarith
  · rw [if_neg hij]
    have h2 := S.pairs (fun x => (dl i).at' (S.o x)) (fun x => (dl j).at' (S.o x)) (hn i) (hn j) fun x => by
      rcases dl_cases i (S.o x) with h | h
      · simp [h]
      · rcases dl_cases j (S.o x) with h' | h'
        · simp [h']
        · exact absurd (h.2.trans h'.2.symm) hij
    have h3 := sum_compl_add_sum S.b fun p => (∑ x with S.I x p, (dl i).at' (S.o x)) *
      ∑ x with S.I x p, (dl j).at' (S.o x)
    rw [← h3, S.sumf ex, S.sumf ex] at h2
    simp_rw [S.sumh] at h2
    unfold Ok
    simp only [mev_sy, mev_outer, mul_assoc, ← mul_sum]
    have h6 := mul_le_mul_of_nonneg_left h2 ha
    linarith

theorem getD_mem {P : Lin → Prop} (l : List Lin) (i : ℕ) (h : ∀ a ∈ l, P a) (h0 : P []) : P (l.getD i []) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : l[i]? with _ | a
  · exact h0
  · exact h a (List.mem_of_getElem? hi)

theorem cardbc : #S.bᶜ = 2640 := by rw [card_compl, S.cardL, S.cardb]

theorem h_eq (p : L) : dot [0, 0, 1, 2, 3, 4, 5, 6, 7, 8] (S.pr p) = ((∑ x with S.I x p, S.o x : ℕ) : ℤ) := by
  have h := S.sumh p ⟨0, 1, 2, 3, 4, 5, 6, 7, 8⟩
  have h1 : ∀ x, V9.at' ⟨0, 1, 2, 3, 4, 5, 6, 7, 8⟩ (S.o x) = S.o x := fun x => by
    have := S.o_le x
    interval_cases S.o x <;> rfl
  simp_rw [h1] at h
  push_cast; rw [h]; rfl

theorem ok_out (h : S.Good ex m) (c : Cert) (hs : c.signs = true) : S.Ok ex (c.out m) := by
  simp only [Cert.signs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨hP, hN⟩, hmu⟩ := hs
  unfold Cert.out
  refine Ok.add S (S.ok_sum _ _ fun a _ => S.ok5 h a) <| Ok.add S (S.ok_sum _ _ fun a _ => S.ok6 h a) <|
    Ok.add S (S.ok_sum _ _ fun a _ => ?_) <| Ok.add S (S.ok_sum _ _ fun a ha => S.okP h a (hP a ha)) <|
    Ok.add S (S.ok_sum _ _ fun a ha => ?_) <| Ok.add S (S.ok_sum _ _ fun a _ => ?_) <|
    Ok.add S ?_ <| Ok.add S ?_ <| Ok.add S ?_ (h.eight _)
  · unfold Ok; simp only [mev_sy, mev_nil, sum_const_zero]
    nlinarith [sq_nonneg (dot a (S.y ex))]
  · unfold Ok; simp only [mev_sy, mev_nil, sum_const_zero]
    have h1 := getD_mem (P := fun l => 0 ≤ dot l (S.y ex)) m.nonneg a.1 h.nonneg (by simp)
    have h2 := getD_mem (P := fun l => 0 ≤ dot l (S.y ex)) m.nonneg a.2.1 h.nonneg (by simp)
    have := mul_nonneg (mul_nonneg (hN a ha) h1) h2
    linarith
  · unfold Ok; simp only [mev_sy, mev_nil, sum_const_zero]
    rw [getD_mem (P := fun l => dot l (S.y ex) = 0) m.zero a.1 h.zero (by simp)]; simp
  · have h1 := S.sum_off fun x => c.A.at' (S.o x)
    have h2 : ∀ x, (48 - (S.o x : ℤ)) * c.A.at' (S.o x) = (c.A.mul 48 (-1)).at' (S.o x) := fun x => by
      rw [at_mul]; ring
    simp_rw [h2, S.sumh] at h1
    rw [S.sumf ex] at h1
    have h3 : ∀ p, dot [c.a0] (S.pr p) = c.a0 := fun p => by simp [pr]
    unfold Ok
    simp only [mev_add, mev_sy, mev_outer, S.one_y, S.one_pr, h3, mev_nil, sum_const_zero, sum_add_distrib,
      mul_one, ← mul_sum, h1, sum_const, S.cardbc, nsmul_eq_mul]
    push_cast; linarith
  · have h1 := S.sum_in fun x => c.B.at' (S.o x)
    have h2 : ∀ x, (S.o x : ℤ) * c.B.at' (S.o x) = (c.B.mul 0 1).at' (S.o x) := fun x => by
      rw [at_mul]; ring
    simp_rw [h2, S.sumh] at h1
    rw [S.sumf ex] at h1
    have h3 : ∀ p, dot [c.b0] (S.pr p) = c.b0 := fun p => by simp [pr]
    unfold Ok
    simp only [mev_add, mev_sy, mev_outer, S.one_y, S.one_pr, h3, mev_nil, sum_const_zero, sum_add_distrib,
      mul_one, ← mul_sum, h1, sum_const, S.cardb, nsmul_eq_mul]
    push_cast; linarith
  · have h1 := S.miss
    simp_rw [← S.h_eq] at h1
    have h2 : ∀ (t : ℤ) p, dot [t, 0, -1, -2, -3, -4, -5, -6, -7, -8] (S.pr p) =
        t - dot [0, 0, 1, 2, 3, 4, 5, 6, 7, 8] (S.pr p) := fun t p => by
      simp only [pr, dot_cons, dot_nil_left]; ring
    unfold Ok
    simp only [mev_sy, mev_outer, S.one_y, mev_nil, sum_const_zero, h2, mul_assoc, ← mul_sum]
    have := mul_le_mul_of_nonneg_left h1 hmu
    linarith

theorem nine (p : L) : S.n p 0 + S.n p 1 + S.n p 2 + S.n p 3 + S.n p 4 + S.n p 5 + S.n p 6 + S.n p 7 + S.n p 8 = 9 := by
  have h := S.sumh p ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩
  have h1 : ∀ x, V9.at' ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩ (S.o x) = 1 := fun x => by
    have := S.o_le x
    interval_cases S.o x <;> rfl
  have h2 : #{x | S.I x p} = 9 := by
    rw [← S.cardE, ← card_univ]
    refine card_bij (fun x _ => S.br x) (fun _ _ => mem_univ _) ?_ ?_
    · intro x hx y hy e
      simp only [mem_filter, mem_univ, true_and] at hx hy
      exact S.cov' p x y e hx hy
    · intro e _
      obtain ⟨x, h1, h2⟩ := S.cov p e
      exact ⟨x, by simpa using h2, h1⟩
  simp_rw [h1] at h
  simp only [sum_const, h2, V9.hat, pr, dot_cons, dot_nil_left] at h
  simp at h; linarith

/-- The profile of a leaf, in natural numbers. -/
noncomputable def nl (p : L) (a : ℕ) : ℕ := #{x | S.I x p ∧ S.o x = a}

theorem mem_off {p : L} (hp : p ∉ S.b) : S.pr p ∈ offL := by
  rw [← offL_eq]
  have h1 := S.nine p
  have h2 := S.offb p hp
  have h3 := S.h_eq p
  have hn : ∀ a, S.n p a = (S.nl p a : ℤ) := fun _ => rfl
  simp only [pr, dot_cons, dot_nil_left, hn] at h3
  simp only [hn] at h1
  refine List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨∑ x with S.I x p, S.o x, List.mem_range.2 (by omega),
    mem_enum _ _ _ [S.nl p 0, S.nl p 1, S.nl p 2, S.nl p 3, S.nl p 4, S.nl p 5, S.nl p 6, S.nl p 7, S.nl p 8]
      rfl ?_ ?_⟩, rfl⟩
  · simp only [List.sum_cons, List.sum_nil]; omega
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil]; omega

theorem n0 {p : L} (hp : p ∈ S.b) : S.nl p 0 = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h => ?_)
  have h1 := S.o_eq x
  rw [h.2] at h1
  have := card_eq_zero.1 h1.symm
  exact (filter_eq_empty_iff.1 this) hp h.1

theorem mem_in {p : L} (hp : p ∈ S.b) : S.pr p ∈ inL := by
  rw [← inL_eq]
  have h1 := S.nine p
  have h2 := S.inb p hp
  have h3 := S.h_eq p
  have h4 := S.n0 hp
  have hn : ∀ a, S.n p a = (S.nl p a : ℤ) := fun _ => rfl
  simp only [pr, dot_cons, dot_nil_left, hn] at h3
  simp only [hn] at h1
  refine List.mem_map.2 ⟨_, mem_enum _ _ _ [S.nl p 1, S.nl p 2, S.nl p 3, S.nl p 4, S.nl p 5, S.nl p 6,
      S.nl p 7, S.nl p 8] rfl ?_ ?_, by simp [pr, hn, h4]⟩
  · simp only [List.sum_cons, List.sum_nil]; omega
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil]; omega

/-- **Soundness.** A certificate that passes the check excludes its box. -/
theorem sound (h : S.Good ex m) {hi : Lin} (hb : Box (S.xs ex) hi) {c : Cert}
    (hc : c.check offL inL m hi = true) : False := by
  simp only [Cert.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, hR⟩, hQ⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  have h6 := S.ok_out h c h1
  unfold Ok at h6
  rw [hR, hQ] at h6
  have h7 : ∑ p ∈ S.bᶜ, mev c.R (S.pr p) (S.pr p) ≤ 0 :=
    sum_nonpos fun p hp => h2 _ (S.mem_off (mem_compl.1 hp))
  have h8 : ∑ p ∈ S.b, mev c.Q (S.pr p) (S.pr p) ≤ 0 := sum_nonpos fun p hp => h3 _ (S.mem_in hp)
  have h9 := le_ub (c.out m).T hb (by
    rcases hT : (c.out m).T with _ | ⟨_ | ⟨a, r⟩, M⟩ <;> simp_all)
  unfold y at h6
  linarith

end Pat
end Kept.Form
