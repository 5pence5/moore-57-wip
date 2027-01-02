import Kept.Boxes

/-!
# No false trace with 48 kept branches

The three cases: no trace of size 8, all of them in one branch, or in two branches.
-/

namespace Kept.Form

open Finset
open scoped Classical

variable {X L E : Type*} [Fintype X] [Fintype L] [Fintype E] (S : Pat X L E)

namespace Pat

theorem x_nonneg (a : ℕ) : 0 ≤ S.x a := by unfold x; positivity

theorem sum_o : ∑ x, (S.o x : ℤ) = 432 := by
  have h := S.sum_in fun _ => 1
  have h2 : ∀ p, ∑ x with S.I x p, (1 : ℤ) = 9 := fun p => by
    have h3 := S.nine p
    have h1 := S.fib ({x | S.I x p} : Finset X) fun _ => 1
    simp only [sum_range_succ, sum_range_zero, filter_filter, mul_one, zero_add] at h1
    simp only [n] at h3
    rw [h1, h3]
  simp only [h2, sum_const, S.cardb, mul_one] at h
  rw [← h]; rfl

theorem sum_o2 : ∑ x, (S.o x : ℤ) ^ 2 = 2688 := by
  have h := S.sum_in fun x => (S.o x : ℤ)
  have h2 : ∀ p ∈ S.b, ∑ x with S.I x p, (S.o x : ℤ) = 56 := fun p hp => by
    exact_mod_cast S.inb p hp
  rw [sum_congr rfl h2, sum_const, S.cardb] at h
  simp_rw [sq]; rw [← h]; rfl

theorem dot_sum (ex : Lin) (f : V9) (g : ℕ → ℤ) (h : ∀ a ≤ 8, f.at' a = g a) :
    dot f.tot (S.y ex) = ∑ x, g (S.o x) := by
  rw [← S.sumf]; exact sum_congr rfl fun x _ => h _ (S.o_le x)

theorem zero1 (ex : Lin) : dot [-432, 1, 2, 3, 4, 5, 6, 7, 8] (S.y ex) = 0 := by
  have h := S.dot_sum ex ⟨0, 1, 2, 3, 4, 5, 6, 7, 8⟩ (fun a => a) (by intro a ha; interval_cases a <;> rfl)
  rw [S.sum_o] at h
  simp only [V9.tot, y, xs, dot_cons, dot_nil_left] at h ⊢; linarith

theorem zero2 (ex : Lin) : dot [-2688, 1, 4, 9, 16, 25, 36, 49, 64] (S.y ex) = 0 := by
  have h := S.dot_sum ex ⟨0, 1, 4, 9, 16, 25, 36, 49, 64⟩ (fun a => (a : ℤ) ^ 2)
    (by intro a ha; interval_cases a <;> rfl)
  rw [S.sum_o2] at h
  simp only [V9.tot, y, xs, dot_cons, dot_nil_left] at h ⊢; linarith

theorem ge_bounds {l h : Lin} (ex : Lin) (hb : InB l h (S.xs ex)) : ∀ f ∈ bounds l h, 0 ≤ dot f (S.y ex) := by
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega); have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega); have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
  simp only [xs, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  intro f hf
  simp only [bounds, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hf
  rcases hf with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [S.one_y]; norm_num
  · interval_cases i <;> simp [y, xs, -List.getD_eq_getElem?_getD] <;> linarith
  · interval_cases i <;> simp [y, xs, -List.getD_eq_getElem?_getD] <;> linarith

theorem fw (g : X → ℤ) : ∑ e, ∑ x with S.br x = e, g x = ∑ x, g x := by
  simp_rw [sum_filter]; rw [sum_comm]; simp

theorem ssA_le (ex : Lin) (f : V9) (p q : ℤ) : mev (ssA f p q) (S.y ex) (S.y ex) ≤
    144 * ∑ e, (∑ x with S.br x = e, f.at' (S.o x)) ^ 2 := by
  rw [ssA, mev_sy, ← S.sumf ex]
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset E)) (f := fun e => ∑ x with S.br x = e, f.at' (S.o x))
  rw [S.fw fun x => f.at' (S.o x), card_univ, S.cardE] at h1
  push_cast at h1; nlinarith

theorem box_xs {l h : Lin} {ex : Lin} (hb : InB l h (S.xs ex)) (hh : ∃ a b c d e f g i, h = [a, b, c, d, e, f, g, i])
    {t : Lin} (ht : Box ex t) : Box (S.xs ex) (h ++ t) := by
  obtain ⟨a, b, c, d, e, f, g, i, rfl⟩ := hh
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega); have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega); have h4 := hb 4 (by omega); have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega); have h7 := hb 7 (by omega)
  simp only [xs, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  exact .cons (S.x_nonneg _) h0.2 <| .cons (S.x_nonneg _) h1.2 <| .cons (S.x_nonneg _) h2.2 <|
    .cons (S.x_nonneg _) h3.2 <| .cons (S.x_nonneg _) h4.2 <| .cons (S.x_nonneg _) h5.2 <|
    .cons (S.x_nonneg _) h6.2 <| .cons (S.x_nonneg _) h7.2 ht

def len8 (h : Lin) : Bool := match h with
  | [_, _, _, _, _, _, _, _] => true
  | _ => false

theorem of_len8 {h : Lin} (hh : len8 h = true) : ∃ a b c d e f g i, h = [a, b, c, d, e, f, g, i] := by
  unfold len8 at hh; split at hh
  · exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  · exact absurd hh (by simp)

theorem inB_of {a b : Lin} {v : Lin} (h : ∀ j ∈ List.range 8, a.getD j 0 ≤ v.getD j 0 ∧ v.getD j 0 ≤ b.getD j 0) :
    InB a b v := fun j hj => h j (List.mem_range.2 hj)

/-- **No trace of size 8.** -/
theorem caseA (h8 : S.x 8 = 0) : False := by
  have z1 := S.zero1 []
  have z2 := S.zero2 []
  have hx := S.x_nonneg
  have := hx 1; have := hx 2; have := hx 3; have := hx 4; have := hx 5; have := hx 6; have := hx 7
  simp only [y, xs, dot_cons, dot_nil_left] at z1 z2
  obtain ⟨b, hb, hv⟩ := Tree.sound _ _ _ _ (S.xs []) okA (inB_of fun j hj => by
    rw [List.mem_range] at hj
    interval_cases j <;> simp [xs] <;> constructor <;> linarith)
  have hl : ∀ b ∈ bxA, len8 b.h = true := by decide
  refine S.sound (m := mA b.l b.h) ⟨S.ssA_le [], S.ge_bounds [] hv, ?_, ?_⟩
    (by simpa using S.box_xs hv (of_len8 (hl b hb)) .nil) (allA b hb)
  · intro l hl
    simp only [mA, sizes, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact S.zero1 []
    · exact S.zero2 []
  · intro f; simp [mA, Ok]

/-- **Two branches have traces of size 8.** -/
theorem caseC (h8 : 2 ≤ S.x 8) (h72 : S.x 1 + S.x 2 + S.x 3 + S.x 4 + S.x 5 + S.x 6 + S.x 7 + S.x 8 = 72) :
    False := by
  have z1 := S.zero1 []
  have z2 := S.zero2 []
  have hx := S.x_nonneg
  have := hx 1; have := hx 2; have := hx 3; have := hx 4; have := hx 5; have := hx 6; have := hx 7
  simp only [y, xs, dot_cons, dot_nil_left] at z1 z2
  obtain ⟨b, hb, hv⟩ := Tree.sound _ _ _ _ (S.xs []) okC (inB_of fun j hj => by
    rw [List.mem_range] at hj
    interval_cases j <;> simp [xs] <;> constructor <;> linarith)
  have hl : ∀ b ∈ bxC, len8 b.h = true := by decide
  refine S.sound (m := mC b.l b.h) ⟨S.ssA_le [], S.ge_bounds [] hv, ?_, ?_⟩
    (by simpa using S.box_xs hv (of_len8 (hl b hb)) .nil) (allC b hb)
  · intro l hl
    simp only [mC, sizes, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact S.zero1 []
    · exact S.zero2 []
    · simp only [y, xs, dot_cons, dot_nil_left]; linarith
  · intro f; simp [mC, Ok]

/-! ### All traces of size 8 in one branch -/

/-- The number of traces of size `a` in branch `e`. -/
noncomputable def w (e : E) (a : ℕ) : ℤ := #{x | S.br x = e ∧ S.o x = a}

noncomputable def ws (e : E) : Lin := [S.w e 1, S.w e 2, S.w e 3, S.w e 4, S.w e 5, S.w e 6, S.w e 7]

theorem w_nonneg (e : E) (a : ℕ) : 0 ≤ S.w e a := by unfold w; positivity

theorem w_le (e : E) (a : ℕ) : S.w e a ≤ S.x a := by
  unfold w x; exact_mod_cast card_le_card fun x hx => by simp only [mem_filter] at hx ⊢; tauto

theorem sum_w (e : E) (g : ℕ → ℤ) : ∑ x with S.br x = e, g (S.o x) = S.w e 0 * g 0 + S.w e 1 * g 1 + S.w e 2 * g 2
    + S.w e 3 * g 3 + S.w e 4 * g 4 + S.w e 5 * g 5 + S.w e 6 * g 6 + S.w e 7 * g 7 + S.w e 8 * g 8 := by
  rw [S.fib]; simp only [sum_range_succ, sum_range_zero, filter_filter, w]; ring

theorem w0 (e : E) : S.w e 0 = 56 - (S.w e 1 + S.w e 2 + S.w e 3 + S.w e 4 + S.w e 5 + S.w e 6 + S.w e 7 + S.w e 8) := by
  have h := S.sum_w e fun _ => 1
  simp only [sum_const, S.cardBr, mul_one] at h
  norm_num at h; linarith

/-- The traces of one branch cut `b` into pieces. -/
theorem branch_o (e : E) : ∑ x with S.br x = e, (S.o x : ℤ) = 48 := by
  have h : ∑ x with S.br x = e, S.o x = #S.b := by
    rw [card_eq_sum_card_fiberwise (f := fun p => (S.cov p e).choose) (t := {x | S.br x = e})
      (fun p _ => by simpa using (S.cov p e).choose_spec.1)]
    refine sum_congr rfl fun x hx => ?_
    rw [S.o_eq]
    congr 1; ext p
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => h ▸ (S.cov p e).choose_spec.2⟩
    exact S.cov' p _ _ ((S.cov p e).choose_spec.1.trans hx.symm) (S.cov p e).choose_spec.2 h
  rw [S.cardb] at h; exact_mod_cast h

theorem own_eq (e : E) {k : ℤ} (hk : S.w e 8 = k) (f : V9) :
    dot (f.own k) (S.y (S.ws e)) = ∑ x with S.br x = e, f.at' (S.o x) := by
  rw [S.sum_w e, S.w0, ← hk]
  simp only [V9.own, y, xs, ws, dot_cons, dot_nil_left, V9.at']; ring

theorem ssB_le (e : E) {k : ℤ} (hk : S.w e 8 = k) (f : V9) (p q : ℤ) :
    mev (ssB k f p q) (S.y (S.ws e)) (S.y (S.ws e)) ≤ 144 * ∑ e, (∑ x with S.br x = e, f.at' (S.o x)) ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset E).erase e)
    (f := fun e => ∑ x with S.br x = e, f.at' (S.o x))
  have h2 := add_sum_erase univ (fun e => ∑ x with S.br x = e, f.at' (S.o x)) (mem_univ e)
  have h3 := add_sum_erase univ (fun e => (∑ x with S.br x = e, f.at' (S.o x)) ^ 2) (mem_univ e)
  rw [card_erase_of_mem (mem_univ _), card_univ, S.cardE] at h1
  rw [S.fw fun x => f.at' (S.o x)] at h2
  try simp only at h2 h3
  have hm : dot [-1] (S.y (S.ws e)) = -1 := by simp [y]
  simp only [ssB, sqs, mev_add, mev_mscale, mev_sy, dot_scale, dot_add, S.one_y, hm, S.own_eq e hk]
  rw [← S.sumf (S.ws e), ← h3, ← h2]
  push_cast at h1
  set s := ∑ x with S.br x = e, f.at' (S.o x)
  set t := ∑ e ∈ univ.erase e, ∑ x with S.br x = e, f.at' (S.o x)
  nlinarith [sq_nonneg (s - p), sq_nonneg (t - q)]

/-- What traces of size 8 do: every other branch has exactly 8 traces that meet `b`, and each of them
shares a leaf of `b` with every trace of size 8. -/
structure Eight : Prop where
  meet : ∀ x y, S.o x = 8 → S.br y ≠ S.br x → 1 ≤ S.o y → ∃ p ∈ S.b, S.I x p ∧ S.I y p
  eight : ∀ x e, S.o x = 8 → e ≠ S.br x → #{y | S.br y = e ∧ 1 ≤ S.o y} = 8

variable {S}

theorem Eight.sum8 (H : S.Eight) {x : X} (hx : S.o x = 8) {e : E} (he : e ≠ S.br x) :
    S.w e 1 + S.w e 2 + S.w e 3 + S.w e 4 + S.w e 5 + S.w e 6 + S.w e 7 + S.w e 8 = 8 := by
  have h := H.eight x e hx he
  have h1 := S.sum_w e fun a => if 1 ≤ a then 1 else 0
  rw [sum_boole, filter_filter, h] at h1
  norm_num at h1; linarith

theorem x_sum (a : ℕ) : S.x a = ∑ e, S.w e a := by
  have h := card_eq_sum_card_fiberwise (f := S.br) (s := ({x | S.o x = a} : Finset X)) (t := univ) (by simp)
  unfold x w; rw [h]; push_cast
  refine sum_congr rfl fun e _ => ?_
  rw [filter_filter]; congr 2; ext x; simp [and_comm]

theorem Eight.two (H : S.Eight) {x y : X} (hx : S.o x = 8) (hy : S.o y = 8) (h : S.br x ≠ S.br y) : False := by
  have h1 : ∀ e, S.w e 1 + S.w e 2 + S.w e 3 + S.w e 4 + S.w e 5 + S.w e 6 + S.w e 7 + S.w e 8 = 8 := fun e => by
    by_cases he : e = S.br x
    · exact H.sum8 hy (he ▸ h)
    · exact H.sum8 hx he
  refine S.caseC ?_ ?_
  · unfold Pat.x
    have : 1 < #{x | S.o x = 8} := one_lt_card.2 ⟨x, by simpa using hx, y, by simpa using hy, by rintro rfl; exact h rfl⟩
    exact_mod_cast this
  · simp only [x_sum, ← sum_add_distrib, h1, sum_const, card_univ, S.cardE]; rfl

theorem dblb (z w : X → ℤ) : ∑ p ∈ S.b, (∑ x with S.I x p, z x) * (∑ x with S.I x p, w x) =
    ∑ x, z x * ∑ y, w y * (#{p ∈ S.b | S.I x p ∧ S.I y p} : ℤ) := by
  have h : ∀ p, (∑ x with S.I x p, z x) * (∑ x with S.I x p, w x) =
      ∑ x, ∑ y, z x * (w y * (if S.I x p ∧ S.I y p then 1 else 0)) := by
    intro p
    rw [sum_filter, sum_filter, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h1 : S.I x p <;> by_cases h2 : S.I y p <;> simp [h1, h2]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, ← mul_sum]; simp

theorem Eight.one (H : S.Eight) {x : X} (hx : S.o x = 8) (h1 : ∀ y, S.o y = 8 → S.br y = S.br x) {k : ℤ}
    (hk : S.w (S.br x) 8 = k) : S.x 8 = k ∧
    (∀ l ∈ (mB k [] []).zero, dot l (S.y (S.ws (S.br x))) = 0) ∧
    0 ≤ 8 - S.x 1 + S.w (S.br x) 1 ∧ ∀ f, S.Ok (S.ws (S.br x)) ((mB k [] []).eight f) := by
  set e := S.br x with he
  have hx8 : S.x 8 = k := by
    rw [← hk]; unfold Pat.x w
    congr 2; ext y; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h1 y h, h⟩, fun h => h.2⟩
  have hw8 : ∀ e' ∈ univ.erase e, S.w e' 8 = 0 := fun e' h' => by
    unfold w
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    rintro y - ⟨h2, h3⟩
    exact (mem_erase.1 h').1 (h2.symm.trans (h1 y h3))
  have hs : ∀ a, S.x a - S.w e a = ∑ e' ∈ univ.erase e, S.w e' a := fun a => by
    rw [x_sum, ← add_sum_erase _ _ (mem_univ e)]; ring
  have hc : #((univ : Finset E).erase e) = 8 := by rw [card_erase_of_mem (mem_univ _), card_univ, S.cardE]
  have h64 : (S.x 1 - S.w e 1) + (S.x 2 - S.w e 2) + (S.x 3 - S.w e 3) + (S.x 4 - S.w e 4) + (S.x 5 - S.w e 5)
      + (S.x 6 - S.w e 6) + (S.x 7 - S.w e 7) = 64 := by
    simp only [hs, ← sum_add_distrib]
    rw [sum_congr rfl (g := fun _ => (8 : ℤ)) fun e' h' => by
      have := H.sum8 hx (mem_erase.1 h').1
      rw [hw8 e' h'] at this; linarith]
    simp [hc]
  have h48 := S.sum_w e fun a => (a : ℤ)
  rw [S.branch_o, hk] at h48
  push_cast at h48
  refine ⟨hx8, ?_, ?_, ?_⟩
  · intro l hl
    simp only [mB, sizes, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    · exact S.zero1 _
    · exact S.zero2 _
    · simp only [y, xs, ws, dot_cons, dot_nil_left]; linarith
    · simp only [y, xs, ws, dot_cons, dot_nil_left]; linarith
    · simp only [y, xs, dot_cons, dot_nil_left]; linarith
  · have h2 : S.x 1 - S.w e 1 ≤ 8 := by
      rw [hs]
      refine (sum_le_card_nsmul _ _ 1 fun e' h' => ?_).trans (by simp [hc])
      have h3 := H.sum8 hx (mem_erase.1 h').1
      have h4 := S.sum_w e' fun a => (a : ℤ)
      rw [S.branch_o] at h4
      push_cast at h4
      have := S.w_nonneg e' 1; have := S.w_nonneg e' 2; have := S.w_nonneg e' 3; have := S.w_nonneg e' 4
      have := S.w_nonneg e' 5; have := S.w_nonneg e' 6; have := hw8 e' h'
      omega
    linarith
  · intro f
    have h2 : ∀ p, dot (dl 8).hat (S.pr p) = ∑ x with S.I x p, (dl 8).at' (S.o x) := fun p => (S.sumh p _).symm
    have h3 : ∀ p ∈ S.b, dot [0, 0, f.f1, f.f2, f.f3, f.f4, f.f5, f.f6, f.f7] (S.pr p) =
        ∑ x with S.I x p, V9.at' ⟨0, f.f1, f.f2, f.f3, f.f4, f.f5, f.f6, f.f7, 0⟩ (S.o x) := fun p _ => by
      rw [S.sumh]; simp only [V9.hat, pr, dot_cons, dot_nil_left]; ring
    have h4 : ∑ p ∈ S.b, (∑ x with S.I x p, (dl 8).at' (S.o x)) *
        (∑ x with S.I x p, V9.at' ⟨0, f.f1, f.f2, f.f3, f.f4, f.f5, f.f6, f.f7, 0⟩ (S.o x)) =
        k * ∑ x with S.br x ≠ e, V9.at' ⟨0, f.f1, f.f2, f.f3, f.f4, f.f5, f.f6, f.f7, 0⟩ (S.o x) := by
      rw [S.dblb]
      have h5 : ∀ x', (dl 8).at' (S.o x') * ∑ y, V9.at' ⟨0, f.f1, f.f2, f.f3, f.f4, f.f5, f.f6, f.f7, 0⟩ (S.o y) *
          (#{p ∈ S.b | S.I x' p ∧ S.I y p} : ℤ) = (dl 8).at' (S.o x') *
          ∑ y with S.br y ≠ e, V9.at' ⟨0, f.f1, f.f2, f.f3, f.f4, f.f5, f.f6, f.f7, 0⟩ (S.o y) := fun x' => by
        rcases dl_cases 8 (S.o x') with h6 | ⟨h6, h7⟩
        · rw [h6, zero_mul, zero_mul]
        · rw [h6, one_mul, one_mul, sum_filter]
          refine sum_congr rfl fun y _ => ?_
          by_cases hy : S.br y = e
          · rw [if_neg (by simpa using hy)]
            by_cases h9 : x' = y
            · subst h9; rw [← h7]; simp [V9.at']
            · rw [show #{p ∈ S.b | S.I x' p ∧ S.I y p} = 0 from card_eq_zero.2 (filter_eq_empty_iff.2
                fun p _ h => h9 (S.cov' p x' y ((h1 x' h7.symm).trans hy.symm) h.1 h.2))]; simp
          · rw [if_pos hy]
            rcases Nat.eq_zero_or_pos (S.o y) with h9 | h9
            · rw [h9]; simp [V9.at']
            · obtain ⟨p, hp, hp1, hp2⟩ := H.meet x' y h7.symm (by rw [h1 x' h7.symm]; exact hy) h9
              have hne : x' ≠ y := by rintro rfl; exact hy (h1 x' h7.symm)
              have h10 : #{p ∈ S.b | S.I x' p ∧ S.I y p} = 1 := by
                refine le_antisymm ((card_le_card ?_).trans (S.meet_le hne)) (card_pos.2 ⟨p, by simp [hp, hp1, hp2]⟩)
                intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact hq.2
              rw [h10]; simp
      rw [sum_congr rfl fun x _ => h5 x, ← sum_mul, S.sumf []]
      congr 1
      simp only [V9.tot, dl, y, xs, dot_cons, dot_nil_left, hx8]; ring
    have h6 := sum_filter_add_sum_filter_not (univ : Finset X) (fun x => S.br x = e) fun x =>
      V9.at' ⟨0, f.f1, f.f2, f.f3, f.f4, f.f5, f.f6, f.f7, 0⟩ (S.o x)
    rw [S.sumf [], S.sum_w e] at h6
    unfold Ok
    simp only [mB, mev_sy, mev_outer, mev_nil, sum_const_zero, mul_assoc, ← mul_sum, S.one_y]
    rw [sum_congr rfl fun p hp => by rw [h2, h3 p hp], h4, eq_sub_of_add_eq' h6]
    simp only [V9.tot, y, xs, ws, dot_cons, dot_nil_left, V9.at']
    apply le_of_eq; ring

/-- Case B with the certificates for `k`. -/
theorem Eight.caseB (H : S.Eight) {x : X} (hx : S.o x = 8) (h1 : ∀ y, S.o y = 8 → S.br y = S.br x) {k : ℤ}
    (hk : S.w (S.br x) 8 = k) (bs : List Bx) (t : Tree)
    (ht : t.ok bs [0, 0, 0, 0, 0, 0, 0, k] [432, 216, 144, 108, 86, 72, 54, k] = true)
    (hl : ∀ b ∈ bs, len8 b.h = true)
    (hc : ∀ b ∈ bs, b.c.check offL inL (mB k b.l b.h) (b.h ++ b.h.take 7) = true) : False := by
  obtain ⟨hx8, hz, hn, h8⟩ := H.one hx h1 hk
  have z1 := S.zero1 (S.ws (S.br x))
  have z2 := S.zero2 (S.ws (S.br x))
  have hx := S.x_nonneg
  have := hx 1; have := hx 2; have := hx 3; have := hx 4; have := hx 5; have := hx 6; have := hx 7
  have := hx 8
  simp only [y, xs, dot_cons, dot_nil_left] at z1 z2
  obtain ⟨b, hb, hv⟩ := Tree.sound _ _ _ _ (S.xs (S.ws (S.br x))) ht (inB_of fun j hj => by
    rw [List.mem_range] at hj
    interval_cases j <;> simp [xs] <;> constructor <;> linarith)
  have hw := S.w_nonneg (S.br x)
  have hw' := S.w_le (S.br x)
  have hbox : Box (S.xs (S.ws (S.br x))) (b.h ++ b.h.take 7) := by
    refine S.box_xs hv (of_len8 (hl b hb)) ?_
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, hh⟩ := of_len8 (hl b hb)
    have h0 := hv 0 (by omega); have h1 := hv 1 (by omega); have h2 := hv 2 (by omega)
    have h3 := hv 3 (by omega); have h4 := hv 4 (by omega); have h5 := hv 5 (by omega)
    have h6 := hv 6 (by omega)
    rw [hh] at h0 h1 h2 h3 h4 h5 h6 ⊢
    simp only [xs, List.getD_cons_zero, List.getD_cons_succ] at h0 h1 h2 h3 h4 h5 h6
    exact .cons (hw _) ((hw' _).trans h0.2) <| .cons (hw _) ((hw' _).trans h1.2) <|
      .cons (hw _) ((hw' _).trans h2.2) <| .cons (hw _) ((hw' _).trans h3.2) <|
      .cons (hw _) ((hw' _).trans h4.2) <| .cons (hw _) ((hw' _).trans h5.2) <|
      .cons (hw _) ((hw' _).trans h6.2) .nil
  refine S.sound (m := mB k b.l b.h) ⟨S.ssB_le _ hk, ?_, hz, h8⟩ hbox (hc b hb)
  intro l hl
  simp only [mB, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hl
  rcases hl with ((hl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | rfl
  · exact S.ge_bounds _ hv l hl
  · interval_cases i <;> simp [y, xs, ws, List.replicate_succ] <;> exact hw _
  · interval_cases i <;> simp [y, xs, ws, List.replicate_succ] <;> exact hw' _
  · simp only [y, xs, ws, dot_cons, dot_nil_left]; linarith

theorem w8_pos {x : X} (hx : S.o x = 8) : 1 ≤ S.w (S.br x) 8 := by
  unfold w
  exact_mod_cast card_pos.2 ⟨x, by simpa using hx⟩

/-- **There is no false trace.** -/
theorem absurd (H : S.Eight) : False := by
  by_cases h : ∃ x, S.o x = 8
  · obtain ⟨x, hx⟩ := h
    by_cases h1 : ∀ y, S.o y = 8 → S.br y = S.br x
    · have h2 := w8_pos hx
      have h3 := S.sum_w (S.br x) fun a => (a : ℤ)
      rw [S.branch_o] at h3
      push_cast at h3
      have hw := S.w_nonneg (S.br x)
      have := hw 1; have := hw 2; have := hw 3; have := hw 4; have := hw 5; have := hw 6; have := hw 7
      obtain ⟨k, hk⟩ : ∃ k, S.w (S.br x) 8 = k := ⟨_, rfl⟩
      have h4 : k ≤ 6 := by omega
      rw [hk] at h2
      interval_cases k
      · exact H.caseB hx h1 hk _ _ okB1 (by decide) allB1
      · exact H.caseB hx h1 hk _ _ okB2 (by decide) allB2
      · exact H.caseB hx h1 hk _ _ okB3 (by decide) allB3
      · exact H.caseB hx h1 hk _ _ okB4 (by decide) allB4
      · exact H.caseB hx h1 hk _ _ okB5 (by decide) allB5
      · exact H.caseB hx h1 hk _ _ okB6 (by decide) allB6
    · push Not at h1
      obtain ⟨y, hy, h2⟩ := h1
      exact H.two hx hy h2.symm
  · refine S.caseA ?_
    unfold x
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    exact fun x _ h1 => h ⟨x, h1⟩

end Pat
end Kept.Form
