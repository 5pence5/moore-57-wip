import Countable.Definition
/-! # The example

The points are the pairs `(a, b)` in `ℤ/p`. The values of `a` are divided into one class for each point of `F`.
Points in classes `i`, `j` are joined if `i j` is a line of `F` and `b + b' = a a' + s i j`. -/
set_option linter.unusedSectionVars false
namespace Countable
open Finset Classical

section
variable {p : ℕ} [Fact p.Prime]

/-- Two different points have at most one common neighbour, and a point has `p` neighbours. -/
theorem common (t : ZMod p) (y y' : ZMod p × ZMod p) :
    ∑ x : ZMod p × ZMod p, ((if x.2 + y.2 = x.1 * y.1 + t then (1 : ℝ) else 0) - 1 / p) * ((if x.2 + y'.2 = x.1 * y'.1 + t then (1 : ℝ) else 0) - 1 / p) ≤
      if y = y' then (p : ℝ) else 0 := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have row : ∀ y : ZMod p × ZMod p, ∑ x : ZMod p × ZMod p, (if x.2 + y.2 = x.1 * y.1 + t then (1 : ℝ) else 0) = p := by
    intro y
    rw [Fintype.sum_prod_type]
    have : ∀ a : ZMod p, ∑ b : ZMod p, (if b + y.2 = a * y.1 + t then (1 : ℝ) else 0) = 1 := by
      intro a
      have e : ∀ b : ZMod p, (b + y.2 = a * y.1 + t) ↔ (b = a * y.1 + t - y.2) := fun b => ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
      simp only [e, sum_ite_eq', mem_univ, ite_true]
    simp [this, ZMod.card]
  have both : ∑ x : ZMod p × ZMod p, (if x.2 + y.2 = x.1 * y.1 + t then (1 : ℝ) else 0) * (if x.2 + y'.2 = x.1 * y'.1 + t then (1 : ℝ) else 0) ≤
      if y = y' then (p : ℝ) else 1 := by
    split_ifs with h
    · subst h
      refine le_of_eq ((sum_congr rfl fun x _ => ?_).trans (row y))
      split_ifs <;> simp
    · have : ∀ x : ZMod p × ZMod p, (if x.2 + y.2 = x.1 * y.1 + t then (1 : ℝ) else 0) * (if x.2 + y'.2 = x.1 * y'.1 + t then (1 : ℝ) else 0) =
          if x.2 + y.2 = x.1 * y.1 + t ∧ x.2 + y'.2 = x.1 * y'.1 + t then 1 else 0 := fun x => by
        by_cases h1 : x.2 + y.2 = x.1 * y.1 + t <;> by_cases h2 : x.2 + y'.2 = x.1 * y'.1 + t <;> simp [h1, h2]
      simp only [this]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have : (univ.filter fun x : ZMod p × ZMod p => x.2 + y.2 = x.1 * y.1 + t ∧ x.2 + y'.2 = x.1 * y'.1 + t).card ≤ 1 := by
        refine card_le_one.2 fun a ha b hb => ?_
        simp only [mem_filter, mem_univ, true_and] at ha hb
        have k : (y.1 - y'.1) * (a.1 - b.1) = 0 := by linear_combination -ha.1 + ha.2 + hb.1 - hb.2
        rcases mul_eq_zero.1 k with k | k
        · refine (h (Prod.ext (sub_eq_zero.1 k) ?_)).elim
          linear_combination ha.1 - ha.2 + a.1 * k
        · refine Prod.ext (sub_eq_zero.1 k) ?_
          linear_combination ha.1 - hb.1 + y.1 * k
      exact_mod_cast this
  have ex : ∀ x : ZMod p × ZMod p, ((if x.2 + y.2 = x.1 * y.1 + t then (1 : ℝ) else 0) - 1 / p) * ((if x.2 + y'.2 = x.1 * y'.1 + t then (1 : ℝ) else 0) - 1 / p) =
      (if x.2 + y.2 = x.1 * y.1 + t then (1 : ℝ) else 0) * (if x.2 + y'.2 = x.1 * y'.1 + t then (1 : ℝ) else 0) -
      (1 / p) * (if x.2 + y.2 = x.1 * y.1 + t then (1 : ℝ) else 0) - (1 / p) * (if x.2 + y'.2 = x.1 * y'.1 + t then (1 : ℝ) else 0) + 1 / p ^ 2 := fun x => by ring
  simp only [ex]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, row, row, sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  have e1 : (1 / p : ℝ) * p = 1 := by field_simp
  have e2 : ((p : ℝ) * p) * (1 / p ^ 2) = 1 := by field_simp
  rw [e1, e2]
  split_ifs at both ⊢ <;> linarith

/-- Incidences are evenly spread. -/
theorem spread (t : ZMod p) (S T : Finset (ZMod p × ZMod p)) :
    |∑ x ∈ S, ∑ y ∈ T, ((if x.2 + y.2 = x.1 * y.1 + t then (1 : ℝ) else 0) - 1 / p)| ≤ √((p : ℝ) ^ 5) := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have cd : ∀ S : Finset (ZMod p × ZMod p), (S.card : ℝ) ≤ p ^ 2 := fun S => by
    have := card_le_univ S; rw [Fintype.card_prod, ZMod.card] at this; rw [sq]; exact_mod_cast this
  let g : ZMod p × ZMod p → ZMod p × ZMod p → ℝ := fun x y => (if x.2 + y.2 = x.1 * y.1 + t then (1 : ℝ) else 0) - 1 / p
  refine Real.abs_le_sqrt ?_
  have h1 : (∑ x ∈ S, ∑ y ∈ T, g x y) ^ 2 ≤ S.card * ∑ x ∈ S, (∑ y ∈ T, g x y) ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : ∑ x ∈ S, (∑ y ∈ T, g x y) ^ 2 ≤ ∑ x, (∑ y ∈ T, g x y) ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h3 : ∑ x, (∑ y ∈ T, g x y) ^ 2 ≤ p * T.card := by
    have : ∀ x, (∑ y ∈ T, g x y) ^ 2 = ∑ y ∈ T, ∑ y' ∈ T, g x y * g x y' := fun x => by rw [sq, sum_mul_sum]
    simp only [this]
    rw [sum_comm]
    refine (sum_le_sum fun y hy => (?_ : _ ≤ (p : ℝ))).trans (by rw [sum_const, nsmul_eq_mul, mul_comm])
    rw [sum_comm]
    refine (sum_le_sum fun y' _ => common t y y').trans ?_
    rw [sum_ite_eq, ite_eq_left hy]
  have h4 : 0 ≤ ∑ x ∈ S, (∑ y ∈ T, g x y) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ x ∈ S, ∑ y ∈ T, g x y) ^ 2 ≤ S.card * ∑ x ∈ S, (∑ y ∈ T, g x y) ^ 2 := h1
    _ ≤ p ^ 2 * ∑ x ∈ S, (∑ y ∈ T, g x y) ^ 2 := mul_le_mul_of_nonneg_right (cd S) h4
    _ ≤ p ^ 2 * (p * p ^ 2) := by gcongr; exact (h2.trans h3).trans (mul_le_mul_of_nonneg_left (cd T) p0.le)
    _ = _ := by ring

variable {W : Type} [Fintype W]

/-- The example. `c` gives the class of a value of `a`, and `s` the shifts. -/
def sheared (F : SimpleGraph W) (c : ZMod p → W) (s : W → W → ZMod p) (hs : ∀ u v, s u v = s v u) : SimpleGraph (ZMod p × ZMod p) where
  Adj x y := F.Adj (c x.1) (c y.1) ∧ x.2 + y.2 = x.1 * y.1 + s (c x.1) (c y.1)
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [hs, mul_comm, add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => F.irrefl h.1⟩

theorem sheared_noFour {F : SimpleGraph W} (hF : NoFour F) (c : ZMod p → W) (s : W → W → ZMod p) (hs : ∀ u v, s u v = s v u) : NoFour (sheared F c s hs) := by
  rintro x y a b ne ⟨f1, xa⟩ ⟨f2, ya⟩ ⟨f3, xb⟩ ⟨f4, yb⟩
  have k : (x.1 - y.1) * (a.1 - b.1) = 0 := by
    by_cases h : c x.1 = c y.1
    · rw [h] at xa xb; linear_combination -xa + ya + xb - yb
    · rw [hF _ _ _ _ h f1 f2 f3 f4] at xa ya; linear_combination -xa + ya + xb - yb
  rcases mul_eq_zero.1 k with k | k
  · have k := sub_eq_zero.1 k
    refine (ne (Prod.ext k ?_)).elim
    rw [k] at xa; linear_combination xa - ya
  · have k := sub_eq_zero.1 k
    refine Prod.ext k ?_
    rw [k] at xa; linear_combination xa - xb

/-- The weights that the example is close to. -/
noncomputable def weight (F : SimpleGraph W) (c : ZMod p → W) : Sym2 (ZMod p × ZMod p) → ℝ :=
  Sym2.lift ⟨fun x y => if F.Adj (c x.1) (c y.1) then 1 else 0, fun x y => by simp only [F.adj_comm]⟩

theorem sheared_close (F : SimpleGraph W) (c : ZMod p → W) (s : W → W → ZMod p) (hs : ∀ u v, s u v = s v u) (A B : Finset (ZMod p × ZMod p)) :
    |(((A ×ˢ B).filter fun q => (sheared F c s hs).Adj q.1 q.2).card : ℝ) - (∑ x ∈ A, ∑ y ∈ B, weight F c s(x, y)) / p| ≤
      (Fintype.card W : ℝ) ^ 2 * √((p : ℝ) ^ 5) := by
  have e1 : (((A ×ˢ B).filter fun q => (sheared F c s hs).Adj q.1 q.2).card : ℝ) - (∑ x ∈ A, ∑ y ∈ B, weight F c s(x, y)) / p =
      ∑ i : W, ∑ j : W, if F.Adj i j then ∑ x ∈ A.filter (fun x => c x.1 = i), ∑ y ∈ B.filter (fun y => c y.1 = j),
        ((if x.2 + y.2 = x.1 * y.1 + s i j then (1 : ℝ) else 0) - 1 / p) else 0 := by
    have a1 : (((A ×ˢ B).filter fun q => (sheared F c s hs).Adj q.1 q.2).card : ℝ) - (∑ x ∈ A, ∑ y ∈ B, weight F c s(x, y)) / p =
        ∑ x ∈ A, ∑ y ∈ B, if F.Adj (c x.1) (c y.1) then ((if x.2 + y.2 = x.1 * y.1 + s (c x.1) (c y.1) then (1 : ℝ) else 0) - 1 / p) else 0 := by
      rw [card_filter, sum_product, Nat.cast_sum, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [Nat.cast_sum, sum_div, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : F.Adj (c x.1) (c y.1) <;> by_cases h' : x.2 + y.2 = x.1 * y.1 + s (c x.1) (c y.1) <;> simp [sheared, weight, h, h']
    rw [a1, ← sum_fiberwise A (fun x => c x.1)]
    refine sum_congr rfl fun i _ => ?_
    have a2 : ∀ j, (if F.Adj i j then ∑ x ∈ A.filter (fun x => c x.1 = i), ∑ y ∈ B.filter (fun y => c y.1 = j),
        ((if x.2 + y.2 = x.1 * y.1 + s i j then (1 : ℝ) else 0) - 1 / p) else 0) = ∑ x ∈ A.filter (fun x => c x.1 = i), ∑ y ∈ B.filter (fun y => c y.1 = j),
        if F.Adj i j then ((if x.2 + y.2 = x.1 * y.1 + s i j then (1 : ℝ) else 0) - 1 / p) else 0 := fun j => by
      by_cases h : F.Adj i j <;> simp [h]
    simp only [a2]
    rw [sum_comm (s := (univ : Finset W))]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_fiberwise B (fun y => c y.1)]
    refine sum_congr rfl fun j _ => sum_congr rfl fun y hy => ?_
    rw [(mem_filter.1 hx).2, (mem_filter.1 hy).2]
  rw [e1]
  have b : ∀ i j : W, |if F.Adj i j then ∑ x ∈ A.filter (fun x => c x.1 = i), ∑ y ∈ B.filter (fun y => c y.1 = j),
        ((if x.2 + y.2 = x.1 * y.1 + s i j then (1 : ℝ) else 0) - 1 / p) else 0| ≤ √((p : ℝ) ^ 5) := fun i j => by
    split_ifs
    · exact spread _ _ _
    · simp
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => b i j)).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]; exact le_of_eq (by ring)

end

/-- The values of `a` can be divided into classes of at least `p / h - 1` values. -/
theorem classes {W : Type} [Fintype W] [Nonempty W] (p : ℕ) [NeZero p] :
    ∃ c : ZMod p → W, ∀ w, p / Fintype.card W ≤ (univ.filter fun a => c a = w).card := by
  set h := Fintype.card W
  have h0 : 0 < h := Fintype.card_pos
  let e := Fintype.equivFin W
  refine ⟨fun a => e.symm ⟨a.val % h, Nat.mod_lt _ h0⟩, fun w => ?_⟩
  have lt : ∀ j < p / h, j * h + (e w).val < p := fun j hj => by
    have h1 : (j + 1) * h ≤ p := (Nat.mul_le_mul_right h hj).trans (Nat.div_mul_le_self p h)
    have h2 := (e w).isLt
    change (e w).val < h at h2
    nlinarith
  have : (range (p / h)).card ≤ (univ.filter fun a : ZMod p => e.symm ⟨a.val % h, Nat.mod_lt _ h0⟩ = w).card := by
    refine card_le_card_of_injOn (fun j => ((j * h + (e w).val : ℕ) : ZMod p)) (fun j hj => ?_) fun j hj j' hj' e' => ?_
    · rw [mem_coe, mem_range] at hj
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [Equiv.symm_apply_eq]
      ext
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (lt j hj)]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (e w).isLt]
    · rw [mem_coe, mem_range] at hj hj'
      have := congrArg ZMod.val e'
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (lt j hj), Nat.mod_eq_of_lt (lt j' hj')] at this
      exact Nat.eq_of_mul_eq_mul_right h0 (by omega)
  simpa using this

end Countable
