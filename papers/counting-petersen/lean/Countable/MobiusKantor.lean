import Countable.Meet
import Mathlib.NumberTheory.LSeries.PrimesInAP
/-! # The Möbius–Kantor graph is not countable

Its configuration of eight points and eight lines exists in a plane over `ℤ/p` only if `x ^ 2 - x + 1` has a root, and it has none if `p` is 2 modulo 3. -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 10000
namespace Countable
open Finset

/-- Points are 0 to 7, and line `8 + i` has the points `i, i + 1, i + 3` modulo 8. -/
def mobiusKantor : SimpleGraph (Fin 16) := ofList [(0,8),(1,8),(3,8),(1,9),(2,9),(4,9),(2,10),(3,10),(5,10),(3,11),(4,11),(6,11),(4,12),(5,12),(7,12),
  (5,13),(6,13),(0,13),(6,14),(7,14),(1,14),(7,15),(0,15),(2,15)] (by decide)
instance : DecidableRel mobiusKantor.Adj := inferInstanceAs (DecidableRel (ofList _ _).Adj)
theorem mobiusKantor_noFour : NoFour mobiusKantor := ofList_noFour (by decide +kernel)

/-- Twice the area of a triangle. -/
def area {K : Type*} [Field K] (a b : Fin 16 → K) (i j k : Fin 16) : K := (a j - a i) * (b k - b i) - (a k - a i) * (b j - b i)

theorem area_line {K : Type*} [Field K] {a b : Fin 16 → K} {i j k l : Fin 16} (h1 : b i + b l = a i * a l) (h2 : b j + b l = a j * a l) (h3 : b k + b l = a k * a l) : area a b i j k = 0 := by
  unfold area; linear_combination (a k - a j) * h1 + (a i - a k) * h2 + (a j - a i) * h3

/-- Areas against a fixed triangle behave like coordinates. -/
theorem area_coordinates {K : Type*} [Field K] (a b : Fin 16 → K) (o u v i j k : Fin 16) :
    area a b i u v * (area a b o j v * area a b o u k - area a b o u j * area a b o k v) - area a b o i v * (area a b j u v * area a b o u k - area a b o u j * area a b k u v) +
      area a b o u i * (area a b j u v * area a b o k v - area a b o j v * area a b k u v) = area a b i j k * area a b o u v ^ 2 := by
  unfold area; ring

/-- Solving the equations of the configuration. -/
theorem mk_root {K : Type*} [Field K] {x3 y3 x6 y6 z6 y4 z4 x7 z7 p q r : K} (hx3 : x3 ≠ 0) (hz4 : z4 ≠ 0) (hz6 : z6 ≠ 0) (hz7 : z7 ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (e1 : x3 * q = y3 * p) (e2 : q * z6 = r * y6) (e3 : x6 * z7 = z6 * x7) (e4 : x3 * (y4 * z6 - z4 * y6) + y3 * z4 * x6 = 0) (e5 : y4 * (p * z7 - r * x7) + z4 * q * x7 = 0) :
    ∃ w : K, w ^ 2 - w + 1 = 0 := by
  refine ⟨x7 * r / (z7 * p), ?_⟩
  have hy3 : y3 = x3 * q / p := by field_simp; linear_combination -e1
  have hy6 : y6 = q * z6 / r := by field_simp; linear_combination -e2
  have hx6 : x6 = z6 * x7 / z7 := by field_simp; linear_combination e3
  subst hy3 hy6 hx6
  have hy4 : y4 = z4 * q / r - q * z4 * x7 / (p * z7) := by
    have h := mul_ne_zero hx3 hz6
    field_simp at e4 ⊢
    exact mul_left_cancel₀ h (by linear_combination e4)
  subst hy4
  have : z4 * q ≠ 0 := mul_ne_zero hz4 hq
  field_simp at e5 ⊢
  exact mul_left_cancel₀ this (by linear_combination e5)

theorem no_root {p : ℕ} (pp : p.Prime) (h3 : p % 3 = 2) (w : ZMod p) : w ^ 2 - w + 1 ≠ 0 := by
  have := Fact.mk pp
  intro h
  have c : (-w) ^ 3 = 1 := by linear_combination (-(w + 1)) * h
  have n1 : -w ≠ 1 := by
    intro k
    have : w = -1 := by linear_combination -k
    subst this
    have : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
    have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 ((ZMod.natCast_eq_zero_iff 3 p).1 this)
    omega
  have o : orderOf (-w) = 3 := orderOf_eq_prime c n1
  have n0 : -w ≠ 0 := by rintro k; rw [k] at c; norm_num at c
  have := ZMod.orderOf_dvd_card_sub_one n0
  rw [o] at this
  have := pp.two_le
  omega

theorem mobiusKantor_root {p : ℕ} (pp : p.Prime) (a b : Fin 16 → ZMod p) (inj : Function.Injective a) (e : ∀ i j, mobiusKantor.Adj i j → b i + b j = a i * a j) : ∃ w : ZMod p, w ^ 2 - w + 1 = 0 := by
  have := Fact.mk pp
  have n : ∀ i j, i ≠ j → a i - a j ≠ 0 := fun i j h => sub_ne_zero.2 (inj.ne h)
  have z : ∀ i j k l, mobiusKantor.Adj i l → mobiusKantor.Adj j l → mobiusKantor.Adj k l → area a b i j k = 0 := fun i j k l h1 h2 h3 => area_line (e _ _ h1) (e _ _ h2) (e _ _ h3)
  have t : ∀ i j k l m, mobiusKantor.Adj i l → mobiusKantor.Adj j l → mobiusKantor.Adj j m → mobiusKantor.Adj k m → j ≠ i → k ≠ j → m ≠ l → area a b i j k ≠ 0 :=
    fun i j k l m h1 h2 h3 h4 n1 n2 n3 => by
      have : area a b i j k = (a j - a i) * (a k - a j) * (a m - a l) := by
        unfold area; linear_combination (a k - a j) * e _ _ h1 + (a j - a k) * e _ _ h2 + (a i - a j) * e _ _ h3 + (a j - a i) * e _ _ h4
      rw [this]; exact mul_ne_zero (mul_ne_zero (n _ _ n1) (n _ _ n2)) (n _ _ n3)
  have c := area_coordinates a b 0 1 2
  have z3 : area a b 0 1 3 = 0 := z 0 1 3 8 (by decide) (by decide) (by decide)
  have x4 : area a b 4 1 2 = 0 := z 4 1 2 9 (by decide) (by decide) (by decide)
  have y7 : area a b 0 7 2 = 0 := z 0 7 2 15 (by decide) (by decide) (by decide)
  have c235 : area a b 2 3 5 = 0 := z 2 3 5 10 (by decide) (by decide) (by decide)
  have c560 : area a b 5 6 0 = 0 := z 5 6 0 13 (by decide) (by decide) (by decide)
  have c671 : area a b 6 7 1 = 0 := z 6 7 1 14 (by decide) (by decide) (by decide)
  have c346 := c 3 4 6; have c457 := c 4 5 7
  rw [z 3 4 6 11 (by decide) (by decide) (by decide), z3, x4] at c346
  rw [z 4 5 7 12 (by decide) (by decide) (by decide), x4, y7] at c457
  have T : area a b 0 1 2 ≠ 0 := t 0 1 2 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine mk_root (x3 := area a b 3 1 2) (y3 := area a b 0 3 2) (x6 := area a b 6 1 2) (y6 := area a b 0 6 2) (z6 := area a b 0 1 6) (y4 := area a b 0 4 2) (z4 := area a b 0 1 4)
    (x7 := area a b 7 1 2) (z7 := area a b 0 1 7) (p := area a b 5 1 2) (q := area a b 0 5 2) (r := area a b 0 1 5)
    (t 3 1 2 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (t 0 1 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (t 0 1 6 8 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (t 0 1 7 8 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have := t 5 2 1 10 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    intro h; apply this; rw [← neg_eq_zero, ← h]; unfold area; ring
  · have := t 0 2 5 15 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    intro h; apply this; rw [← neg_eq_zero, ← h]; unfold area; ring
  · have := t 1 0 5 8 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    intro h; apply this; rw [← neg_eq_zero, ← h]; unfold area; ring
  · refine mul_left_cancel₀ T ?_
    have : area a b 0 1 2 * (area a b 3 1 2 * area a b 0 5 2 - area a b 0 3 2 * area a b 5 1 2) = area a b 2 3 5 * area a b 0 1 2 ^ 2 := by unfold area; ring
    rw [c235, zero_mul] at this; linear_combination this
  · refine mul_left_cancel₀ T ?_
    have : area a b 0 1 2 * (area a b 0 5 2 * area a b 0 1 6 - area a b 0 1 5 * area a b 0 6 2) = area a b 5 6 0 * area a b 0 1 2 ^ 2 := by unfold area; ring
    rw [c560, zero_mul] at this; linear_combination this
  · refine mul_left_cancel₀ T ?_
    have : area a b 0 1 2 * (area a b 0 1 6 * area a b 7 1 2 - area a b 6 1 2 * area a b 0 1 7) = area a b 6 7 1 * area a b 0 1 2 ^ 2 := by unfold area; ring
    rw [c671, zero_mul] at this; linear_combination -this
  · linear_combination c346
  · linear_combination -c457

theorem mobiusKantor_forced : ForcedOften mobiusKantor 0 8 := by
  intro N
  obtain ⟨p, hp, pp, h⟩ := Nat.forall_exists_prime_gt_and_modEq N (q := 3) (a := 2) (by norm_num) (by decide)
  refine ⟨p, pp, hp.le, 0, fun a b inj e l => ?_⟩
  obtain ⟨w, hw⟩ := mobiusKantor_root pp a b inj fun i j ij => by
    rw [add_zero] at l
    by_cases h : (i = 0 ∧ j = 8) ∨ (i = 8 ∧ j = 0)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact l
      · rw [add_comm, mul_comm]; exact l
    · exact e i j ij h
  exact no_root pp h w hw

/-- **The Möbius–Kantor graph is not countable.** -/
theorem mobiusKantor_not_countable : ¬ IsCountable mobiusKantor := often_not_countable mobiusKantor_noFour ⟨SimpleGraph.Copy.id _⟩ (by decide) mobiusKantor_forced
end Countable
