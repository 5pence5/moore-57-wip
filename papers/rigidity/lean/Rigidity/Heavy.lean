import Rigidity.Local

/-!
# Degree 57: no badly matched vertex, and the light case
-/

namespace Rigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj]

theorem card_eq {k : ℕ} (hA : Moore A k) (x : V) : (Fintype.card V : ℤ) = k ^ 2 + 1 := by
  have h := spread hA (fun _ => 1) x
  have h1 : ∀ y, nb A (fun _ => 1) y = k := fun y => by simp [nb, hA.row]
  simp only [h1, sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_mul, hA.row] at h
  rw [h]; ring

theorem f_le (hA : Moore A 57) (x : V) : f A B x ≤ 57 := by
  rw [f_eq hA]; push_cast; linarith [c_nonneg (A := A) (B := B) x x]

/-- the part of the total found through a neighbour that loses `t` -/
def phi (t : ℤ) : ℤ := t + max 0 (t * (57 - t) - 57)

theorem total_ge (hA : Moore A 57) (hB : Moore B 57) (x : V) :
    f A B x + ∑ y ∈ A.neighborFinset x, phi (f A B y) ≤ ∑ w, f A B w := by
  rw [spread hA (f A B) x, SimpleGraph.neighborFinset_eq_filter, sum_filter]
  refine add_le_add le_rfl (sum_le_sum fun y _ => ?_)
  by_cases h : A.Adj x y
  · rw [if_pos h, a_of h, one_mul, phi, add_comm]
    refine add_le_add (max_le ?_ ?_) le_rfl
    · have : a A y x * f A B x ≤ nb A (f A B) y :=
        single_le_sum (f := fun w => a A y w * f A B w) (fun w _ => mul_nonneg (a_nonneg _ _) (f_nonneg _)) (mem_univ x)
      rw [a_of h.symm] at this; linarith
    · have h1 := flow hA hB y
      have h2 := f_le (B := B) hA x
      push_cast at h1; linarith
  · simp [h, a_not h]

theorem phi_lin {t : ℤ} (h0 : 0 ≤ t) (h1 : t ≤ 49) : 8 * (t - 1) ≤ phi t := by
  unfold phi; interval_cases t <;> decide

theorem phi_big {t : ℤ} (h0 : 3 ≤ t) (h1 : t ≤ 49) : 108 ≤ phi t := by
  unfold phi; interval_cases t <;> decide

theorem phi_ge (t : ℤ) : t ≤ phi t := by unfold phi; linarith [le_max_left 0 (t * (57 - t) - 57)]

/-- **Main step.** If `x` loses at least 50 neighbours, no other vertex of `B` has more than 33 of the
old neighbours of `x`, and at most 7 of those lose at least 50, then the total is large. -/
theorem heavy (hA : Moore A 57) (hB : Moore B 57) {x : V} (hx : 50 ≤ f A B x)
    (hc : ∀ u, u ≠ x → c A B x u ≤ 33)
    (hV : ((A.neighborFinset x).filter (fun y => 50 ≤ f A B y)).card ≤ 7) :
    3185 ≤ ∑ w, f A B w := by
  have tot := total_ge hA hB x
  set Y := A.neighborFinset x
  have hY : ∀ y ∈ Y, A.Adj x y := fun y hy => by simpa [Y] using hy
  set H := Y.filter (fun y => 50 ≤ f A B y)
  set Z := Y.filter (fun y => ¬ 50 ≤ f A B y)
  have hZ : ∀ y ∈ Z, A.Adj x y := fun y hy => hY y (mem_filter.1 hy).1
  have hZ49 : ∀ y ∈ Z, f A B y ≤ 49 := fun y hy => by have := (mem_filter.1 hy).2; omega
  have cYn : H.card + Z.card = 57 := by
    rw [card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree, hA.deg]
  have cY : (H.card : ℤ) + Z.card = 57 := by exact_mod_cast cYn
  have hV' : (H.card : ℤ) ≤ 7 := by exact_mod_cast hV
  have sY : ∑ y ∈ Y, phi (f A B y) = ∑ y ∈ H, phi (f A B y) + ∑ y ∈ Z, phi (f A B y) :=
    (sum_filter_add_sum_filter_not ..).symm
  have sH : 50 * (H.card : ℤ) ≤ ∑ y ∈ H, phi (f A B y) := by
    have := card_nsmul_le_sum H (fun y => phi (f A B y)) 50 fun y hy => (mem_filter.1 hy).2.trans (phi_ge _)
    rw [nsmul_eq_mul] at this; linarith
  have czc : ∀ u (L : Finset V), (∀ y ∈ L, A.Adj x y) → cz B u L ≤ c A B x u := fun u L hL => by
    rw [cz, c]
    calc ∑ y ∈ L, a B u y = ∑ y ∈ L, a A x y * a B u y :=
          sum_congr rfl fun y hy => by rw [a_of (hL y hy), one_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
          mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
  by_cases big : ∃ v, v ≠ x ∧ 11 ≤ cz B v Z
  · obtain ⟨v, hvx, hq⟩ := big
    have hq' := (czc v Z hZ).trans (hc v hvx)
    have h1 := block hA hB hZ v
    rw [if_neg hvx] at h1
    have h2 : 8 * (∑ y ∈ Z, f A B y) - 8 * Z.card ≤ ∑ y ∈ Z, phi (f A B y) := by
      have : 8 * (∑ y ∈ Z, f A B y) - 8 * Z.card = ∑ y ∈ Z, 8 * (f A B y - 1) := by
        rw [← mul_sum, sum_sub_distrib]; simp; ring
      rw [this]; exact sum_le_sum fun y hy => phi_lin (f_nonneg y) (hZ49 y hy)
    push_cast at h1
    have h3 : 11 * (Z.card - 11 : ℤ) ≤ cz B v Z * (Z.card - cz B v Z) := by nlinarith
    linarith
  · push Not at big
    set L := Z.filter (fun y => f A B y ≤ 2)
    set M := Z.filter (fun y => ¬ f A B y ≤ 2)
    have hL : ∀ y ∈ L, A.Adj x y := fun y hy => hZ y (mem_filter.1 hy).1
    have cZ : (L.card : ℤ) + M.card = Z.card := by
      exact_mod_cast card_filter_add_card_filter_not ..
    have h1 := pair_lemma hA hB hL (q := 10) fun u hu => by
      have h2 : cz B u L ≤ cz B u Z := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => a_nonneg _ _
      have := big u hu; omega
    have h2 : ∑ y ∈ L, f A B y ≤ 2 * L.card := by
      have := sum_le_card_nsmul L (fun y => f A B y) 2 fun y hy => (mem_filter.1 hy).2
      rw [nsmul_eq_mul] at this; linarith
    have h3 := f_le (B := B) hA x
    push_cast at h1
    have hk : (57 - f A B x) * (57 - f A B x - 1) ≤ 42 := by nlinarith
    have hl : (L.card : ℤ) ≤ 24 := by
      by_contra hh; push Not at hh; nlinarith
    have h4 : 108 * (M.card : ℤ) ≤ ∑ y ∈ M, phi (f A B y) := by
      have := card_nsmul_le_sum M (fun y => phi (f A B y)) 108 fun y hy => by
        have h5 := (mem_filter.1 hy).2
        exact phi_big (by omega) (hZ49 y (mem_filter.1 hy).1)
      rw [nsmul_eq_mul] at this; linarith
    have h5 : ∑ y ∈ M, phi (f A B y) ≤ ∑ y ∈ Z, phi (f A B y) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => (f_nonneg y).trans (phi_ge _)
    linarith

/-- If every vertex losing at least 50 neighbours has at least 8 such neighbours, the total is large. -/
theorem many (hA : Moore A 57) {x : V} (hx : 50 ≤ f A B x)
    (hV : ∀ x, 50 ≤ f A B x → 8 ≤ ((A.neighborFinset x).filter (fun y => 50 ≤ f A B y)).card) :
    3185 ≤ ∑ w, f A B w := by
  set h : V → ℤ := fun y => ind (50 ≤ f A B y)
  have h01 : ∀ y, 0 ≤ h y := fun y => by simp only [h, ind]; split_ifs <;> simp
  have hx1 : h x = 1 := if_pos hx
  have nbh : ∀ y, nb A h y = ((A.neighborFinset y).filter (fun y => 50 ≤ f A B y)).card := fun y => by
    rw [nb, SimpleGraph.neighborFinset_eq_filter, filter_filter, card_filter]
    push_cast
    exact sum_congr rfl fun z _ => by
      by_cases h1 : A.Adj y z <;> by_cases h2 : 50 ≤ f A B z <;> simp [h, ind, a, h1, h2]
  have h1 : 65 ≤ ∑ w, h w := by
    rw [spread hA h x, hx1]
    have h2 : 8 * nb A h x ≤ ∑ y, a A x y * (nb A h y - 1 + h y) := by
      rw [nb, mul_sum]
      refine sum_le_sum fun y _ => ?_
      by_cases e : A.Adj x y
      · rw [a_of e]
        by_cases hy : 50 ≤ f A B y
        · have := hV y hy
          have h3 : (8 : ℤ) ≤ nb A h y := by rw [nbh]; exact_mod_cast this
          have : h y = 1 := if_pos hy
          rw [this]; linarith
        · have h4 : h y = 0 := if_neg hy
          have : a A y x * h x ≤ nb A h y :=
            single_le_sum (f := fun w => a A y w * h w) (fun w _ => mul_nonneg (a_nonneg _ _) (h01 _)) (mem_univ x)
          rw [a_of e.symm, hx1] at this
          rw [h4]; linarith
      · simp [a_not e]
    have h3 : (8 : ℤ) ≤ nb A h x := by rw [nbh]; exact_mod_cast hV x hx
    linarith
  have h2 : ∑ w, 50 * h w ≤ ∑ w, f A B w := sum_le_sum fun w _ => by
    by_cases hw : 50 ≤ f A B w
    · simp [h, ind, hw]
    · simp [h, ind, hw, f_nonneg]
  rw [← mul_sum] at h2; linarith

/-! ### Eigenvalues -/

/-- The bound from the eigenvalues 57, 7, -8, without using eigenvectors. -/
theorem spectral (hA : Moore A 57) (g : V → ℤ) :
    65 * ∑ x, g x * nb A g x ≤ 455 * ∑ x, g x ^ 2 + (∑ x, g x) ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · simp
  have hn : (Fintype.card V : ℤ) = 3250 := by rw [card_eq hA x₀]; norm_num
  have sym : ∀ u v : V → ℤ, ∑ x, u x * nb A v x = ∑ x, nb A u x * v x := fun u v => by
    simp only [nb, mul_sum, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [a_symm]; ring
  have one : ∑ x, nb A g x = 57 * ∑ x, g x := by
    have h := sym (fun _ => 1) g
    simp only [one_mul] at h
    rw [h, mul_sum]; exact sum_congr rfl fun x _ => by simp [nb, hA.row]
  have sq : ∀ x, nb A (nb A g) x = ∑ y, g y - nb A g x + 56 * g x := fun x => by
    have : nb A (nb A g) x = ∑ y, (∑ t, a A x t * a A t y) * g y := by
      simp only [nb, mul_sum, sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [this, nb, ← sum_sub_distrib]
    have e : 56 * g x = ∑ y, ind (x = y) * (56 * g y) := by simp [ind, ite_mul]
    rw [e, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by
      rw [hA.sq]; by_cases e : x = y <;> simp [ind, e] <;> ring
  have sq2 : ∑ x, nb A g x ^ 2 = (∑ x, g x) ^ 2 - ∑ x, g x * nb A g x + 56 * ∑ x, g x ^ 2 := by
    have : ∑ x, nb A g x ^ 2 = ∑ x, g x * nb A (nb A g) x := by
      rw [sym g]; exact sum_congr rfl fun x _ => by ring
    rw [this, pow_two (∑ x, g x), sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [sq]; ring
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x => 7 * g x - nb A g x)
  have h1 : ∑ x, (7 * g x - nb A g x) = -50 * ∑ x, g x := by
    rw [sum_sub_distrib, one, ← mul_sum]; ring
  have h2 : ∑ x, (7 * g x - nb A g x) ^ 2 =
      49 * ∑ x, g x ^ 2 - 14 * ∑ x, g x * nb A g x + ∑ x, nb A g x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h1, h2, sq2, card_univ, hn] at cs
  linarith

/-- **Light case** (Proposition 2.4 of the paper). -/
theorem light (hA : Moore A 57) (hB : Moore B 57) (h49 : ∀ x, f A B x ≤ 49) (hpos : 0 < ∑ x, f A B x) :
    3185 ≤ ∑ w, f A B w := by
  have h1 := spectral hA (f A B)
  have h2 : ∑ x, f A B x * (f A B x * (57 - f A B x)) ≤ ∑ x, f A B x * nb A (f A B) x :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by have := flow hA hB x; push_cast at this; exact this) (f_nonneg x)
  have h3 : 49 * ∑ x, f A B x ≤ ∑ x, f A B x * (f A B x * (57 - f A B x)) - 7 * ∑ x, f A B x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    have h0 := f_nonneg (A := A) (B := B) x
    obtain h | h : f A B x = 0 ∨ 1 ≤ f A B x := by omega
    · rw [h]; norm_num
    · have := h49 x
      nlinarith [mul_nonneg h0 (mul_nonneg (by linarith : 0 ≤ f A B x - 1) (by linarith : 0 ≤ 49 - f A B x))]
  nlinarith

/-- **No small change without a better labelling.** -/
theorem large (hA : Moore A 57) (hB : Moore B 57) (hpos : 0 < ∑ x, f A B x)
    (hc : ∀ x u, x ≠ u → c A B x u + c A B u x ≤ c A B x x + c A B u u + 1) :
    3185 ≤ ∑ w, f A B w := by
  by_cases h49 : ∀ x, f A B x ≤ 49
  · exact light hA hB h49 hpos
  push Not at h49
  obtain ⟨x, hx⟩ := h49
  by_contra hlt
  refine hlt (many hA (x := x) (by omega) fun y hy => ?_)
  by_contra h8
  refine hlt (heavy hA hB hy (fun u hu => ?_) (by omega))
  have h1 := hc y u (Ne.symm hu)
  have h2 := f_eq (B := B) hA y
  have h3 := c_nonneg (A := A) (B := B) u y
  have h4 : c A B y u + c A B u u ≤ 58 := by
    have h5 := hA.sq y u
    rw [if_neg (Ne.symm hu)] at h5
    have h6 : c A B y u + c A B u u ≤ ∑ t, a B u t + ∑ t, a A y t * a A t u := by
      rw [c, c, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      rw [a_symm (G := A) t u]
      rcases a_zo (G := A) y t with h | h <;> rcases a_zo (G := A) u t with h' | h' <;>
        rcases a_zo (G := B) u t with h'' | h'' <;> simp [h, h', h'']
    rw [hB.row, h5] at h6
    have := a_nonneg (G := A) y u
    push_cast at h6; linarith
  push_cast at h2; omega

end Rigidity
