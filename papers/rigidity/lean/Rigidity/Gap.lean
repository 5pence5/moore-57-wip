import Rigidity.Window

/-!
# Degree 57: the total loss of a well-labelled graph is at least 5,968
-/

namespace Rigidity

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj]

/-- The bound from the eigenvalue -8, without using eigenvectors. -/
theorem lower (hA : Moore A 57) (g : V → ℤ) :
    (∑ x, g x) ^ 2 ≤ 50 * ∑ x, g x * nb A g x + 400 * ∑ x, g x ^ 2 := by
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
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x => 8 * g x + nb A g x)
  have h1 : ∑ x, (8 * g x + nb A g x) = 65 * ∑ x, g x := by
    rw [sum_add_distrib, one, ← mul_sum]; ring
  have h2 : ∑ x, (8 * g x + nb A g x) ^ 2 =
      64 * ∑ x, g x ^ 2 + 16 * ∑ x, g x * nb A g x + ∑ x, nb A g x ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h1, h2, sq2, card_univ, hn] at cs
  linarith

/-! ### No vertex loses 40 or more -/

/-- Around a badly matched vertex many neighbours are lost. -/
theorem around (hA : Moore A 57) (hB : Moore B 57) {y : V} (hy : 40 ≤ f A B y)
    (hc : ∀ u, u ≠ y → c A B y u ≤ 38) : 365 ≤ nb A (f A B) y := by
  set Y := A.neighborFinset y
  have hYe : Y = univ.filter (A.Adj y) := SimpleGraph.neighborFinset_eq_filter ..
  have hY : ∀ z ∈ Y, A.Adj y z := fun z hz => by simpa [Y] using hz
  have cY : (Y.card : ℤ) = 57 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hA.deg]; rfl
  have nY : nb A (f A B) y = ∑ z ∈ Y, f A B z := by
    rw [nb, hYe, sum_filter]
    exact sum_congr rfl fun z _ => by simp only [a]; split_ifs <;> simp
  have cc : ∀ u, cz B u Y = c A B y u := fun u => by
    rw [cz, c, hYe, sum_filter]
    exact sum_congr rfl fun z _ => by simp only [a]; split_ifs <;> simp
  have h57 := f_le (B := B) hA y
  rw [nY]
  by_cases big : ∃ v, v ≠ y ∧ 8 ≤ cz B v Y
  · obtain ⟨v, hv, hq⟩ := big
    have h1 := block hA hB hY v
    rw [if_neg hv, cY] at h1
    have h2 := hc v hv
    rw [← cc] at h2
    push_cast at h1
    nlinarith
  · push Not at big
    have h1 := pair_lemma hA hB hY (q := 7) fun u hu => by have := big u hu; omega
    rw [cY] at h1
    push_cast at h1
    have : (57 - f A B y) * (57 - f A B y - 1) ≤ 272 := by nlinarith
    linarith

theorem phi_small {t : ℤ} (h0 : 0 ≤ t) (h1 : t ≤ 7) : 50 * (t - 1) ≤ phi t := by
  unfold phi; interval_cases t <;> decide

theorem phi_mid {t : ℤ} (h0 : 8 ≤ t) (h1 : t ≤ 39) : 343 ≤ phi t := by
  unfold phi; interval_cases t <;> decide

theorem heavy40 (hA : Moore A 57) (hB : Moore B 57) {x : V} (hx : 40 ≤ f A B x)
    (hc : ∀ y, 40 ≤ f A B y → ∀ u, u ≠ y → c A B y u ≤ 38) : 5968 ≤ ∑ w, f A B w := by
  set Y := A.neighborFinset x
  have hYe : Y = univ.filter (A.Adj x) := SimpleGraph.neighborFinset_eq_filter ..
  have hY : ∀ y ∈ Y, A.Adj x y := fun y hy => by simpa [Y] using hy
  have h57 := f_le (B := B) hA x
  have tot : f A B x + ∑ y ∈ Y, (if 8 ≤ f A B y then 343 else phi (f A B y)) ≤ ∑ w, f A B w := by
    rw [spread hA (f A B) x, hYe, sum_filter]
    refine add_le_add le_rfl (sum_le_sum fun y _ => ?_)
    by_cases h : A.Adj x y
    · rw [if_pos h, a_of h, one_mul]
      have h0 := f_nonneg (A := A) (B := B) y
      have low : phi (f A B y) ≤ nb A (f A B) y - f A B x + f A B y := by
        rw [phi, add_comm]
        refine add_le_add (max_le ?_ ?_) le_rfl
        · have : a A y x * f A B x ≤ nb A (f A B) y :=
            single_le_sum (f := fun w => a A y w * f A B w) (fun w _ => mul_nonneg (a_nonneg _ _) (f_nonneg _)) (mem_univ x)
          rw [a_of h.symm] at this; linarith
        · have h1 := flow hA hB y
          push_cast at h1; linarith
      by_cases h8 : 8 ≤ f A B y
      · rw [if_pos h8]
        by_cases h40 : 40 ≤ f A B y
        · have := around hA hB h40 (hc y h40); linarith
        · exact (phi_mid h8 (by omega)).trans low
      · rw [if_neg h8]; exact low
    · simp [h, a_not h]
  set L := Y.filter (fun y => ¬ 8 ≤ f A B y)
  set H := Y.filter (fun y => 8 ≤ f A B y)
  have hL : ∀ y ∈ L, A.Adj x y := fun y hy => hY y (mem_filter.1 hy).1
  have cYn : H.card + L.card = 57 := by
    rw [card_filter_add_card_filter_not, SimpleGraph.card_neighborFinset_eq_degree, hA.deg]
  have cY : (H.card : ℤ) + L.card = 57 := by exact_mod_cast cYn
  have h1 : ∑ y ∈ Y, (if 8 ≤ f A B y then 343 else phi (f A B y)) = 343 * H.card + ∑ y ∈ L, phi (f A B y) := by
    rw [sum_ite]; simp only [sum_const, nsmul_eq_mul]; ring
  have h2 : 50 * (∑ y ∈ L, f A B y) - 50 * L.card ≤ ∑ y ∈ L, phi (f A B y) := by
    have : 50 * (∑ y ∈ L, f A B y) - 50 * L.card = ∑ y ∈ L, 50 * (f A B y - 1) := by
      rw [← mul_sum, sum_sub_distrib]; simp; ring
    rw [this]
    exact sum_le_sum fun y hy => phi_small (f_nonneg y) (by have := (mem_filter.1 hy).2; omega)
  have h3 : 0 ≤ ∑ y ∈ L, phi (f A B y) := sum_nonneg fun y _ => (f_nonneg y).trans (phi_ge _)
  rw [h1] at tot
  have b0 : (0 : ℤ) ≤ H.card := by positivity
  by_cases hb : 18 ≤ H.card
  · have : (18 : ℤ) ≤ H.card := by exact_mod_cast hb
    linarith
  have hb' : (H.card : ℤ) ≤ 17 := by omega
  have cl : (L.card : ℤ) = 57 - H.card := by linarith
  have hL0 : 5928 ≤ 343 * (H.card : ℤ) + (50 * (∑ y ∈ L, f A B y) - 50 * L.card) := by
    by_cases big : ∃ v, v ≠ x ∧ 5 ≤ cz B v L
    · obtain ⟨v, hv, hq⟩ := big
      have h4 := block hA hB hL v
      rw [if_neg hv] at h4
      have h5 : cz B v L ≤ 38 := by
        refine le_trans ?_ (hc x hx v hv)
        rw [cz, c]
        calc ∑ y ∈ L, a B v y = ∑ y ∈ L, a A x y * a B v y :=
              sum_congr rfl fun y hy => by rw [a_of (hL y hy), one_mul]
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ =>
              mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
      push_cast at h4
      rw [cl] at h4 ⊢
      -- concave in `q`: the value is at least a chord between `q = 5` and `q = 38`
      have h6 : (cz B v L - 5) * (38 - cz B v L) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      have h7 : 0 ≤ (cz B v L - 5) * (17 - (H.card : ℤ)) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    · push Not at big
      have h4 := pair_lemma hA hB hL (q := 4) fun u hu => by have := big u hu; omega
      have h5 : (57 - f A B x) * (57 - f A B x - 1) ≤ 272 := by nlinarith
      push_cast at h4
      rw [cl] at h4 ⊢
      nlinarith
  linarith

/-! ### No vertex loses more than 39 -/

theorem quad_bound (hA : Moore A 57) (hB : Moore B 57) :
    65 * ∑ x, f A B x ^ 2 * (50 - f A B x) ≤ (∑ x, f A B x) ^ 2 := by
  have h1 := spectral hA (f A B)
  have h2 : ∑ x, f A B x * (f A B x * (57 - f A B x)) ≤ ∑ x, f A B x * nb A (f A B) x :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by have := flow hA hB x; push_cast at this; exact this) (f_nonneg x)
  have h3 : ∑ x, f A B x ^ 2 * (50 - f A B x) = ∑ x, f A B x * (f A B x * (57 - f A B x)) - 7 * ∑ x, f A B x ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [h3]; linarith

theorem cub {t : ℤ} (h0 : 0 ≤ t) (h1 : t ≤ 39) : 143 * t - 94 ≤ t ^ 2 * (50 - t) := by
  interval_cases t <;> norm_num

/-- what one vertex costs when the average is near 1 -/
def cost (t : ℤ) : ℤ := t ^ 2 * (50 - t) - 100 * t + 51

theorem cost_nonneg {t : ℤ} (h0 : 0 ≤ t) (h1 : t ≤ 39) : 0 ≤ cost t := by
  unfold cost; interval_cases t <;> norm_num

theorem cost_big {t : ℤ} (h0 : 11 ≤ t) (h1 : t ≤ 39) : 3342 ≤ cost t := by
  unfold cost; interval_cases t <;> norm_num

theorem cost_dev {t : ℤ} (h0 : 0 ≤ t) (h1 : t ≤ 39) : 43 - 43 * ind (t = 1) ≤ cost t := by
  unfold cost ind; interval_cases t <;> norm_num

theorem cost_cube {t : ℤ} (h0 : 0 ≤ t) (h1 : t ≤ 10) :
    5 * (t ^ 3 + 2 * t ^ 2 + t) ≤ 20 * t + 2 * cost t := by
  unfold cost; interval_cases t <;> norm_num

/-- The total is not between 3,185 and 5,967 when no vertex loses more than 39. -/
theorem light40 (hA : Moore A 57) (hB : Moore B 57) (h39 : ∀ x, f A B x ≤ 39) (hpos : 0 < ∑ x, f A B x) :
    5968 ≤ ∑ w, f A B w := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · simp at hpos
  have hn : (Fintype.card V : ℤ) = 3250 := by rw [card_eq hA x₀]; norm_num
  have lo := light hA hB (fun x => (h39 x).trans (by norm_num)) hpos
  have hq := quad_bound hA hB
  have f0 := fun x => f_nonneg (A := A) (B := B) x
  have one : ∑ _x : V, (1 : ℤ) = 3250 := by simp [hn]
  by_contra hlt
  push Not at hlt
  have up : ∑ x, f A B x ≤ 3327 := by
    have h1 : 143 * ∑ x, f A B x - 94 * 3250 ≤ ∑ x, f A B x ^ 2 * (50 - f A B x) := by
      rw [← one, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_le_sum fun x _ => by have := cub (f0 x) (h39 x); linarith
    by_contra h; push Not at h; nlinarith
  have hcost : ∑ x, cost (f A B x) ≤ 3341 := by
    have : ∑ x, cost (f A B x) = ∑ x, f A B x ^ 2 * (50 - f A B x) - 100 * ∑ x, f A B x + 51 * 3250 := by
      rw [← one, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by rw [cost]; ring
    rw [this]; nlinarith
  have c0 := fun x => cost_nonneg (f0 x) (h39 x)
  have f10 : ∀ x, f A B x ≤ 10 := fun x => by
    by_contra h; push Not at h
    have h1 := cost_big (by omega : 11 ≤ f A B x) (h39 x)
    have h2 := single_le_sum (f := fun x => cost (f A B x)) (fun x _ => c0 x) (mem_univ x)
    linarith
  have hcube : 5 * ∑ v, (f A B v ^ 3 + 2 * f A B v ^ 2 + f A B v) ≤ 20 * ∑ v, f A B v + 2 * ∑ v, cost (f A B v) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => cost_cube (f0 x) (f10 x)
  have hdev : 43 * 3250 - 43 * ((univ.filter fun v => f A B v = 1).card : ℤ) ≤ ∑ v, cost (f A B v) := by
    have : ((univ.filter fun v => f A B v = 1).card : ℤ) = ∑ v, ind (f A B v = 1) := by simp [ind]
    rw [this, ← one, mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun x _ => by have := cost_dev (f0 x) (h39 x); linarith
  have hP : (1509 : ℤ) ≤ (Sl A B).card := by
    have h1 := half hA hB
    have h2 := sl_card hA hB
    omega
  set g : V → ℤ := fun v => ind (v ∈ Sl A B)
  have g1 : ∑ v, g v = (Sl A B).card := by simp [g, ind]
  have g2 : ∑ v, g v ^ 2 = (Sl A B).card := by
    rw [← g1]; exact sum_congr rfl fun v _ => by by_cases h : v ∈ Sl A B <;> simp [g, ind, h]
  have h1 := lower hA g
  rw [g1, g2] at h1
  have h2 : ∑ v, g v * nb A g v ≤ ∑ v, ∑ x, (a A v x * e A B v x + a A v x * e A B x v) :=
    sum_le_sum fun v _ => by
      rw [nb, mul_sum]
      refine sum_le_sum fun x _ => ?_
      have e1 := e_nonneg (A := A) (B := B) v x
      have e2 := e_nonneg (A := A) (B := B) x v
      have a0 := a_nonneg (G := A) v x
      have nn : 0 ≤ a A v x * e A B v x + a A v x * e A B x v := add_nonneg (mul_nonneg a0 e1) (mul_nonneg a0 e2)
      by_cases hv : v ∈ Sl A B
      · by_cases hx : x ∈ Sl A B
        · by_cases hvx : A.Adj v x
          · have := clash hA hB hv hx hvx
            simpa [g, ind, hv, hx, a_of hvx] using this
          · simp [a_not hvx]
        · simpa [g, ind, hx] using nn
      · simpa [g, ind, hv] using nn
  have h3 : ∑ v, ∑ x, a A v x * e A B x v = ∑ v, ∑ x, a A v x * e A B v x := by
    rw [sum_comm]; exact sum_congr rfl fun v _ => sum_congr rfl fun x _ => by rw [a_symm]
  simp only [sum_add_distrib] at h2
  rw [h3] at h2
  have h4 := few hA hB
  nlinarith

/-- **No small change without a better labelling.** -/
theorem large (hA : Moore A 57) (hB : Moore B 57) (hpos : 0 < ∑ x, f A B x)
    (hc : ∀ x u, x ≠ u → c A B x u + c A B u x ≤ c A B x x + c A B u u + 1) :
    5968 ≤ ∑ w, f A B w := by
  by_cases h39 : ∀ x, f A B x ≤ 39
  · exact light40 hA hB h39 hpos
  push Not at h39
  obtain ⟨x, hx⟩ := h39
  refine heavy40 hA hB (x := x) (by omega) fun y hy u hu => ?_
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
