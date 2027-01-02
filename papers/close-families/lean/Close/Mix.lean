import Close.Count2
import Close.Sums

/-!
# Sums over neighbours are close to their averages
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {s : V → Bool} {q : ℕ}

/-- the sum of `h` over the vertices of the same kind -/
def sameS (s : V → Bool) (h : V → ℤ) (x : V) : ℤ := sd s (s x) h

theorem sum_sd (g : V → ℤ) : ∑ w, g w = sd s true g + sd s false g := by
  rw [sd, sd, ← sum_add_distrib]; exact sum_congr rfl fun w _ => by cases s w <;> simp [ind]

namespace Quad

theorem sz (hG : Quad G s q) [Nonempty V] (b : Bool) : sd s b (fun _ => 1) = (q + 1) * (q ^ 2 + 1) := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hx : ∃ x, s x = !b := by
    by_cases e : s x₀ = !b
    · exact ⟨x₀, e⟩
    · have : ∑ u, a G x₀ u ≠ 0 := by rw [hG.row]; positivity
      obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero this
      refine ⟨u, ?_⟩; rw [hG.side (of_a hu)]; cases h1 : s x₀ <;> cases b <;> simp_all
  obtain ⟨x, hx⟩ := hx
  rw [← hG.size x, opp_eq, hx, Bool.not_not]

/-- if `h` has sum zero on both sides -/
theorem bal (hG : Quad G s q) (h0 : 0 < q) {h : V → ℤ} (hh : ∀ x, opp s h x = 0) :
    ∑ x, nb G h x ^ 2 ≤ 2 * q * ∑ x, h x ^ 2 ∧
    ∑ x, n2 G q h x ^ 2 ≤ 8 * q ^ 2 * ∑ x, h x ^ 2 := by
  have h3 : ∑ x, h x * nb G (nb G h) x = ∑ x, nb G h x ^ 2 := by
    rw [nb_sym]; exact sum_congr rfl fun x _ => by ring
  have h4 : ∑ x, nb G (nb G h) x ^ 2 = 2 * q * ∑ x, nb G h x ^ 2 := by
    have e : ∑ x, nb G (nb G h) x ^ 2 = ∑ x, nb G h x * nb G (nb G (nb G h)) x := by
      rw [nb_sym]; exact sum_congr rfl fun x _ => by ring
    rw [e, mul_sum]; exact sum_congr rfl fun x _ => by rw [hG.nb3, hh]; ring
  have p : (0 : ℤ) < q := by exact_mod_cast h0
  have h5 : 0 ≤ ∑ x, (2 * q * h x - nb G (nb G h) x) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h6 : ∑ x, (2 * q * h x - nb G (nb G h) x) ^ 2 =
      4 * q ^ 2 * ∑ x, h x ^ 2 - 4 * q * ∑ x, h x * nb G (nb G h) x + ∑ x, nb G (nb G h) x ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [h6, h3, h4] at h5
  have h7 : ∑ x, nb G h x ^ 2 ≤ 2 * q * ∑ x, h x ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℤ) < 2 * q); linarith
  refine ⟨h7, ?_⟩
  have h8 : ∑ x, n2 G q h x ^ 2 = ∑ x, nb G (nb G h) x ^ 2 - 2 * (q + 1) * ∑ x, h x * nb G (nb G h) x
      + (q + 1) ^ 2 * ∑ x, h x ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by rw [n2_eq]; ring
  have h9 : 0 ≤ ∑ x, nb G h x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h10 : 0 ≤ ∑ x, h x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [h8, h3, h4]
  have h11 : ((q : ℤ) + 1) ^ 2 ≤ 4 * q ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h11 h10, mul_le_mul_of_nonneg_left h7 p.le]

theorem mix (hG : Quad G s q) (h0 : 0 < q) (h : V → ℤ) :
    ∑ x, ((q ^ 2 + 1) * nb G h x - opp s h x) ^ 2 ≤ 2 * q * (q ^ 2 + 1) ^ 2 * ∑ x, h x ^ 2 ∧
    ∑ x, ((q ^ 2 + 1) * n2 G q h x - q * sameS s h x) ^ 2 ≤ 8 * q ^ 2 * (q ^ 2 + 1) ^ 2 * ∑ x, h x ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  set N : ℤ := (q + 1) * (q ^ 2 + 1)
  have Np : 0 < N := by positivity
  set g : V → ℤ := fun x => N * h x - sd s (s x) h
  have sg : ∀ b, sd s b g = 0 := fun b => by
    have : sd s b g = N * sd s b h - sd s b h * sd s b (fun _ => 1) := by
      simp only [sd, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun w _ => ?_
      by_cases e : s w = b
      · simp only [g, sd, e]; ring
      · simp [ind, e]
    rw [this, hG.sz]; ring
  have og : ∀ x, opp s g x = 0 := fun x => by rw [opp_eq, sg]
  obtain ⟨b1, b2⟩ := hG.bal h0 og
  have g2 : ∑ x, g x ^ 2 ≤ N ^ 2 * ∑ x, h x ^ 2 := by
    have k : ∀ b, sd s b (fun x => g x ^ 2) = N ^ 2 * sd s b (fun x => h x ^ 2) - N * sd s b h ^ 2 := fun b => by
      have : sd s b (fun x => g x ^ 2) = N ^ 2 * sd s b (fun x => h x ^ 2) - 2 * N * sd s b h * sd s b h
          + sd s b h ^ 2 * sd s b (fun _ => 1) := by
        have e0 : sd s b (fun x => g x ^ 2) = ∑ w, (N ^ 2 * (ind (s w = b) * h w ^ 2)
            - 2 * N * sd s b h * (ind (s w = b) * h w) + sd s b h ^ 2 * (ind (s w = b) * 1)) := by
          rw [sd]; refine sum_congr rfl fun w _ => ?_
          by_cases e : s w = b
          · simp only [g, e]; ring
          · simp [ind, e]
        rw [e0, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]; rfl
      rw [this, hG.sz]; ring
    rw [sum_sd (s := s), sum_sd (s := s) (fun x => h x ^ 2), k, k]
    nlinarith [mul_nonneg Np.le (sq_nonneg (sd s true h)), mul_nonneg Np.le (sq_nonneg (sd s false h))]
  have e1 : ∀ x, nb G g x = (q + 1) * ((q ^ 2 + 1) * nb G h x - opp s h x) := fun x => by
    have : nb G g x = N * nb G h x - (q + 1) * opp s h x := by
      rw [← hG.row x, nb, nb, mul_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      rcases a_zo (G := G) x y with h | h
      · rw [h]; ring
      · have hs := hG.side (of_a (by rw [h]; norm_num : a G x y ≠ 0))
        simp only [g]; rw [opp_eq, hs]; ring
    rw [this]; ring
  have e2 : ∀ x, n2 G q g x = (q + 1) * ((q ^ 2 + 1) * n2 G q h x - q * sameS s h x) := fun x => by
    have : n2 G q g x = N * n2 G q h x - (q * (q + 1)) * sameS s h x := by
      rw [← hG.d2_row x, n2, n2, mul_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      rcases hG.d2_zo x y with h | h
      · rw [h]; ring
      · obtain ⟨-, t, h1, h2⟩ := hG.of_d2 (by rw [h]; norm_num : d2 G q x y ≠ 0)
        simp only [g, sameS]; rw [hG.same h1 h2]; ring
    rw [this]; ring
  simp only [e1, e2, mul_pow, ← mul_sum] at b1 b2
  have p : (0 : ℤ) < (q + 1) ^ 2 := by positivity
  constructor
  · refine le_of_mul_le_mul_left (b1.trans ?_) p
    have := mul_le_mul_of_nonneg_left g2 (by positivity : (0 : ℤ) ≤ 2 * q)
    simp only [N] at this; linarith
  · refine le_of_mul_le_mul_left (b2.trans ?_) p
    have := mul_le_mul_of_nonneg_left g2 (by positivity : (0 : ℤ) ≤ 8 * q ^ 2)
    simp only [N] at this; linarith

/-- the sum over neighbours, tested against `g` -/
theorem mix1 (hG : Quad G s q) (h0 : 0 < q) (g h : V → ℤ) :
    |((q : ℝ) ^ 2 + 1) * ((∑ x, g x * nb G h x : ℤ) : ℝ) - ((∑ x, g x * opp s h x : ℤ) : ℝ)| ≤
      (q ^ 2 + 1) * √(2 * q * ((∑ x, g x ^ 2 : ℤ) : ℝ) * ((∑ x, h x ^ 2 : ℤ) : ℝ)) := by
  have m := (hG.mix h0 h).1
  have cs := sum_mul_sq_le_sq_mul_sq univ g fun x => (q ^ 2 + 1) * nb G h x - opp s h x
  have e : ∑ x, g x * ((q ^ 2 + 1) * nb G h x - opp s h x) = (q ^ 2 + 1) * ∑ x, g x * nb G h x - ∑ x, g x * opp s h x := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e] at cs
  have h1 := cs.trans (mul_le_mul_of_nonneg_left m (sum_nonneg fun x _ => sq_nonneg (g x)))
  have p : (0 : ℝ) ≤ q ^ 2 + 1 := by positivity
  have key : ∀ X : ℝ, ((q : ℝ) ^ 2 + 1) * √X = √((q ^ 2 + 1) ^ 2 * X) := fun X => by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p]
  rw [key]
  refine Real.abs_le_sqrt ?_
  have h2 : (((q ^ 2 + 1) * ∑ x, g x * nb G h x - ∑ x, g x * opp s h x : ℤ) : ℝ) ^ 2 ≤
    (((∑ x, g x ^ 2) * (2 * q * (q ^ 2 + 1) ^ 2 * ∑ x, h x ^ 2) : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at h2 ⊢; linarith

/-- the sum over the vertices at distance two, tested against `g` -/
theorem mix2 (hG : Quad G s q) (h0 : 0 < q) (g h : V → ℤ) :
    |((q : ℝ) ^ 2 + 1) * ((∑ x, g x * n2 G q h x : ℤ) : ℝ) - q * ((∑ x, g x * sameS s h x : ℤ) : ℝ)| ≤
      (q ^ 2 + 1) * √(8 * q ^ 2 * ((∑ x, g x ^ 2 : ℤ) : ℝ) * ((∑ x, h x ^ 2 : ℤ) : ℝ)) := by
  have m := (hG.mix h0 h).2
  have cs := sum_mul_sq_le_sq_mul_sq univ g fun x => (q ^ 2 + 1) * n2 G q h x - q * sameS s h x
  have e : ∑ x, g x * ((q ^ 2 + 1) * n2 G q h x - q * sameS s h x) =
      (q ^ 2 + 1) * ∑ x, g x * n2 G q h x - q * ∑ x, g x * sameS s h x := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e] at cs
  have h1 := cs.trans (mul_le_mul_of_nonneg_left m (sum_nonneg fun x _ => sq_nonneg (g x)))
  have p : (0 : ℝ) ≤ q ^ 2 + 1 := by positivity
  have key : ∀ X : ℝ, ((q : ℝ) ^ 2 + 1) * √X = √((q ^ 2 + 1) ^ 2 * X) := fun X => by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p]
  rw [key]
  refine Real.abs_le_sqrt ?_
  have h2 : (((q ^ 2 + 1) * ∑ x, g x * n2 G q h x - q * ∑ x, g x * sameS s h x : ℤ) : ℝ) ^ 2 ≤
    (((∑ x, g x ^ 2) * (8 * q ^ 2 * (q ^ 2 + 1) ^ 2 * ∑ x, h x ^ 2) : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at h2 ⊢; linarith

end Quad
end Close
