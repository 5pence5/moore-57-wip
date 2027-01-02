import Mathlib
/-!
# Odd levels from 7 up

`Q c s` is the polynomial whose roots are `y = λ² - (k-1) - (l-1)` at level `2s+1`,
with `c = (k-1)(l-1)`.
-/
open Polynomial
namespace TwoSided

noncomputable def Q (c : ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X - 1
  | (i+2) => X * Q c (i+1) - C c * Q c i

lemma Q_monic_deg (c : ℤ) : ∀ s, (Q c s).Monic ∧ (Q c s).natDegree = s ∧
    (Q c (s+1)).Monic ∧ (Q c (s+1)).natDegree = s+1
  | 0 => by
    refine ⟨monic_one, by simp [Q], ?_, ?_⟩
    · simpa [Q] using monic_X_sub_C (1:ℤ)
    · simpa [Q] using natDegree_X_sub_C (1:ℤ)
  | (s+1) => by
    obtain ⟨h1, h2, h3, h4⟩ := Q_monic_deg c s
    have hX : (X * Q c (s+1)).Monic := monic_X.mul h3
    have hXd : (X * Q c (s+1)).natDegree = s+2 := by
      rw [monic_X.natDegree_mul h3, h4, natDegree_X]; ring
    have hnl : (C c * Q c s).natDegree < (X * Q c (s+1)).natDegree := by
      rw [hXd]; exact lt_of_le_of_lt (natDegree_C_mul_le c _) (by omega)
    have hlt : (C c * Q c s).degree < (X * Q c (s+1)).degree := degree_lt_degree hnl
    refine ⟨h3, h4, ?_, ?_⟩
    · show (X * Q c (s+1) - C c * Q c s).Monic
      exact hX.sub_of_left hlt
    · show (X * Q c (s+1) - C c * Q c s).natDegree = s+2
      rw [natDegree_sub_eq_left_of_natDegree_lt hnl, hXd]

lemma Q_monic (c : ℤ) (s) : (Q c s).Monic := (Q_monic_deg c s).1
lemma Q_deg (c : ℤ) (s) : (Q c s).natDegree = s := (Q_monic_deg c s).2.1

/-- The value at `c+1` is `c^s`. -/
lemma Q_eval (c : ℤ) : ∀ s, (Q c s).eval (c+1) = c^s ∧ (Q c (s+1)).eval (c+1) = c^(s+1)
  | 0 => by simp [Q]
  | (s+1) => by
    obtain ⟨h1, h2⟩ := Q_eval c s
    refine ⟨h2, ?_⟩
    show (X * Q c (s+1) - C c * Q c s).eval (c+1) = _
    simp only [eval_sub, eval_mul, eval_X, eval_C, h1, h2]; ring

/-- Modulo a prime dividing `c`. -/
lemma Q_mod (c : ℤ) (p : ℕ) (hp : (p:ℤ) ∣ c) : ∀ s,
    (Q c (s+1)).map (Int.castRingHom (ZMod p)) = X^s * (X - 1)
  | 0 => by simp [Q]
  | (s+1) => by
    have h := Q_mod c p hp s
    have hc : ((c:ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).2 hp
    show (X * Q c (s+1) - C c * Q c s).map _ = _
    have hc2 : (Int.castRingHom (ZMod p)) c = 0 := by simpa using hc
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, h, Polynomial.map_C, hc2,
      Polynomial.map_X, C_0]
    ring

/-- Real-rootedness. -/
lemma im_pos (c : ℤ) (hc : 0 < c) (z : ℂ) (hz : 0 < z.im) : ∀ s,
    0 < (aeval z (Q c (s+1)) * (starRingEnd ℂ) (aeval z (Q c s))).im
  | 0 => by simp [Q, hz]
  | (s+1) => by
    have h := im_pos c hc z hz s
    have hne : aeval z (Q c (s+1)) ≠ 0 := by intro h0; simp [h0] at h
    have e : aeval z (Q c (s+2)) = z * aeval z (Q c (s+1)) - c * aeval z (Q c s) := by
      show aeval z (X * Q c (s+1) - C c * Q c s) = _
      simp
    have hn : 0 < Complex.normSq (aeval z (Q c (s+1))) := Complex.normSq_pos.2 hne
    have hc' : (0:ℝ) < c := by exact_mod_cast hc
    rw [show s+1+1 = s+2 from rfl, e]
    set u := aeval z (Q c (s+1)); set v := aeval z (Q c s)
    have : ((z * u - c * v) * (starRingEnd ℂ) u).im
        = z.im * Complex.normSq u + c * (u * (starRingEnd ℂ) v).im := by
      simp [Complex.normSq_apply]; ring
    rw [this]; positivity

lemma root_real (c : ℤ) (hc : 0 < c) (z : ℂ) (s) (h : aeval z (Q c s) = 0) : z.im = 0 := by
  rcases s with _ | s
  · simp [Q] at h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · have h2 := im_pos c hc ((starRingEnd ℂ) z) (by simpa using h1) s
    have h3 : aeval ((starRingEnd ℂ) z) (Q c (s+1)) = 0 := by
      have := Polynomial.hom_eval₂ (Q c (s+1)) (algebraMap ℤ ℂ) (starRingEnd ℂ) z
      rw [aeval_def] at h ⊢
      rw [h, map_zero] at this
      rw [this]; exact congrArg (fun f => eval₂ f _ _) (RingHom.ext_int _ _)
    simp [h3] at h2
  · have h2 := im_pos c hc z h1 s
    simp [h] at h2

/-- No root at or above `2√c`. -/
lemma upper (c : ℤ) (r y : ℝ) (hr : 1 < r) (hrc : r^2 = c) (hy : 2*r ≤ y) : ∀ s,
    0 < aeval y (Q c s) ∧ r * aeval y (Q c s) ≤ aeval y (Q c (s+1)) + (r - (y-1)) * 0 ^ s
  | 0 => by simp [Q]
  | (s+1) => by
    obtain ⟨h1, h2⟩ := upper c r y hr hrc hy s
    have e : aeval y (Q c (s+2)) = y * aeval y (Q c (s+1)) - r^2 * aeval y (Q c s) := by
      show aeval y (X * Q c (s+1) - C c * Q c s) = _
      simp [hrc]
    have h3 : r * aeval y (Q c s) ≤ aeval y (Q c (s+1)) := by
      rcases s with _ | s
      · simp [Q]; linarith
      · simpa using h2
    have h4 : 0 < aeval y (Q c (s+1)) := lt_of_lt_of_le (by positivity) h3
    refine ⟨h4, ?_⟩
    rw [show s+1+1 = s+2 from rfl, e]
    have := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ r)
    have h5 := mul_le_mul_of_nonneg_right hy h4.le
    simp; nlinarith

/-- No root at or below `-2√c`. -/
lemma lower (c : ℤ) (r y : ℝ) (hr : 1 < r) (hrc : r^2 = c) (hy : 2*r ≤ y) : ∀ s,
    0 < (-1)^s * aeval (-y) (Q c s) ∧
      r * ((-1)^s * aeval (-y) (Q c s)) ≤ (-1)^(s+1) * aeval (-y) (Q c (s+1))
  | 0 => by simp [Q]; linarith
  | (s+1) => by
    obtain ⟨h1, h3⟩ := lower c r y hr hrc hy s
    have e : aeval (-y) (Q c (s+2)) = -y * aeval (-y) (Q c (s+1)) - r^2 * aeval (-y) (Q c s) := by
      show aeval (-y) (X * Q c (s+1) - C c * Q c s) = _
      simp [hrc]
    have h4 : 0 < (-1)^(s+1) * aeval (-y) (Q c (s+1)) := lt_of_lt_of_le (by positivity) h3
    refine ⟨h4, ?_⟩
    have e2 : (-1:ℝ)^(s+2) * aeval (-y) (Q c (s+2))
        = y * ((-1)^(s+1) * aeval (-y) (Q c (s+1))) - r^2 * ((-1)^s * aeval (-y) (Q c s)) := by
      rw [e]; ring
    rw [show s+1+1 = s+2 from rfl, e2]
    have := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ r)
    have h5 := mul_le_mul_of_nonneg_right hy h4.le
    nlinarith

lemma root_bound (c : ℤ) (r y : ℝ) (hr : 1 < r) (hrc : r^2 = c) (s) (h : aeval y (Q c s) = 0) :
    (r-1)^2 < c + 1 - y ∧ c + 1 - y < (r+1)^2 := by
  have h1 : y < 2*r := by
    by_contra h'; have := (upper c r y hr hrc (not_lt.1 h') s).1; simp [h] at this
  have h2 : -y < 2*r := by
    by_contra h'; have := (lower c r (-y) hr hrc (not_lt.1 h') s).1; simp [h] at this
  constructor <;> nlinarith

/-- The value at `c+1` of a factor of degree 1 or 2. -/
lemma window (c : ℤ) (r : ℝ) (hr : 1 < r) (hrc : r^2 = c) (s) (g : ℤ[X]) (hg : g.Monic)
    (hd : g.natDegree = 1 ∨ g.natDegree = 2) (hdv : g ∣ Q c s) :
    (r-1)^(2*g.natDegree) < ((g.eval (c+1) : ℤ) : ℝ) ∧
      ((g.eval (c+1) : ℤ) : ℝ) < (r+1)^(2*g.natDegree) := by
  have hc : 0 < c := by have : (0:ℝ) < c := by rw [← hrc]; positivity
                        exact_mod_cast this
  obtain ⟨k, hk⟩ := hdv
  have hroot : ∀ y : ℝ, aeval y g = 0 → aeval y (Q c s) = 0 := fun y hy => by
    rw [hk, map_mul, hy, zero_mul]
  rcases hd with hd | hd
  · rw [hd]
    have hge : g = X + C (g.coeff 0) := hg.eq_X_add_C hd
    have h0 : aeval (-(g.coeff 0 : ℝ)) g = 0 := by
      rw [hge]; simp
    have h1 := root_bound c r _ hr hrc s (hroot _ h0)
    have e : ((g.eval (c+1) : ℤ) : ℝ) = c + 1 - -(g.coeff 0 : ℝ) := by
      conv_lhs => rw [hge]
      simp
    rw [e]; simpa using h1
  · rw [hd]
    have hge : g = X^2 + C (g.coeff 1) * X + C (g.coeff 0) := by
      conv_lhs => rw [g.as_sum_range_C_mul_X_pow, hd]
      have : g.coeff 2 = 1 := by rw [← hd]; exact hg
      simp [Finset.sum_range_succ, this]; ring
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ g (by
      intro h; rw [degree_eq_natDegree hg.ne_zero, hd] at h; exact absurd h (by norm_num))
    have hzr := root_real c hc z s (by rw [hk, map_mul, hz, zero_mul])
    set x := z.re
    have hzx : z = (x:ℂ) := by apply Complex.ext <;> simp [x, hzr]
    set u : ℝ := ((g.coeff 1 : ℤ) : ℝ) with hu; set v : ℝ := ((g.coeff 0 : ℤ) : ℝ) with hv
    have hx : x^2 + u*x + v = 0 := by
      have : ((x^2 + u*x + v : ℝ) : ℂ) = 0 := by
        rw [hge, hzx] at hz; simp at hz; push_cast; simpa [u, v] using hz
      exact_mod_cast this
    have ev : ∀ y : ℝ, aeval y g = y^2 + u*y + v := fun y => by
      conv_lhs => rw [hge]
      simp [u, v]
    have h1 := root_bound c r x hr hrc s (hroot _ (by rw [ev]; exact hx))
    have h2 := root_bound c r (-u-x) hr hrc s (hroot _ (by rw [ev]; linear_combination hx))
    have e : ((g.eval (c+1) : ℤ) : ℝ) = (c+1-x) * (c+1-(-u-x)) := by
      conv_lhs => rw [hge]
      rw [hu, hv] at hx; simp; linear_combination hx
    rw [e]
    have p1 : 0 < (r-1)^2 := by have : 0 < r-1 := by linarith
                                positivity
    constructor
    · calc (r-1)^(2*2) = (r-1)^2 * (r-1)^2 := by ring
        _ < _ := mul_lt_mul'' h1.1 h2.1 p1.le p1.le
    · calc _ < (r+1)^2 * (r+1)^2 := mul_lt_mul'' h1.2 h2.2 (by linarith) (by linarith)
        _ = _ := by ring
end TwoSided
