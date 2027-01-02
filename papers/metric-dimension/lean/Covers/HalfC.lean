import Covers.HalfB

/-! # Diameter three beats the square root: the arithmetic (part 3)

One eigenvalue is a whole number different from `-1`, the other two are not whole. -/

namespace Half

/-- two products that are small compared with the sizes force one small number -/
lemma combin {t r g B : ℤ} (hB : 1 ≤ B) (h1 : |(t + g) * (r - g)| ≤ B * (|r| + |g| + 2 * |t|))
    (h2 : |t * r| ≤ B * (|r| + |g| + 2 * |t|)) : |t| ≤ 20 * B ∨ |r| ≤ 20 * B := by
  rw [abs_mul] at h1 h2
  have t0 := abs_nonneg t; have r0 := abs_nonneg r; have g0 := abs_nonneg g
  by_cases hg : 2 * |t| ≤ |g| ∧ 2 * |r| ≤ |g|
  · have a1 : |g| ≤ 2 * |t + g| := by
      have := abs_sub_abs_le_abs_sub g (-t)
      rw [abs_neg, sub_neg_eq_add, add_comm g t] at this; linarith [hg.1]
    have a2 : |g| ≤ 2 * |r - g| := by
      have := abs_sub_abs_le_abs_sub g r
      rw [abs_sub_comm g r] at this; linarith [hg.2]
    have a3 : |g| * |g| ≤ 4 * (|t + g| * |r - g|) := by
      calc |g| * |g| ≤ (2 * |t + g|) * (2 * |r - g|) := by gcongr
        _ = _ := by ring
    have a4 : B * (|r| + |g| + 2 * |t|) ≤ B * (3 * |g|) := by gcongr; linarith [hg.1, hg.2]
    left
    rcases g0.lt_or_eq with h | h
    · have : |g| * |g| ≤ |g| * (12 * B) := by linarith
      have := le_of_mul_le_mul_left this h
      linarith [hg.1]
    · linarith [hg.1]
  · rcases le_total |t| |r| with h | h
    · left
      have : |g| ≤ 2 * |r| := by
        by_contra hh; push Not at hh; exact hg ⟨by linarith, by linarith⟩
      have a4 : B * (|r| + |g| + 2 * |t|) ≤ B * (5 * |r|) := by gcongr; linarith
      rcases r0.lt_or_eq with h' | h'
      · have : |r| * |t| ≤ |r| * (5 * B) := by linarith
        have := le_of_mul_le_mul_left this h'
        linarith
      · linarith
    · right
      have : |g| ≤ 2 * |t| := by
        by_contra hh; push Not at hh; exact hg ⟨by linarith, by linarith⟩
      have a4 : B * (|r| + |g| + 2 * |t|) ≤ B * (5 * |t|) := by gcongr; linarith
      rcases t0.lt_or_eq with h' | h'
      · have : |t| * |r| ≤ |t| * (5 * B) := by linarith
        have := le_of_mul_le_mul_left this h'
        linarith
      · linarith

section
variable {X k l s c a k₂ k₃ v : ℤ}

/-- the same over the rational numbers, with everything in terms of `c, s, t, x, k` -/
lemma poly_field {c s t x k v D : ℚ} (hc : c ≠ 0) (hx : x ≠ 0) (ht : t ≠ 0) (hD : k - (x - t + s) = D) (hD0 : D ≠ 0)
  {g r : ℚ} (hg : g = s * c * (t - 1) / x) (hr : r = (k - c + g) / t)
  (hv : v = (c * D * (1 + k) + D * k * (k - 1 - (r + c - t)) + s * k * (k - 1 - (r + c - t))) / (c * D)) :
  c * D * t * x ^ 3 * ((t * (v - 1) - k) * (-(t * x * (r - (x - t))) + g * (r + 3 * (x - t) + 2 * t)
      - c * (r + (x - t) + 2 * t) + 2 * s * c) + (k * (t - 1) * (k + t) * (r + (x - t) + 2 * t))) = k * (t - 1) * (
    (-(x^2*(-c*s*t + c*s + t*x^2))) * k ^ 3
    + (x*(c^2*s^2*t^2 - 3*c^2*s^2*t + 2*c^2*s^2 - c^2*s*t*x + 2*c^2*s*x - c*s*t^3*x + 2*c*s*t^2*x^2
      + 3*c*s*t^2*x - 2*c*s*t*x + c*t*x^3 - t^3*x^3 + t^2*x^4 - 2*t^2*x^3 + t*x^4)) * k ^ 2
    + (-(c^3*s^3*t^2 - 2*c^3*s^3*t + c^3*s^3 - 2*c^3*s^2*t*x + 2*c^3*s^2*x + c^3*s*x^2 - 3*c^2*s^2*t^3*x + 3*c^2*s^2*t^2*x^2 + 6*c^2*s^2*t^2*x - c^2*s^2*t*x^2 - 3*c^2*s^2*t*x + c^2*s*t^2*x^2 - c^2*s*t*x^3 - 3*c^2*s*t*x^2 + 2*c*s*t^4*x^2 - 6*c*s*t^3*x^3 - 3*c*s*t^3*x^2 + 3*c*s*t^2*x^4 + 2*c*s*t^2*x^3 + c*s*t^2*x^2 + c*s*t*x^4 - 2*c*t^2*x^4 + c*t*x^5 + 2*t^4*x^4 - 3*t^3*x^5 + t^3*x^4 + t^2*x^6 - t^2*x^5)) * k
    + (-(t*(c^3*s^3*t^2 - 2*c^3*s^3*t + c^3*s^3 - 2*c^3*s^2*t*x + 2*c^3*s^2*x + c^3*s*x^2 - 2*c^2*s^2*t^3*x + 3*c^2*s^2*t^2*x^2 + 3*c^2*s^2*t^2*x - c^2*s^2*t*x^2 - c^2*s^2*t*x - c^2*s*t*x^3 - c^2*s*t*x^2 + c*s*t^4*x^2 - 4*c*s*t^3*x^3 - c*s*t^3*x^2 + 3*c*s*t^2*x^4 + 2*c*s*t^2*x^3 + c*s*t*x^4 - c*t^2*x^4 + c*t*x^5 + t^4*x^4 - 2*t^3*x^5 + t^2*x^6)))) := by
  rw [hv, hr, hg]
  field_simp
  rw [← hD]
  ring

/-- the equation that the degree satisfies when the two multiplicities are equal -/
lemma poly_eq {t x : ℤ} (d : Dat X k l s c a k₂ k₃ v) {g r : ℤ} (hx : x ≠ 0)
    (ht : t ≠ 0) (hg1 : t ≠ 1) (ha : a = x - t + s) (hl : l = r + c - t) (hk : k = t * r + c - g)
    (hg : g * x = s * c * (t - 1))
    (E : (t * (v - 1) - k) * (-(t * x * (r - (x - t))) + g * (r + 3 * (x - t) + 2 * t)
      - c * (r + (x - t) + 2 * t) + 2 * s * c) = -(k * (t - 1) * (k + t) * (r + (x - t) + 2 * t))) :
    (-(x^2*(-c*s*t + c*s + t*x^2))) * k ^ 3
    + (x*(c^2*s^2*t^2 - 3*c^2*s^2*t + 2*c^2*s^2 - c^2*s*t*x + 2*c^2*s*x - c*s*t^3*x + 2*c*s*t^2*x^2
      + 3*c*s*t^2*x - 2*c*s*t*x + c*t*x^3 - t^3*x^3 + t^2*x^4 - 2*t^2*x^3 + t*x^4)) * k ^ 2
    + (-(c^3*s^3*t^2 - 2*c^3*s^3*t + c^3*s^3 - 2*c^3*s^2*t*x + 2*c^3*s^2*x + c^3*s*x^2 - 3*c^2*s^2*t^3*x + 3*c^2*s^2*t^2*x^2 + 6*c^2*s^2*t^2*x - c^2*s^2*t*x^2 - 3*c^2*s^2*t*x + c^2*s*t^2*x^2 - c^2*s*t*x^3 - 3*c^2*s*t*x^2 + 2*c*s*t^4*x^2 - 6*c*s*t^3*x^3 - 3*c*s*t^3*x^2 + 3*c*s*t^2*x^4 + 2*c*s*t^2*x^3 + c*s*t^2*x^2 + c*s*t*x^4 - 2*c*t^2*x^4 + c*t*x^5 + 2*t^4*x^4 - 3*t^3*x^5 + t^3*x^4 + t^2*x^6 - t^2*x^5)) * k
    + (-(t*(c^3*s^3*t^2 - 2*c^3*s^3*t + c^3*s^3 - 2*c^3*s^2*t*x + 2*c^3*s^2*x + c^3*s*x^2 - 2*c^2*s^2*t^3*x + 3*c^2*s^2*t^2*x^2 + 3*c^2*s^2*t^2*x - c^2*s^2*t*x^2 - c^2*s^2*t*x - c^2*s*t*x^3 - c^2*s*t*x^2 + c*s*t^4*x^2 - 4*c*s*t^3*x^3 - c*s*t^3*x^2 + 3*c*s*t^2*x^4 + 2*c*s*t^2*x^3 + c*s*t*x^4 - c*t^2*x^4 + c*t*x^5 + t^4*x^4 - 2*t^3*x^5 + t^2*x^6))) = 0 := by
  have hk := d.kpos
  have hD := d.hc₃
  have hc := d.hc
  have cv := d.cv
  have e1 : (c * (k - a) * t * x ^ 3) * ((t * (v - 1) - k) * (-(t * x * (r - (x - t))) + g * (r + 3 * (x - t) + 2 * t)
      - c * (r + (x - t) + 2 * t) + 2 * s * c) + (k * (t - 1) * (k + t) * (r + (x - t) + 2 * t))) = 0 := by
    rw [E]; ring
  have hxQ : (x:ℚ) ≠ 0 := by exact_mod_cast hx
  have htQ : (t:ℚ) ≠ 0 := by exact_mod_cast ht
  have hcQ : (c:ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hDQ : ((k - a : ℤ):ℚ) ≠ 0 := by exact_mod_cast (by omega : k - a ≠ 0)
  have hkQ : (k:ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have htQ1 : (t:ℚ) - 1 ≠ 0 := by
    intro h; apply hg1; have : (t:ℚ) = 1 := by linarith
    exact_mod_cast this
  have key := poly_field (c := c) (s := s) (t := t) (x := x) (k := k) (v := v) (D := ((k - a : ℤ):ℚ))
    (g := g) (r := r) hcQ hxQ htQ (by rw [ha]; push_cast; ring) hDQ
    (by rw [eq_div_iff hxQ]; exact_mod_cast hg)
    (by rw [eq_div_iff htQ]; have : r * t = k - c + g := by linarith
        exact_mod_cast this)
    (by rw [eq_div_iff (mul_ne_zero hcQ hDQ)]; rw [hl] at cv
        have : v * (c * (k - a)) = c * (k - a) * (1 + k) + (k - a) * k * (k - 1 - (r + c - t))
          + s * k * (k - 1 - (r + c - t)) := by linarith
        exact_mod_cast this)
  have e2 : (k:ℚ) * (t - 1) * _ = 0 := key.symm.trans (by exact_mod_cast e1)
  have e3 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hkQ htQ1)
  exact_mod_cast e3

set_option maxHeartbeats 4000000 in
lemma coefB {X c s t x : ℤ} (hX : 2 ≤ X) (bc : Bd X c 0 1) (bs : Bd X s 0 1) (bt : Bd X t 6 1) (bx : Bd X x 6 1) :
    Bd X (x*(c^2*s^2*t^2 - 3*c^2*s^2*t + 2*c^2*s^2 - c^2*s*t*x + 2*c^2*s*x - c*s*t^3*x + 2*c*s*t^2*x^2
      + 3*c*s*t^2*x - 2*c*s*t*x + c*t*x^3 - t^3*x^3 + t^2*x^4 - 2*t^2*x^3 + t*x^4)) 58 25 := by
  bd hX

set_option maxHeartbeats 4000000 in
lemma coefC {X c s t x : ℤ} (hX : 2 ≤ X) (bc : Bd X c 0 1) (bs : Bd X s 0 1) (bt : Bd X t 6 1) (bx : Bd X x 6 1) :
    Bd X (-(c^3*s^3*t^2 - 2*c^3*s^3*t + c^3*s^3 - 2*c^3*s^2*t*x + 2*c^3*s^2*x + c^3*s*x^2 - 3*c^2*s^2*t^3*x + 3*c^2*s^2*t^2*x^2 + 6*c^2*s^2*t^2*x - c^2*s^2*t*x^2 - 3*c^2*s^2*t*x + c^2*s*t^2*x^2 - c^2*s*t*x^3 - 3*c^2*s*t*x^2 + 2*c*s*t^4*x^2 - 6*c*s*t^3*x^3 - 3*c*s*t^3*x^2 + 3*c*s*t^2*x^4 + 2*c*s*t^2*x^3 + c*s*t^2*x^2 + c*s*t*x^4 - 2*c*t^2*x^4 + c*t*x^5 + 2*t^4*x^4 - 3*t^3*x^5 + t^3*x^4 + t^2*x^6 - t^2*x^5)) 58 25 := by
  bd hX

set_option maxHeartbeats 4000000 in
lemma coefD {X c s t x : ℤ} (hX : 2 ≤ X) (bc : Bd X c 0 1) (bs : Bd X s 0 1) (bt : Bd X t 6 1) (bx : Bd X x 6 1) :
    Bd X (-(t*(c^3*s^3*t^2 - 2*c^3*s^3*t + c^3*s^3 - 2*c^3*s^2*t*x + 2*c^3*s^2*x + c^3*s*x^2 - 2*c^2*s^2*t^3*x + 3*c^2*s^2*t^2*x^2 + 3*c^2*s^2*t^2*x - c^2*s^2*t*x^2 - c^2*s^2*t*x - c^2*s*t*x^3 - c^2*s*t*x^2 + c*s*t^4*x^2 - 4*c*s*t^3*x^3 - c*s*t^3*x^2 + 3*c*s*t^2*x^4 + 2*c*s*t^2*x^3 + c*s*t*x^4 - c*t^2*x^4 + c*t*x^5 + t^4*x^4 - 2*t^3*x^5 + t^2*x^6))) 116 50 := by
  bd hX

set_option maxHeartbeats 4000000 in
/-- when `r` is large, `t + y` is at most a constant times `X` -/
lemma x_small (d : Dat X k l s c a k₂ k₃ v) {t r y g M R : ℤ} (hpos : 0 < t)
    (hgx : g * (t + y) = s * c * (t - 1))
    (hM : M = -(t * ((t + y) * (r - y))) + g * (r + 3 * y + 2 * t) - c * (r + y + 2 * t) + 2 * s * c)
    (hMb : |M| ≤ 12 * X * R) (hW : |r + y + 2 * t| ≤ R) (hR1 : 2 ≤ R) (hr0 : 0 ≤ |r|) (hy' : 0 ≤ |y|)
    (hR : R = |r| + |y| + 2 * |t|) (hRr : R ≤ 4 * |r - y|) (hRX : 2 * X ≤ R) : |t + y| ≤ 57 * X := by
  have ht0' := abs_nonneg t
  have hX := d.hX
  have hc := d.hc; have hs := d.hs; have hcX := d.hcX; have hsX := d.hsX
  have u0 := abs_nonneg (t + y)
  have h1 : (t + y) * (t * ((t + y) * (r - y))) = (t + y) * (-M) + (g * (t + y)) * (r + 3 * y + 2 * t)
      + (t + y) * (-(c * (r + y + 2 * t))) + (t + y) * (2 * s * c) := by
    rw [hM]; ring
  have h2 : t * (|t + y| ^ 2 * |r - y|) ≤ |t + y| * (12 * X * R) + (X ^ 2 * t) * (3 * R)
      + |t + y| * (X * R) + |t + y| * (2 * X ^ 2) := by
    have e1 : t * (|t + y| ^ 2 * |r - y|) = |(t + y) * (t * ((t + y) * (r - y)))| := by
      rw [abs_mul, abs_mul t, abs_mul (t + y) (r - y), abs_of_pos hpos]; ring
    rw [e1, h1]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [abs_mul, abs_neg]; gcongr
    · rw [hgx, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))]
      have a2 : |r + 3 * y + 2 * t| ≤ 3 * R := by
        refine (abs_add_le _ _).trans ?_
        have h3 := abs_add_le r (3 * y)
        rw [abs_mul] at h3
        rw [abs_mul]; norm_num at h3 ⊢; linarith
      have a3 : s * c * (t - 1) ≤ X ^ 2 * t := by
        have : s * c ≤ X ^ 2 := by nlinarith
        have : s * c * (t - 1) ≤ X ^ 2 * (t - 1) := by gcongr; linarith
        nlinarith [sq_nonneg X]
      gcongr
    · rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ c by linarith)]; gcongr
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * s * c by nlinarith)]
      have : 2 * s * c ≤ 2 * X ^ 2 := by nlinarith
      gcongr
  have h3 : |t + y| * (2 * X ^ 2) ≤ |t + y| * (X * R) := by
    have : 2 * X ^ 2 ≤ X * R := by nlinarith
    gcongr
  have h4 : |t + y| * (X * R) ≤ t * (|t + y| * (X * R)) := le_mul_of_one_le_left (by positivity) (by linarith)
  have h5 : t * (|t + y| ^ 2 * R) ≤ t * ((56 * X * |t + y| + 12 * X ^ 2) * R) := by
    have : t * (|t + y| ^ 2 * R) ≤ t * (|t + y| ^ 2 * (4 * |r - y|)) := by gcongr
    nlinarith
  have h6 := le_of_mul_le_mul_right (le_of_mul_le_mul_left h5 hpos) (by linarith : 0 < R)
  by_contra hh
  push Not at hh
  nlinarith

/-- the degree is `a (a - l)` -/
lemma whole_B_zero (d : Dat X k l s c a k₂ k₃ v) {e S P m m' : ℤ} (h : TrB k l s c a v e S P m m')
    (hT : a ^ 2 - l * a - k = 0) : k ≤ Q X := by
  have hX := d.hX
  have hc := d.hc; have hs := d.hs; have hl := d.hl; have hcX := d.hcX; have hsX := d.hsX
  have hk := d.kpos
  have he : e = a := by
    have h0 : (a - e) * (a ^ 2 - S * a + P) = 0 := by
      linear_combination (-a ^ 2) * h.s1 + a * h.s2 - h.s3 + s * hT
    have := (mul_eq_zero.mp h0).resolve_right (h.irr a)
    linarith
  subst he
  have ha : 0 < e := by
    rcases d.ha.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hT; linarith
  obtain ⟨b, rfl⟩ : ∃ b, l = e - b := ⟨e - l, by ring⟩
  have hkb : k = e * b := by linarith
  have hb : 0 < b := by nlinarith
  have hS : S = -b + e - c - s := by linarith [h.s1]
  have hP : P = -(e * b) + b * s + c := by
    apply mul_right_cancel₀ ha.ne'
    rw [h.s3, hkb]; ring
  have hmS : m * S < 0 := by nlinarith [h.t1, mul_nonneg h.n2 ha.le]
  have hm : 0 < m := by
    rcases h.n1.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hmS; simp at hmS
  have hS0 : S < 0 := by nlinarith
  have key : m * (2 * b * s + 2 * c + (e - b) * S - S ^ 2) = k * (k - (e - b) - 1) := by
    have t2 := h.t2
    rw [hP] at t2
    have t1 := h.t1; have t0 := h.t0
    have : m' * e ^ 2 = e * (-k - m * S) := by rw [← t1]; ring
    subst hkb
    linear_combination (-1) * t2 + (e - b) * t1 + (e * b) * t0
  by_contra hkk
  push Not at hkk
  have hp : 16 * X ^ 4 ≤ Q X := (show Bd X (16 * X ^ 4) 10 10 by bd hX).leQ hX (by norm_num) (by norm_num)
  have hp2 : X * 2 ≤ Q X := (show Bd X (X * 2) 10 10 by bd hX).leQ hX (by norm_num) (by norm_num)
  have hp4 : 2 * X ^ 2 ≤ X ^ 4 := (by
    have h1 : (2:ℤ) ≤ X ^ 2 := by nlinarith
    have h2 : 2 * X ^ 2 ≤ X ^ 2 * X ^ 2 := by gcongr
    linarith [show X ^ 4 = X ^ 2 * X ^ 2 by ring])
  by_cases hb8 : 8 * X ^ 2 ≤ b
  · have hlS : 0 ≤ (e - b) * S + S ^ 2 + 8 * X ^ 2 + 0 := by
      have a1 : -(2 * X) ≤ S := by linarith
      have a2 : e - b ≤ 2 * X := by linarith
      nlinarith
    have a1 : b ≤ 2 * b * s + 2 * c + (e - b) * S - S ^ 2 := by
      have a1 : -(2 * X) ≤ S := by linarith
      have a2 : e - b ≤ 2 * X := by linarith
      have a3 : S ^ 2 ≤ 4 * X ^ 2 := by nlinarith
      have a4 : -(4 * X ^ 2) ≤ (e - b) * S := by nlinarith
      have a5 : 2 * b ≤ 2 * b * s := by nlinarith
      linarith
    have hv : 2 * k ≤ v := by
      apply d.big
      linarith
    have a2 : m * (2 * e - S) = e * (v - 1) + k := by linear_combination e * h.t0 - h.t1
    have a3 : 2 * X ≤ e := by nlinarith
    have a4 : v - 1 ≤ 3 * m := by
      have : e * (v - 1) ≤ e * (3 * m) := by nlinarith
      exact le_of_mul_le_mul_left this ha
    have a5 : (v - 1) * b ≤ 3 * k ^ 2 := by
      have b1 : m * b ≤ k * (k - (e - b) - 1) := by rw [← key]; gcongr
      have b2 : k * (k - (e - b) - 1) ≤ k ^ 2 := by nlinarith
      nlinarith
    have a6 := d.hv
    nlinarith
  · push Not at hb8
    have h1 : e ≤ 8 * X ^ 2 + 2 * X := by linarith
    have b1 : Bd X b 8 2 := Bd.of_le hb.le hb8.le (by bd hX)
    have b2 : Bd X e 8 2 := Bd.of_le ha.le h1 (by bd hX)
    have b3 : Bd X k 20 20 := by rw [hkb]; bd hX
    exact absurd (b3.leQ hX (by norm_num) (by norm_num)) (by linarith)

set_option maxHeartbeats 6000000 in
lemma whole_B (d : Dat X k l s c a k₂ k₃ v) {e S P m m' : ℤ} (h : TrB k l s c a v e S P m m')
    (hg1 : a ≠ s - 1) : k ≤ Q X := by
  have hX := d.hX
  have hc := d.hc; have hs := d.hs; have hl := d.hl; have hcX := d.hcX; have hsX := d.hsX
  have bc := d.bc; have bs := d.bs
  have hk := d.kpos
  by_cases hT : a ^ 2 - l * a - k = 0
  · exact whole_B_zero d h hT
  have he1 : e ≠ -1 := by
    rintro rfl
    have : (k - 1 - l) * (a - s + 1) = 0 := by
      linear_combination h.s1 + h.s2 + h.s3
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith [d.hb]
    · exact hg1 (by linarith)
  obtain ⟨t, rfl⟩ : ∃ t, e = -t := ⟨-e, by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, a = y + s := ⟨a - s, by ring⟩
  obtain ⟨r, rfl⟩ : ∃ r, l = r + c - t := ⟨l - c + t, by ring⟩
  obtain ⟨g, rfl⟩ : ∃ g, k = t * r + c - g := ⟨t * r + c - k, by ring⟩
  have hS : S = r + y := by linarith [h.s1]
  have hP : P = y * (r - t) - (t * r - g) - s * c + t * (r + y) := by
    have := h.s2; rw [hS] at this; linarith
  have ht1 : t ≠ 1 := by rintro rfl; exact he1 rfl
  have hgx : g * (t + y) = s * c * (t - 1) := by
    have := h.s3; rw [hP] at this; linear_combination (-1) * this
  subst hS
  have hx : t + y ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hgx
    have : s * c * (t - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by intro h; exact ht1 (by linarith))
    exact this hgx.symm
  have hgb : |g| ≤ X ^ 2 * (|t| + 1) := by
    have h1 : |g| * 1 ≤ |g| * |t + y| := by gcongr; exact Int.one_le_abs hx
    rw [← abs_mul, hgx, abs_mul, abs_of_nonneg (show 0 ≤ s * c by nlinarith)] at h1
    have h2 : |t - 1| ≤ |t| + 1 := by simpa using abs_sub t 1
    have h3 : s * c ≤ X ^ 2 := by nlinarith
    calc |g| ≤ s * c * |t - 1| := by linarith
      _ ≤ X ^ 2 * (|t| + 1) := by gcongr
  have bg : ∀ {i n : ℕ}, Bd X t i n → Bd X g (i + 2) (n + 2) := by
    intro i n hn
    have h1 : Bd X (X ^ 2 * (|t| + 1)) (i + 1) (2 + n) := by
      have := (((Bd.self hX).pow 2).mul hX (hn.abs.add hX Bd.one))
      exact this.mono hX (by simp) (by simp)
    exact (Bd.of_abs' hgb h1).mono hX (by omega) (by omega)
  by_contra hkk
  push Not at hkk
  have fin : ∀ {i j m n : ℕ}, i + j ≤ 50 → m + n ≤ 20 → Bd X t i n → Bd X r j m → False := by
    intro i j m n hij hmn b1 b2
    have b3 := bg b1
    have b4 := ((b1.mul hX b2).add hX bc).sub hX b3
    have b5 := b4.leQ hX (by omega) (by omega)
    linarith
  have tr1 := h.t1
  -- the sign of the trace
  have sgn : t < 0 → y < -r := by
    intro ht
    by_contra hh
    have h1 : 0 ≤ m * (r + y) := mul_nonneg h.n1 (by linarith)
    have h2 : 0 ≤ m' * (-t) := mul_nonneg h.n2 (by linarith)
    linarith
  have hy0 : -s ≤ y := by linarith [d.ha]
  rcases eq_or_ne t 0 with ht0 | ht0
  · subst ht0
    exact fin (i := 0) (n := 0) (j := 0) (m := 0) (by norm_num) (by norm_num) (by simp [Bd]) (by
      have hr : 0 * r + c - g ≤ 2 * X ^ 2 := by
        have := neg_abs_le g
        rw [abs_zero] at hgb
        nlinarith
      have := (show Bd X (2 * X ^ 2) 10 10 by bd hX).leQ hX (by norm_num) (by norm_num)
      linarith)
  have ht1' : 1 ≤ |t| := Int.one_le_abs ht0
  set K := t * r + c - g with hKdef
  have hbigX : X * 4 ≤ K ∧ 8 * X ^ 2 ≤ K := by
    exact ⟨((show Bd X (X * 4) 10 10 by bd hX).leQ hX (by norm_num) (by norm_num)).trans hkk.le,
      ((show Bd X (8 * X ^ 2) 10 10 by bd hX).leQ hX (by norm_num) (by norm_num)).trans hkk.le⟩
  have hv : 4 * K ≤ v := d.big hbigX.1
  have htk : |t| ≤ 2 * K := by
    by_contra hh
    push Not at hh
    have h1 : |t| * |r| ≤ |t| * (2 * X ^ 2 + 1) := by
      have : t * r = K - c + g := by rw [hKdef]; ring
      rw [← abs_mul, this]
      have h2 : |K - c + g| ≤ K + |g| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by nlinarith)]; linarith
      nlinarith
    have h2 := le_of_mul_le_mul_left h1 (by linarith)
    have h3 : |t| ≤ |r| + X + K := by
      have h4 := d.hb; have := neg_abs_le r; have := le_abs_self r
      rw [abs_le]; constructor <;> linarith
    nlinarith
  -- the main identity
  have M1 : m * (r + y + 2 * t) = t * (v - 1) - K := by linear_combination t * h.t0 + h.t1
  have hPK : t * P = y * (K - c) - s * c := by linear_combination (-1) * h.s3
  have M2 : m * (-(t * ((t + y) * (r - y))) + g * (r + 3 * y + 2 * t) - c * (r + y + 2 * t) + 2 * s * c)
      = -(K * (t - 1) * (K + t)) := by
    have e1 : -(t * ((t + y) * (r - y))) + g * (r + 3 * y + 2 * t) - c * (r + y + 2 * t) + 2 * s * c
        = t * ((r + y) ^ 2 - 2 * P - 2 * t ^ 2) - (r + y + 2 * t) * (K - t ^ 2) := by
      linear_combination 2 * hPK + (r + 3 * y + 2 * t - 4 * y) * hKdef + 2 * y * hKdef
    rw [e1]
    linear_combination t * h.t2 - t ^ 3 * h.t0 - (K - t ^ 2) * M1
  set M := -(t * ((t + y) * (r - y))) + g * (r + 3 * y + 2 * t) - c * (r + y + 2 * t) + 2 * s * c with hM
  set R := |r| + |y| + 2 * |t| with hR
  have hr0 := abs_nonneg r; have hy' := abs_nonneg y
  have hR1 : 2 ≤ R := by linarith
  have hW : |r + y + 2 * t| ≤ R := by
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le r y
    rw [abs_mul]; norm_num; linarith
  have hmp : |t| * v ≤ 2 * (m * |r + y + 2 * t|) := by
    rw [← abs_of_nonneg h.n1, ← abs_mul, M1]
    have h1 : |t * (v - 1)| - |K| ≤ |t * (v - 1) - K| := abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ v - 1 by linarith), abs_of_nonneg (show 0 ≤ K by linarith)] at h1
    nlinarith
  have hm0 : 0 < m := by
    rcases h.n1.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hmp; simp at hmp; nlinarith
  have hMb : |M| ≤ 12 * X * R := by
    have h1 : m * |M| ≤ m * (12 * X * |r + y + 2 * t|) := by
      have e1 : m * |M| = K * |t - 1| * |K + t| := by
        have : |m * M| = m * |M| := by rw [abs_mul, abs_of_nonneg h.n1]
        rw [← this, M2, abs_neg, abs_mul, abs_mul,
          abs_of_nonneg (show 0 ≤ K by linarith)]
      have h2 : |t - 1| ≤ 2 * |t| := by
        have : |t - 1| ≤ |t| + 1 := by simpa using abs_sub t 1
        linarith
      have h3 : |K + t| ≤ 3 * K := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (show 0 ≤ K by linarith)]; linarith
      have h4 : K * |t - 1| * |K + t| ≤ K * (2 * |t|) * (3 * K) := by
        have : 0 ≤ K := by linarith
        gcongr
      have h5 : K * (2 * |t|) * (3 * K) ≤ 6 * |t| * (X * v) := by
        have := d.hv
        nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg t)]
      have h6 : 6 * X * (|t| * v) ≤ 6 * X * (2 * (m * |r + y + 2 * t|)) := by gcongr
      rw [e1]; linarith
    refine (le_of_mul_le_mul_left h1 hm0).trans ?_
    gcongr
  have hgb2 : |g| ≤ 2 * X ^ 2 * |t| := by nlinarith [sq_nonneg X]
  have hxz : |(t + y) * (r - y)| ≤ 16 * X ^ 2 * R := by
    have h1 : t * ((t + y) * (r - y)) = -M + g * (r + 3 * y + 2 * t) - c * (r + y + 2 * t) + 2 * s * c := by
      rw [hM]; ring
    have h2 : |t| * |(t + y) * (r - y)| ≤ |t| * (16 * X ^ 2 * R) := by
      rw [← abs_mul, h1]
      have a1 : |-M + g * (r + 3 * y + 2 * t) - c * (r + y + 2 * t) + 2 * s * c| ≤
          |M| + |g| * |r + 3 * y + 2 * t| + c * |r + y + 2 * t| + 2 * s * c := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (show 0 ≤ 2 * s * c by nlinarith)]
        refine add_le_add ((abs_sub _ _).trans ?_) le_rfl
        rw [abs_mul c, abs_of_nonneg (show 0 ≤ c by linarith)]
        refine add_le_add ((abs_add_le _ _).trans ?_) le_rfl
        rw [abs_neg, abs_mul]
      have a2 : |r + 3 * y + 2 * t| ≤ 3 * R := by
        refine (abs_add_le _ _).trans ?_
        have h3 := abs_add_le r (3 * y)
        rw [abs_mul] at h3
        rw [abs_mul]; norm_num at h3 ⊢; linarith
      have a3 : |g| * |r + 3 * y + 2 * t| ≤ 2 * X ^ 2 * |t| * (3 * R) := by gcongr
      have a4 : c * |r + y + 2 * t| ≤ X * R := by gcongr
      have a5 : 2 * s * c ≤ X ^ 2 * R := by nlinarith
      have a6 : X ≤ X ^ 2 := by nlinarith
      have a7 : 13 * X * R ≤ 7 * (X ^ 2 * R) := by
        have : 13 * X ≤ 7 * X ^ 2 := by nlinarith
        nlinarith
      have a8 : X ^ 2 * R ≤ |t| * (X ^ 2 * R) := le_mul_of_one_le_left (by positivity) ht1'
      have a9 : 0 ≤ |t| * (X ^ 2 * R) := by positivity
      nlinarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  have hB : (1:ℤ) ≤ 128 * X ^ 3 := by have : (1:ℤ) ≤ X ^ 3 := one_le_pow₀ (by linarith)
                                      linarith
  have hRk : K ≤ 64 * X ^ 3 * R := by
    have h1 : K - (y + s) ≤ |s * ((y + s) ^ 2 - (r + c - t) * (y + s) - K)| :=
      Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by linarith) hT)) ((dvd_abs _ _).mpr d.dvd_T)
    have h2 : (y + s) ^ 2 - (r + c - t) * (y + s) - K =
      -((t + y) * (r - y)) + g + s * (t + 2 * y - r) + s ^ 2 - c * (y + s) - c := by rw [hKdef]; ring
    have h3 : |s * ((y + s) ^ 2 - (r + c - t) * (y + s) - K)| ≤ X * (16 * X ^ 2 * R + X ^ 2 * R + X * (2 * R) + X ^ 2
        + X * (R + X) + X) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ s by linarith), h2]
      have b1 : |-((t + y) * (r - y)) + g + s * (t + 2 * y - r) + s ^ 2 - c * (y + s) - c| ≤
          |(t + y) * (r - y)| + |g| + s * |t + 2 * y - r| + s ^ 2 + c * |y + s| + c := by
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)) ?_)
        · rw [abs_neg]
        · exact le_rfl
        · rw [abs_mul, abs_of_nonneg (show 0 ≤ s by linarith)]
        · rw [abs_of_nonneg (sq_nonneg s)]
        · rw [abs_mul, abs_of_nonneg (show 0 ≤ c by linarith)]
        · rw [abs_of_nonneg (show 0 ≤ c by linarith)]
      have b2 : |t + 2 * y - r| ≤ 2 * R := by
        refine (abs_sub _ _).trans ?_
        have := abs_add_le t (2 * y)
        rw [abs_mul] at this; norm_num at this; linarith
      have b3 : |y + s| ≤ R + X := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (show 0 ≤ s by linarith)]; linarith
      have b4 : |g| ≤ X ^ 2 * R := by nlinarith [sq_nonneg X]
      refine mul_le_mul hsX (b1.trans ?_) (abs_nonneg _) (by linarith)
      gcongr
    have h4 : y + s ≤ R + X := by linarith [le_abs_self y]
    have h5 : X ≤ X ^ 2 := by nlinarith
    have h6 : X * X = X ^ 2 := by ring
    have h7 : X ^ 2 ≤ X ^ 2 * R := by nlinarith [sq_nonneg X]
    have h8 : X * R ≤ X ^ 2 * R := by gcongr
    have h9 : 16 * X ^ 2 * R + X ^ 2 * R + X * (2 * R) + X ^ 2 + X * (R + X) + X ≤ 32 * X ^ 2 * R := by
      nlinarith
    have h10 : X * (16 * X ^ 2 * R + X ^ 2 * R + X * (2 * R) + X ^ 2 + X * (R + X) + X) ≤ X * (32 * X ^ 2 * R) := by
      gcongr
    have h11 : R + X ≤ 32 * X ^ 3 * R := by
      have e1 : X ^ 2 * R ≤ X ^ 3 * R := by
        have : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
        gcongr
      have e2 : 1 * R ≤ X ^ 2 * R := by gcongr; nlinarith
      linarith
    linarith [show X * (32 * X ^ 2 * R) = 32 * X ^ 3 * R by ring]
  have hX23 : X ^ 2 * R ≤ X ^ 3 * R := by
    have : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    gcongr
  have hcomb := combin (t := t) (r := r) (g := y) hB (hxz.trans (by nlinarith)) (by
      have : t * r = K - c + g := by rw [hKdef]; ring
      rw [this]
      have h2 : |K - c + g| ≤ K + |g| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by nlinarith)]; linarith
      have h3 : |g| ≤ X ^ 2 * R := by nlinarith [sq_nonneg X]
      nlinarith)
  have conv : ∀ u : ℤ, |u| ≤ 20 * (128 * X ^ 3) → Bd X u 12 3 := by
    intro u hu
    unfold Bd
    have : (0:ℤ) ≤ X ^ 3 := by positivity
    linarith
  have hdx : (t + y) ∣ s * c * (y + 1) := ⟨s * c - g, by linear_combination hgx⟩
  have hne : s * c * (y + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by intro h; exact hg1 (by linarith))
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · have h1 := sgn hneg
    rcases hcomb with h2 | h2
    · have bt := conv t h2
      have b1 : Bd X r 15 3 := by
        have l1 : -(c + -t) ≤ r := by linarith
        refine Bd.of_abs' (b := c + |t| + s) ?_ (by bd hX)
        have := neg_abs_le t
        rw [abs_le]; constructor <;> linarith
      exact fin (by norm_num) (by norm_num) bt b1
    · have br := conv r h2
      have by1 : Bd X y 15 3 := by
        refine Bd.of_abs' (b := |r| + s) ?_ (by bd hX)
        have := neg_abs_le r
        have := abs_nonneg r
        rw [abs_le]; constructor <;> linarith
      have bx : Bd X (t + y) 18 5 := Bd.of_dvd hdx hne (by bd hX)
      have bt : Bd X t 20 5 := by
        have : Bd X (t + y - y) 20 5 := by bd hX
        simpa using this
      exact fin (by norm_num) (by norm_num) bt br
  · have ht2 : 2 ≤ t := by omega
    rcases hcomb with h2 | h2
    · have bt := conv t h2
      have bx : Bd X (t + y) 15 5 := by
        refine Bd.of_dvd (b := s * c * (t - 1)) ⟨g, by linarith⟩ ?_ (by bd hX)
        exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
      have bg' := bg bt
      have byy : Bd X y 17 5 := by
        have : Bd X (t + y - t) 17 5 := by bd hX
        simpa using this
      -- `r` is much larger than `t` and `y`
      have htr : t * r = K - c + g := by rw [hKdef]; ring
      have b6 : 8 * t * |y| + 8 * t * t + c + |g| ≤ K :=
        ((show Bd X (8 * t * |y| + 8 * t * t + c + |g|) 50 20 by bd hX).leQ hX (by norm_num) (by norm_num)).trans hkk.le
      have hgg := neg_abs_le g
      have r1 : 8 * |y| ≤ r := by
        have : t * (8 * |y|) ≤ t * r := by nlinarith
        exact le_of_mul_le_mul_left this hpos
      have r2 : 8 * t ≤ r := by
        have : t * (8 * t) ≤ t * r := by nlinarith
        exact le_of_mul_le_mul_left this hpos
      have hRr : R ≤ 4 * |r - y| := by
        have q1 := le_abs_self (r - y)
        have q2 := le_abs_self y
        rw [hR, abs_of_pos (by linarith : 0 < r), abs_of_pos hpos]; linarith
      have hRX : 2 * X ≤ R := by
        have q1 : 2 * X ≤ r ∨ r < 2 * X := le_or_gt _ _
        rcases q1 with q1 | q1
        · rw [hR]; linarith [le_abs_self r]
        · exfalso
          have q2 : t * r ≤ t * (2 * X) := by gcongr
          have q3 : t * (2 * X) + c + |g| < K :=
            ((show Bd X (t * (2 * X) + c + |g|) 50 20 by bd hX).leQ hX (by norm_num) (by norm_num)).trans_lt hkk
          linarith
      -- so `t + y` is at most a constant times `X`
      have hx57 := x_small d hpos hgx hM hMb hW hR1 hr0 hy' hR hRr hRX
      have hay : 0 ≤ t + y - t + s := by linarith
      replace bx : Bd X (t + y) 6 1 := by unfold Bd; rw [pow_one]; linarith
      replace bt : Bd X t 6 1 := by
        unfold Bd; rw [pow_one, abs_of_pos hpos]
        linarith [le_abs_self (t + y)]
      clear byy bg' b6 hx57 r1 r2 hRr hRX
      have E := poly_eq d (t := t) (x := t + y) (g := g) (r := r) hx ht0 ht1 (by ring) rfl hKdef hgx
        (by
          have M3 := M2
          rw [hM] at M3
          linear_combination (-(-(t * ((t + y) * (r - y))) + g * (r + 3 * y + 2 * t)
            - c * (r + y + 2 * t) + 2 * s * c)) * M1 + (r + y + 2 * t) * M3)
      generalize t + y = x at *
      have hN : (1:ℤ) ≤ 2 ^ 58 * X ^ 25 := by
        have : (1:ℤ) ≤ X ^ 25 := one_le_pow₀ (by linarith)
        linarith
      have := cubic_root hN (coefB hX bc bs bt bx) (coefC hX bc bs bt bx)
        ((coefD hX bc bs bt bx).trans (le_of_eq (by ring))) (by linarith) (by
        by_contra hh
        push Not at hh
        exact lead (c := c) (s := s) (t := t) (x := x) hc ht2 hx hay (by
          have := hh.1
          have h3 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
          have := (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left h3
          linarith) ((mul_eq_zero.mp hh.2).resolve_left hx)) E
      unfold Q at hkk
      linarith
    · have br := conv r h2
      have bt : Bd X t 15 3 := Bd.of_le (b := |r| + c) hpos.le (by linarith [le_abs_self r]) (by bd hX)
      exact fin (by norm_num) (by norm_num) bt br

end

end Half
