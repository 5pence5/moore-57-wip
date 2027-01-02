import Covers.HalfA

/-! # Diameter three beats the square root: the arithmetic (part 2)

The parameters, and the case in which `-1` is an eigenvalue. -/

namespace Half

/-- The numbers of a distance-regular graph of diameter three that the argument uses:
`k` the degree, `l = a₁`, `s = b₂`, `c = c₂`, `a = a₃`, the class sizes and the number of vertices.
`X` bounds `b₂`, `c₂` and `k² / v`. -/
structure Dat (X k l s c a k₂ k₃ v : ℤ) : Prop where
  hX : 2 ≤ X
  hc : 1 ≤ c
  hcX : c ≤ X
  hs : 1 ≤ s
  hsX : s ≤ X
  hl : 0 ≤ l
  hb : 1 ≤ k - 1 - l
  ha : 0 ≤ a
  hc₃ : 1 ≤ k - a
  e₂ : c * k₂ = k * (k - 1 - l)
  e₃ : (k - a) * k₃ = s * k₂
  ev : v = 1 + k + k₂ + k₃
  hv : k ^ 2 ≤ X * v
  h₂ : 1 ≤ k₂
  h₃ : 1 ≤ k₃
  p₃₃ : a ^ 2 + (k - a) * s - l * a - k ≤ c * (k₃ - 1 - a)
  prim : ¬ (a = 0 ∧ s = 1)

section
variable {X k l s c a k₂ k₃ v : ℤ}

namespace Dat

lemma cv (d : Dat X k l s c a k₂ k₃ v) :
    c * (k - a) * v = c * (k - a) * (1 + k) + (k - a) * k * (k - 1 - l) + s * k * (k - 1 - l) := by
  have := d.e₂; have := d.e₃; rw [d.ev]
  linear_combination (k - a + s) * d.e₂ + c * d.e₃

lemma cv' (d : Dat X k l s c a k₂ k₃ v) {b : ℤ} (hl : l = a - b) (hk : k = a * b) (ha : a ≠ 0) :
    c * v = c + c * (a * b) + a * b * (a + 1) * (b - 1) + s * b * (a + 1) := by
  have h2 := d.e₂; have h3 := d.e₃; have h4 := d.hc₃
  have hb : b - 1 ≠ 0 := by
    intro h; rw [hk, show b = 1 by linarith] at h4; linarith
  have h5 : c * k₃ = s * b * (a + 1) := by
    apply mul_left_cancel₀ (mul_ne_zero ha hb)
    rw [hk] at h3 h2
    rw [hl] at h2
    linear_combination c * h3 + s * h2
  rw [d.ev]
  rw [hl] at h2; rw [hk] at h2 ⊢
  linear_combination h2 + h5

lemma dvd_T (d : Dat X k l s c a k₂ k₃ v) : (k - a) ∣ s * (a ^ 2 - l * a - k) :=
  ⟨c * k₃ - s * (k + a - l), by linear_combination (-c) * d.e₃ - s * d.e₂⟩

lemma bc (d : Dat X k l s c a k₂ k₃ v) : Bd X c 0 1 := by
  unfold Bd; rw [abs_of_nonneg (by linarith [d.hc])]; simpa using d.hcX
lemma bs (d : Dat X k l s c a k₂ k₃ v) : Bd X s 0 1 := by
  unfold Bd; rw [abs_of_nonneg (by linarith [d.hs])]; simpa using d.hsX
lemma kpos (d : Dat X k l s c a k₂ k₃ v) : 2 ≤ k := by linarith [d.hl, d.hb]

lemma big (d : Dat X k l s c a k₂ k₃ v) {y : ℤ} (h : X * y ≤ k) : y * k ≤ v := by
  have h1 := d.hv; have h2 := d.hX; have h3 := d.kpos
  have : X * (y * k) ≤ X * v := by nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

end Dat

/-- the trace equations when all three eigenvalues are whole numbers -/
structure TrA (k l s c a v e₁ e₂ e₃ m₁ m₂ m₃ : ℤ) : Prop where
  s1 : e₁ + e₂ + e₃ = l - c + (a - s)
  s2 : e₁ * e₂ + e₁ * e₃ + e₂ * e₃ = (a - s) * (l - c) - (k - c) - s * c
  s3 : e₁ * e₂ * e₃ = -((a - s) * (k - c)) + s * c
  t0 : m₁ + m₂ + m₃ = v - 1
  t1 : m₁ * e₁ + m₂ * e₂ + m₃ * e₃ = -k
  t2 : m₁ * e₁ ^ 2 + m₂ * e₂ ^ 2 + m₃ * e₃ ^ 2 = k * v - k ^ 2
  n1 : 0 ≤ m₁
  n2 : 0 ≤ m₂
  n3 : 0 ≤ m₃

lemma TrA.rot {k l s c a v e₁ e₂ e₃ m₁ m₂ m₃ : ℤ} (h : TrA k l s c a v e₁ e₂ e₃ m₁ m₂ m₃) :
    TrA k l s c a v e₂ e₃ e₁ m₂ m₃ m₁ :=
  ⟨by linarith [h.s1], by linarith [h.s2], by linarith [h.s3], by linarith [h.t0], by linarith [h.t1],
    by linarith [h.t2], h.n2, h.n3, h.n1⟩

lemma TrA.swap {k l s c a v e₁ e₂ e₃ m₁ m₂ m₃ : ℤ} (h : TrA k l s c a v e₁ e₂ e₃ m₁ m₂ m₃) :
    TrA k l s c a v e₁ e₃ e₂ m₁ m₃ m₂ :=
  ⟨by linarith [h.s1], by linarith [h.s2], by linarith [h.s3], by linarith [h.t0], by linarith [h.t1],
    by linarith [h.t2], h.n1, h.n3, h.n2⟩

/-- the trace equations when one eigenvalue `e` is a whole number and the other two, with sum `S` and
product `P`, are not; those two have the same multiplicity `m` -/
structure TrB (k l s c a v e S P m m' : ℤ) : Prop where
  s1 : e + S = l - c + (a - s)
  s2 : P + e * S = (a - s) * (l - c) - (k - c) - s * c
  s3 : P * e = -((a - s) * (k - c)) + s * c
  t0 : 2 * m + m' = v - 1
  t1 : m * S + m' * e = -k
  t2 : m * (S ^ 2 - 2 * P) + m' * e ^ 2 = k * v - k ^ 2
  n1 : 0 ≤ m
  n2 : 0 ≤ m'
  irr : ∀ y : ℤ, y ^ 2 - S * y + P ≠ 0

/-- `-1` is an eigenvalue and the other two are not whole numbers -/
lemma minus_B (d : Dat X k l s c a k₂ k₃ v) {e S P m m' : ℤ} (h : TrB k l s c a v e S P m m')
    (ha : a = s - 1) : k ≤ Q X := by
  have hX := d.hX
  have hs2 : 2 ≤ s := by
    have := d.hs; have := d.prim
    by_contra hh
    exact this ⟨by omega, by omega⟩
  have he : e = -1 := by
    have h0 : (-1 - e) * ((-1) ^ 2 - S * (-1) + P) = 0 := by
      have := h.s1; have := h.s2; have := h.s3; subst ha
      linear_combination (-1) * h.s1 - h.s2 - h.s3
    have := (mul_eq_zero.mp h0).resolve_right (h.irr (-1))
    linarith
  subst he
  have hS : S = l - c := by have := h.s1; rw [ha] at this; linarith
  have hP : P = -(k + c * (s - 1)) := by have := h.s3; rw [ha] at this; linarith
  by_contra hk
  push Not at hk
  have hv : 2 * k ≤ v := by
    apply d.big
    have h1 : X * 2 ≤ Q X := (show Bd X (X * 2) 10 10 by bd hX).leQ hX (by norm_num) (by norm_num)
    linarith
  have hm : m * (2 + S) = v - 1 - k := by linear_combination h.t0 + h.t1
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := d.kpos
    linarith
  have key : S * k = S ^ 2 + S + 2 * c * (s - 1) := by
    apply mul_left_cancel₀ hm0
    have := h.t2; rw [hP] at this
    linear_combination (-1) * this - h.t1 + k * hm
  have hdvd : S ∣ 2 * c * (s - 1) := ⟨k - S - 1, by linear_combination (-1) * key⟩
  have hc := d.hc
  have hne : 2 * c * (s - 1) ≠ 0 := by
    have : 0 < 2 * c * (s - 1) := by apply mul_pos <;> linarith
    exact this.ne'
  have bc := d.bc; have bs := d.bs
  have bS : Bd X S 10 4 := Bd.of_dvd hdvd hne (by bd hX)
  have bk : Bd X k 20 6 := by
    have h1 : S ^ 2 + S + 2 * c * (s - 1) ≠ 0 := by
      rw [← key]
      have : S ≠ 0 := by rintro rfl; simp at key; omega
      exact mul_ne_zero this (by linarith [d.kpos])
    have : k ∣ S ^ 2 + S + 2 * c * (s - 1) := ⟨S, by linear_combination (-1) * key⟩
    have h2 : k ≤ S + 1 + 2 * c * (s - 1) ∨ k ≤ 0 := by
      obtain ⟨y, hy⟩ := hdvd
      have hS0 : S ≠ 0 := by rintro rfl; simp at hy; omega
      have : k = S + 1 + y := by
        apply mul_left_cancel₀ hS0; linear_combination key + hy
      have hy' : |y| ≤ 2 * c * (s - 1) := by
        have h5 : y ∣ 2 * c * (s - 1) := ⟨S, by rw [hy]; ring⟩
        have := Int.le_of_dvd (by apply mul_pos <;> linarith) ((abs_dvd _ _).mpr h5)
        exact this
      left; linarith [le_abs_self y]
    have h3 : k ≤ S + 1 + 2 * c * (s - 1) := h2.resolve_right (by linarith [d.kpos])
    refine Bd.of_le (by linarith [d.kpos]) h3 (by bd hX)
  exact absurd (bk.leQ hX (by norm_num) (by norm_num)) (by linarith)

set_option maxHeartbeats 1600000 in
lemma minus_A_aux (d : Dat X k l s c a k₂ k₃ v) {h t m₁ m₂ m₃ : ℤ}
    (H : TrA k l s c a v (-1) h (-t) m₁ m₂ m₃) (ha : a = s - 1) (hh : 0 ≤ h) : k ≤ Q X := by
  have hX := d.hX
  have hc := d.hc; have hs := d.hs; have hl := d.hl
  have bc := d.bc; have bs := d.bs
  have hs2 : 2 ≤ s := by
    have := d.prim
    by_contra hh
    exact this ⟨by omega, by omega⟩
  have e1 : h - t = l - c := by have := H.s1; rw [ha] at this; linarith
  have e2 : h * t = k + c * (s - 1) := by have := H.s3; rw [ha] at this; linarith
  have hk := d.kpos
  have hcs : 0 < c * (s - 1) := by apply mul_pos <;> linarith
  have hh0 : 0 < h := by
    rcases hh.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at e2; linarith
  have ht0 : 0 < t := by
    by_contra h1
    nlinarith
  have ht2 : 2 ≤ t := by
    by_contra h1
    have : t = 1 := by omega
    subst this
    have := d.hb
    have : l = k - 1 + c * s := by linarith
    nlinarith
  have hkk : k = h * t - c * (s - 1) := by linarith
  have hll : l = h - t + c := by linarith
  -- the multiplicity of `h`
  have M : m₂ * ((h + 1) * (h + t)) = k * v - k ^ 2 - (1 + t) * k + t * (v - 1) := by
    linear_combination H.t2 + (1 + t) * H.t1 + t * H.t0
  have Mv := d.cv
  by_cases hls : l = s - 2
  · by_cases hc1 : c = 1
    · subst hc1
      have hht : h = t + s - 3 := by linarith
      have hR : (2 * t - (3 - s)) ∣ (s - 1) ^ 3 * (s + 1) ^ 3 * (s ^ 2 - 2 * s + 5) := by
        refine ⟨2 ^ 8 * (m₂ * (h + 1) * (1 * (k - a))) - (-s^7 + 2*s^6*t - s^6 - 4*s^5*t^2 + 8*s^5*t - 5*s^5 + 8*s^4*t^3 - 28*s^4*t^2 + 34*s^4*t - 21*s^4 + 240*s^3*t^4 - 1200*s^3*t^3 + 2152*s^3*t^2 - 1648*s^3*t + 461*s^3 + 544*s^2*t^5 - 3536*s^2*t^4 + 8736*s^2*t^3 - 10216*s^2*t^2 + 5654*s^2*t - 1171*s^2 + 448*s*t^6 - 3584*s*t^5 + 11344*s*t^4 - 18128*s*t^3 + 15388*s*t^2 - 6552*s*t + 1081*s + 128*t^7 - 1216*t^6 + 4704*t^5 - 9584*t^4 + 11096*t^3 - 7292*t^2 + 2502*t - 343), ?_⟩
        have hw : 2 * t - (3 - s) = h + t := by linarith
        rw [ha] at Mv ⊢
        have M2 : (m₂ * (h + 1) * (1 * (k - (s - 1)))) * (h + t) =
          (k + t) * (1 * (k - (s - 1)) * (1 + k) + (k - (s - 1)) * k * (k - 1 - l) + s * k * (k - 1 - l))
            - (k ^ 2 + (1 + t) * k + t) * (1 * (k - (s - 1))) := by
          linear_combination (1 * (k - (s - 1))) * M + (k + t) * Mv
        have M3 := congrArg (fun z => 2 ^ 8 * z) M2
        beta_reduce at M3
        rw [hw, mul_sub]
        have : (h + t) * (2 ^ 8 * (m₂ * (h + 1) * (1 * (k - (s - 1))))) =
          2 ^ 8 * (m₂ * (h + 1) * (1 * (k - (s - 1))) * (h + t)) := by ring
        rw [this, M3, hkk, hll, hht]
        ring
      have h0 : (s - 1) ^ 3 * (s + 1) ^ 3 * (s ^ 2 - 2 * s + 5) ≠ 0 := by
        have a1 : 0 < s - 1 := by linarith
        have a2 : 0 < s + 1 := by linarith
        have a3 : 0 < s ^ 2 - 2 * s + 5 := by nlinarith
        positivity
      have b1 : Bd X (2 * t - (3 - s)) 20 8 := Bd.of_dvd hR h0 (by bd hX)
      have b2 : Bd X t 22 8 := by
        have : Bd X (2 * t - (3 - s) + 3) 22 8 := by bd hX
        exact Bd.of_le ht0.le (by linarith) this
      have b3 : Bd X k 50 16 := by rw [hkk, hht]; bd hX
      exact b3.leQ hX (by norm_num) (by norm_num)
    · have hc2 : 2 ≤ c := by omega
      have M1 : m₁ * (k + 1 + s * (c - 1)) = -(k * v - k ^ 2) - (l - c) * k + (k + c * (s - 1)) * (v - 1) := by
        have : (1 + h) * (t - 1) = k + 1 + s * (c - 1) := by linear_combination e2 - e1 - hls
        rw [← this]
        linear_combination (-1) * H.t2 + (h - t) * H.t1 + h * t * H.t0 + (-k) * e1 + (v - 1) * e2
      have hR : (k + 1 + s * (c - 1)) ∣ c^2*s^2*(c - 1)*(s - 1)*(c*s - s + 1) := by
        refine ⟨-(m₁ * (c * (k - a))) + c*s*(c^2*s^2 - c^2*s - c*k*s + c*k - c*s^2 + c*s + k^2), ?_⟩
        rw [ha] at Mv ⊢
        rw [hls] at Mv M1
        linear_combination (c * (k - (s - 1))) * M1 + (c * (s - 1)) * Mv
      have h0 : c^2*s^2*(c - 1)*(s - 1)*(c*s - s + 1) ≠ 0 := by
        have a1 : 0 < c - 1 := by linarith
        have a2 : 0 < s - 1 := by linarith
        have a3 : 0 < c * s - s + 1 := by nlinarith
        positivity
      have b1 : Bd X (k + 1 + s * (c - 1)) 20 20 := Bd.of_dvd hR h0 (by bd hX)
      have b2 := b1.leQ hX (by norm_num) (by norm_num)
      nlinarith
  · -- `l` is large, so `t` is small
    have hT : (k - a) ∣ s * (s - 1) * (s - 2 - l) := by
      have := (d.dvd_T).add (Dvd.intro_left s rfl : (k - a) ∣ s * (k - a))
      rw [ha] at this ⊢
      convert this using 1; ring
    have hne : s * (s - 1) * (s - 2 - l) ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero (by linarith) (by linarith))
      intro h1; exact hls (by linarith)
    have hle : k - a ≤ s * (s - 1) * (s + l) := by
      have h1 := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hT)
      rw [abs_mul, abs_of_nonneg (show 0 ≤ s * (s - 1) by nlinarith)] at h1
      refine h1.trans ?_
      have : |s - 2 - l| ≤ s + l := by rw [abs_le]; constructor <;> linarith
      have h3 : 0 ≤ s * (s - 1) := by nlinarith
      exact mul_le_mul_of_nonneg_left this h3
    by_contra hkb
    push Not at hkb
    have hX2 : s * (s - 1) ≤ X ^ 2 := by nlinarith [d.hsX]
    have p1 : k ≤ X + X ^ 2 * (X + l) := by
      have : s * (s - 1) * (s + l) ≤ X ^ 2 * (X + l) := by
        apply mul_le_mul hX2 (by linarith [d.hsX]) (by linarith) (by positivity)
      linarith [d.hsX]
    have p2 : X * (X + X ^ 3 + 2 * X ^ 2 * X) ≤ k := by
      have : X * (X + X ^ 3 + 2 * X ^ 2 * X) ≤ Q X :=
        (show Bd X (X * (X + X ^ 3 + 2 * X ^ 2 * X)) 10 10 by bd hX).leQ hX (by norm_num) (by norm_num)
      linarith
    have p3 : 2 * X ^ 2 * X ≤ X ^ 2 * l := by nlinarith
    have p4 : 2 * X ≤ l := by
      have : X ^ 2 * (2 * X) ≤ X ^ 2 * l := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    have p5 : l ≤ 2 * h := by linarith [d.hcX]
    have p6 : h * t ≤ h * (4 * X ^ 2) := by
      have q1 : c * (s - 1) ≤ X * X := by
        apply mul_le_mul d.hcX (by linarith [d.hsX]) (by linarith) (by linarith)
      have q2 : X * X + X + X ^ 2 * X ≤ X ^ 2 * (2 * X) * 1 := by nlinarith [mul_self_nonneg X, mul_nonneg (sq_nonneg X) (show 0 ≤ X - 2 by linarith)]
      have q3 : k + c * (s - 1) ≤ 2 * (X ^ 2 * l) := by nlinarith
      have q4 : 2 * (X ^ 2 * l) ≤ 4 * X ^ 2 * h := by nlinarith [sq_nonneg X]
      linarith
    have bt : Bd X t 4 2 := by
      have := le_of_mul_le_mul_left p6 hh0
      exact Bd.of_le ht0.le this (by bd hX)
    have hR : (h + 1) ∣ c^2*s*(s - 1)*(c*s - c + t)*(c*s - c + t - 1) := by
      refine ⟨m₂ * (h + t) * (c * (k - a)) - (-4*c^3*s^3*t + c^3*s^3 + 9*c^3*s^2*t - 3*c^3*s^2 - 6*c^3*s*t + 3*c^3*s + c^3*t - c^3 + 6*c^2*h*s^2*t^2 - 3*c^2*h*s^2*t - 9*c^2*h*s*t^2 + 6*c^2*h*s*t + 3*c^2*h*t^2 - 3*c^2*h*t + 2*c^2*s^2*t - c^2*s^2 - c^2*s*t^2 - 2*c^2*s*t + 2*c^2*s + c^2*t^2 - c^2 - 4*c*h^2*s*t^3 + 3*c*h^2*s*t^2 + 3*c*h^2*t^3 - 3*c*h^2*t^2 - 2*c*h*s*t^3 - c*h*s*t^2 + 2*c*h*s*t + 2*c*h*t^3 - 2*c*h*t - c*s*t^2 + c*s*t + c*t^2 - c*t + h^3*t^4 - h^3*t^3 + h^2*t^4 - h^2*t^2 + h*t^3 - h*t^2), ?_⟩
      rw [ha] at Mv ⊢
      have M2 : (h + 1) * (m₂ * (h + t) * (c * (k - (s - 1)))) =
          (k + t) * (c * (k - (s - 1)) * (1 + k) + (k - (s - 1)) * k * (k - 1 - l) + s * k * (k - 1 - l))
            - (k ^ 2 + (1 + t) * k + t) * (c * (k - (s - 1))) := by
        linear_combination (c * (k - (s - 1))) * M + (k + t) * Mv
      rw [mul_sub (h + 1) (m₂ * (h + t) * (c * (k - (s - 1)))), M2, hkk, hll]
      ring
    have h0 : c^2*s*(s - 1)*(c*s - c + t)*(c*s - c + t - 1) ≠ 0 := by
      have a2 : 0 < s - 1 := by linarith
      have a0 : c * (s - 1) = c * s - c := by ring
      have a3 : 0 < c * s - c + t := by linarith
      have a4 : 0 < c * s - c + t - 1 := by linarith
      positivity
    have b1 : Bd X (h + 1) 24 8 := Bd.of_dvd hR h0 (by bd hX)
    have b2 : Bd X h 24 8 := Bd.of_le hh0.le (by linarith) b1
    have b3 : Bd X k 40 12 := by rw [hkk]; bd hX
    exact absurd (b3.leQ hX (by norm_num) (by norm_num)) (by linarith)

lemma minus_A (d : Dat X k l s c a k₂ k₃ v) {e₂ e₃ m₁ m₂ m₃ : ℤ}
    (H : TrA k l s c a v (-1) e₂ e₃ m₁ m₂ m₃) (ha : a = s - 1) : k ≤ Q X := by
  rcases le_total 0 e₂ with h | h
  · exact minus_A_aux d (t := -e₃) (by simpa using H) ha h
  · rcases le_total 0 e₃ with h' | h'
    · exact minus_A_aux d (t := -e₂) (by simpa using H.swap) ha h'
    · exfalso
      have := H.s3; rw [ha] at this
      have h1 : 0 ≤ e₂ * e₃ := mul_nonneg_of_nonpos_of_nonpos h h'
      have h2 := d.kpos
      have h3 : 0 ≤ c * (s - 1) := mul_nonneg (by linarith [d.hc]) (by linarith [d.hs])
      linarith

end

end Half
