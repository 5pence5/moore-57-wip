import Covers.HalfB

/-! # Diameter three beats the square root: the arithmetic (part 4)

All eigenvalues are whole numbers and `a₃` is one of them, so that the degree is `a₃ (a₃ - a₁)`. -/

namespace Half

lemma fneg {c d : ℤ} (hd : 1 ≤ d) (h1 : 2 * d ≤ c) (h2 : 2 * c ≤ 2 * d ^ 2 - d - 2) :
    (2*d+1)*c^3 - (2*d^3+3*d^2)*c^2 + (3*d^4+d^3)*c - d^5 < 0 := by
  have hd3 : 3 ≤ d := by nlinarith
  rcases hd3.eq_or_lt with h3 | hd4
  · subst h3
    have : c = 6 := by omega
    subst this; norm_num
  have hd4 : 4 ≤ d := hd4
  have hU : 0 ≤ c - 2 * d := by linarith
  have hV : 0 ≤ 2 * d ^ 2 - d - 2 - 2 * c := by linarith
  have p1 : 0 < 3 * d^2 - 6 * d - 8 := by nlinarith
  have p2 : 0 < 8*d^5 - 26*d^4 - 11*d^3 + 30*d^2 + 28*d + 8 := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 4 := ⟨d - 4, by ring⟩
    have he : 0 ≤ e := by linarith
    have : 8*(e+4)^5 - 26*(e+4)^4 - 11*(e+4)^3 + 30*(e+4)^2 + 28*(e+4) + 8 =
      8*e^5 + 134*e^4 + 853*e^3 + 2522*e^2 + 3324*e + 1432 := by ring
    rw [this]; positivity
  have p3 : 0 < 2 * d^2 - 5 * d - 2 := by nlinarith
  have hc : 0 < c := by linarith
  have p4 : 0 < 4*c*d + 2*c + 2*d^2 - d - 2 := by nlinarith
  have hd0 : 0 < d := by linarith
  have key : (2 * d^2 - 5 * d - 2) * (-(8 * ((2*d+1)*c^3 - (2*d^3+3*d^2)*c^2 + (3*d^4+d^3)*c - d^5))) =
    (2 * d ^ 2 - d - 2 - 2 * c) * (8*d^3*(3 * d^2 - 6 * d - 8))
      + 2 * (c - 2 * d) * (8*d^5 - 26*d^4 - 11*d^3 + 30*d^2 + 28*d + 8)
      + (c - 2 * d) * (2 * d ^ 2 - d - 2 - 2 * c) * (2*(2*d^2 - 5*d - 2)*(4*c*d + 2*c + 2*d^2 - d - 2)) := by ring
  have pos : 0 < (2 * d^2 - 5 * d - 2) * (-(8 * ((2*d+1)*c^3 - (2*d^3+3*d^2)*c^2 + (3*d^4+d^3)*c - d^5))) := by
    rw [key]
    have a3 : 0 ≤ (c - 2 * d) * (2 * d ^ 2 - d - 2 - 2 * c) * (2*(2*d^2 - 5*d - 2)*(4*c*d + 2*c + 2*d^2 - d - 2)) := by
      have := mul_pos (mul_pos two_pos p3) p4
      exact mul_nonneg (mul_nonneg hU hV) this.le
    have a1' : 0 < 8*d^3*(3 * d^2 - 6 * d - 8) := by positivity
    have a1 := mul_nonneg hV a1'.le
    have a2 : 0 ≤ 2 * (c - 2 * d) * (8*d^5 - 26*d^4 - 11*d^3 + 30*d^2 + 28*d + 8) := by positivity
    rcases hU.lt_or_eq with h | h
    · have : 0 < 2 * (c - 2 * d) * (8*d^5 - 26*d^4 - 11*d^3 + 30*d^2 + 28*d + 8) := by positivity
      linarith
    · have : 0 < 2 * d ^ 2 - d - 2 - 2 * c := by nlinarith
      have := mul_pos this a1'
      linarith
  have := (mul_pos_iff_of_pos_left p3).mp pos
  linarith
lemma fpos {c d : ℤ} (hd : 1 ≤ d) (h1 : 2 * d ≤ c) (h2 : 2 * d ^ 2 - d - 1 ≤ 2 * c) (h3 : c ≤ d ^ 2 - 1) :
    0 < (2*d+1)*c^3 - (2*d^3+3*d^2)*c^2 + (3*d^4+d^3)*c - d^5 := by
  have hd2 : 2 ≤ d := by nlinarith
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * c - (2 * d ^ 2 - d - 1) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by linarith
  have key : 8 * ((2*d+1)*c^3 - (2*d^3+3*d^2)*c^2 + (3*d^4+d^3)*c - d^5) =
    W^3*(2*d + 1) + W^2*(8*d^3 - 6*d^2 - 9*d - 3) + W*(8*d^5 - 16*d^4 - 6*d^3 + 15*d^2 + 12*d + 3)
      + (10*d^4 - 3*d^3 - 9*d^2 - 5*d - 1) := by rw [hW]; ring
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by ring⟩
  have he : 0 ≤ e := by linarith
  have q1 : 8*(e+2)^3 - 6*(e+2)^2 - 9*(e+2) - 3 = 8*e^3 + 42*e^2 + 63*e + 19 := by ring
  have q2 : 8*(e+2)^5 - 16*(e+2)^4 - 6*(e+2)^3 + 15*(e+2)^2 + 12*(e+2) + 3 = 8*e^5 + 64*e^4 + 186*e^3 + 235*e^2 + 128*e + 39 := by ring
  have q3 : 10*(e+2)^4 - 3*(e+2)^3 - 9*(e+2)^2 - 5*(e+2) - 1 = 10*e^4 + 77*e^3 + 213*e^2 + 243*e + 89 := by ring
  rw [q1, q2, q3] at key
  have : 0 < W^3*(2*(e+2) + 1) + W^2*(8*e^3 + 42*e^2 + 63*e + 19) + W*(8*e^5 + 64*e^4 + 186*e^3 + 235*e^2 + 128*e + 39) + (10*e^4 + 77*e^3 + 213*e^2 + 243*e + 89) := by positivity
  linarith

set_option maxHeartbeats 1600000 in
/-- the two remainders do not vanish together -/
lemma remainders {c s p : ℤ} (hp : 1 ≤ p) (hpc : p < c) (hc2 : c ≤ 2 * p) (hps : p ≤ s)
    (hex : ¬ (s = 2 ∧ c = 4 ∧ p = 2)) :
    -p^4*s*(-c + p)^2*(c + s)^2*(-c*s + c + p*s)^2*(-c^2 + c*p - c*s + c + p*s)*(c^3*s - c^3
      - 2*c^2*p*s + c^2*s^2 - 2*c^2*s + c*p^2*s - 2*c*p*s^2 + c*p*s + p^2*s^2) ≠ 0 ∨
    -p^3*(-c + p)^3*(c*s + p^2)*(c*s - c + p^2)^2*(c^2 - 2*c*p - c + p^2)*(c^3*s - c^3 + c^2*p^2
      - 2*c^2*p*s + c^2*p - c^2*s - 2*c*p^3 + c*p^2*s - c*p^2 + p^4) ≠ 0 := by
  by_contra hh
  push Not at hh
  obtain ⟨h1, h2⟩ := hh
  obtain ⟨d, rfl⟩ : ∃ d, p = c - d := ⟨c - p, by ring⟩
  have hd : 1 ≤ d := by linarith
  have hs : 1 ≤ s := by linarith
  have hc : 2 ≤ c := by linarith
  have z1 : c = s * d ∨ (s*d)^2 + c*s*d*(d-1) - c^2*(c+s) = 0 := by
    simp only [mul_eq_zero, neg_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h1
    rcases h1 with (((((h | h) | h) | h) | h) | h) | h
    · omega
    · omega
    · omega
    · omega
    · left; linarith
    · exfalso
      have : 0 ≤ c * (d - 1) := mul_nonneg (by linarith) (by linarith)
      have : 0 < s * d := by positivity
      linarith
    · right; linarith
  have z2 : c = d ^ 2 ∨ (c*s + (c-d)^2)*(d^2-c) - c^2*d = 0 := by
    simp only [mul_eq_zero, neg_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h2
    have p1 : 0 < c * s := by positivity
    have p2 : 0 < (c - d) ^ 2 := by have : 0 < c - d := by linarith
                                    positivity
    rcases h2 with ((((h | h) | h) | h) | h) | h
    · omega
    · omega
    · linarith
    · exfalso
      have : 0 ≤ c * (s - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    · left; linarith
    · right; linarith
  rcases z1 with a1 | a1 <;> rcases z2 with a2 | a2
  · have hsd : s = d := by
      have : d * s = d * d := by linarith
      exact mul_left_cancel₀ (by omega) this
    subst hsd
    have : s ≤ 2 := by nlinarith
    interval_cases s
    · omega
    · exact hex ⟨rfl, by omega, by omega⟩
  · have h3 : d ≤ 2 := by
      by_contra h4
      push Not at h4
      have h5 : d * (s - 1) ≤ s := by linarith
      have : s ≤ 1 := by nlinarith
      have : s = 1 := by omega
      subst this
      omega
    interval_cases d
    · have e1 : c = s := by linarith
      subst e1
      have : 0 < (c * c + (c - 1) ^ 2) * (c - 1) := by
        have : 0 < c - 1 := by linarith
        positivity
      nlinarith
    · have : s ≤ 2 := by linarith
      interval_cases s
      · omega
      · exact hex ⟨rfl, by omega, by omega⟩
  · subst a2
    have h3 : d ^ 2 * (s ^ 2 - s * d - d ^ 4) = 0 := by linear_combination a1
    have h4 : s ^ 2 - s * d - d ^ 4 = 0 := (mul_eq_zero.mp h3).resolve_left (by positivity)
    obtain ⟨u, rfl⟩ : ∃ u, s = d ^ 2 + u := ⟨s - d ^ 2, by ring⟩
    have h5 : u * (2 * d ^ 2 + u - d) = d ^ 3 := by linear_combination h4
    have h6 : 0 < 2 * d ^ 2 + u - d := by nlinarith
    have hu : 0 < u := by
      by_contra h7
      have : u * (2 * d ^ 2 + u - d) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h6.le
      have : 0 < d ^ 3 := by positivity
      linarith
    rcases le_or_gt (2 * u) d with h7 | h7
    · nlinarith [mul_le_mul_of_nonneg_right h7 h6.le, sq_nonneg d]
    · have h8 : d + 1 ≤ 2 * u := h7
      nlinarith [mul_le_mul_of_nonneg_right h8 h6.le, sq_nonneg d]
  · have hj : c ≤ d ^ 2 - 1 := by
      by_contra h3
      have h4 : d ^ 2 - c ≤ 0 := by linarith
      have h5 : (c*s + (c-d)^2)*(d^2-c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h4
      have h6 : 0 < c ^ 2 * d := by positivity
      linarith
    have h3 : d ^ 3 * (c * d + c - d ^ 2) * ((2*d+1)*c^3 - (2*d^3+3*d^2)*c^2 + (3*d^4+d^3)*c - d^5) = 0 := by
      have b : (d^2-c)*c*s = c^2*d - (d^2-c)*(c-d)^2 := by linear_combination a2
      have e := congrArg (fun z => ((d^2-c)*c)^2 * z) a1
      beta_reduce at e
      have e1 : ((d^2-c)*c)^2 * ((s*d)^2 + c*s*d*(d-1) - c^2*(c+s)) =
        d^2*((d^2-c)*c*s)^2 + c*d*(d-1)*(d^2-c)*c*((d^2-c)*c*s) - (d^2-c)^2*c^5 - (d^2-c)*c^3*((d^2-c)*c*s) := by ring
      rw [e1, b, mul_zero] at e
      linear_combination e
    have h4 : 0 < c * d + c - d ^ 2 := by nlinarith
    have h5 := (mul_eq_zero.mp h3).resolve_left (by positivity)
    rcases le_or_gt (2 * c) (2 * d ^ 2 - d - 2) with h6 | h6
    · exact absurd h5 (fneg hd (by linarith) h6).ne
    · exact absurd h5 (fpos hd (by linarith) (by linarith) hj).ne'

section
variable {X k l s c a k₂ k₃ v : ℤ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- the divisor coming from the multiplicity of `a` -/
lemma div_one {b p m v : ℤ} (hrel : p * b = p + (c - p) * (a + 1 - s - p))
    (cv : c * v = c + c * (a * b) + a * b * (a + 1) * (b - 1) + s * b * (a + 1))
    (hm : m * ((s + p) * (a + b + c - p)) = a * b * v - (a * b) ^ 2 + (a - b - c - s) * (a * b)
      + (-(b * (a - s) - c)) * (v - 1)) :
    (c * a - (c * s - c - p * s)) ∣ p^3*(-c + p)*(s*(c + s)*(-c*s + c + p*s)*(-c^2 + c*p - c*s + c + p*s)*(c^3*s - c^3 - 2*c^2*p*s + c^2*s^2 - 2*c^2*s + c*p^2*s - 2*c*p*s^2 + c*p*s + p^2*s^2)) := by
  have hD : p * (a + b + c - p) = c * a - (c * s - c - p * s) := by linear_combination hrel
  have hN : p ^ 3 * (c * (m * ((s + p) * (a + b + c - p)))) = a^5*c^3*s - 3*a^5*c^2*p*s + 3*a^5*c*p^2*s - a^5*p^3*s - 3*a^4*c^3*p*s - 3*a^4*c^3*s^2 + 4*a^4*c^3*s + 9*a^4*c^2*p^2*s + 9*a^4*c^2*p*s^2 - 10*a^4*c^2*p*s - 9*a^4*c*p^3*s - 9*a^4*c*p^2*s^2 + 8*a^4*c*p^2*s + 3*a^4*p^4*s + 3*a^4*p^3*s^2 - 2*a^4*p^3*s + 3*a^3*c^3*p^2*s + 6*a^3*c^3*p*s^2 - 8*a^3*c^3*p*s + 3*a^3*c^3*s^3 - 9*a^3*c^3*s^2 + 6*a^3*c^3*s - 9*a^3*c^2*p^3*s - 18*a^3*c^2*p^2*s^2 + 21*a^3*c^2*p^2*s - 9*a^3*c^2*p*s^3 + 24*a^3*c^2*p*s^2 - 12*a^3*c^2*p*s + 9*a^3*c*p^4*s + 18*a^3*c*p^3*s^2 - 18*a^3*c*p^3*s + 9*a^3*c*p^2*s^3 - 21*a^3*c*p^2*s^2 + 7*a^3*c*p^2*s - 3*a^3*p^5*s - 6*a^3*p^4*s^2 + 5*a^3*p^4*s - 3*a^3*p^3*s^3 + 6*a^3*p^3*s^2 - a^3*p^3*s - a^2*c^3*p^3*s - 3*a^2*c^3*p^2*s^2 + 4*a^2*c^3*p^2*s - 3*a^2*c^3*p*s^3 + 10*a^2*c^3*p*s^2 - 7*a^2*c^3*p*s - a^2*c^3*s^4 + 6*a^2*c^3*s^3 - 9*a^2*c^3*s^2 + 4*a^2*c^3*s + 3*a^2*c^2*p^4*s + 9*a^2*c^2*p^3*s^2 - 12*a^2*c^2*p^3*s + 9*a^2*c^2*p^2*s^3 - 30*a^2*c^2*p^2*s^2 + 17*a^2*c^2*p^2*s + 3*a^2*c^2*p*s^4 - 18*a^2*c^2*p*s^3 + 22*a^2*c^2*p*s^2 - 6*a^2*c^2*p*s - 3*a^2*c*p^5*s - 9*a^2*c*p^4*s^2 + 12*a^2*c*p^4*s - 9*a^2*c*p^3*s^3 + 30*a^2*c*p^3*s^2 - 12*a^2*c*p^3*s - 3*a^2*c*p^2*s^4 + 18*a^2*c*p^2*s^3 - 16*a^2*c*p^2*s^2 + 2*a^2*c*p^2*s + a^2*p^6*s + 3*a^2*p^5*s^2 - 4*a^2*p^5*s + 3*a^2*p^4*s^3 - 10*a^2*p^4*s^2 + 2*a^2*p^4*s + a^2*p^3*s^4 - 6*a^2*p^3*s^3 + 3*a^2*p^3*s^2 - a*c^3*p^2*s^2 + a*c^3*p^2*s - 2*a*c^3*p*s^3 + 4*a*c^3*p*s^2 - 2*a*c^3*p*s - a*c^3*s^4 + 3*a*c^3*s^3 - 3*a*c^3*s^2 + a*c^3*s + a*c^2*p^4*s + 6*a*c^2*p^3*s^2 - 5*a*c^2*p^3*s + 9*a*c^2*p^2*s^3 - 16*a*c^2*p^2*s^2 + 6*a*c^2*p^2*s + 4*a*c^2*p*s^4 - 11*a*c^2*p*s^3 + 8*a*c^2*p*s^2 - a*c^2*p*s - 2*a*c*p^5*s - 9*a*c*p^4*s^2 + 5*a*c*p^4*s - 12*a*c*p^3*s^3 + 16*a*c*p^3*s^2 - 3*a*c*p^3*s - 5*a*c*p^2*s^4 + 11*a*c*p^2*s^3 - 4*a*c*p^2*s^2 + a*p^6*s + 4*a*p^5*s^2 - a*p^5*s + 5*a*p^4*s^3 - 4*a*p^4*s^2 + 2*a*p^3*s^4 - 3*a*p^3*s^3 + c^2*p^3*s^2 - c^2*p^3*s + 2*c^2*p^2*s^3 - 3*c^2*p^2*s^2 + c^2*p^2*s + c^2*p*s^4 - 2*c^2*p*s^3 + c^2*p*s^2 - 2*c*p^4*s^2 + c*p^4*s - 4*c*p^3*s^3 + 3*c*p^3*s^2 - 2*c*p^2*s^4 + 2*c*p^2*s^3 + p^5*s^2 + 2*p^4*s^3 + p^3*s^4 := by
    rw [hm]
    have : c * (a * b * v - (a * b) ^ 2 + (a - b - c - s) * (a * b) + (-(b * (a - s) - c)) * (v - 1)) =
        (a * b - (b * (a - s) - c)) * (c * v)
        + c * (- (a * b) ^ 2 + (a - b - c - s) * (a * b) + (b * (a - s) - c)) := by ring
    rw [this, cv]
    linear_combination (a^4*c^2*s - 2*a^4*c*p*s + a^4*p^2*s + a^3*b*c*p*s - a^3*b*p^2*s - 2*a^3*c^2*p*s - 2*a^3*c^2*s^2 + 3*a^3*c^2*s + 4*a^3*c*p^2*s + 4*a^3*c*p*s^2 - 5*a^3*c*p*s - 2*a^3*p^3*s - 2*a^3*p^2*s^2 + 2*a^3*p^2*s + a^2*b^2*p^2*s - a^2*b*c*p^2*s - a^2*b*c*p*s^2 + 2*a^2*b*c*p*s + a^2*b*p^3*s + a^2*b*p^2*s^2 - 2*a^2*b*p^2*s + a^2*c^2*p^2*s + 2*a^2*c^2*p*s^2 - 3*a^2*c^2*p*s + a^2*c^2*s^3 - 4*a^2*c^2*s^2 + 3*a^2*c^2*s - 2*a^2*c*p^3*s - 4*a^2*c*p^2*s^2 + 6*a^2*c*p^2*s - 2*a^2*c*p*s^3 + 8*a^2*c*p*s^2 - 4*a^2*c*p*s + a^2*p^4*s + 2*a^2*p^3*s^2 - 3*a^2*p^3*s + a^2*p^2*s^3 - 4*a^2*p^2*s^2 + a^2*p^2*s + a*b^2*p^2*s - a*b*c*p*s^2 + a*b*c*p*s + a*b*p^3*s + 2*a*b*p^2*s^2 - a*b*p^2*s + a*c^2*p*s^2 - a*c^2*p*s + a*c^2*s^3 - 2*a*c^2*s^2 + a*c^2*s - a*c*p^3*s - 4*a*c*p^2*s^2 + 3*a*c*p^2*s - 3*a*c*p*s^3 + 5*a*c*p*s^2 - a*c*p*s + a*p^4*s + 3*a*p^3*s^2 - a*p^3*s + 2*a*p^2*s^3 - 2*a*p^2*s^2 + b*p^2*s^2 - c*p^2*s^2 + c*p^2*s - c*p*s^3 + c*p*s^2 + p^3*s^2 + p^2*s^3) * hrel
  refine ⟨c ^ 6 * (p ^ 2 * (m * (s + p))) - (a^4*c^7*s - 3*a^4*c^6*p*s + 3*a^4*c^5*p^2*s - a^4*c^4*p^3*s - 3*a^3*c^7*p*s - 2*a^3*c^7*s^2 + 3*a^3*c^7*s + 9*a^3*c^6*p^2*s + 5*a^3*c^6*p*s^2 - 7*a^3*c^6*p*s - 9*a^3*c^5*p^3*s - 3*a^3*c^5*p^2*s^2 + 5*a^3*c^5*p^2*s + 3*a^3*c^4*p^4*s - a^3*c^4*p^3*s^2 - a^3*c^4*p^3*s + a^3*c^3*p^4*s^2 + 3*a^2*c^7*p^2*s + 3*a^2*c^7*p*s^2 - 5*a^2*c^7*p*s + a^2*c^7*s^3 - 4*a^2*c^7*s^2 + 3*a^2*c^7*s - 9*a^2*c^6*p^3*s - 6*a^2*c^6*p^2*s^2 + 12*a^2*c^6*p^2*s - 2*a^2*c^6*p*s^3 + 9*a^2*c^6*p*s^2 - 5*a^2*c^6*p*s + 9*a^2*c^5*p^4*s - 9*a^2*c^5*p^3*s + a^2*c^5*p^2*s^3 - 6*a^2*c^5*p^2*s^2 + 2*a^2*c^5*p^2*s - 3*a^2*c^4*p^5*s + 6*a^2*c^4*p^4*s^2 + 2*a^2*c^4*p^4*s - a^2*c^4*p^3*s^3 + a^2*c^4*p^3*s^2 - 3*a^2*c^3*p^5*s^2 + 2*a^2*c^3*p^4*s^3 - a^2*c^2*p^5*s^3 - a*c^7*p^3*s + a*c^7*p^2*s + 2*a*c^7*p*s^2 - 2*a*c^7*p*s + a*c^7*s^3 - 2*a*c^7*s^2 + a*c^7*s + 3*a*c^6*p^4*s - 3*a*c^6*p^3*s^2 - 3*a*c^6*p^3*s - 7*a*c^6*p^2*s^2 + 5*a*c^6*p^2*s - 3*a*c^6*p*s^3 + 5*a*c^6*p*s^2 - a*c^6*p*s - 3*a*c^5*p^5*s + 9*a*c^5*p^4*s^2 + 3*a*c^5*p^4*s - 3*a*c^5*p^3*s^3 + 9*a*c^5*p^3*s^2 - 3*a*c^5*p^3*s + 2*a*c^5*p^2*s^3 - 3*a*c^5*p^2*s^2 + a*c^4*p^6*s - 9*a*c^4*p^5*s^2 - a*c^4*p^5*s + 9*a*c^4*p^4*s^3 - 5*a*c^4*p^4*s^2 - a*c^4*p^3*s^4 + 2*a*c^4*p^3*s^3 + 3*a*c^3*p^6*s^2 - 9*a*c^3*p^5*s^3 + a*c^3*p^5*s^2 + 3*a*c^3*p^4*s^4 - 3*a*c^3*p^4*s^3 + 3*a*c^2*p^6*s^3 - 3*a*c^2*p^5*s^4 + a*c^2*p^5*s^3 + a*c*p^6*s^4 - c^7*p^3*s^2 + c^7*p^3*s + 4*c^6*p^4*s^2 - 2*c^6*p^4*s - 3*c^6*p^3*s^3 + 5*c^6*p^3*s^2 - 2*c^6*p^3*s - 2*c^6*p^2*s^2 + c^6*p^2*s - c^6*p*s^3 + c^6*p*s^2 - 6*c^5*p^5*s^2 + c^5*p^5*s + 12*c^5*p^4*s^3 - 12*c^5*p^4*s^2 + 2*c^5*p^4*s - 3*c^5*p^3*s^4 + 7*c^5*p^3*s^3 - c^5*p^3*s^2 + c^5*p^2*s^3 + 4*c^4*p^6*s^2 - 18*c^4*p^5*s^3 + 9*c^4*p^5*s^2 + 12*c^4*p^4*s^4 - 18*c^4*p^4*s^3 + 4*c^4*p^4*s^2 - c^4*p^3*s^5 + 3*c^4*p^3*s^4 - 2*c^4*p^3*s^3 - c^3*p^7*s^2 + 12*c^3*p^6*s^3 - 2*c^3*p^6*s^2 - 18*c^3*p^5*s^4 + 15*c^3*p^5*s^3 - c^3*p^5*s^2 + 4*c^3*p^4*s^5 - 8*c^3*p^4*s^4 + 3*c^3*p^4*s^3 - 3*c^2*p^7*s^3 + 12*c^2*p^6*s^4 - 4*c^2*p^6*s^3 - 6*c^2*p^5*s^5 + 7*c^2*p^5*s^4 - c^2*p^5*s^3 - 3*c*p^7*s^4 + 4*c*p^6*s^5 - 2*c*p^6*s^4 - p^7*s^5), ?_⟩
  have : (c * a - (c * s - c - p * s)) * (c ^ 6 * (p ^ 2 * (m * (s + p)))) =
      c ^ 5 * (p ^ 3 * (c * (m * ((s + p) * (a + b + c - p))))) := by rw [← hD]; ring
  rw [mul_sub (c * a - (c * s - c - p * s)) (c ^ 6 * (p ^ 2 * (m * (s + p)))), this, hN]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- the divisor coming from the multiplicity of `a - s - p` -/
lemma div_two {b p m v : ℤ} (hrel : p * b = p + (c - p) * (a + 1 - s - p))
    (cv : c * v = c + c * (a * b) + a * b * (a + 1) * (b - 1) + s * b * (a + 1))
    (hm : m * (-(s + p) * (a - s - p + b + c - p)) = a * b * v - (a * b) ^ 2 + (a - (b + c - p)) * (a * b)
      + (-(a * (b + c - p))) * (v - 1)) :
    (c * a - (c * s - c + p ^ 2)) ∣ p^2*((-c + p)*(c*s + p^2)*(c*s - c + p^2)*(c^2 - 2*c*p - c + p^2)*(c^3*s - c^3 + c^2*p^2 - 2*c^2*p*s + c^2*p - c^2*s - 2*c*p^3 + c*p^2*s - c*p^2 + p^4)) := by
  have hD : p * (a - s - p + b + c - p) = c * a - (c * s - c + p ^ 2) := by linear_combination hrel
  have hN : p ^ 2 * (c * (m * (-(s + p) * (a - s - p + b + c - p)))) = -a^5*c^3 + 3*a^5*c^2*p - 3*a^5*c*p^2 + a^5*p^3 + 2*a^4*c^3*p + 2*a^4*c^3*s - 4*a^4*c^3 - 6*a^4*c^2*p^2 - 6*a^4*c^2*p*s + 10*a^4*c^2*p + 6*a^4*c*p^3 + 6*a^4*c*p^2*s - 8*a^4*c*p^2 - 2*a^4*p^4 - 2*a^4*p^3*s + 2*a^4*p^3 - a^3*c^3*p^2 - 2*a^3*c^3*p*s + 5*a^3*c^3*p - a^3*c^3*s^2 + 6*a^3*c^3*s - 6*a^3*c^3 + 3*a^3*c^2*p^3 + 6*a^3*c^2*p^2*s - 13*a^3*c^2*p^2 + 3*a^3*c^2*p*s^2 - 16*a^3*c^2*p*s + 12*a^3*c^2*p - 3*a^3*c*p^4 - 6*a^3*c*p^3*s + 11*a^3*c*p^3 - 3*a^3*c*p^2*s^2 + 14*a^3*c*p^2*s - 7*a^3*c*p^2 + a^3*p^5 + 2*a^3*p^4*s - 3*a^3*p^4 + a^3*p^3*s^2 - 4*a^3*p^3*s + a^3*p^3 - a^2*c^3*p^2 - 3*a^2*c^3*p*s + 4*a^2*c^3*p - 2*a^2*c^3*s^2 + 6*a^2*c^3*s - 4*a^2*c^3 + 3*a^2*c^2*p^3 + 9*a^2*c^2*p^2*s - 9*a^2*c^2*p^2 + 6*a^2*c^2*p*s^2 - 14*a^2*c^2*p*s + 6*a^2*c^2*p - 3*a^2*c*p^4 - 9*a^2*c*p^3*s + 6*a^2*c*p^3 - 6*a^2*c*p^2*s^2 + 10*a^2*c*p^2*s - 2*a^2*c*p^2 + a^2*p^5 + 3*a^2*p^4*s - a^2*p^4 + 2*a^2*p^3*s^2 - 2*a^2*p^3*s - a*c^3*p*s + a*c^3*p - a*c^3*s^2 + 2*a*c^3*s - a*c^3 + 3*a*c^2*p^2*s - 2*a*c^2*p^2 + 3*a*c^2*p*s^2 - 4*a*c^2*p*s + a*c^2*p - 3*a*c*p^3*s + a*c*p^3 - 3*a*c*p^2*s^2 + 2*a*c*p^2*s + a*p^4*s + a*p^3*s^2 := by
    rw [hm]
    have : c * (a * b * v - (a * b) ^ 2 + (a - (b + c - p)) * (a * b) + (-(a * (b + c - p))) * (v - 1)) =
        (a * b - a * (b + c - p)) * (c * v)
        + c * (- (a * b) ^ 2 + (a - (b + c - p)) * (a * b) + a * (b + c - p)) := by ring
    rw [this, cv]
    linear_combination (-a^4*c^2 + 2*a^4*c*p - a^4*p^2 - a^3*b*c*p + a^3*b*p^2 + a^3*c^2*p + a^3*c^2*s - 3*a^3*c^2 - 2*a^3*c*p^2 - 2*a^3*c*p*s + 5*a^3*c*p + a^3*p^3 + a^3*p^2*s - 2*a^3*p^2 - 2*a^2*b*c*p + a^2*b*p^2 + a^2*c^2*p + 2*a^2*c^2*s - 3*a^2*c^2 - 2*a^2*c*p^2 - 4*a^2*c*p*s + 4*a^2*c*p + a^2*p^3 + 2*a^2*p^2*s - a^2*p^2 - a*b*c*p + a*c^2*s - a*c^2 - 2*a*c*p*s + a*c*p + a*p^2*s) * hrel
  refine ⟨(c ^ 6 * (p * (m * (-(s + p)))) - (-a^4*c^7 + 3*a^4*c^6*p - 3*a^4*c^5*p^2 + a^4*c^4*p^3 + 2*a^3*c^7*p + a^3*c^7*s - 3*a^3*c^7 - 7*a^3*c^6*p^2 - 3*a^3*c^6*p*s + 7*a^3*c^6*p + 9*a^3*c^5*p^3 + 3*a^3*c^5*p^2*s - 5*a^3*c^5*p^2 - 5*a^3*c^4*p^4 - a^3*c^4*p^3*s + a^3*c^4*p^3 + a^3*c^3*p^5 - a^2*c^7*p^2 + 3*a^2*c^7*p + 2*a^2*c^7*s - 3*a^2*c^7 + 5*a^2*c^6*p^3 - 9*a^2*c^6*p^2 - 6*a^2*c^6*p*s + 5*a^2*c^6*p - 10*a^2*c^5*p^4 + 9*a^2*c^5*p^3 + 6*a^2*c^5*p^2*s - 2*a^2*c^5*p^2 + 10*a^2*c^4*p^5 - 3*a^2*c^4*p^4 - 2*a^2*c^4*p^3*s - 5*a^2*c^3*p^6 + a^2*c^2*p^7 - a*c^7*p^2*s + a*c^7*p + a*c^7*s - a*c^7 - a*c^6*p^4 + 5*a*c^6*p^3*s + a*c^6*p^3 + 2*a*c^6*p^2*s - 3*a*c^6*p^2 - 3*a*c^6*p*s + a*c^6*p + 5*a*c^5*p^5 - 10*a*c^5*p^4*s - 2*a*c^5*p^4 - 6*a*c^5*p^3*s + 2*a*c^5*p^3 + 2*a*c^5*p^2*s - 10*a*c^4*p^6 + 10*a*c^4*p^5*s + 6*a*c^4*p^4*s + 10*a*c^3*p^7 - 5*a*c^3*p^6*s + 2*a*c^3*p^6 - 2*a*c^3*p^5*s - 5*a*c^2*p^8 + a*c^2*p^7*s - a*c^2*p^7 + a*c*p^9 - c^7*p^2*s^2 + c^7*p^2*s - 2*c^6*p^4*s + c^6*p^4 + 5*c^6*p^3*s^2 - 4*c^6*p^3*s + 2*c^6*p^2*s^2 - c^6*p^2*s - c^5*p^6 + 10*c^5*p^5*s - 4*c^5*p^5 - 10*c^5*p^4*s^2 + 10*c^5*p^4*s - c^5*p^4 - 6*c^5*p^3*s^2 + 2*c^5*p^3*s - c^5*p^2*s^2 + 5*c^4*p^7 - 20*c^4*p^6*s + 8*c^4*p^6 + 10*c^4*p^5*s^2 - 16*c^4*p^5*s + 2*c^4*p^5 + 6*c^4*p^4*s^2 - 3*c^4*p^4*s + c^4*p^3*s^2 - 10*c^3*p^8 + 20*c^3*p^7*s - 10*c^3*p^7 - 5*c^3*p^6*s^2 + 13*c^3*p^6*s - 2*c^3*p^6 - 2*c^3*p^5*s^2 + 2*c^3*p^5*s + 10*c^2*p^9 - 10*c^2*p^8*s + 7*c^2*p^8 + c^2*p^7*s^2 - 4*c^2*p^7*s + c^2*p^7 - 5*c*p^10 + 2*c*p^9*s - 2*c*p^9 + p^11)), ?_⟩
  have : (c * a - (c * s - c + p ^ 2)) * (c ^ 6 * (p * (m * (-(s + p))))) =
      c ^ 5 * (p ^ 2 * (c * (m * (-(s + p) * (a - s - p + b + c - p))))) := by rw [← hD]; ring
  rw [mul_sub (c * a - (c * s - c + p ^ 2)) (c ^ 6 * (p * (m * (-(s + p))))), this, hN]
  ring

/-- the same remainders with the repeated factors removed -/
lemma remainders' {c s p : ℤ} (hp : 1 ≤ p) (hpc : p < c) (hc2 : c ≤ 2 * p) (hps : p ≤ s)
    (hex : ¬ (s = 2 ∧ c = 4 ∧ p = 2)) :
    p^3*(-c + p)*(s*(c + s)*(-c*s + c + p*s)*(-c^2 + c*p - c*s + c + p*s)*(c^3*s - c^3 - 2*c^2*p*s + c^2*s^2 - 2*c^2*s + c*p^2*s - 2*c*p*s^2 + c*p*s + p^2*s^2)) ≠ 0 ∨ p^2*((-c + p)*(c*s + p^2)*(c*s - c + p^2)*(c^2 - 2*c*p - c + p^2)*(c^3*s - c^3 + c^2*p^2 - 2*c^2*p*s + c^2*p - c^2*s - 2*c*p^3 + c*p^2*s - c*p^2 + p^4)) ≠ 0 := by
  rcases remainders hp hpc hc2 hps hex with h | h
  · left
    simp only [ne_eq, mul_eq_zero, neg_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, not_or] at h ⊢
    tauto
  · right
    simp only [ne_eq, mul_eq_zero, neg_eq_zero, pow_eq_zero_iff, OfNat.ofNat_ne_zero, not_false_eq_true, not_or] at h ⊢
    tauto

/-- if the second remainder vanishes then `c - p` is at most about the square root of `c` -/
lemma small_d {c s p : ℤ} (hp : 1 ≤ p) (hpc : p < c) (hc2 : c ≤ 2 * p) (hps : p ≤ s)
    (h2 : p^2*((-c + p)*(c*s + p^2)*(c*s - c + p^2)*(c^2 - 2*c*p - c + p^2)*(c^3*s - c^3 + c^2*p^2 - 2*c^2*p*s + c^2*p - c^2*s - 2*c*p^3 + c*p^2*s - c*p^2 + p^4)) = 0) : (c - p) ^ 2 ≤ 2 * c := by
  obtain ⟨d, rfl⟩ : ∃ d, p = c - d := ⟨c - p, by ring⟩
  have hd : 1 ≤ d := by linarith
  have hs : 1 ≤ s := by linarith
  have hc : 2 ≤ c := by linarith
  rw [sub_sub_cancel]
  have z2 : c = d ^ 2 ∨ (c*s + (c-d)^2)*(d^2-c) - c^2*d = 0 := by
    simp only [mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at h2
    have p1 : 0 < c * s := by positivity
    have p2 : 0 < (c - d) ^ 2 := by have : 0 < c - d := by linarith
                                    positivity
    rcases h2 with h | (((h | h) | h) | h) | h
    · omega
    · omega
    · linarith
    · exfalso
      have : 0 ≤ c * (s - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    · left; linarith
    · right; linarith
  rcases z2 with h | h
  · linarith
  · by_contra hh
    push Not at hh
    have h3 : 4 * d < d ^ 2 := by linarith
    have h4 : 4 < d := by nlinarith
    have h5 : d ^ 2 ≤ 2 * (d ^ 2 - c) := by linarith
    have h6 : c ^ 2 ≤ 2 * (c * s + (c - d) ^ 2) := by nlinarith [sq_nonneg (c - d)]
    have h7 : c ^ 2 * d ^ 2 ≤ (2 * (c * s + (c - d) ^ 2)) * (2 * (d ^ 2 - c)) := by gcongr
    have h8 : c ^ 2 * d ^ 2 ≤ c ^ 2 * (4 * d) := by linarith
    have := le_of_mul_le_mul_left h8 (by positivity)
    linarith

set_option maxHeartbeats 4000000 in
lemma whole_A_zero_aux (d : Dat X k l s c a k₂ k₃ v) {e₂ e₃ m₁ m₂ m₃ : ℤ}
    (H : TrA k l s c a v a e₂ e₃ m₁ m₂ m₃) (hT : a ^ 2 - l * a - k = 0) (ha : 0 < a) (h2 : 0 < e₂) :
    k ≤ Q X := by
  have hX := d.hX
  have hc := d.hc; have hs := d.hs; have hl := d.hl; have hcX := d.hcX; have hsX := d.hsX
  have bc := d.bc; have bs := d.bs
  obtain ⟨b, rfl⟩ : ∃ b, l = a - b := ⟨a - l, by ring⟩
  obtain rfl : k = a * b := by linarith
  obtain ⟨p, rfl⟩ : ∃ p, e₂ = a - s - p := ⟨a - s - e₂, by ring⟩
  obtain rfl : e₃ = -(b + c - p) := by linarith [H.s1]
  have hb : 2 ≤ b := by
    have := d.hc₃
    by_contra hh
    have : b ≤ 1 := by linarith
    nlinarith
  have hba : b ≤ a := by linarith
  have hrel : p * b = p + (c - p) * (a + 1 - s - p) := by
    have h3 : a * (p * b) = a * (p + (c - p) * (a + 1 - s - p)) := by linear_combination H.s3
    exact mul_left_cancel₀ ha.ne' h3
  have hp : 1 ≤ p := by
    by_contra hh
    have h3 : p ≤ 0 := by linarith
    have h4 : p * (b - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h3 (by linarith)
    have h5 : 0 < (c - p) * (a + 1 - s - p) := mul_pos (by linarith) (by linarith)
    linarith
  have hpc : p < c := by
    by_contra hh
    have h4 : 0 < p * (b - 1) := mul_pos (by linarith) (by linarith)
    have h5 : (c - p) * (a + 1 - s - p) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have bp : Bd X p 0 1 := Bd.of_le (by linarith) hpc.le bc
  by_contra hkk
  push Not at hkk
  have fin : Bd X a 30 12 → False := by
    intro b1
    have b2 : Bd X b 30 12 := Bd.of_le (by linarith) hba b1
    have b3 : Bd X (a * b) 60 24 := by bd hX
    exact absurd (b3.leQ hX (by norm_num) (by norm_num)) (by linarith)
  have hbig : 8 * X ^ 2 < a := by
    by_contra hh
    have : Bd X (8 * X ^ 2) 30 12 := by bd hX
    exact fin (Bd.of_le ha.le (by linarith) this)
  have hc2 : c ≤ 2 * p := by
    by_contra hh
    have h3 : p + 1 ≤ c - p := by linarith
    have h4 : (p + 1) * (a + 1 - s - p) ≤ (c - p) * (a + 1 - s - p) := mul_le_mul_of_nonneg_right h3 (by linarith)
    have h5 : p * b ≤ p * a := mul_le_mul_of_nonneg_left hba (by linarith)
    have h6 : p * s ≤ X ^ 2 := by nlinarith
    have h7 : p * p ≤ X ^ 2 := by nlinarith
    nlinarith
  have hp3 : c * (a + 1) ≤ s * (a + b) := by
    have h3 := d.p₃₃
    have h4 : (b - 1) * (c * k₃) = (b - 1) * (s * b * (a + 1)) := by
      apply mul_left_cancel₀ ha.ne'
      linear_combination c * d.e₃ + s * d.e₂
    have h5 := mul_left_cancel₀ (by linarith : b - 1 ≠ 0) h4
    nlinarith
  have hps : p ≤ s := by
    by_contra hh
    have h3 : s + 1 ≤ p := by linarith
    have h4 : p * (c * (a + 1)) ≤ p * (s * (a + b)) := mul_le_mul_of_nonneg_left hp3 (by linarith)
    have h5 : p * (s * (a + b)) = s * (c * a + p + (c - p) * (1 - s - p)) := by linear_combination s * hrel
    have h6 : (c - p) * (1 - s - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h7 : (s + 1) * (c * (a + 1)) ≤ p * (c * (a + 1)) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h8 : s * p ≤ X ^ 2 := by nlinarith
    nlinarith
  have hex : ¬ (s = 2 ∧ c = 4 ∧ p = 2) := by
    rintro ⟨rfl, rfl, rfl⟩
    linarith
  have cv := d.cv' rfl rfl ha.ne'
  have b1 := div_one (m := m₁) (v := v) hrel cv (by
    linear_combination H.t2 - (a - b - c - s) * H.t1 + (-(b * (a - s) - c)) * H.t0
      + (m₁ + m₂ + m₃) * hrel)
  have b2 := div_two (m := m₂) (v := v) hrel cv (by
    linear_combination H.t2 - (a - (b + c - p)) * H.t1 + (-(a * (b + c - p))) * H.t0)
  have hp0 : 0 < p := by linarith
  have hc0 : 0 < c := by linarith
  have bW2 : Bd X ((-c + p)*(c*s + p^2)*(c*s - c + p^2)*(c^2 - 2*c*p - c + p^2)*(c^3*s - c^3 + c^2*p^2 - 2*c^2*p*s + c^2*p - c^2*s - 2*c*p^3 + c*p^2*s - c*p^2 + p^4)) 25 11 := by bd hX
  have bW1 : Bd X (s*(c + s)*(-c*s + c + p*s)*(-c^2 + c*p - c*s + c + p*s)*(c^3*s - c^3 - 2*c^2*p*s + c^2*s^2 - 2*c^2*s + c*p^2*s - 2*c*p*s^2 + c*p*s + p^2*s^2)) 25 10 := by bd hX
  have rem := remainders' hp hpc hc2 hps hex
  have sm := small_d (s := s) hp hpc hc2 hps
  generalize ((-c + p)*(c*s + p^2)*(c*s - c + p^2)*(c^2 - 2*c*p - c + p^2)*(c^3*s - c^3 + c^2*p^2 - 2*c^2*p*s + c^2*p - c^2*s - 2*c*p^3 + c*p^2*s - c*p^2 + p^4)) = W₂ at b2 bW2 rem sm
  generalize (s*(c + s)*(-c*s + c + p*s)*(-c^2 + c*p - c*s + c + p*s)*(c^3*s - c^3 - 2*c^2*p*s + c^2*s^2 - 2*c^2*s + c*p^2*s - 2*c*p*s^2 + c*p*s + p^2*s^2)) = W₁ at b1 bW1 rem
  by_cases h0 : p ^ 2 * W₂ = 0
  · -- the second remainder vanishes, so `c - p` is small
    have hsm := sm h0
    have h1 := rem.resolve_right (fun h => h h0)
    obtain ⟨e, he⟩ : ∃ e, e = c - p := ⟨_, rfl⟩
    have he1 : 1 ≤ e := by linarith
    rw [← he] at hsm hrel
    have l1 : c * a - (c * s - c - p * s) ≤ p ^ 3 * e * |W₁| := by
      refine (Int.le_of_dvd (abs_pos.mpr h1) ((dvd_abs _ _).mpr b1)).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos hp0 3), show -c + p = -e by linarith, abs_neg, abs_of_pos (by linarith)]
    have w0 := abs_nonneg W₁
    have l2 : a ≤ p ^ 2 * e * (|W₁| + s) := by
      have q1 : c * a ≤ c * (p ^ 2 * e * (|W₁| + s)) := by
        have q2 : p ^ 3 * e * |W₁| ≤ c * (p ^ 2 * e * |W₁|) := by
          have : p * (p ^ 2 * e * |W₁|) ≤ c * (p ^ 2 * e * |W₁|) := by gcongr
          linarith [show p ^ 3 * e * |W₁| = p * (p ^ 2 * e * |W₁|) by ring]
        have q3 : c * s ≤ c * (p ^ 2 * e * s) := by
          have : 1 * s ≤ (p ^ 2 * e) * s := by
            gcongr
            exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hp) he1
          gcongr; linarith
        have q4 : 0 ≤ p * s := by positivity
        have q5 : c * (p ^ 2 * e * (|W₁| + s)) = c * (p ^ 2 * e * |W₁|) + c * (p ^ 2 * e * s) := by ring
        linarith
      exact le_of_mul_le_mul_left q1 hc0
    obtain ⟨U, hU⟩ : ∃ U, U = |W₁| + s := ⟨_, rfl⟩
    have bU : Bd X U 26 10 := by rw [hU]; bd hX
    have hU0 : 0 ≤ U := by rw [hU]; linarith
    rw [← hU] at l2
    have l3 : p * b ≤ p + e * a := by
      rw [hrel]
      have : e * (a + 1 - s - p) ≤ e * a := by gcongr; linarith
      linarith
    have l4 : p * (a * b) ≤ p * (a + p ^ 3 * (2 * c) ^ 2 * U ^ 2) := by
      have q1 : a * (p * b) ≤ a * (p + e * a) := by gcongr
      have q2 : e * a ^ 2 ≤ e * (p ^ 2 * e * U) ^ 2 := by gcongr
      have q3 : e ^ 3 ≤ (2 * c) ^ 2 := by
        calc e ^ 3 ≤ e ^ 4 := pow_le_pow_right₀ he1 (by norm_num)
          _ = (e ^ 2) ^ 2 := by ring
          _ ≤ _ := by gcongr
      have q4 : p ^ 4 * U ^ 2 * e ^ 3 ≤ p ^ 4 * U ^ 2 * (2 * c) ^ 2 := by gcongr
      have q5 : e * (p ^ 2 * e * U) ^ 2 = p ^ 4 * U ^ 2 * e ^ 3 := by ring
      have q6 : p * (a + p ^ 3 * (2 * c) ^ 2 * U ^ 2) = p * a + p ^ 4 * U ^ 2 * (2 * c) ^ 2 := by ring
      rw [q6]; linarith [show a * (p * b) = p * (a * b) by ring, show a * (p + e * a) = p * a + e * a ^ 2 by ring]
    have l5 := le_of_mul_le_mul_left l4 hp0
    have be : Bd X e 0 1 := Bd.of_le (by linarith) (by linarith) bc
    have ba : Bd X a 40 13 := Bd.of_le ha.le l2 (by bd hX)
    have b3 : Bd X (a * b) 60 25 := Bd.of_le (by positivity) l5 (by bd hX)
    exact absurd (b3.leQ hX (by norm_num) (by norm_num)) (by linarith)
  · have l1 : c * a - (c * s - c + p ^ 2) ≤ p ^ 2 * |W₂| := by
      refine (Int.le_of_dvd (abs_pos.mpr h0) ((dvd_abs _ _).mpr b2)).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos (pow_pos hp0 2)]
    have w0 := abs_nonneg W₂
    have l2 : a ≤ p * |W₂| + s + p := by
      have q1 : c * a ≤ c * (p * |W₂| + s + p) := by
        have q2 : p * (p * |W₂|) ≤ c * (p * |W₂|) := by gcongr
        have q3 : p * p ≤ c * p := by gcongr
        nlinarith
      exact le_of_mul_le_mul_left q1 hc0
    exact fin (Bd.of_le ha.le l2 (by bd hX))

lemma whole_A_zero (d : Dat X k l s c a k₂ k₃ v) {e₁ e₂ e₃ m₁ m₂ m₃ : ℤ}
    (H : TrA k l s c a v e₁ e₂ e₃ m₁ m₂ m₃) (hT : a ^ 2 - l * a - k = 0) : k ≤ Q X := by
  have hX := d.hX
  have hk := d.kpos
  have ha : 0 < a := by
    rcases d.ha.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at hT; linarith
  have h0 : (a - e₁) * ((a - e₂) * (a - e₃)) = 0 := by
    linear_combination (-a ^ 2) * H.s1 + a * H.s2 - H.s3 + s * hT
  have main : ∀ {e₂ e₃ m₁ m₂ m₃ : ℤ}, TrA k l s c a v a e₂ e₃ m₁ m₂ m₃ → k ≤ Q X := by
    intro e₂ e₃ m₁ m₂ m₃ H
    by_cases hbig : 2 * X < a
    · have hneg : e₂ * e₃ < 0 := by
        obtain ⟨b, hb⟩ : ∃ b, l = a - b := ⟨a - l, by ring⟩
        have hkb : k = a * b := by rw [hb] at hT; linarith
        have h1 : a * (e₂ * e₃) = a * (-(b * (a - s) - c)) := by rw [hkb] at H; linear_combination H.s3
        have h2 := mul_left_cancel₀ ha.ne' h1
        have hb0 : 0 < b := by nlinarith
        have : X < b * (a - s) := by nlinarith [d.hsX]
        rw [h2]; linarith [d.hcX]
      rcases lt_trichotomy 0 e₂ with h | h | h
      · exact whole_A_zero_aux d H hT ha h
      · rw [← h] at hneg; simp at hneg
      · exact whole_A_zero_aux d H.swap hT ha (by nlinarith)
    · have hl := d.hl
      have h1 : k ≤ a ^ 2 := by nlinarith
      have h2 : a ^ 2 ≤ Q X := by
        have h3 : (2 * X) ^ 2 ≤ Q X := (show Bd X ((2 * X) ^ 2) 5 5 by bd hX).leQ hX (by norm_num) (by norm_num)
        have h4 : a ^ 2 ≤ (2 * X) ^ 2 := by gcongr; linarith
        linarith
      linarith
  rcases mul_eq_zero.mp h0 with h | h
  · obtain rfl : e₁ = a := by linarith
    exact main H
  rcases mul_eq_zero.mp h with h | h
  · obtain rfl : e₂ = a := by linarith
    exact main H.rot
  · obtain rfl : e₃ = a := by linarith
    exact main H.rot.rot

set_option maxHeartbeats 4000000 in
/-- all eigenvalues are whole, none is `-1`, and the degree is not `a (a - l)` -/
lemma whole_A_other (d : Dat X k l s c a k₂ k₃ v) {e₁ e₂ e₃ m₁ m₂ m₃ : ℤ}
    (H : TrA k l s c a v e₁ e₂ e₃ m₁ m₂ m₃) (hg1 : a ≠ s - 1) (hT : a ^ 2 - l * a - k ≠ 0)
    (hneg : e₁ < 0) : k ≤ Q X := by
  have hX := d.hX
  have hc := d.hc; have hs := d.hs; have hl := d.hl; have hcX := d.hcX; have hsX := d.hsX
  have bc := d.bc; have bs := d.bs
  have hk := d.kpos
  have he1 : e₁ ≠ -1 := by
    rintro rfl
    have : (k - 1 - l) * (a - s + 1) = 0 := by linear_combination H.s1 + H.s2 + H.s3
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith [d.hb]
    · exact hg1 (by linarith)
  obtain ⟨t, rfl⟩ : ∃ t, e₁ = -t := ⟨-e₁, by ring⟩
  have ht2 : 2 ≤ t := by omega
  obtain ⟨y, rfl⟩ : ∃ y, a = y + s := ⟨a - s, by ring⟩
  obtain ⟨r, rfl⟩ : ∃ r, l = r + c - t := ⟨l - c + t, by ring⟩
  obtain ⟨g, rfl⟩ : ∃ g, k = t * r + c - g := ⟨t * r + c - k, by ring⟩
  obtain ⟨y₂, rfl⟩ : ∃ y₂, e₂ = y - y₂ := ⟨y - e₂, by ring⟩
  obtain ⟨y₃, rfl⟩ : ∃ y₃, e₃ = y - y₃ := ⟨y - e₃, by ring⟩
  have hsum : y - r = y₂ + y₃ := by linarith [H.s1]
  have hgx : g * (t + y) = s * c * (t - 1) := by
    linear_combination (-t ^ 2) * H.s1 - t * H.s2 - H.s3
  have hprod : (t + y) * (y₂ * y₃) = -(s * c * (y + 1)) := by
    linear_combination (-y ^ 2) * H.s1 + y * H.s2 - H.s3
  have hpair : -((t + y) * (r - y)) + g - s * c = (t + y) * y₂ + (t + y) * y₃ + y₂ * y₃ := by
    linear_combination (2 * y) * H.s1 - H.s2
  have hsc : 0 < s * c := by positivity
  have hy1 : y + 1 ≠ 0 := by intro h; exact hg1 (by linarith)
  have hne : s * c * (y + 1) ≠ 0 := mul_ne_zero hsc.ne' hy1
  have hne2 : s * c * (t - 1) ≠ 0 := mul_ne_zero hsc.ne' (by linarith)
  have hy0 : -s ≤ y := by linarith [d.ha]
  have hX2 : s * c ≤ X ^ 2 := by nlinarith
  have hx1 : t + y ≤ X ^ 2 * t := by
    have h1 := Int.le_of_dvd (by apply mul_pos hsc; linarith) (⟨g, by linarith⟩ : (t + y) ∣ s * c * (t - 1))
    nlinarith
  have hya : |y + 1| ≤ X ^ 2 * t := by
    rw [abs_le]; constructor <;> nlinarith
  have n1 : t + y ≠ 0 := by intro h; rw [h] at hgx; rw [mul_zero] at hgx; exact hne2 hgx.symm
  have n2 : y₂ ≠ 0 := by rintro rfl; apply hne; linarith
  have n3 : y₃ ≠ 0 := by rintro rfl; apply hne; linarith
  -- each product of two differences is small
  have small : ∀ {u w : ℤ}, w ≠ 0 → w * u = -(s * c * (y + 1)) → |u| ≤ X ^ 4 * t := by
    intro u w hw huw
    have h1 : |u| ≤ |w| * |u| := le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hw)
    rw [← abs_mul, huw, abs_neg, abs_mul, abs_of_pos hsc] at h1
    calc |u| ≤ s * c * |y + 1| := h1
      _ ≤ X ^ 2 * (X ^ 2 * t) := by gcongr
      _ = _ := by ring
  have s1 : |(t + y) * y₂| ≤ X ^ 4 * t := small n3 (by linear_combination hprod)
  have s2 : |(t + y) * y₃| ≤ X ^ 4 * t := small n2 (by linear_combination hprod)
  have s3 : |y₂ * y₃| ≤ X ^ 4 * t := small n1 hprod
  have hr : t - X ≤ r := by linarith
  set K := t * r + c - g with hK
  have hTb : K ≤ y + s + X * (3 * (X ^ 4 * t) + X ^ 2 + X * (t + 2 * (X ^ 2 * t + 1) + |r|) + X ^ 2
      + X * (X ^ 2 * t + 1 + X) + X) := by
    have h1 : K - (y + s) ≤ |s * ((y + s) ^ 2 - (r + c - t) * (y + s) - K)| :=
      Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by linarith) hT)) ((dvd_abs _ _).mpr d.dvd_T)
    have h2 : (y + s) ^ 2 - (r + c - t) * (y + s) - K =
      ((t + y) * y₂ + (t + y) * y₃ + y₂ * y₃) + s * c + s * (t + 2 * y - r) + s ^ 2 - c * (y + s) - c := by
      rw [← hpair, hK]; ring
    have hyb : |y| ≤ X ^ 2 * t + 1 := by
      have := abs_sub (y + 1) 1
      rw [add_sub_cancel_right, abs_one] at this; linarith
    have b1 : |((t + y) * y₂ + (t + y) * y₃ + y₂ * y₃) + s * c + s * (t + 2 * y - r) + s ^ 2 - c * (y + s) - c| ≤
        (|(t + y) * y₂| + |(t + y) * y₃| + |y₂ * y₃|) + s * c + s * |t + 2 * y - r| + s ^ 2 + c * |y + s| + c := by
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) ?_)) ?_)) ?_)) ?_)) ?_)
      · rw [abs_of_pos hsc]
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ s by linarith)]
      · rw [abs_of_nonneg (sq_nonneg s)]
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ c by linarith)]
      · rw [abs_of_nonneg (show 0 ≤ c by linarith)]
    have b2 : |t + 2 * y - r| ≤ t + 2 * (X ^ 2 * t + 1) + |r| := by
      refine (abs_sub _ _).trans ?_
      have := abs_add_le t (2 * y)
      rw [abs_mul, abs_of_nonneg (show 0 ≤ t by linarith)] at this; norm_num at this; linarith
    have b3 : |y + s| ≤ X ^ 2 * t + 1 + X := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (show 0 ≤ s by linarith)]; linarith
    have h3 : |s * ((y + s) ^ 2 - (r + c - t) * (y + s) - K)| ≤ X * (3 * (X ^ 4 * t) + X ^ 2
        + X * (t + 2 * (X ^ 2 * t + 1) + |r|) + X ^ 2 + X * (X ^ 2 * t + 1 + X) + X) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ s by linarith), h2]
      refine mul_le_mul hsX (b1.trans ?_) (abs_nonneg _) (by linarith)
      have : |(t + y) * y₂| + |(t + y) * y₃| + |y₂ * y₃| ≤ 3 * (X ^ 4 * t) := by linarith
      gcongr
    linarith
  have hgb : |g| ≤ X ^ 2 * t := by
    have h1 : |g| * 1 ≤ |g| * |t + y| := by gcongr; exact Int.one_le_abs n1
    rw [← abs_mul, hgx, abs_mul, abs_of_pos hsc, abs_of_nonneg (show 0 ≤ t - 1 by linarith)] at h1
    nlinarith
  have bt : Bd X t 5 5 := by
    refine Bd.of_le (b := 32 * X ^ 5) (by linarith) ?_ (by bd hX)
    by_contra hh
    push Not at hh
    have hr2 : t ≤ 2 * r := by
      have : 2 * X ≤ 32 * X ^ 5 := by
        have h1 : X ^ 1 ≤ X ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h2 : 0 ≤ X ^ 5 := by positivity
        linarith
      linarith
    have hr0 : 0 < r := by linarith
    rw [abs_of_pos hr0] at hTb
    have f1 : t * r ≤ r * (32 * X ^ 5) := by
      have g1 : t * r = K - c + g := by rw [hK]; ring
      have g2 := le_abs_self g
      have g3 : t * r ≤ (X ^ 2 * t + X) + X * (3 * (X ^ 4 * t) + X ^ 2 + X * (t + 2 * (X ^ 2 * t + 1) + r) + X ^ 2
        + X * (X ^ 2 * t + 1 + X) + X) + X ^ 2 * t := by linarith [abs_le.mp hya]
      have g4 : (X ^ 2 * t + X) + X * (3 * (X ^ 4 * t) + X ^ 2 + X * (t + 2 * (X ^ 2 * t + 1) + r) + X ^ 2
        + X * (X ^ 2 * t + 1 + X) + X) + X ^ 2 * t ≤ (X ^ 2 * (2 * r) + X) + X * (3 * (X ^ 4 * (2 * r)) + X ^ 2
        + X * ((2 * r) + 2 * (X ^ 2 * (2 * r) + 1) + r) + X ^ 2
        + X * (X ^ 2 * (2 * r) + 1 + X) + X) + X ^ 2 * (2 * r) := by gcongr
      have w : ∀ n ≤ 5, X ^ n * r ≤ X ^ 5 * r ∧ X ^ n ≤ X ^ 5 * r := by
        intro n hn
        have e1 : X ^ n ≤ X ^ 5 := pow_le_pow_right₀ (by linarith) hn
        have e2 : X ^ n * r ≤ X ^ 5 * r := by gcongr
        have e3 : X ^ n ≤ X ^ n * r := le_mul_of_one_le_right (by positivity) hr0
        exact ⟨e2, e3.trans e2⟩
      have w1 := w 1 (by norm_num); have w2 := w 2 (by norm_num); have w3 := w 3 (by norm_num)
      have w4 := w 4 (by norm_num)
      have g5 : (X ^ 2 * (2 * r) + X) + X * (3 * (X ^ 4 * (2 * r)) + X ^ 2
        + X * ((2 * r) + 2 * (X ^ 2 * (2 * r) + 1) + r) + X ^ 2
        + X * (X ^ 2 * (2 * r) + 1 + X) + X) + X ^ 2 * (2 * r) ≤ 32 * (X ^ 5 * r) := by
        rw [pow_one] at w1
        ring_nf at w1 w2 w3 w4 ⊢
        linarith [w1.1, w1.2, w2.1, w2.2, w3.1, w3.2, w4.1, w4.2]
      linarith
    have : r * t ≤ r * (32 * X ^ 5) := by linarith
    have := le_of_mul_le_mul_left this hr0
    linarith
  have by1 : Bd X (y + 1) 5 7 := by
    refine Bd.of_abs (hya.trans (le_abs_self _)) ?_
    bd hX
  have by' : Bd X y 6 7 := by
    have := by1.sub hX Bd.one
    simpa using this
  have b2 : Bd X y₂ 8 9 := Bd.of_dvd (b := s * c * (y + 1)) ⟨-((t + y) * y₃), by linear_combination hprod⟩ hne (by bd hX)
  have b3 : Bd X y₃ 8 9 := Bd.of_dvd (b := s * c * (y + 1)) ⟨-((t + y) * y₂), by linear_combination hprod⟩ hne (by bd hX)
  have br : Bd X r 12 9 := by
    have : Bd X (y - (y₂ + y₃)) 12 9 := by bd hX
    rw [← hsum] at this; simpa using this
  have bg : Bd X g 8 7 := by
    refine Bd.of_abs (hgb.trans (le_abs_self _)) ?_
    bd hX
  have b5 : Bd X (t * r + c - g) 20 14 := by bd hX
  exact b5.leQ hX (by norm_num) (by norm_num)

lemma whole_A (d : Dat X k l s c a k₂ k₃ v) {e₁ e₂ e₃ m₁ m₂ m₃ : ℤ}
    (H : TrA k l s c a v e₁ e₂ e₃ m₁ m₂ m₃) (hg1 : a ≠ s - 1) : k ≤ Q X := by
  by_cases hT : a ^ 2 - l * a - k = 0
  · exact whole_A_zero d H hT
  by_cases h1 : e₁ < 0
  · exact whole_A_other d H hg1 hT h1
  by_cases h2 : e₂ < 0
  · exact whole_A_other d H.rot hg1 hT h2
  by_cases h3 : e₃ < 0
  · exact whole_A_other d H.rot.rot hg1 hT h3
  exfalso
  have := mul_nonneg H.n1 (not_lt.mp h1)
  have := mul_nonneg H.n2 (not_lt.mp h2)
  have := mul_nonneg H.n3 (not_lt.mp h3)
  linarith [H.t1, d.kpos]

end

end Half
