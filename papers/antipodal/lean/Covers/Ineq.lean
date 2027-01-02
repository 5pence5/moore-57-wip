import Covers.Cut

/-!
# The inequalities behind the cutting theorem

With `k = θ τ`, `a = μ + θ - τ` and `s = 2 k - 3 - a`, the test of `edge_cut` is a quadratic
inequality in `δ`.  Its discriminant is handled by explicit sums of nonnegative products.
-/

namespace Covers

/-- From one size `g` and the discriminant to all sizes `m ≥ g` and all `δ`. -/
lemma gen {k a c s θ g m δ : ℝ} (hA : 0 < g + s)
    (hD : 0 < 4 * (g + s) * (g * (k ^ 2 - s * c) - s * (k - c)) - (2 * g * k + s * (a - c)) ^ 2)
    (hs : s * c ≤ (k - θ) ^ 2) (hk : θ ≤ k) (h1 : δ ≤ θ) (hm : g ≤ m) :
    s * (k + δ * (a - c) - δ ^ 2 + (m - 1) * c) < m * (k - δ) ^ 2 := by
  have h2 : s * c ≤ (k - δ) ^ 2 := hs.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have h3 : 0 < g * ((k - δ) ^ 2 - s * c) - s * (k + δ * (a - c) - δ ^ 2 - c) := by
    have : 0 < 4 * (g + s) * (g * ((k - δ) ^ 2 - s * c) - s * (k + δ * (a - c) - δ ^ 2 - c)) := by
      nlinarith [sq_nonneg (2 * (g + s) * δ - (2 * g * k + s * (a - c)))]
    exact pos_of_mul_pos_right this (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h2)]

/-- The discriminant. -/
def Disc (θ τ μ g : ℝ) : ℝ :=
  4 * (g + (2 * (θ * τ) - 3 - (μ + θ - τ))) *
    (g * ((θ * τ) ^ 2 - (2 * (θ * τ) - 3 - (μ + θ - τ)) * μ)
      - (2 * (θ * τ) - 3 - (μ + θ - τ)) * (θ * τ - μ))
    - (2 * g * (θ * τ) + (2 * (θ * τ) - 3 - (μ + θ - τ)) * (θ - τ)) ^ 2

set_option maxHeartbeats 2000000 in
lemma disc1 {x y m b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 ≤ m)
    (hb : 0 ≤ b) (e : b = (x + 3) * (x + y + 1) - 3 * (y + m)) :
    0 < Disc (2 + x) (2 + x + y) (y + m) (3 + (2 + x) * (2 + x + y) - (y + m + (2 + x) - (2 + x + y)) - (y + m)) := by
  have : Disc (2 + x) (2 + x + y) (y + m) (3 + (2 + x) * (2 + x + y) - (y + m + (2 + x) - (2 + x + y)) - (y + m)) =
      1 + 91/9*b^2 + 20*b^3 + 8*b^4
      + 11*m + 127/3*m*b + 84*m*b^2 + 52*m*b^3
      + 8*m^2 + 100*m^2*b + 128*m^2*b^2 + 48*m^3
      + 144*m^3*b + 60*m^4 + 136/13*y + 16201/416*y*b
      + 128429/1872*y*b^2 + 149657/3744*y*b^3 + 927/52*y*m + 103409/624*y*m*b
      + 122201/624*y*m*b^2 + 6225/52*y*m^2 + 138009/416*y*m^2*b + 188*y*m^3
      + 148/13*y^2 + 106935/1664*y^2*b + 1016411/14976*y^2*b^2 + 1165/13*y^2*m
      + 1116251/4992*y^2*m*b + 187*y^2*m^2 + 20*y^3 + 40*y^3*b
      + 60*y^3*m + 20/3*x + 68/9*x*b + 103/3744*x*y^2*b^2
      + 5/52*x*y^2*m + 103/1248*x*y^2*m*b + 5/39*x*y^3 + 1957/14976*x*y^3*b
      + 5/3*x^2 + 17/9*x^2*b + 5/52*x^2*y*m + 10/39*x^2*y^2
      + 3605/14976*x^2*y^2*b + 5/39*x^3*y + 103/468*x^3*y*b + 103/3744*x^3*y^2*b
      + 103/3744*x^4*y*b := by
    rw [e, Disc]; ring
  rw [this]; positivity

set_option maxHeartbeats 2000000 in
lemma disc2 {t y m b : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hm : 0 ≤ m)
    (hb : 0 ≤ b) (e : b = (t + y + 6) * (t + 4) - 3 * m) :
    0 < Disc (5 + t + y) (5 + t) m (3 + (5 + t + y) * (5 + t) - 2 * (m + (5 + t + y) - (5 + t))) := by
  have : Disc (5 + t + y) (5 + t) m (3 + (5 + t + y) * (5 + t) - 2 * (m + (5 + t + y) - (5 + t))) =
      1 + 72499/3456*b^3 + 294167/36864*b^4 + 527969/4608*m*b^2
      + 624359/12288*m*b^3 + 163307/512*m^2*b + 14817/128*m^2*b^2 + 223499/512*m^3
      + 6483/64*m^3*b + 2967/256*m^4 + 109373/1152*y*b^2 + 5209/9216*y*b^3
      + 272023/576*y*m*b + 89725/128*y*m^2 + 13663/288*y^2*b + 45245/288*y^2*m
      + 785/216*y^3 + 544465/55296*t*m*b^2 + 1582225/18432*t*m^2*b + 329225/2048*t*m^3
      + 164615/4608*t*y*b^2 + 31897753/175104*t*y*m*b + 12633683/12607488*t*y*m*b^2 + 44949617/175104*t*y*m^2
      + 9077551/1050624*t*y*m^2*b + 22534583/1400832*t*y*m^3 + 66922943/3545856*t*y^2*b + 313560949/85100544*t*y^2*b^2
      + 4086119/73872*t*y^2*m + 65747665/3545856*t*y^2*m*b + 243151123/9455616*t*y^2*m^2 + 2867629/886464*t*y^3
      + 8939815/5318784*t*y^3*b + 38460493/7091712*t*y^3*m + 1950385/5318784*t*y^4 + 2444323/1575936*t^2*b^2
      + 687827/37822464*t^2*b^3 + 3351979/525312*t^2*m*b + 7072175/6303744*t^2*m*b^2 + 4283/2304*t^2*m^2
      + 37203293/4202496*t^2*m^2*b + 4131/256*t^2*m^3 + 37870051/9455616*t^2*y*b^2 + 123712201/6303744*t^2*y*m*b
      + 53909243/2101248*t^2*y*m^2 + 68038369/42550272*t^2*y^2*b + 77512003/14183424*t^2*y^2*m + 1946281/5318784*t^2*y^3
      + 90065/787968*t^3*b + 1065865/4727808*t^3*b^2 + 2631305/3151872*t^3*m*b + 2645/18432*t^3*m^2
      + 806627/1575936*t^3*y*m + 1799/116736*t^3*y*m^2 + 5274337/42550272*t^3*y^2*b + 4817833/56733696*t^3*y^2*m
      + 694121/37822464*t^3*y^3*b + 19/139968*t^3*y^4 + 1799/1050624*t^4*b^2 + 19843/165888*t^4*m
      + 14719/590976*t^4*y + 2738137/18911232*t^4*y*b + 334199/3151872*t^4*y*m + 96727/8864640*t^4*y^2
      + 12066449/283668480*t^4*y^2*b + 1189663/189112320*t^4*y^2*m + 10822487/851005440*t^4*y^3 + 70249/37822464*t^4*y^4
      + 3325/248832*t^5 + 35/1728*t^5*m + 847207/37822464*t^5*y*b + 500041/283668480*t^5*y^3
      + 1055/497664*t^6 + 11779/37822464*t^6*b + 14311/283668480*t^6*y^2 + 5485/37822464*t^7*y := by
    rw [e, Disc]; ring
  rw [this]; positivity

set_option maxHeartbeats 2000000 in
lemma disc4 {y m b : ℝ} (hy : 0 ≤ y) (hm : 0 ≤ m)
    (hb : 0 ≤ b) (e : b = 3 * (y + 5) - 4 * m) :
    0 < Disc (4 + y) 4 m (3 + (4 + y) * 4 - 2 * (m + (4 + y) - 4)) := by
  have : Disc (4 + y) 4 m (3 + (4 + y) * 4 - 2 * (m + (4 + y) - 4)) =
      1 + 17152/675*b^3 + 623/81*b^4 + 55426/225*m*b^2
      + 6194/81*m*b^3 + 195031/225*m^2*b + 7357/27*m^2*b^2 + 793852/675*m^3
      + 31616/81*m^3*b + 12200/81*m^4 + 6332/75*y*b^2 + 8834/15*y*m*b
      + 84863/75*y*m^2 + 979/25*y^2*b + 4384/25*y^2*m + 13/5*y^3 := by
    rw [e, Disc]; ring
  rw [this]; positivity

set_option maxHeartbeats 2000000 in
lemma disc3 {y m b : ℝ} (hy : 0 ≤ y) (hm : 0 ≤ m)
    (hb : 0 ≤ b) (e : b = 2 * (y + 4) - 6 * m) :
    0 < Disc (3 + y) 3 m (3 + (3 + y) * 3 - 2 * (m + (3 + y) - 3)) := by
  have : Disc (3 + y) 3 m (3 + (3 + y) * 3 - 2 * (m + (3 + y) - 3)) =
      1 + 19419/512*b^3 + 95/16*b^4 + 155171/256*m*b^2
      + 383/4*m*b^3 + 422905/128*m^2*b + 2135/4*m^2*b^2 + 397257/64*m^3
      + 1104*m^3*b + 420*m^4 + 19423/256*y*b^2 + 53293/64*y*m*b
      + 152311/64*y*m^2 + 3937/128*y^2*b + 13331/64*y^2*m + 101/64*y^3 := by
    rw [e, Disc]; ring
  rw [this]; positivity

/-- The slope in the size of the part is never negative. -/
lemma slope {θ τ μ : ℝ} (h1 : 2 ≤ θ) (h2 : 2 ≤ τ) (h3 : 0 ≤ μ) (h4 : 3 * μ ≤ (θ + 1) * (τ - 1)) :
    (2 * (θ * τ) - 3 - (μ + θ - τ)) * μ ≤ (θ * τ - θ) ^ 2 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 ≤ x ∧ θ = 2 + x := ⟨θ - 2, by linarith, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ τ = 2 + y := ⟨τ - 2, by linarith, by ring⟩
  obtain ⟨b, hb, e⟩ : ∃ b, 0 ≤ b ∧ b = (x + 3) * (y + 1) - 3 * μ := ⟨_, by linarith, rfl⟩
  have key : 9 * (((2 + x) * (2 + y) - (2 + x)) ^ 2
      - (2 * ((2 + x) * (2 + y)) - 3 - (μ + (2 + x) - (2 + y))) * μ) =
      4*b^2 + 9*μ*b + 4*x*b + 4*x*y*b + 9*x*y*μ + x^2 + 2*x^2*y + x^2*y^2 := by
    rw [e]; ring
  have : 0 ≤ 4*b^2 + 9*μ*b + 4*x*b + 4*x*y*b + 9*x*y*μ + x^2 + 2*x^2*y + x^2*y^2 := by positivity
  linarith

/-- The test holds for every size when the fibres have at least three vertices, apart from small `τ`. -/
theorem test_main {θ τ μ m δ : ℝ} (h0 : 0 ≤ μ) (ha : 0 ≤ μ + θ - τ)
    (h3 : 3 * μ ≤ (θ + 1) * (τ - 1)) (hθ : 2 ≤ θ)
    (hc : θ ≤ τ ∨ (5 ≤ τ ∧ τ ≤ θ) ∨ (τ = 4 ∧ 4 ≤ θ ∧ 4 * μ ≤ 3 * (θ + 1)) ∨
      (τ = 3 ∧ 3 ≤ θ ∧ 6 * μ ≤ 2 * (θ + 1)))
    (hm : 3 + θ * τ - (μ + θ - τ) - max (μ + θ - τ) μ ≤ m) (hδ : δ ≤ θ) :
    (2 * (θ * τ) - 3 - (μ + θ - τ)) * (θ * τ + δ * ((μ + θ - τ) - μ) - δ ^ 2 + (m - 1) * μ)
      < m * (θ * τ - δ) ^ 2 := by
  have hτ : 2 ≤ τ := by
    rcases hc with h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hk : θ ≤ θ * τ := by nlinarith
  have hsl := slope hθ hτ h0 h3
  have hp : 0 ≤ (θ - 2) * (τ - 2) := mul_nonneg (by linarith) (by linarith)
  rcases le_total θ τ with h | h
  · rw [max_eq_right (by linarith)] at hm
    refine gen (by nlinarith) ?_ hsl hk hδ hm
    have := disc1 (x := θ - 2) (y := τ - θ) (m := μ + θ - τ) (by linarith) (by linarith) ha
      (b := (θ + 1) * (τ - 1) - 3 * μ) (by linarith) (by ring)
    refine this.trans_le (le_of_eq ?_)
    unfold Disc; ring
  · rw [max_eq_left (by linarith)] at hm
    have hm' : 3 + θ * τ - 2 * (μ + θ - τ) ≤ m := by linarith
    refine gen (by nlinarith) ?_ hsl hk hδ hm'
    rcases hc with h' | ⟨h5, -⟩ | ⟨rfl, h4, h6⟩ | ⟨rfl, h4, h6⟩
    · obtain rfl : θ = τ := le_antisymm h' h
      have := disc1 (x := θ - 2) (y := 0) (m := μ) (by linarith) le_rfl h0
        (b := (θ + 1) * (θ - 1) - 3 * μ) (by linarith) (by ring)
      refine this.trans_le (le_of_eq ?_)
      unfold Disc; ring
    · have := disc2 (t := τ - 5) (y := θ - τ) (m := μ) (by linarith) (by linarith) h0
        (b := (θ + 1) * (τ - 1) - 3 * μ) (by linarith) (by ring)
      refine this.trans_le (le_of_eq ?_)
      unfold Disc; ring
    · have := disc4 (y := θ - 4) (m := μ) (by linarith) h0
        (b := 3 * (θ + 1) - 4 * μ) (by linarith) (by ring)
      refine this.trans_le (le_of_eq ?_)
      unfold Disc; ring
    · have := disc3 (y := θ - 3) (m := μ) (by linarith) h0
        (b := 2 * (θ + 1) - 6 * μ) (by linarith) (by ring)
      refine this.trans_le (le_of_eq ?_)
      unfold Disc; ring

end Covers
