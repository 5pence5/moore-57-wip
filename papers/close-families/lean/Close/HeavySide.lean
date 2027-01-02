import Close.HeavyPoint

/-!
# Many heavy vertices on one side
-/

namespace Close

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B G : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel G.Adj] {s : V → Bool} {q : ℕ}

theorem ave_num {q n S W κ a c X co R : ℝ} (hq : 0 < q) (hκ : 0 < κ) (hn : κ * q ^ 2 ≤ n) (hS0 : 0 ≤ S) (hW : 0 ≤ W) (ha : 0 < a)
    (hco : 0 ≤ co) (hR : 0 ≤ R) (h : (q ^ 2 + 1) * X ≤ co * (n * S) + (q ^ 2 + 1) * √(R * n * W))
    (hc : co * S / q ^ 2 + (a + R * W / (a * κ * q ^ 2)) / 2 ≤ c) : X ≤ n * c := by
  have p : 0 < q ^ 2 + 1 := by positivity
  have n0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h1 : √(R * n * W) ≤ n * ((a + R * W / (a * κ * q ^ 2)) / 2) := by
    have h2 := amgm (a := a) ha n0.le (mul_nonneg hR hW)
    rw [show n * (R * W) = R * n * W by ring] at h2
    refine h2.trans ?_
    have h3 : R * W / a ≤ n * (R * W / (a * κ * q ^ 2)) := by
      have e : R * W / a = κ * q ^ 2 * (R * W / (a * κ * q ^ 2)) := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_right hn (by positivity)
    linarith
  have h4 : co * (n * S) ≤ (q ^ 2 + 1) * (n * (co * S / q ^ 2)) := by
    have e : co * (n * S) = q ^ 2 * (n * (co * S / q ^ 2)) := by field_simp
    have : 0 ≤ n * (co * S / q ^ 2) := by positivity
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc n0.le)
  refine le_of_mul_le_mul_left ?_ p
  have := mul_le_mul_of_nonneg_left h1 p.le
  linarith

/-- the mark `H` restricted to one side -/
def on (s : V → Bool) (b : Bool) (H : V → ℤ) (x : V) : ℤ := ind (s x = b) * H x

theorem on_zo {H : V → ℤ} (H01 : ∀ v, H v = 0 ∨ H v = 1) (b : Bool) (x : V) : on s b H x = 0 ∨ on s b H x = 1 := by
  unfold on ind; rcases H01 x with h | h <;> by_cases e : s x = b <;> simp [h, e]

namespace Quad

theorem ave1 (hG : Quad G s q) (h0 : 0 < q) {H h : V → ℤ} (H01 : ∀ v, H v = 0 ∨ H v = 1) (b : Bool)
    {κ a c S W : ℝ} (hκ : 0 < κ) (hn : κ * q ^ 2 ≤ ((∑ x, on s b H x : ℤ) : ℝ)) (hh : ∀ v, 0 ≤ h v)
    (hS : (sd s (!b) h : ℝ) ≤ S) (hW : ((∑ x, h x ^ 2 : ℤ) : ℝ) ≤ W) (ha : 0 < a)
    (hc : 1 * S / q ^ 2 + (a + (2 * q) * W / (a * κ * q ^ 2)) / 2 ≤ c) :
    ((∑ x, on s b H x * nb G h x : ℤ) : ℝ) ≤ ((∑ x, on s b H x : ℤ) : ℝ) * c := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast h0
  have m := (abs_le.1 (hG.mix1 h0 (on s b H) h)).2
  have e1 : ∑ x, on s b H x ^ 2 = ∑ x, on s b H x := sum_congr rfl fun x _ => by rcases on_zo (s := s) H01 b x with h | h <;> simp [h]
  have e2 : ∑ x, on s b H x * opp s h x = (∑ x, on s b H x) * sd s (!b) h := by
    rw [sum_mul]; refine sum_congr rfl fun x _ => ?_
    by_cases e : s x = b
    · rw [opp_eq, e]
    · simp [on, ind, e]
  rw [e1, e2] at m
  have S0 : (0 : ℝ) ≤ sd s (!b) h := by exact_mod_cast (sum_nonneg fun x _ => mul_nonneg (ind_nonneg _) (hh x) : 0 ≤ sd s (!b) h)
  have W0 : (0 : ℝ) ≤ ((∑ x, h x ^ 2 : ℤ) : ℝ) := by exact_mod_cast (sum_nonneg fun x _ => sq_nonneg (h x) : (0 : ℤ) ≤ ∑ x, h x ^ 2)
  have n0 : (0 : ℝ) ≤ ((∑ x, on s b H x : ℤ) : ℝ) := le_trans (by positivity) hn
  refine ave_num (co := 1) (R := 2 * q) q0 hκ hn (S0.trans hS) (W0.trans hW) ha zero_le_one (by positivity) ?_ hc
  have r1 : √(2 * q * ((∑ x, on s b H x : ℤ) : ℝ) * ((∑ x, h x ^ 2 : ℤ) : ℝ)) ≤ √(2 * q * ((∑ x, on s b H x : ℤ) : ℝ) * W) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hW (by positivity))
  have r2 := mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ q ^ 2 + 1)
  have r3 := mul_le_mul_of_nonneg_left hS n0
  rw [Int.cast_mul (∑ x, on s b H x)] at m
  linarith

theorem ave2 (hG : Quad G s q) (h0 : 0 < q) {H h : V → ℤ} (H01 : ∀ v, H v = 0 ∨ H v = 1) (b : Bool)
    {κ a c S W : ℝ} (hκ : 0 < κ) (hn : κ * q ^ 2 ≤ ((∑ x, on s b H x : ℤ) : ℝ)) (hh : ∀ v, 0 ≤ h v)
    (hS : (sd s b h : ℝ) ≤ S) (hW : ((∑ x, h x ^ 2 : ℤ) : ℝ) ≤ W) (ha : 0 < a)
    (hc : q * S / q ^ 2 + (a + (8 * q ^ 2) * W / (a * κ * q ^ 2)) / 2 ≤ c) :
    ((∑ x, on s b H x * n2 G q h x : ℤ) : ℝ) ≤ ((∑ x, on s b H x : ℤ) : ℝ) * c := by
  have q0 : (0 : ℝ) < q := by exact_mod_cast h0
  have m := (abs_le.1 (hG.mix2 h0 (on s b H) h)).2
  have e1 : ∑ x, on s b H x ^ 2 = ∑ x, on s b H x := sum_congr rfl fun x _ => by rcases on_zo (s := s) H01 b x with h | h <;> simp [h]
  have e2 : ∑ x, on s b H x * sameS s h x = (∑ x, on s b H x) * sd s b h := by
    rw [sum_mul]; refine sum_congr rfl fun x _ => ?_
    by_cases e : s x = b
    · rw [sameS, e]
    · simp [on, ind, e]
  rw [e1, e2] at m
  have S0 : (0 : ℝ) ≤ sd s b h := by exact_mod_cast (sum_nonneg fun x _ => mul_nonneg (ind_nonneg _) (hh x) : 0 ≤ sd s b h)
  have W0 : (0 : ℝ) ≤ ((∑ x, h x ^ 2 : ℤ) : ℝ) := by exact_mod_cast (sum_nonneg fun x _ => sq_nonneg (h x) : (0 : ℤ) ≤ ∑ x, h x ^ 2)
  have n0 : (0 : ℝ) ≤ ((∑ x, on s b H x : ℤ) : ℝ) := le_trans (by positivity) hn
  refine ave_num (co := q) (R := 8 * q ^ 2) q0 hκ hn (S0.trans hS) (W0.trans hW) ha q0.le (by positivity) ?_ hc
  have r1 : √(8 * q ^ 2 * ((∑ x, on s b H x : ℤ) : ℝ) * ((∑ x, h x ^ 2 : ℤ) : ℝ)) ≤ √(8 * q ^ 2 * ((∑ x, on s b H x : ℤ) : ℝ) * W) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hW (by positivity))
  have r2 := mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ q ^ 2 + 1)
  have r3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS n0) q0.le
  rw [Int.cast_mul (∑ x, on s b H x)] at m
  linarith

end Quad

/-- the numbers needed for large `q` -/
theorem num_ave {ε κ δ μ K : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hδ : 0 < δ) (hμ : 0 < μ) (hK : K = 16 * (3 + 700 / κ) / ε) :
    ∃ Q : ℝ, ∀ q : ℝ, Q ≤ q → 200 ≤ q ∧ 64 / δ ≤ q ∧ 8 / (3 * δ) ^ 2 ≤ q ∧ 1000 * K ≤ ε * q ∧
      1 * (4 * q ^ 2 / δ) / q ^ 2 + (ε / 16 * μ * q + 2 * q * (4 * q ^ 2 / δ) / (ε / 16 * μ * q * κ * q ^ 2)) / 2 ≤ ε / 16 * (μ * q) ∧
      q * (4 * q ^ 2 / δ) / q ^ 2 + (ε / 16 * μ * q ^ 2 + 8 * q ^ 2 * (4 * q ^ 2 / δ) / (ε / 16 * μ * q ^ 2 * κ * q ^ 2)) / 2 ≤ ε / 16 * (μ * q ^ 2) ∧
      1 * (2 * q ^ 3) / q ^ 2 + (q + 2 * q * (700 * q ^ 3) / (q * κ * q ^ 2)) / 2 ≤ ε / 16 * (K * q) ∧
      q * (2 * q ^ 3) / q ^ 2 + (q ^ 2 + 8 * q ^ 2 * (700 * q ^ 3) / (q ^ 2 * κ * q ^ 2)) / 2 ≤ ε / 16 * (K * q ^ 2) ∧
      q * ((1 - ε) * q ^ 3) / q ^ 2 + (ε / 16 * q ^ 2 + 8 * q ^ 2 * (700 * q ^ 3) / (ε / 16 * q ^ 2 * κ * q ^ 2)) / 2 ≤ (1 - ε + ε / 16) * q ^ 2 ∧
      6000 * q / δ ^ 2 ≤ ε / 16 * (κ * q ^ 2) ∧ 6000 * q / δ ^ 2 / δ ≤ ε / 16 * (κ * q ^ 2) := by
  set θ := ε / 16 * μ
  have θ0 : 0 < θ := by positivity
  refine ⟨200 + 64 / δ + 8 / (3 * δ) ^ 2 + 1000 * K / ε + (4 / δ + 4 / (δ * θ * κ)) * 2 / θ + (4 / δ + 16 / (δ * θ * κ)) * 2 / θ
    + 2800 * 16 * 32 / (κ * ε * ε) + 6000 / δ ^ 2 * 16 / (ε * κ) + 6000 / δ ^ 2 / δ * 16 / (ε * κ), fun q hq => ?_⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have p1 : 0 < 64 / δ := by positivity
  have p2 : 0 < 8 / (3 * δ) ^ 2 := by positivity
  have p3 : 0 < 1000 * K / ε := by positivity
  have p4 : 0 < (4 / δ + 4 / (δ * θ * κ)) * 2 / θ := by positivity
  have p5 : 0 < (4 / δ + 16 / (δ * θ * κ)) * 2 / θ := by positivity
  have p6 : 0 < 2800 * 16 * 32 / (κ * ε * ε) := by positivity
  have p7 : 0 < 6000 / δ ^ 2 * 16 / (ε * κ) := by positivity
  have p8 : 0 < 6000 / δ ^ 2 / δ * 16 / (ε * κ) := by positivity
  have q0 : 0 < q := by linarith
  have q1 : 1 ≤ q := by linarith
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 1000 * K / ε ≤ q := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  · have h : (4 / δ + 4 / (δ * θ * κ)) * 2 / θ ≤ q := by linarith
    rw [div_le_iff₀ θ0] at h
    have e : 1 * (4 * q ^ 2 / δ) / q ^ 2 + (θ * q + 2 * q * (4 * q ^ 2 / δ) / (θ * q * κ * q ^ 2)) / 2 =
        4 / δ + θ * q / 2 + 4 / (δ * θ * κ) := by field_simp; ring
    rw [e]; simp only [θ] at h ⊢; linarith
  · have h : (4 / δ + 16 / (δ * θ * κ)) * 2 / θ ≤ q := by linarith
    rw [div_le_iff₀ θ0] at h
    have e : q * (4 * q ^ 2 / δ) / q ^ 2 + (θ * q ^ 2 + 8 * q ^ 2 * (4 * q ^ 2 / δ) / (θ * q ^ 2 * κ * q ^ 2)) / 2 =
        4 / δ * q + θ * q ^ 2 / 2 + 16 / (δ * θ * κ) := by field_simp; ring
    rw [e]
    have h2 := mul_le_mul_of_nonneg_right h q0.le
    have h3 : 16 / (δ * θ * κ) ≤ 16 / (δ * θ * κ) * q := le_mul_of_one_le_right (by positivity) q1
    simp only [θ] at h2 h3 ⊢; linarith
  · have e : 1 * (2 * q ^ 3) / q ^ 2 + (q + 2 * q * (700 * q ^ 3) / (q * κ * q ^ 2)) / 2 = (5 / 2 + 700 / κ) * q := by
      field_simp; ring
    have e2 : ε / 16 * (K * q) = (3 + 700 / κ) * q := by rw [hK]; field_simp
    rw [e, e2]; exact mul_le_mul_of_nonneg_right (by linarith) q0.le
  · have e : q * (2 * q ^ 3) / q ^ 2 + (q ^ 2 + 8 * q ^ 2 * (700 * q ^ 3) / (q ^ 2 * κ * q ^ 2)) / 2 = 5 / 2 * q ^ 2 + 2800 / κ * q := by
      field_simp; ring
    have e2 : ε / 16 * (K * q ^ 2) = (3 + 700 / κ) * q ^ 2 := by rw [hK]; field_simp
    rw [e, e2]
    have : 2800 / κ * q ≤ 700 / κ * q ^ 2 := by
      have h1 : 0 < 700 / κ := by positivity
      have h2 : 2800 / κ = 4 * (700 / κ) := by ring
      rw [h2]; nlinarith [mul_pos h1 q0]
    nlinarith [pow_pos q0 2]
  · have e : q * ((1 - ε) * q ^ 3) / q ^ 2 + (ε / 16 * q ^ 2 + 8 * q ^ 2 * (700 * q ^ 3) / (ε / 16 * q ^ 2 * κ * q ^ 2)) / 2 =
        (1 - ε) * q ^ 2 + ε / 32 * q ^ 2 + 2800 * 16 / (κ * ε) * q := by field_simp; ring
    rw [e]
    have h : 2800 * 16 * 32 / (κ * ε * ε) ≤ q := by linarith
    have h1 : 2800 * 16 / (κ * ε) ≤ ε / 32 * q := by
      have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ε / 32)
      refine le_trans (le_of_eq ?_) this; field_simp
    have := mul_le_mul_of_nonneg_right h1 q0.le
    nlinarith
  · have h : 6000 / δ ^ 2 * 16 / (ε * κ) ≤ q := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    have := mul_le_mul_of_nonneg_right h q0.le
    have e : 6000 * q / δ ^ 2 = 6000 / δ ^ 2 * 16 * q / 16 := by ring
    rw [e]; linarith
  · have h : 6000 / δ ^ 2 / δ * 16 / (ε * κ) ≤ q := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    have := mul_le_mul_of_nonneg_right h q0.le
    have e : 6000 * q / δ ^ 2 / δ = 6000 / δ ^ 2 / δ * 16 * q / 16 := by ring
    rw [e]; linarith

end Close
