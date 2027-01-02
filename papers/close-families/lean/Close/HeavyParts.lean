import Close.Cost2
import Close.Light
import Close.Main

/-!
# Three bounds used when many vertices are heavy
-/

namespace Close

open Finset

theorem amgm {a x y : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x * y) ≤ (a * x + y / a) / 2 := by
  have h : x * y = (a * x) * (y / a) := by field_simp
  have h0 : 0 ≤ y / a := by positivity
  apply Real.sqrt_le_iff.2
  constructor
  · positivity
  · rw [h]; nlinarith [sq_nonneg (a * x - y / a)]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ}

namespace Quad

theorem opp_const (hA : Quad A s q) {T : ℤ} (h0 : 0 < q) (hT : ∑ x, f A B x = 2 * T) (b : Bool) : sd s b (f A B) = T := by
  have := hA.sides (B := B) h0 b; omega

theorem F2_le (hA : Quad A s q) {T : ℤ} (hT : ∑ x, f A B x = 2 * T) : ∑ x, f A B x ^ 2 ≤ (q + 1) * (2 * T) := by
  rw [← hT, mul_sum]; exact sum_le_sum fun x _ => by
    rw [sq]; exact mul_le_mul_of_nonneg_right (f_le (B := B) hA x) (f_nonneg x)

/-- flow summed against `g` -/
theorem flow_sum (hA : Quad A s q) (hB : Quad B s q) {T : ℤ} (h0 : 1 ≤ q) (hT : ∑ x, f A B x = 2 * T) (hT2 : (T : ℝ) ≤ 2 * q ^ 3)
    (T0 : 0 ≤ T) {g : V → ℤ} (g0 : ∀ x, 0 ≤ g x) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ((∑ x, g x * (f A B x * (q ^ 2 - 1 - (q + 1) * f A B x)) : ℤ) : ℝ) ≤
      4 * q ^ 2 * ((∑ x, g x : ℤ) : ℝ) + q * (a * ((∑ x, g x ^ 2 : ℤ) : ℝ) + 16 * q ^ 5 / a) / 2
        + (c * ((∑ x, g x ^ 2 : ℤ) : ℝ) + 64 * q ^ 6 / c) / 2 := by
  have q0 : 0 < q := h0
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast h0
  have sT := fun b => hA.opp_const (B := B) q0 hT b
  have h1 : ∑ x, g x * (f A B x * (q ^ 2 - 1 - (q + 1) * f A B x)) ≤
      q * ∑ x, g x * nb A (f A B) x + ∑ x, g x * n2 A q (f A B) x := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by have := mul_le_mul_of_nonneg_left (flow hA hB x) (g0 x); linarith
  have m1 := (abs_le.1 (hA.mix1 q0 g (f A B))).2
  have m2 := (abs_le.1 (hA.mix2 q0 g (f A B))).2
  have e1 : ∑ x, g x * opp s (f A B) x = T * ∑ x, g x := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [opp_eq, sT]; ring
  have e2 : ∑ x, g x * sameS s (f A B) x = T * ∑ x, g x := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [sameS, sT]; ring
  rw [e1] at m1; rw [e2] at m2
  have F2 : ((∑ x, f A B x ^ 2 : ℤ) : ℝ) ≤ 8 * q ^ 4 := by
    have : ((∑ x, f A B x ^ 2 : ℤ) : ℝ) ≤ (q + 1) * (2 * T) := by exact_mod_cast hA.F2_le (B := B) hT
    have h3 : (0 : ℝ) ≤ 2 * T := by exact_mod_cast (by omega : 0 ≤ 2 * T)
    nlinarith [mul_le_mul (by linarith : (q : ℝ) + 1 ≤ 2 * q) (by linarith : 2 * (T : ℝ) ≤ 4 * q ^ 3) h3 (by positivity)]
  have F0 : (0 : ℝ) ≤ ((∑ x, f A B x ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast (sum_nonneg fun x _ => sq_nonneg (f A B x) : (0 : ℤ) ≤ ∑ x, f A B x ^ 2)
  have G0 : (0 : ℝ) ≤ ((∑ x, g x ^ 2 : ℤ) : ℝ) := by
    exact_mod_cast (sum_nonneg fun x _ => sq_nonneg (g x) : (0 : ℤ) ≤ ∑ x, g x ^ 2)
  have S0 : (0 : ℝ) ≤ ((∑ x, g x : ℤ) : ℝ) := by exact_mod_cast (sum_nonneg fun x _ => g0 x : (0 : ℤ) ≤ ∑ x, g x)
  have h1' : ((∑ x, g x * (f A B x * (q ^ 2 - 1 - (q + 1) * f A B x)) : ℤ) : ℝ) ≤
      q * ((∑ x, g x * nb A (f A B) x : ℤ) : ℝ) + ((∑ x, g x * n2 A q (f A B) x : ℤ) : ℝ) := by exact_mod_cast h1
  refine h1'.trans ?_
  generalize ((∑ x, g x * nb A (f A B) x : ℤ) : ℝ) = X1 at *
  generalize ((∑ x, g x * n2 A q (f A B) x : ℤ) : ℝ) = X2 at *
  push_cast at m1 m2 F2 F0 G0 S0 ⊢
  generalize (∑ x, (f A B x : ℝ) ^ 2) = Z at *
  generalize (∑ x, (g x : ℝ) ^ 2) = W at *
  generalize (∑ x, (g x : ℝ)) = N at *
  have p : (0 : ℝ) < q ^ 2 + 1 := by positivity
  have TN : (T : ℝ) * N ≤ (q ^ 2 + 1) * (2 * q * N) := by nlinarith [mul_le_mul_of_nonneg_right hT2 S0, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * q) S0]
  have r1 : √(2 * q * W * Z) ≤ (a * W + 16 * q ^ 5 / a) / 2 := by
    refine le_trans (Real.sqrt_le_sqrt (?_ : _ ≤ W * (16 * q ^ 5))) (amgm ha G0 (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left F2 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * q) G0)]
  have r2 : √(8 * q ^ 2 * W * Z) ≤ (c * W + 64 * q ^ 6 / c) / 2 := by
    refine le_trans (Real.sqrt_le_sqrt (?_ : _ ≤ W * (64 * q ^ 6))) (amgm hc G0 (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left F2 (mul_nonneg (by positivity : (0 : ℝ) ≤ 8 * q ^ 2) G0)]
  have x1 : X1 ≤ 2 * q * N + (a * W + 16 * q ^ 5 / a) / 2 := by
    refine le_of_mul_le_mul_left ?_ p
    have := mul_le_mul_of_nonneg_left r1 p.le; linarith
  have x2 : X2 ≤ q * (2 * q * N) + (c * W + 64 * q ^ 6 / c) / 2 := by
    refine le_of_mul_le_mul_left ?_ p
    have := mul_le_mul_of_nonneg_left r2 p.le
    have := mul_le_mul_of_nonneg_left TN (by positivity : (0 : ℝ) ≤ q); linarith
  have := mul_le_mul_of_nonneg_left x1 (by positivity : (0 : ℝ) ≤ q)
  linarith

/-- the light vertices contribute `O(q³)` to `Σ f²` -/
theorem light_sq (hA : Quad A s q) (hB : Quad B s q) {T : ℤ} (h0 : 200 ≤ q) (hT : ∑ x, f A B x = 2 * T) (hT2 : (T : ℝ) ≤ 2 * q ^ 3)
    (T0 : 0 ≤ T) {H : V → ℤ} (H01 : ∀ v, H v = 0 ∨ H v = 1) (Hl : ∀ v, H v = 0 → 4 * f A B v ≤ q) :
    ((∑ x, ((1 - H x) * f A B x) ^ 2 : ℤ) : ℝ) ≤ 700 * q ^ 3 := by
  have q1 : (200 : ℝ) ≤ q := by exact_mod_cast h0
  have qz : (200 : ℤ) ≤ q := by exact_mod_cast h0
  have q0 : (0 : ℝ) < q := by linarith
  set g : V → ℤ := fun x => (1 - H x) * f A B x
  have g0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (by rcases H01 x with h | h <;> simp [h]) (f_nonneg x)
  have h1 := hA.flow_sum hB (by omega) hT hT2 T0 g0 (a := q / 8) (c := q ^ 2 / 4) (by positivity) (by positivity)
  have h2 : q ^ 2 * ∑ x, g x ^ 2 ≤ 2 * ∑ x, g x * (f A B x * (q ^ 2 - 1 - (q + 1) * f A B x)) := by
    rw [mul_sum, mul_sum]; refine sum_le_sum fun x _ => ?_
    simp only [g]; rcases H01 x with h | h
    · have f0 := f_nonneg (A := A) (B := B) x
      have := Hl x h
      rw [h]
      have : (q : ℤ) ^ 2 ≤ 2 * (q ^ 2 - 1 - (q + 1) * f A B x) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (sq_nonneg (f A B x)); linarith
    · rw [h]; simp
  have h3 : ((∑ x, g x : ℤ) : ℝ) ≤ 4 * q ^ 3 := by
    have : ∑ x, g x ≤ 2 * T := by
      rw [← hT]; exact sum_le_sum fun x _ => mul_le_of_le_one_left (f_nonneg x) (by rcases H01 x with h | h <;> simp [h])
    have : ((∑ x, g x : ℤ) : ℝ) ≤ 2 * T := by exact_mod_cast this
    linarith
  have h2' : (q : ℝ) ^ 2 * ((∑ x, g x ^ 2 : ℤ) : ℝ) ≤ 2 * ((∑ x, g x * (f A B x * (q ^ 2 - 1 - (q + 1) * f A B x)) : ℤ) : ℝ) := by
    exact_mod_cast h2
  have e1 : 16 * (q : ℝ) ^ 5 / (q / 8) = 128 * q ^ 4 := by field_simp; ring
  have e2 : 64 * (q : ℝ) ^ 6 / (q ^ 2 / 4) = 256 * q ^ 4 := by field_simp; ring
  rw [e1, e2] at h1
  generalize ((∑ x, g x ^ 2 : ℤ) : ℝ) = W at *
  generalize ((∑ x, g x : ℤ) : ℝ) = N at *
  have p : (0 : ℝ) < q ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * q ^ 2)
  have h4 : 256 * (q : ℝ) ^ 4 ≤ 2 * q ^ 5 := by nlinarith [pow_pos q0 4]
  refine le_of_mul_le_mul_left ?_ p
  nlinarith [pow_pos q0 5]

/-- few vertices lose a middling share -/
theorem few_mid (hA : Quad A s q) (hB : Quad B s q) {T : ℤ} (hT : ∑ x, f A B x = 2 * T) (hT2 : (T : ℝ) ≤ 2 * q ^ 3)
    (T0 : 0 ≤ T) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hq : 64 / δ ≤ q) {m : V → ℤ} (m01 : ∀ v, m v = 0 ∨ m v = 1)
    (hm : ∀ v, m v = 1 → δ * q ≤ f A B v ∧ (f A B v : ℝ) ≤ (1 - δ) * q) :
    ((∑ x, m x : ℤ) : ℝ) ≤ 6000 * q / δ ^ 2 := by
  have hq' : 64 ≤ δ * q := by rw [div_le_iff₀ hδ] at hq; linarith
  have q1 : (256 : ℝ) ≤ q := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    nlinarith
  have q0 : (0 : ℝ) < q := by linarith
  have m0 : ∀ x, 0 ≤ m x := fun x => by rcases m01 x with h | h <;> simp [h]
  have h1 := hA.flow_sum hB (by exact_mod_cast (by linarith : (1 : ℝ) ≤ q)) hT hT2 T0 m0 (a := δ * q ^ 2 / 16) (c := δ * q ^ 3 / 16) (by positivity) (by positivity)
  have e0 : ∑ x, m x ^ 2 = ∑ x, m x := sum_congr rfl fun x _ => by rcases m01 x with h | h <;> simp [h]
  rw [e0] at h1
  have h2 : δ / 4 * q ^ 3 * ((∑ x, m x : ℤ) : ℝ) ≤ ((∑ x, m x * (f A B x * (q ^ 2 - 1 - (q + 1) * f A B x)) : ℤ) : ℝ) := by
    push_cast; rw [mul_sum]; refine sum_le_sum fun x _ => ?_
    rcases m01 x with h | h
    · rw [h]; simp
    · obtain ⟨a1, a2⟩ := hm x h
      rw [h]; push_cast
      generalize (f A B x : ℝ) = F at *
      have b1 : 0 ≤ (F - δ * q) * ((1 - δ) * q - F) := mul_nonneg (by linarith) (by linarith)
      have b2 : F ≤ q := by nlinarith
      have b3 : 0 ≤ F := by nlinarith
      have b4 : δ / 2 * q ^ 2 ≤ F * (q - F) := by nlinarith [pow_pos q0 2, mul_pos hδ (pow_pos q0 2)]
      have b5 : F * (q ^ 2 - 1 - (q + 1) * F) = q * (F * (q - F)) - F - F ^ 2 := by ring
      have b6 : F ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ b3 b2 2
      have b7 := mul_le_mul_of_nonneg_left b4 q0.le
      have b8 := mul_le_mul_of_nonneg_right hq' (pow_pos q0 2).le
      rw [one_mul, b5]; nlinarith
  have e1 : 16 * (q : ℝ) ^ 5 / (δ * q ^ 2 / 16) = 256 * q ^ 3 / δ := by field_simp; ring
  have e2 : 64 * (q : ℝ) ^ 6 / (δ * q ^ 3 / 16) = 1024 * q ^ 3 / δ := by field_simp; ring
  rw [e1, e2] at h1
  have N0 : (0 : ℝ) ≤ ((∑ x, m x : ℤ) : ℝ) := by exact_mod_cast (sum_nonneg fun x _ => m0 x : (0 : ℤ) ≤ ∑ x, m x)
  generalize ((∑ x, m x : ℤ) : ℝ) = N at *
  have h3 : 4 * (q : ℝ) ^ 2 * N ≤ δ / 16 * q ^ 3 * N := by
    have := mul_le_mul_of_nonneg_right hq' (mul_nonneg (pow_pos q0 2).le N0); nlinarith
  have h4 : 1024 * (q : ℝ) ^ 3 / δ ≤ 4 * (q ^ 4 / δ) := by
    rw [div_le_iff₀ hδ]; have : 4 * (q ^ 4 / δ) * δ = 4 * (q : ℝ) ^ 4 := by field_simp
    rw [this]; nlinarith [pow_pos q0 3]
  have h5 : q * (256 * (q : ℝ) ^ 3 / δ) = 256 * (q ^ 4 / δ) := by ring
  have h6 : δ / 8 * q ^ 3 * N ≤ 132 * (q ^ 4 / δ) := by nlinarith
  have p : 0 < δ / 8 * q ^ 3 := by positivity
  refine le_of_mul_le_mul_left (h6.trans ?_) p
  have : δ / 8 * q ^ 3 * (6000 * q / δ ^ 2) = 750 * ((q : ℝ) ^ 4 / δ) := by field_simp; ring
  rw [this]; have : 0 ≤ (q : ℝ) ^ 4 / δ := by positivity
  linarith

/-- few vertices `x` can each give a share of their lines to the same `z` -/
theorem few_share (hA : Quad A s q) (hB : Quad B s q) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hq : 8 / β ^ 2 ≤ q) (z : V)
    {r : V → ℤ} (r01 : ∀ x, r x = 0 ∨ r x = 1) (hr : ∀ x, r x = 1 → β * q ≤ cr A B x z) :
    ((∑ x, r x : ℤ) : ℝ) ≤ 3 / β := by
  have hq' : 8 ≤ β ^ 2 * q := by rw [div_le_iff₀ (by positivity)] at hq; linarith
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have q1 : (8 : ℝ) ≤ q := by nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : β ^ 2 ≤ 1) q0]
  have r0 : ∀ x, 0 ≤ r x := fun x => by rcases r01 x with h | h <;> simp [h]
  set σ := ∑ x, r x * cr A B x z
  have s1 : σ = ∑ y, a B z y * (a B z y * ∑ x, r x * a A x y) := by
    simp only [σ, cr, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rcases a_zo (G := B) z y with h | h <;> rw [h] <;> ring
  have s2 : σ ^ 2 ≤ (q + 1) * (σ + (∑ x, r x) ^ 2) := by
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun y => a B z y) fun y => a B z y * ∑ x, r x * a A x y
    have e1 : ∑ y, a B z y ^ 2 = q + 1 := by
      rw [← hB.row z]; exact sum_congr rfl fun y _ => by rcases a_zo (G := B) z y with h | h <;> simp [h]
    rw [← s1, e1] at cs
    refine cs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have e2 : ∑ y, (a B z y * ∑ x, r x * a A x y) ^ 2 = ∑ x, ∑ x', r x * r x' * ∑ y, a B z y * (a A x y * a A x' y) := by
      simp only [mul_sum]
      rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_sum, mul_pow, sq (∑ i, r i * a A i y), sum_mul_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun x' _ => ?_
      rcases a_zo (G := B) z y with h | h <;> rw [h] <;> ring
    rw [e2]
    have e3 : ∀ x x', ∑ y, a B z y * (a A x y * a A x' y) ≤ ind (x = x') * cr A B x z + 1 := fun x x' => by
      by_cases e : x = x'
      · subst e; simp only [ind, ite_true, one_mul]
        have : ∑ y, a B z y * (a A x y * a A x y) = cr A B x z := by
          rw [cr]; exact sum_congr rfl fun y _ => by rcases a_zo (G := A) x y with h | h <;> rw [h] <;> ring
        linarith
      · simp only [ind, e, ite_false, zero_mul, zero_add]
        calc _ ≤ ∑ y, a A x y * a A y x' := sum_le_sum fun y _ => by
              rw [a_symm y x']; exact mul_le_of_le_one_left (mul_nonneg (a_nonneg _ _) (a_nonneg _ _)) (a_le _ _)
          _ ≤ 1 := by have := hA.cm_zo e; rw [cm] at this; rcases this with h | h <;> simp [h]
    calc _ ≤ ∑ x, ∑ x', r x * r x' * (ind (x = x') * cr A B x z + 1) := sum_le_sum fun x _ => sum_le_sum fun x' _ =>
          mul_le_mul_of_nonneg_left (e3 x x') (mul_nonneg (r0 x) (r0 x'))
      _ = _ := by
          simp only [mul_add, sum_add_distrib, mul_one]
          rw [sq, sum_mul_sum]; congr 1
          refine sum_congr rfl fun x _ => ?_
          simp only [ind, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
          rcases r01 x with h | h <;> simp [h]
  have s3 : β * q * ((∑ x, r x : ℤ) : ℝ) ≤ (σ : ℝ) := by
    simp only [σ]; push_cast; rw [mul_sum]; refine sum_le_sum fun x _ => ?_
    rcases r01 x with h | h
    · rw [h]; simp
    · rw [h]; simpa using hr x h
  have s2' : (σ : ℝ) ^ 2 ≤ (q + 1) * (σ + ((∑ x, r x : ℤ) : ℝ) ^ 2) := by exact_mod_cast s2
  have R0 : (0 : ℝ) ≤ ((∑ x, r x : ℤ) : ℝ) := by exact_mod_cast (sum_nonneg fun x _ => r0 x : (0 : ℤ) ≤ ∑ x, r x)
  generalize ((∑ x, r x : ℤ) : ℝ) = R at *
  generalize (σ : ℝ) = t at *
  have t0 : 0 ≤ t := le_trans (by positivity) s3
  have h1 : (q + 1) * R ^ 2 ≤ t ^ 2 / 4 := by
    have b1 := pow_le_pow_left₀ (by positivity) s3 2
    have b2 := mul_le_mul_of_nonneg_right hq' (mul_nonneg q0 (sq_nonneg R))
    nlinarith [sq_nonneg R]
  have h2 : t ≤ 3 * q := by
    by_contra h
    push Not at h
    nlinarith
  rw [le_div_iff₀ hβ]
  have : q * (R * β) ≤ q * 3 := by linarith
  exact le_of_mul_le_mul_left this (by linarith)

end Quad
end Close
