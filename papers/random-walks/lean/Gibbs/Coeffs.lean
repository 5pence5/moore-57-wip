import Mathlib

/-! Coefficient relations between neighbouring polynomials `G`. -/
namespace Gibbs
open Finset

/-- `[i] = 1 + b + ... + b^(i-1)` -/
noncomputable def qn (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => 1 + b * qn b i

@[simp] lemma qn_zero (b : ℝ) : qn b 0 = 0 := rfl
lemma qn_succ (b : ℝ) (i : ℕ) : qn b (i + 1) = 1 + b * qn b i := rfl
@[simp] lemma qn_one (b : ℝ) : qn b 1 = 1 := by simp [qn_succ]

lemma pow_eq (b : ℝ) (i : ℕ) : b ^ i = 1 + (b - 1) * qn b i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, ih, qn_succ]; ring

lemma qn_succ' (b : ℝ) (i : ℕ) : qn b (i + 1) = qn b i + b ^ i := by
  rw [pow_eq, qn_succ]; ring

lemma qn_nonneg {b : ℝ} (hb : 0 < b) (i : ℕ) : 0 ≤ qn b i := by
  induction i with
  | zero => simp
  | succ i ih => rw [qn_succ]; positivity

lemma qn_succ_pos {b : ℝ} (hb : 0 < b) (i : ℕ) : 0 < qn b (i + 1) := by
  have := qn_nonneg hb i
  rw [qn_succ]; positivity

lemma qn_strictMono {b : ℝ} (hb : 0 < b) : StrictMono (qn b) :=
  strictMono_nat_of_lt_succ fun i => by rw [qn_succ']; have := pow_pos hb i; linarith

/-- coefficients of `G` with parameters `D, B, a, a' = a t` -/
noncomputable def g (b a t B : ℝ) (D : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => g b a t B D i * ((qn b D - qn b i) * (B - a * t * qn b i))
      / (qn b (i + 1) * (1 + a * qn b i))

variable {b a t B : ℝ} {D : ℕ}

lemma g_zero : g b a t B D 0 = 1 := rfl

lemma g_step (hb : 0 < b) (ha : 0 ≤ a) (i : ℕ) :
    g b a t B D (i + 1) * (qn b (i + 1) * (1 + a * qn b i))
      = g b a t B D i * ((qn b D - qn b i) * (B - a * t * qn b i)) := by
  have h1 := qn_succ_pos hb i
  have h2 : 0 < 1 + a * qn b i := by have := qn_nonneg hb i; positivity
  rw [g, div_mul_cancel₀]; positivity

lemma g_vanish (i : ℕ) (hi : D < i) : g b a t B D i = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [g]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · rw [ih h]; simp
    · subst h; simp

lemma g_pos (hb : 0 < b) (ha : 0 ≤ a) (hB : ∀ i, i < D → a * t * qn b i < B)
    (i : ℕ) (hi : i ≤ D) : 0 < g b a t B D i := by
  induction i with
  | zero => simp [g_zero]
  | succ i ih =>
    have h1 := qn_succ_pos hb i
    have h2 : 0 < 1 + a * qn b i := by have := qn_nonneg hb i; positivity
    have h3 := qn_strictMono hb (show i < D by omega)
    have h4 := hB i (by omega)
    have h5 := ih (by omega)
    have h6 : 0 < qn b D - qn b i := by linarith
    have h7 : 0 < B - a * t * qn b i := by linarith
    rw [g]; positivity

/-- (B): `g_i ([D]-[i]) (B - a'[i]) = [D] B b^i h_i` -/
lemma g_h (hb : 0 < b) (ha : 0 ≤ a) (i : ℕ) :
    g b a t B (D + 1) i * ((qn b (D + 1) - qn b i) * (B - a * t * qn b i))
      = qn b (D + 1) * B * b ^ i * g b a (b * t) (B - a * t) D i := by
  induction i with
  | zero => simp [g_zero]
  | succ i ih =>
    have h1 := qn_succ_pos hb i
    have h2 : 0 < 1 + a * qn b i := by have := qn_nonneg hb i; positivity
    have e1 := g_step (t := t) (B := B) (D := D + 1) hb ha i
    have e2 := g_step (t := b * t) (B := B - a * t) (D := D) hb ha i
    have h3 : qn b (i + 1) * (1 + a * qn b i) ≠ 0 := by positivity
    apply mul_right_cancel₀ h3
    rw [ih] at e1
    have q1 := qn_succ b i
    have q2 := qn_succ b D
    calc _ = (g b a t B (D + 1) (i + 1) * (qn b (i + 1) * (1 + a * qn b i)))
            * ((qn b (D + 1) - qn b (i + 1)) * (B - a * t * qn b (i + 1))) := by ring
      _ = qn b (D + 1) * B * b ^ (i + 1) * (g b a (b * t) (B - a * t) D i
            * ((qn b D - qn b i) * (B - a * t - a * (b * t) * qn b i))) := by
          rw [e1, q1, q2]; ring
      _ = _ := by rw [← e2]; ring

/-- (A) -/
lemma g_h' (hb : 0 < b) (ha : 0 ≤ a) (i : ℕ) :
    g b a t B (D + 1) (i + 1) * (qn b (i + 1) * (1 + a * qn b i))
      = qn b (D + 1) * B * b ^ i * g b a (b * t) (B - a * t) D i := by
  rw [g_step hb ha, g_h hb ha]

/-- values -/
noncomputable def ev (f : ℕ → ℝ) (M : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range (M + 1), f i * x ^ i

lemma ev_succ_top {f : ℕ → ℝ} {M : ℕ} (h : f (M + 1) = 0) (x : ℝ) : ev f (M + 1) x = ev f M x := by
  rw [ev, sum_range_succ, h]; simp [ev]

lemma ev_shift (f : ℕ → ℝ) (M : ℕ) (x : ℝ) :
    ev f (M + 1) x = f 0 + x * ev (fun i => f (i + 1)) M x := by
  rw [ev, sum_range_succ', ev, mul_sum, add_comm]
  congr 1
  · simp
  · apply sum_congr rfl; intros; ring

/-- General principle: a coefficient relation gives a relation between values. -/
lemma ev_rel (f u v : ℕ → ℝ) (p q : ℝ) (M : ℕ) (h0 : f 0 = p * u 0)
    (h : ∀ i, f (i + 1) = p * u (i + 1) + q * v i) (hv : v (M + 1) = 0) (x : ℝ) :
    ev f (M + 1) x = p * ev u (M + 1) x + q * x * ev v (M + 1) x := by
  rw [ev_succ_top hv, ev_shift f, ev_shift u, h0]
  have : ev (fun i => f (i + 1)) M x
      = p * ev (fun i => u (i + 1)) M x + q * ev v M x := by
    simp only [ev, mul_sum, ← sum_add_distrib, h]
    apply sum_congr rfl; intros; ring
  rw [this]; ring

/-- `[i] g_i` -/
noncomputable def ng (b a t B : ℝ) (D : ℕ) (i : ℕ) : ℝ := qn b i * g b a t B D i

noncomputable def M1 (b a t B : ℝ) (D : ℕ) : ℝ := B + a * t * qn b (D + 1) - a * t + b * t
noncomputable def R1 (b a t B : ℝ) (D : ℕ) : ℝ :=
  a * (B * qn b (D + 1) * b - B * qn b (D + 1) + B + t * (qn b (D + 1) * a - a + b))
noncomputable def D1 (b a t B : ℝ) (D : ℕ) : ℝ := (B - a * t + b * t) * (qn b (D + 1) * a - a + b)

/-- E1: value of `H` at `b x`. -/
lemma rel1 (hb : 0 < b) (ha : 0 ≤ a) (x : ℝ) :
    qn b (D + 1) * B * ev (g b a t B (D + 1)) (D + 1) x - M1 b a t B D * ev (ng b a t B (D + 1)) (D + 1) x
      = qn b (D + 1) * B * (1 - b * t * x) * ev (g b a (b * t) (B - a * t) D) D (b * x) := by
  have key := ev_rel
    (fun i => qn b (D + 1) * B * g b a t B (D + 1) i - M1 b a t B D * ng b a t B (D + 1) i)
    (fun i => b ^ i * g b a (b * t) (B - a * t) D i) (fun i => b ^ i * g b a (b * t) (B - a * t) D i)
    (qn b (D + 1) * B) (- (qn b (D + 1) * B * (b * t))) D (by simp [ng, g_zero]) ?_
    (by simp [g_vanish]) x
  · have e1 : ev (fun i => b ^ i * g b a (b * t) (B - a * t) D i) (D + 1) x
        = ev (g b a (b * t) (B - a * t) D) D (b * x) := by
      rw [ev_succ_top (by simp [g_vanish])]
      apply sum_congr rfl; intros; rw [mul_pow]; ring
    have e2 : ev (fun i => qn b (D + 1) * B * g b a t B (D + 1) i - M1 b a t B D * ng b a t B (D + 1) i) (D + 1) x
        = qn b (D + 1) * B * ev (g b a t B (D + 1)) (D + 1) x
          - M1 b a t B D * ev (ng b a t B (D + 1)) (D + 1) x := by
      simp only [ev, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl; intros; ring
    rw [e1, e2] at key
    rw [key]; ring
  · intro i
    have h1 := g_h (t := t) (B := B) (D := D) hb ha (i + 1)
    have h2 := g_h' (t := t) (B := B) (D := D) hb ha i
    simp only [ng, M1]
    have q1 := qn_succ b i
    have : qn b (D + 1) * B * (b ^ (i + 1) * g b a (b * t) (B - a * t) D (i + 1))
        + -(qn b (D + 1) * B * (b * t)) * (b ^ i * g b a (b * t) (B - a * t) D i)
        = g b a t B (D + 1) (i + 1) * ((qn b (D + 1) - qn b (i + 1)) * (B - a * t * qn b (i + 1)))
        - b * t * (g b a t B (D + 1) (i + 1) * (qn b (i + 1) * (1 + a * qn b i))) := by
      rw [h1, h2]; ring
    rw [this, q1]; ring

/-- E2: `G` from `H`. -/
lemma rel2 (hb : 0 < b) (ha : 0 ≤ a) : ∃ Q : ℝ, ∀ x : ℝ,
    D1 b a t B D * ev (g b a t B (D + 1)) (D + 1) x
      = (D1 b a t B D + Q * x) * ev (g b a (b * t) (B - a * t) D) D x
        + R1 b a t B D * (1 - b * t * x) * ev (ng b a (b * t) (B - a * t) D) D x := by
  set E := qn b (D + 1) with hE
  refine ⟨B^2*E*b - B^2*E + B^2 + B*E^2*a*b*t - B*E^2*a*t - 2*B*E*a*b*t + 3*B*E*a*t + B*E*b^2*t
    - B*E*b*t - 2*B*a*t + B*b*t + E^2*a^2*t^2 - 2*E*a^2*t^2 + E*a*b*t^2 + a^2*t^2 - a*b*t^2, ?_⟩
  intro x
  set Q := B^2*E*b - B^2*E + B^2 + B*E^2*a*b*t - B*E^2*a*t - 2*B*E*a*b*t + 3*B*E*a*t + B*E*b^2*t
    - B*E*b*t - 2*B*a*t + B*b*t + E^2*a^2*t^2 - 2*E*a^2*t^2 + E*a*b*t^2 + a^2*t^2 - a*b*t^2 with hQ
  set h := g b a (b * t) (B - a * t) D with hh
  have key := ev_rel (fun i => D1 b a t B D * g b a t B (D + 1) i)
    (fun i => (D1 b a t B D + R1 b a t B D * qn b i) * h i)
    (fun i => (Q - R1 b a t B D * (b * t) * qn b i) * h i) 1 1 D (by simp [g_zero, hh]) ?_
    (by simp [hh, g_vanish]) x
  · have hv : h (D + 1) = 0 := by simp [hh, g_vanish]
    rw [ev_succ_top (f := fun i => (D1 b a t B D + R1 b a t B D * qn b i) * h i) (by simp [hv]),
      ev_succ_top (f := fun i => (Q - R1 b a t B D * (b * t) * qn b i) * h i) (by simp [hv])] at key
    have e : ∀ p q : ℝ, ev (fun i => (p + q * qn b i) * h i) D x
        = p * ev h D x + q * ev (ng b a (b * t) (B - a * t) D) D x := by
      intro p q
      simp only [ev, mul_sum, ← sum_add_distrib, ng]
      apply sum_congr rfl; intros; rw [hh]; ring
    have e2 : (fun i => (Q - R1 b a t B D * (b * t) * qn b i) * h i)
        = (fun i => (Q + (-(R1 b a t B D * (b * t))) * qn b i) * h i) := by funext i; ring
    rw [e2, e, e] at key
    have e3 : ev (fun i => D1 b a t B D * g b a t B (D + 1) i) (D + 1) x
        = D1 b a t B D * ev (g b a t B (D + 1)) (D + 1) x := by
      simp only [ev, mul_sum]; apply sum_congr rfl; intros; ring
    rw [e3] at key
    rw [key]; ring
  · intro i
    have h1 := qn_succ_pos hb i
    have h2 : 0 < 1 + a * qn b i := by have := qn_nonneg hb i; positivity
    have h3 : b * (qn b (i + 1) * (1 + a * qn b i)) ≠ 0 := by positivity
    have e1 := g_h' (t := t) (B := B) (D := D) hb ha i
    have e2 := g_step (t := b * t) (B := B - a * t) (D := D) hb ha i
    rw [← hh] at e1 e2
    rw [← hE] at e1
    apply mul_right_cancel₀ h3
    have q2 : b * qn b D = E - 1 := by rw [hE, qn_succ]; ring
    have l1 : D1 b a t B D * g b a t B (D + 1) (i + 1) * (b * (qn b (i + 1) * (1 + a * qn b i)))
        = D1 b a t B D * b * (E * B * (1 + (b - 1) * qn b i) * h i) := by
      rw [← pow_eq, ← e1]; ring
    have l2 : (1 * ((D1 b a t B D + R1 b a t B D * qn b (i + 1)) * h (i + 1))
        + 1 * ((Q - R1 b a t B D * (b * t) * qn b i) * h i)) * (b * (qn b (i + 1) * (1 + a * qn b i)))
        = (D1 b a t B D + R1 b a t B D * qn b (i + 1)) * (h i * ((b * qn b D - b * qn b i)
            * (B - a * t - a * (b * t) * qn b i)))
        + ((Q - R1 b a t B D * (b * t) * qn b i) * h i) * (b * (qn b (i + 1) * (1 + a * qn b i))) := by
      have := congrArg (fun z => (D1 b a t B D + R1 b a t B D * qn b (i + 1)) * b * z) e2
      beta_reduce at this
      linear_combination this
    rw [l1, l2, q2, qn_succ b i, hQ, D1, R1, ← hE]
    ring

/-- E3: `NG` from `G` and `H`. -/
lemma rel3 (hb : 0 < b) (ha : 0 ≤ a) (x : ℝ) :
    R1 b a t B D * ev (ng b a t B (D + 1)) (D + 1) x
      = qn b (D + 1) * B * (b * (a + 1 - b)) * ev (g b a t B (D + 1)) (D + 1) x
        - qn b (D + 1) * B * (b * (a + 1 - b) - b ^ (D + 1) * (B * (b - 1) + a * t) * x)
          * ev (g b a (b * t) (B - a * t) D) D x := by
  set E := qn b (D + 1) with hE
  set h := g b a (b * t) (B - a * t) D with hh
  have hp : b ^ (D + 1) = 1 + (b - 1) * E := pow_eq _ _
  have key := ev_rel (fun i => R1 b a t B D * ng b a t B (D + 1) i
      - E * B * (b * (a + 1 - b)) * g b a t B (D + 1) i) h h
    (- (E * B * (b * (a + 1 - b)))) (E * B * (b ^ (D + 1) * (B * (b - 1) + a * t))) D
    (by simp [ng, g_zero, hh]) ?_ (by simp [hh, g_vanish]) x
  · rw [ev_succ_top (f := h) (by simp [hh, g_vanish])] at key
    have e3 : ev (fun i => R1 b a t B D * ng b a t B (D + 1) i
        - E * B * (b * (a + 1 - b)) * g b a t B (D + 1) i) (D + 1) x
        = R1 b a t B D * ev (ng b a t B (D + 1)) (D + 1) x
          - E * B * (b * (a + 1 - b)) * ev (g b a t B (D + 1)) (D + 1) x := by
      simp only [ev, mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intros; ring
    rw [e3] at key
    linear_combination key
  · intro i
    have h1 := qn_succ_pos hb i
    have h2 : 0 < 1 + a * qn b i := by have := qn_nonneg hb i; positivity
    have h3 : b * (qn b (i + 1) * (1 + a * qn b i)) ≠ 0 := by positivity
    have e1 := g_h' (t := t) (B := B) (D := D) hb ha i
    have e2 := g_step (t := b * t) (B := B - a * t) (D := D) hb ha i
    rw [← hh] at e1 e2
    rw [← hE] at e1
    apply mul_right_cancel₀ h3
    have q2 : b * qn b D = E - 1 := by rw [hE, qn_succ]; ring
    have l1 : (R1 b a t B D * ng b a t B (D + 1) (i + 1)
        - E * B * (b * (a + 1 - b)) * g b a t B (D + 1) (i + 1)) * (b * (qn b (i + 1) * (1 + a * qn b i)))
        = (R1 b a t B D * qn b (i + 1) - E * B * (b * (a + 1 - b))) * b
          * (E * B * (1 + (b - 1) * qn b i) * h i) := by
      rw [← pow_eq, ← e1, ng]; ring
    have l2 : (-(E * B * (b * (a + 1 - b))) * h (i + 1)
        + E * B * (b ^ (D + 1) * (B * (b - 1) + a * t)) * h i) * (b * (qn b (i + 1) * (1 + a * qn b i)))
        = -(E * B * (b * (a + 1 - b))) * (h i * ((b * qn b D - b * qn b i)
            * (B - a * t - a * (b * t) * qn b i)))
        + E * B * (b ^ (D + 1) * (B * (b - 1) + a * t)) * h i * (b * (qn b (i + 1) * (1 + a * qn b i))) := by
      have := congrArg (fun z => (-(E * B * (b * (a + 1 - b)))) * b * z) e2
      beta_reduce at this
      linear_combination this
    rw [l1, l2, q2, hp, qn_succ b i, R1, ← hE]
    ring

end Gibbs
