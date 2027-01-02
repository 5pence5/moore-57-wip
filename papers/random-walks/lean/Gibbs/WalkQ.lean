import Gibbs.Walk

/-! Simple random walk on a graph with classical parameters `(d, b, α, β)`, `b > 1`:
Grassmann graphs (`α ≥ b`) and bilinear forms graphs (`α = b - 1`). -/
namespace Gibbs
open Finset

/-! ### Products with at most one negative factor -/

lemma prod_le_one_of {s : Finset ℕ} {x : ℕ → ℝ} (h1 : ∀ k ∈ s, x k ≤ 1)
    (h2 : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ≤ 0 → 0 < x j) : ∏ k ∈ s, x k ≤ 1 := by
  by_cases h : ∀ k ∈ s, 0 < x k
  · exact prod_le_one₀ (fun k hk => (h k hk).le) h1
  · push Not at h
    obtain ⟨i, hi, hx⟩ := h
    rw [← mul_prod_erase s x hi]
    have : 0 ≤ ∏ k ∈ s.erase i, x k := prod_nonneg fun j hj =>
      (h2 i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm hx).le
    nlinarith

/-- One step of the walk on distance counts. -/
noncomputable def stq (d : ℕ) (b α β : ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i = 0 then 0 else bb b α β d (i - 1) * f (i - 1)) + cc b α (i + 1) * f (i + 1)
    + (bb b α β d 0 - bb b α β d i - cc b α i) * f i

lemma ws_scale (t : ℕ → ℝ) (d : ℕ) (c y : ℝ) :
    w0 t d (c * y) = ws (fun i => c ^ i) (cf t d) d y := by
  rw [w0, ws, ws]; apply sum_congr rfl; intros; rw [mul_pow]; ring

lemma bcc (b α : ℝ) (i : ℕ) : b * cc b α i = (b - α) * qn b i + α * qn b i ^ 2 := by
  rcases i with _ | i
  · simp [cc]
  · rw [cc, Nat.add_sub_cancel, qn_succ]; ring

/-- The step in terms of the values at `y`, `b y`, `b² y`. -/
lemma stq_ev (d : ℕ) {b : ℝ} (hb : 1 < b) (α β : ℝ) (t : ℕ → ℝ) (y : ℝ) :
    b * (b - 1) ^ 2 * (y * ev (stq d b α β (cf t d)) d y) =
      b * (b - 1) ^ 2 * y ^ 2 * (qn b d * β) * w0 t d y
      - b * (b - 1) * y * (y - 1) * (qn b d * α + β) * (w0 t d (b * y) - w0 t d y)
      + b * y * (y - 1) * α * (w0 t d (b ^ 2 * y) - 2 * w0 t d (b * y) + w0 t d y)
      + (1 - y) * ((b - α) * (b - 1) * (w0 t d (b * y) - w0 t d y)
        + α * (w0 t d (b ^ 2 * y) - 2 * w0 t d (b * y) + w0 t d y)) := by
  set f := cf t d with hf
  have ft : f (d + 1) = 0 := cf_top t d _ (by omega)
  have up : ∑ i ∈ range (d + 1), (if i = 0 then 0 else bb b α β d (i - 1) * f (i - 1)) * y ^ i
      = ∑ i ∈ range (d + 1), y * (bb b α β d i * (f i * y ^ i)) := by
    rw [sum_range_succ', sum_range_succ]
    have : bb b α β d d = 0 := by simp [bb]
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ite_true, zero_mul, add_zero, mul_zero, this]
    apply sum_congr rfl; intros; rw [pow_succ]; ring
  have dn : y * ∑ i ∈ range (d + 1), cc b α (i + 1) * f (i + 1) * y ^ i
      = ∑ i ∈ range (d + 1), cc b α i * (f i * y ^ i) := by
    rw [sum_range_succ, ft, sum_range_succ' (fun i : ℕ => cc b α i * (f i * y ^ i))]
    have : cc b α 0 = 0 := by simp [cc]
    simp only [mul_zero, zero_mul, add_zero, mul_sum, this]
    apply sum_congr rfl; intros; rw [pow_succ]; ring
  have e : ev (stq d b α β f) d y
      = ∑ i ∈ range (d + 1), (if i = 0 then 0 else bb b α β d (i - 1) * f (i - 1)) * y ^ i
        + ∑ i ∈ range (d + 1), cc b α (i + 1) * f (i + 1) * y ^ i
        + ∑ i ∈ range (d + 1), (bb b α β d 0 - bb b α β d i - cc b α i) * f i * y ^ i := by
    rw [← sum_add_distrib, ← sum_add_distrib, ev]; apply sum_congr rfl; intros; rw [stq]; ring
  have z0 : w0 t d y = ∑ i ∈ range (d + 1), f i * y ^ i := by
    rw [w0, ws]; apply sum_congr rfl; intros; ring
  have z1 : w0 t d (b * y) - w0 t d y = ∑ i ∈ range (d + 1), (b - 1) * qn b i * (f i * y ^ i) := by
    rw [ws_scale, z0, ws, ← sum_sub_distrib]; apply sum_congr rfl; intro i _; rw [pow_eq b i]; ring
  have z2 : w0 t d (b ^ 2 * y) - 2 * w0 t d (b * y) + w0 t d y
      = ∑ i ∈ range (d + 1), ((b - 1) * qn b i) ^ 2 * (f i * y ^ i) := by
    rw [ws_scale, ws_scale, z0, ws, ws, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; rw [← pow_mul, mul_comm 2 i, pow_mul, pow_eq b i]; ring
  rw [e, mul_add y, mul_add y, dn, up, z1, z2, z0]
  simp only [mul_sum, mul_add, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  have h := bcc b α i
  simp only [bb, qn_zero] at *
  linear_combination ((b - 1) ^ 2 * (1 - y) * (f i * y ^ i)) * h

/-! ### The ratios `ρ_k = z_k(b y) / z_k(y)` -/

/-- near zeros have `ρ > b`, far ones `0 < ρ < 1`, and at most one factor of each product is `≤ 0` -/
structure Ratios (b : ℝ) (d m : ℕ) (ρ : ℕ → ℝ) : Prop where
  md : m < d
  near : ∀ k ≤ m, b < ρ k
  far : ∀ k, m < k → k < d → 0 < ρ k ∧ ρ k < 1
  h_far : ∀ k, m + 1 < k → k < d → 0 < (b + 1) * ρ k - b
  g_near : ∀ k < m, 0 < b + 1 - ρ k
  g_far : ∀ j, m + j + 2 < d → (b + 1 - ρ (m + j + 2)) * (b ^ (j + 2) - 1) ≤ b ^ (j + 3) - 1

lemma Ratios.pos {b : ℝ} {d m : ℕ} {ρ : ℕ → ℝ} (h : Ratios b d m ρ) (hb : 1 < b) {k : ℕ} (hk : k < d) :
    0 < ρ k := by
  rcases Nat.lt_or_ge m k with h' | h'
  · exact (h.far k h' hk).1
  · linarith [h.near k h']

lemma Ratios.sq {b : ℝ} {d m : ℕ} {ρ : ℕ → ℝ} (h : Ratios b d m ρ) (hb : 1 < b) {k : ℕ} (hk : k < d) :
    0 ≤ (ρ k - 1) * (ρ k - b) := by
  rcases Nat.lt_or_ge m k with h' | h'
  · have := (h.far k h' hk).2; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have := h.near k h'; exact mul_nonneg (by linarith) (by linarith)

/-- `f(b² y) f(y) ≤ f(b y)²` -/
lemma Ratios.sq_bound {b : ℝ} {d m : ℕ} {ρ : ℕ → ℝ} (h : Ratios b d m ρ) (hb : 1 < b) :
    ∏ k ∈ range d, ((b + 1) * ρ k - b) ≤ (∏ k ∈ range d, ρ k) ^ 2 := by
  have p : 0 < (∏ k ∈ range d, ρ k) ^ 2 := by
    have := prod_pos fun k hk => h.pos hb (mem_range.mp hk); positivity
  rw [← div_le_one p, ← prod_pow, ← prod_div_distrib]
  apply prod_le_one_of
  · intro k hk
    have a := h.pos hb (mem_range.mp hk)
    have := h.sq hb (mem_range.mp hk)
    rw [div_le_one (by positivity)]; nlinarith
  · have key : ∀ j < d, j ≠ m + 1 → 0 < ((b + 1) * ρ j - b) / ρ j ^ 2 := by
      intro j hj hne
      have a := h.pos hb hj
      refine div_pos ?_ (by positivity)
      rcases Nat.lt_or_ge m j with h' | h'
      · exact h.h_far j (by omega) hj
      · have := h.near j h'; nlinarith
    intro i hi j hj hij hx
    have : i = m + 1 := by by_contra hc; linarith [key i (mem_range.mp hi) hc]
    exact key j (mem_range.mp hj) (by omega)

/-- `f(y / b) f(b y) ≤ f(y)²` -/
lemma Ratios.inv_bound {b : ℝ} {d m : ℕ} {ρ : ℕ → ℝ} (h : Ratios b d m ρ) (hb : 1 < b) :
    (∏ k ∈ range d, ((b + 1 - ρ k) / b)) * ∏ k ∈ range d, ρ k ≤ 1 := by
  rw [← prod_mul_distrib]
  have b0 : 0 < b := by linarith
  apply prod_le_one_of
  · intro k hk
    have := h.sq hb (mem_range.mp hk)
    rw [div_mul_eq_mul_div, div_le_one b0]; nlinarith
  · intro i hi j hj hij hx
    have key : ∀ k < d, k ≠ m → 0 < (b + 1 - ρ k) / b * ρ k := by
      intro k hk hne
      have a := h.pos hb hk
      refine mul_pos (div_pos ?_ b0) a
      rcases Nat.lt_or_ge m k with h' | h'
      · linarith [(h.far k h' hk).2]
      · exact h.g_near k (by omega)
    have : i = m := by by_contra hc; linarith [key i (mem_range.mp hi) hc]
    exact key j (mem_range.mp hj) (by omega)

lemma near_prod {b : ℝ} (hb : 1 < b) {ρ : ℕ → ℝ} : ∀ m, (∀ k ≤ m, b < ρ k) → b ≤ ∏ k ∈ range (m + 1), ρ k := by
  intro m; induction m with
  | zero => intro h; simpa using (h 0 le_rfl).le
  | succ m ih =>
    intro h
    have a := ih fun k hk => h k (by omega)
    have c := h (m + 1) le_rfl
    rw [prod_range_succ]; nlinarith

lemma far_prod {b : ℝ} (hb : 1 < b) {σ : ℕ → ℝ} : ∀ e, (∀ k < e, 0 < σ k ∧ σ k < 1) →
    0 < ∏ k ∈ range e, σ k ∧ ∏ k ∈ range e, σ k ≤ 1 ∧
      ∏ k ∈ range e, σ k + b * (1 - ∏ k ∈ range e, σ k) ≤ ∏ k ∈ range e, (σ k + b * (1 - σ k)) := by
  intro e; induction e with
  | zero => intro _; simp
  | succ e ih =>
    intro h
    obtain ⟨a1, a2, a3⟩ := ih fun k hk => h k (by omega)
    obtain ⟨c1, c2⟩ := h e (by omega)
    rw [prod_range_succ, prod_range_succ]
    set q := ∏ k ∈ range e, σ k
    refine ⟨by positivity, by nlinarith, ?_⟩
    have h1 : 0 < σ e + b * (1 - σ e) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right a3 h1.le
    have h3 : 0 ≤ b * (b - 1) * ((1 - q) * (1 - σ e)) :=
      mul_nonneg (by nlinarith) (mul_nonneg (by linarith) (by linarith))
    nlinarith

/-- the sharper bound used when `α = b - 1` -/
lemma Ratios.lin_bound {b : ℝ} {d m : ℕ} {ρ : ℕ → ℝ} (h : Ratios b d m ρ) (hb : 1 < b)
    (hl : (2 * b - 1) * ∏ k ∈ range d, ρ k ≤ b ^ 2) :
    ∏ k ∈ range d, ((b + 1) * ρ k - b) ≤ ∏ k ∈ range d, ρ k := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt h.md
  rw [show m + e + 1 = m + 1 + e by omega, prod_range_add] at hl
  rw [show m + e + 1 = m + 1 + e by omega, prod_range_add _ (m + 1) e, prod_range_add _ (m + 1) e]
  have pb := near_prod hb m h.near
  have hσ : ∀ k < e, 0 < ρ (m + 1 + k) ∧ ρ (m + 1 + k) < 1 := fun k hk => h.far _ (by omega) (by omega)
  obtain ⟨q0, q1, qv⟩ := far_prod (σ := fun k => ρ (m + 1 + k)) hb e hσ
  have N0 : 0 < ∏ k ∈ range (m + 1), ((b + 1) * ρ k - b) := prod_pos fun k hk => by
    have := h.near k (by have := mem_range.mp hk; omega); nlinarith
  have N1 : ∏ k ∈ range (m + 1), ((b + 1) * ρ k - b) ≤ (∏ k ∈ range (m + 1), ρ k) ^ 2 := by
    rw [← prod_pow]
    apply prod_le_prod₀
    · intro k hk
      have := h.near k (by have := mem_range.mp hk; omega); nlinarith
    · intro k hk
      have := h.near k (by have := mem_range.mp hk; omega); nlinarith
  have F1 : (∏ k ∈ range e, ((b + 1) * ρ (m + 1 + k) - b))
      * ∏ k ∈ range e, (ρ (m + 1 + k) + b * (1 - ρ (m + 1 + k))) ≤ (∏ k ∈ range e, ρ (m + 1 + k)) ^ 2 := by
    rw [← prod_mul_distrib, ← prod_pow]
    have P0 : 0 < ∏ k ∈ range e, ρ (m + 1 + k) ^ 2 := prod_pos fun k hk => by
      have := (hσ k (mem_range.mp hk)).1; positivity
    rw [← div_le_one P0, ← prod_div_distrib]
    apply prod_le_one_of
    · intro k hk
      obtain ⟨a1, a2⟩ := hσ k (mem_range.mp hk)
      rw [div_le_one (by positivity)]
      have : 0 ≤ b ^ 2 * (1 - ρ (m + 1 + k)) ^ 2 := by positivity
      nlinarith
    · intro i hi j hj hij hx
      have key : ∀ k < e, k ≠ 0 → 0 < ((b + 1) * ρ (m + 1 + k) - b) * (ρ (m + 1 + k) + b * (1 - ρ (m + 1 + k)))
          / ρ (m + 1 + k) ^ 2 := by
        intro k hk hne
        obtain ⟨a1, a2⟩ := hσ k hk
        have := h.h_far (m + 1 + k) (by omega) (by omega)
        have : 0 < ρ (m + 1 + k) + b * (1 - ρ (m + 1 + k)) := by nlinarith
        positivity
      have : i = 0 := by by_contra hc; linarith [key i (mem_range.mp hi) hc]
      exact key j (mem_range.mp hj) (by omega)
  set p := ∏ k ∈ range (m + 1), ρ k
  set q := ∏ k ∈ range e, ρ (m + 1 + k)
  set N := ∏ k ∈ range (m + 1), ((b + 1) * ρ k - b)
  set Fh := ∏ k ∈ range e, ((b + 1) * ρ (m + 1 + k) - b)
  set W := ∏ k ∈ range e, (ρ (m + 1 + k) + b * (1 - ρ (m + 1 + k)))
  have p0 : 0 < p := by linarith
  rcases le_or_gt Fh 0 with hF | hF
  · have := mul_nonneg N0.le (neg_nonneg.mpr hF)
    have := mul_pos p0 q0
    linarith
  · have W1 : 0 < q + b * (1 - q) := by nlinarith
    have h1 : Fh * (q + b * (1 - q)) ≤ q ^ 2 := (mul_le_mul_of_nonneg_left qv hF.le).trans F1
    have h2 : p * q ≤ q + b * (1 - q) := by
      have : b * q ≤ p * q := mul_le_mul_of_nonneg_right pb q0.le
      have : b * (p * q + (b - 1) * q) ≤ b * b := by nlinarith
      have := le_of_mul_le_mul_left this (by linarith : (0 : ℝ) < b)
      nlinarith
    have h3 : N * Fh ≤ p ^ 2 * Fh := mul_le_mul_of_nonneg_right N1 hF.le
    have h4 : p ^ 2 * Fh * (q + b * (1 - q)) ≤ p * q * (q + b * (1 - q)) := by
      have a1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ p ^ 2)
      have a2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ p * q)
      nlinarith
    exact h3.trans (le_of_mul_le_mul_right h4 W1)

lemma tele {b : ℝ} (hb : 1 < b) {x : ℕ → ℝ} : ∀ n, (∀ j < n, 0 ≤ x j ∧ b * x j * (b ^ (j + 2) - 1) ≤ b ^ (j + 3) - 1) →
    0 ≤ ∏ j ∈ range n, x j ∧ (∏ j ∈ range n, x j) * (b ^ n * (b ^ 2 - 1)) ≤ b ^ (n + 2) - 1 := by
  intro n; induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    obtain ⟨a1, a2⟩ := ih fun j hj => h j (by omega)
    obtain ⟨c1, c2⟩ := h n (by omega)
    rw [prod_range_succ]
    refine ⟨by positivity, ?_⟩
    set R := ∏ j ∈ range n, x j
    have h1 := mul_le_mul_of_nonneg_right a2 (mul_nonneg (by linarith : 0 ≤ b) c1)
    have e1 : R * x n * (b ^ (n + 1) * (b ^ 2 - 1)) = R * (b ^ n * (b ^ 2 - 1)) * (b * x n) := by rw [pow_succ]; ring
    rw [e1]; refine h1.trans ?_
    have e2 : b ^ (n + 1 + 2) - 1 = b ^ (n + 3) - 1 := by ring
    rw [e2]; linarith

/-- the sharper bound at `y / b` used when `α = b - 1` -/
lemma Ratios.inv_sharp {b : ℝ} {d m : ℕ} {ρ : ℕ → ℝ} (h : Ratios b d m ρ) (hb : 1 < b)
    (hl : ∏ k ∈ range d, ρ k ≤ b) :
    (∏ k ∈ range d, ((b + 1 - ρ k) / b)) * ((b ^ 2 - 1) * b) ≤ b ^ 2 + b - ∏ k ∈ range d, ρ k := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt h.md
  have b0 : 0 < b := by linarith
  have b2 : 0 < b ^ 2 - 1 := by nlinarith
  rw [show m + e + 1 = m + 1 + e by omega, prod_range_add] at hl
  rw [show m + e + 1 = m + 1 + e by omega, prod_range_add _ (m + 1) e, prod_range_add _ (m + 1) e]
  have pb := near_prod hb m h.near
  have hσ : ∀ k < e, 0 < ρ (m + 1 + k) ∧ ρ (m + 1 + k) < 1 := fun k hk => h.far _ (by omega) (by omega)
  obtain ⟨q0, q1, -⟩ := far_prod (σ := fun k => ρ (m + 1 + k)) hb e hσ
  have N1 : (∏ k ∈ range (m + 1), ((b + 1 - ρ k) / b)) * ∏ k ∈ range (m + 1), ρ k ≤ 1 := by
    rw [← prod_mul_distrib]
    apply prod_le_one_of
    · intro k hk
      have := h.near k (by have := mem_range.mp hk; omega)
      rw [div_mul_eq_mul_div, div_le_one b0]; nlinarith
    · intro i hi j hj hij hx
      have key : ∀ k < m, 0 < (b + 1 - ρ k) / b * ρ k := by
        intro k hk
        have a := h.near k hk.le
        exact mul_pos (div_pos (h.g_near k hk) b0) (by linarith)
      have i1 := mem_range.mp hi
      have j1 := mem_range.mp hj
      have : i = m := by by_contra hc; linarith [key i (by omega)]
      exact key j (by omega)
  have F0 : 0 ≤ ∏ k ∈ range e, ((b + 1 - ρ (m + 1 + k)) / b) := prod_nonneg fun k hk => by
    have := (hσ k (mem_range.mp hk)).2; exact div_nonneg (by linarith) b0.le
  have F1 : (∏ k ∈ range e, ((b + 1 - ρ (m + 1 + k)) / b)) * (b ^ 2 - 1)
      ≤ (b + 1 - ∏ k ∈ range e, ρ (m + 1 + k)) * b := by
    rcases e with _ | n
    · simp; nlinarith
    · obtain ⟨T0, T1⟩ := tele (x := fun j => (b + 1 - ρ (m + 1 + (j + 1))) / b) hb n (by
        intro j hj
        have a := hσ (j + 1) (by omega)
        refine ⟨div_nonneg (by linarith) b0.le, ?_⟩
        have := h.g_far j (by omega)
        rw [show m + 1 + (j + 1) = m + j + 2 by omega, mul_div_cancel₀ _ b0.ne']
        exact this)
      have q2 : ∏ k ∈ range (n + 1), ρ (m + 1 + k) ≤ ρ (m + 1) := by
        rw [prod_range_succ']
        have := (far_prod (σ := fun k => ρ (m + 1 + (k + 1))) hb n (fun k hk => hσ (k + 1) (by omega))).2.1
        have a := (hσ 0 (by omega)).1
        simp only [add_zero] at a ⊢
        nlinarith
      rw [prod_range_succ']
      simp only [add_zero]
      set T := ∏ j ∈ range n, ((b + 1 - ρ (m + 1 + (j + 1))) / b)
      have pn : 0 < b ^ n := by positivity
      have T2 : T * (b ^ 2 - 1) ≤ b ^ 2 := by
        have : b ^ n * (T * (b ^ 2 - 1)) ≤ b ^ n * b ^ 2 := by rw [← pow_add]; linarith
        exact le_of_mul_le_mul_left this pn
      have c0 : 0 ≤ (b + 1 - ρ (m + 1)) / b := by
        have := (hσ 0 (by omega)).2; simp only [add_zero] at this
        exact div_nonneg (by linarith) b0.le
      calc T * ((b + 1 - ρ (m + 1)) / b) * (b ^ 2 - 1) = T * (b ^ 2 - 1) * ((b + 1 - ρ (m + 1)) / b) := by ring
        _ ≤ b ^ 2 * ((b + 1 - ρ (m + 1)) / b) := mul_le_mul_of_nonneg_right T2 c0
        _ = (b + 1 - ρ (m + 1)) * b := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) b0.le
  set p := ∏ k ∈ range (m + 1), ρ k
  set q := ∏ k ∈ range e, ρ (m + 1 + k)
  set N := ∏ k ∈ range (m + 1), ((b + 1 - ρ k) / b)
  set Fg := ∏ k ∈ range e, ((b + 1 - ρ (m + 1 + k)) / b)
  have p0 : 0 < p := by linarith
  rcases le_or_gt N 0 with hN | hN
  · have := mul_nonneg (mul_nonneg (neg_nonneg.mpr hN) F0) (mul_nonneg b2.le b0.le)
    nlinarith
  · have h1 : N * Fg * ((b ^ 2 - 1) * b) ≤ N * ((b + 1 - q) * b ^ 2) := by
      have := mul_le_mul_of_nonneg_left F1 (mul_nonneg hN.le b0.le)
      nlinarith
    have h2 : (b + 1 - q) * b ^ 2 ≤ p * (b ^ 2 + b - p * q) := by
      have : 0 ≤ (p - b) * (b ^ 2 + b - p * q - q * b) :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 hN.le
    have h4 : 0 ≤ b ^ 2 + b - p * q := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right N1 h4
    nlinarith

/-! ### Biases with odds decreasing by factors more than `b` -/

def Spaced (b : ℝ) (t : ℕ → ℝ) : Prop := ∀ k, b * (t (k + 1) * (1 - t k)) < t k * (1 - t (k + 1))

lemma Spaced.next {b : ℝ} (hb : 1 < b) {t : ℕ → ℝ} (ht : ∀ k, 0 < t k ∧ t k < 1) (hs : Spaced b t)
    {y : ℝ} {k : ℕ} (h : 0 ≤ z t y k) : 0 < z t (b * y) (k + 1) := by
  rw [z] at *
  have a := (ht k).1
  have c := (ht (k + 1)).1
  have : 0 < t k * (1 - t (k + 1) + t (k + 1) * (b * y)) := by
    have := hs k
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ b) c.le) h
    nlinarith
  exact pos_of_mul_pos_right this a.le

lemma Spaced.anti {b : ℝ} (hb : 1 < b) {t : ℕ → ℝ} (ht : ∀ k, 0 < t k ∧ t k < 1) (hs : Spaced b t) :
    StrictAnti t := by
  apply strictAnti_nat_of_succ_lt; intro k
  have a := (ht k).1; have a' := (ht k).2
  have c := (ht (k + 1)).1
  have := hs k
  have : t (k + 1) * (1 - t k) ≤ b * (t (k + 1) * (1 - t k)) := by
    have := mul_nonneg c.le (by linarith : 0 ≤ 1 - t k); nlinarith
  nlinarith

lemma z_b (b : ℝ) (t : ℕ → ℝ) (y : ℝ) (k : ℕ) : z t (b ^ 2 * y) k = (b + 1) * z t (b * y) k - b * z t y k := by
  simp only [z]; ring

lemma far_g {b r a A : ℝ} (hb : 1 < b) (hr : 0 < r) (j : ℕ) (ha : b ^ (j + 2) * r ≤ a) (hA : 0 < A) :
    (b + 1 - A * (a - b * r) / (A * (a - r))) * (b ^ (j + 2) - 1) ≤ b ^ (j + 3) - 1 := by
  have p1 : 1 < b ^ (j + 2) := one_lt_pow₀ hb (by omega)
  have a1 : 0 < a - r := by nlinarith
  rw [mul_div_mul_left _ _ hA.ne', show b + 1 - (a - b * r) / (a - r) = (b * a - r) / (a - r) by field_simp; ring,
    div_mul_eq_mul_div, div_le_iff₀ a1, show b ^ (j + 3) = b * b ^ (j + 2) by ring]
  nlinarith

/-- the ratios have the right shape -/
lemma ratios_of {b : ℝ} (hb : 1 < b) {t : ℕ → ℝ} (ht : ∀ k, 0 < t k ∧ t k < 1) (hs : Spaced b t)
    {y : ℝ} (hy : y < 0) {d m : ℕ} (md : m < d) (h1 : ∀ k ≤ m, z t y k < 0)
    (h2 : ∀ k, m < k → k < d → 0 < z t y k) (hl : 0 < ∏ k ∈ range d, z t (b * y) k / z t y k) :
    Ratios b d m fun k => z t (b * y) k / z t y k := by
  have b0 : 0 < b := by linarith
  have e1 : ∀ k, z t (b * y) k - z t y k < 0 := fun k => by
    have : z t (b * y) k - z t y k = t k * (b - 1) * y := by simp only [z]; ring
    rw [this]; exact mul_neg_of_pos_of_neg (mul_pos (ht k).1 (by linarith)) hy
  have e2 : ∀ k, z t (b * y) k - b * z t y k < 0 := fun k => by
    have : z t (b * y) k - b * z t y k = -((b - 1) * (1 - t k)) := by simp only [z]; ring
    rw [this]; have := mul_pos (by linarith : 0 < b - 1) (by linarith [(ht k).2] : 0 < 1 - t k); linarith
  have near : ∀ k ≤ m, b < z t (b * y) k / z t y k := fun k hk => by
    rw [lt_div_iff_of_neg (h1 k hk)]; linarith [e2 k]
  have w2 : ∀ k, m + 1 < k → k < d → 0 < z t (b * y) k := fun k hk hd => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact hs.next hb ht (h2 j (by omega) (by omega)).le
  have w1 : m + 1 < d → 0 < z t (b * y) (m + 1) := fun hd => by
    rw [← mul_prod_erase _ _ (mem_range.mpr hd)] at hl
    have : 0 < ∏ k ∈ (range d).erase (m + 1), z t (b * y) k / z t y k := prod_pos fun k hk => by
      have k1 := mem_range.mp (mem_of_mem_erase hk)
      have k2 := ne_of_mem_erase hk
      rcases Nat.lt_or_ge m k with h | h
      · exact div_pos (w2 k (by omega) k1) (h2 k h k1)
      · linarith [near k h]
    have := pos_of_mul_pos_left hl this.le
    exact (div_pos_iff_of_pos_right (h2 _ (by omega) hd)).mp this
  have w : ∀ k, m < k → k < d → 0 < z t (b * y) k := fun k hk hd => by
    rcases Nat.lt_or_ge (m + 1) k with h | h
    · exact w2 k h hd
    · have : k = m + 1 := by omega
      subst this; exact w1 hd
  refine ⟨md, near, fun k hk hd => ⟨div_pos (w k hk hd) (h2 k hk hd), ?_⟩, fun k hk hd => ?_, fun k hk => ?_, ?_⟩
  · rw [div_lt_one (h2 k hk hd)]; linarith [e1 k]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have a := hs.next hb ht (w j (by omega) (by omega)).le
    rw [← mul_assoc, ← pow_two, z_b] at a
    have c := h2 (j + 1) (by omega) hd
    have : (b + 1) * (z t (b * y) (j + 1) / z t y (j + 1)) - b
        = ((b + 1) * z t (b * y) (j + 1) - b * z t y (j + 1)) / z t y (j + 1) := by field_simp
    rw [this]; exact div_pos a c
  · by_contra hc
    push Not at hc
    have c := h1 k (by omega)
    have p : 0 ≤ z t (y / b) k := by
      have e : b * z t (y / b) k = (b + 1) * z t y k - z t (b * y) k := by
        simp only [z]; field_simp; ring
      have : b + 1 ≤ z t (b * y) k / z t y k := by linarith
      rw [le_div_iff_of_neg c] at this
      have : 0 ≤ b * z t (y / b) k := by rw [e]; linarith
      exact nonneg_of_mul_nonneg_right this b0
    have := hs.next hb ht p
    rw [mul_div_cancel₀ _ b0.ne'] at this
    linarith [h1 (k + 1) (by omega)]
  · intro j hj
    have zz : ∀ x k, z t x k = t k * ((1 - t k) / t k - -x) := fun x k => by
      have := (ht k).1.ne'; simp only [z]; field_simp; ring
    have gr : ∀ j, m + 1 + j < d → b ^ (j + 1) * -y ≤ (1 - t (m + 1 + j)) / t (m + 1 + j) := by
      intro j; induction j with
      | zero =>
        intro hd
        have := w (m + 1) (by omega) (by omega)
        rw [zz] at this
        have := pos_of_mul_pos_right this (ht _).1.le
        simp only [add_zero, zero_add, pow_one]; linarith
      | succ j ih =>
        intro hd
        have a := ih (by omega)
        have c := hs (m + 1 + j)
        have t1 := (ht (m + 1 + j)).1
        have t2 := (ht (m + 1 + (j + 1))).1
        have : b * ((1 - t (m + 1 + j)) / t (m + 1 + j)) ≤ (1 - t (m + 1 + (j + 1))) / t (m + 1 + (j + 1)) := by
          rw [← mul_div_assoc, div_le_div_iff₀ t1 t2]
          rw [show m + 1 + (j + 1) = m + 1 + j + 1 by omega]; linarith
        refine le_trans ?_ this
        rw [pow_succ]; nlinarith
    have g := gr (j + 1) (by omega)
    rw [show m + 1 + (j + 1) = m + j + 2 by omega] at g
    have := far_g hb (neg_pos.mpr hy) j g (ht (m + j + 2)).1
    rw [zz (b * y), zz y, show -(b * y) = b * -y by ring]
    exact this

/-! ### The step keeps signs at `η` and at `η / b` -/

/-- the two families covered: `α ≥ b`, or `α = b - 1` with `b ≥ 3` and `β` not too small -/
def Par (b α β : ℝ) (d : ℕ) : Prop := b ≤ α ∨ (α = b - 1 ∧ 3 ≤ b ∧ b ^ d ≤ (b - 2) * (β + 1))

/-- arithmetic at `η = -r`; `u = λ - 1` -/
lemma num1 {b α r P l H : ℝ} (hb : 1 < b) (hr : 0 < r) (hl : 1 < l)
    (e : (1 + r) * (l - 1) = (b - 1) * P * r) (h2 : H ≤ l ^ 2)
    (h : b ≤ α ∨ (α = b - 1 ∧ 3 ≤ b ∧ ((2 * b - 1) * l ≤ b ^ 2 → H ≤ l))) :
    -(b * (b - 1) ^ 2 * r ^ 2 * P ^ 2 * α) + (b - α) * (b - 1) ^ 2 * P * r
      + α * (1 + b * r) * (1 + r) * (H - 2 * l + 1) < 0 := by
  have id : -(b * (b - 1) ^ 2 * r ^ 2 * P ^ 2 * α) + (b - α) * (b - 1) ^ 2 * P * r
      + α * (1 + b * r) * (1 + r) * (H - 2 * l + 1)
      = (1 + r) * (-(b * α * (1 + r) * (l - 1) ^ 2) + (b - α) * (b - 1) * (l - 1)
        + α * (1 + b * r) * (H - 2 * l + 1)) := by
    linear_combination (b * α * ((1 + r) * (l - 1) + (b - 1) * P * r) - (b - α) * (b - 1)) * e
  rw [id]
  apply mul_neg_of_pos_of_neg (by linarith)
  have u0 : 0 < l - 1 := by linarith
  rcases h with h | ⟨rfl, b3, h⟩
  · have a0 : 0 < α := by linarith
    have c1 : α * (1 + b * r) * (H - 2 * l + 1) ≤ α * (1 + b * r) * (l - 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have c2 : 0 ≤ (α - b) * (b - 1) * (l - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) u0.le
    have c3 : 0 < α * (b - 1) * (l - 1) ^ 2 := mul_pos (mul_pos a0 (by linarith)) (by positivity)
    nlinarith
  · have b1 : 0 < b - 1 := by linarith
    have : -(b * (b - 1) * (1 + r) * (l - 1) ^ 2) + (b - (b - 1)) * (b - 1) * (l - 1)
        + (b - 1) * (1 + b * r) * (H - 2 * l + 1)
        = (b - 1) * (-(b * (1 + r) * (l - 1) ^ 2) + (l - 1) + (1 + b * r) * (H - 2 * l + 1)) := by ring
    rw [this]
    apply mul_neg_of_pos_of_neg b1
    have br : 0 < 1 + b * r := by positivity
    by_cases hh : (2 * b - 1) * l ≤ b ^ 2
    · have c1 := mul_le_mul_of_nonneg_left (show H - 2 * l + 1 ≤ -(l - 1) by linarith [h hh]) br.le
      have c2 : 0 < b * (1 + r) * (l - 1) ^ 2 := by positivity
      have c3 : 0 < b * r * (l - 1) := by positivity
      nlinarith
    · push Not at hh
      have c1 := mul_le_mul_of_nonneg_left (show H - 2 * l + 1 ≤ (l - 1) ^ 2 by nlinarith) br.le
      have c2 : 1 < (b - 1) * (l - 1) := by
        by_contra hc; push Not at hc
        nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 2 * b - 1),
          mul_lt_mul_of_pos_left hh b1]
      have c3 := mul_pos u0 (by linarith : 0 < (b - 1) * (l - 1) - 1)
      nlinarith

set_option maxHeartbeats 1000000 in
/-- arithmetic at `η / b` -/
lemma num2 {b α β r P l v : ℝ} (hb : 1 < b) (hr : 0 < r) (hl : 1 < l) (hP : 0 < P) (hβ : 0 < β)
    (e : (1 + r) * (l - 1) = (b - 1) * P * r) (h1 : v * l ≤ 1)
    (h : b ≤ α ∨ (α = b - 1 ∧ 3 ≤ b ∧ 1 + (b - 1) * P ≤ (b - 2) * (β + 1) ∧ b ^ 2 ≤ 1 + (b - 1) * P ∧
      (l ≤ b → v * ((b ^ 2 - 1) * b) ≤ b ^ 2 + b - l))) :
    (b - 1) ^ 2 * r ^ 2 * P * β * v - (b - 1) * r * (r + b) * (P * α + β) * (1 - v)
      + r * (r + b) * α * (l - 2 + v) + (b + r) * ((b - α) * (b - 1) * (1 - v) + α * (l - 2 + v)) < 0 := by
  have l0 : 0 < l := by linarith
  have b1 : 0 < b - 1 := by linarith
  have b0 : 0 < b := by linarith
  rcases h with h | ⟨rfl, b3, hB, hX, h⟩
  · have a0 : 0 < α := by linarith
    have V : 0 ≤ (b - 1) ^ 2 * r ^ 2 * P * β + (b - 1) * r * (r + b) * (P * α + β) + r * (r + b) * α
        + (b + r) * (α - (b - α) * (b - 1)) := by
      have : 0 ≤ α - (b - α) * (b - 1) := by nlinarith [mul_nonneg (by linarith : 0 ≤ α - b) b1.le]
      have := mul_nonneg (by linarith : 0 ≤ b + r) this
      positivity
    have key := mul_le_mul_of_nonneg_left h1 V
    have pos : 0 < P * r * (b - 1) ^ 2 * (b * (α - b) + r * (α - b) + β * r * (b - 1)) := by
      have : 0 < β * r * (b - 1) := by positivity
      have : 0 ≤ b * (α - b) := mul_nonneg b0.le (by linarith)
      have : 0 ≤ r * (α - b) := mul_nonneg hr.le (by linarith)
      have : 0 < b * (α - b) + r * (α - b) + β * r * (b - 1) := by linarith
      positivity
    by_contra hc
    push Not at hc
    have h3 := mul_nonneg (mul_nonneg hc l0.le) (by linarith : 0 ≤ 1 + r)
    have h4 := mul_le_mul_of_nonneg_right key (by linarith : 0 ≤ 1 + r)
    have id : ((b - 1) ^ 2 * r ^ 2 * P * β + (b - 1) * r * (r + b) * (P * α + β) + r * (r + b) * α
        + (b + r) * (α - (b - α) * (b - 1))) * (1 + r)
        + l * (1 + r) * (- ((b - 1) * r * (r + b) * (P * α + β)) + r * (r + b) * α * (l - 2)
          + (b + r) * ((b - α) * (b - 1) + α * (l - 2)))
        = -(P * r * (b - 1) ^ 2 * (b * (α - b) + r * (α - b) + β * r * (b - 1))) := by
      linear_combination (-(b + r) * (α * b - α * l * r - α * l + α * r - b ^ 2 + b * β * r + b - β * r)) * e
    nlinarith
  · set X := 1 + (b - 1) * P with hXd
    set B := β + 1 with hBd
    have b2 : 0 < b - 2 := by linarith
    have B0 : 0 < B := by linarith
    have X0 : 0 < X := by nlinarith
    have e' : X * r = l * (1 + r) - 1 := by rw [hXd]; linarith
    have red : (b - 1) ^ 2 * r ^ 2 * P * β * v - (b - 1) * r * (r + b) * (P * (b - 1) + β) * (1 - v)
        + r * (r + b) * (b - 1) * (l - 2 + v) + (b + r) * ((b - (b - 1)) * (b - 1) * (1 - v) + (b - 1) * (l - 2 + v))
        = (b - 1) * r * (v * (B * (X * r) + B * b + (X - 1) * b) - B * (b + r)) := by
      have : (b - 1) * P = X - 1 := by rw [hXd]; ring
      have hh : (b - 1) * r * (v * (B * (X * r) + B * b + (X - 1) * b) - B * (b + r))
          - ((b - 1) ^ 2 * r ^ 2 * P * β * v - (b - 1) * r * (r + b) * (P * (b - 1) + β) * (1 - v)
        + r * (r + b) * (b - 1) * (l - 2 + v) + (b + r) * ((b - (b - 1)) * (b - 1) * (1 - v) + (b - 1) * (l - 2 + v)))
         = 0 := by
        rw [hXd, hBd]; linear_combination (-(b - 1) * (b + r)) * e
      linarith
    rw [red]
    apply mul_neg_of_pos_of_neg (by positivity)
    have X3 : 0 < X - 1 := by rw [hXd]; have := mul_pos b1 hP; linarith
    have K : 0 < B * (X * r) + B * b + (X - 1) * b := by positivity
    have X1 : (X - 1) * b < (b - 2) * B * b := by nlinarith
    rcases le_total b l with hbl | hbl
    · -- `λ ≥ b`
      have a1 : B * (X * r) + B * b + (X - 1) * b < l * (B * (b + r)) := by
        have : b * (b - 1) - 1 + l * (1 + r) ≤ l * (b + r) := by nlinarith
        have := mul_le_mul_of_nonneg_left this B0.le
        rw [e']; nlinarith
      have a2 := mul_le_mul_of_nonneg_right h1 K.le
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_left (by linarith : B * (b + r) ≤ v * (B * (X * r) + B * b + (X - 1) * b)) l0.le
      nlinarith
    · have hv := h hbl
      have rb : r * b ≤ 1 := by
        have : r * (b * (b - 1)) ≤ b - 1 := by
          have : r * (b ^ 2 - b) ≤ r * (X - l) := mul_le_mul_of_nonneg_left (by linarith) hr.le
          nlinarith
        have : (b - 1) * (r * b) ≤ (b - 1) * 1 := by linarith
        exact le_of_mul_le_mul_left this b1
      have rX : X * r ≤ b := by rw [e']; nlinarith
      have L0 : 0 < b ^ 2 + b - l := by nlinarith
      have D1 : (b ^ 2 + b - l) * (b ^ 2 - b - 1 + l) ≤ b ^ 2 * (b ^ 2 - 1) := by
        have : 0 ≤ (b - l) * (b + 1 - l) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      have D2 : (b ^ 2 + b - l) * l ≤ b ^ 3 := by
        have : 0 ≤ (b - l) * (b ^ 2 - l) := mul_nonneg (by linarith) (by nlinarith)
        nlinarith
      have D : (b ^ 2 + b - l) * (X * r + b + (b - 2) * b) ≤ (b ^ 2 - 1) * b * (b + r) + b * r := by
        rw [e']; nlinarith [mul_le_mul_of_nonneg_left D2 hr.le]
      have D3 : b * (X * r) < (b ^ 2 + b - l) * ((b - 2) * b) := by
        have a1 : b * (X * r) ≤ b * b := mul_le_mul_of_nonneg_left rX b0.le
        have a2 : b ^ 2 * ((b - 2) * b) ≤ (b ^ 2 + b - l) * ((b - 2) * b) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have a3 : b * b < b ^ 2 * ((b - 2) * b) := by
          have : 1 < (b - 2) * b := by nlinarith
          have := mul_lt_mul_of_pos_left this (by positivity : 0 < b ^ 2); linarith
        linarith
      have X2 : X * ((X - 1) * b) ≤ (b - 2) * B * ((X - 1) * b) :=
        mul_le_mul_of_nonneg_right hB (mul_nonneg X3.le b0.le)
      have T : X * ((b ^ 2 + b - l) * (B * (X * r) + B * b + (X - 1) * b)) < X * ((b ^ 2 - 1) * b * (B * (b + r))) := by
        have s1 := mul_le_mul_of_nonneg_left X2 L0.le
        have s2 := mul_le_mul_of_nonneg_left D (mul_pos X0 B0).le
        have s3 := mul_lt_mul_of_pos_left D3 B0
        clear_value X B
        linear_combination s1 + s2 + s3
      have T' := lt_of_mul_lt_mul_left T X0.le
      by_contra hc; push Not at hc
      have b4 : 0 < (b ^ 2 - 1) * b := mul_pos (by nlinarith) b0
      have s1 := mul_le_mul_of_nonneg_left (by linarith : B * (b + r) ≤ v * (B * (X * r) + B * b + (X - 1) * b)) b4.le
      have s2 := mul_le_mul_of_nonneg_right hv K.le
      nlinarith

/-- At the zeros of `[d] y f + (1 - y) ∑ [i] f_i y^i` the step keeps the sign, and also at `y / b`. -/
lemma two_sign {d m : ℕ} {b α β : ℝ} (hb : 1 < b) (hβ : 0 < β) (par : Par b α β d)
    {t : ℕ → ℝ} (ht : ∀ k, 0 < t k ∧ t k < 1) (hs : Spaced b t) {y : ℝ} (hy : y < 0) (md : m + 1 < d)
    (h1 : ∀ k ≤ m, z t y k < 0) (h2 : ∀ k, m < k → k < d → 0 < z t y k)
    (hg : (b - 1) * qn b d * y * w0 t d y + (1 - y) * (w0 t d (b * y) - w0 t d y) = 0) :
    0 < ev (stq d b α β (cf t d)) d y * w0 t d y ∧
      0 < ev (stq d b α β (cf t d)) d (y / b) * w0 t d y := by
  have b0 : 0 < b := by linarith
  have b1 : 0 < b - 1 := by linarith
  have zn : ∀ k < d, z t y k ≠ 0 := fun k hk => by
    rcases Nat.lt_or_ge m k with h | h
    · exact (h2 k h hk).ne'
    · exact (h1 k h).ne
  have f0 : w0 t d y ≠ 0 := by rw [w0_prod]; exact prod_ne_zero_iff.mpr fun k hk => zn k (mem_range.mp hk)
  set ρ : ℕ → ℝ := fun k => z t (b * y) k / z t y k with hρ
  have F1 : w0 t d (b * y) = (∏ k ∈ range d, ρ k) * w0 t d y := by
    rw [w0_prod, w0_prod, ← prod_mul_distrib]
    apply prod_congr rfl; intro k hk
    have := zn k (mem_range.mp hk); simp only [hρ]; field_simp
  have F2 : w0 t d (b ^ 2 * y) = (∏ k ∈ range d, ((b + 1) * ρ k - b)) * w0 t d y := by
    rw [w0_prod, w0_prod, ← prod_mul_distrib]
    apply prod_congr rfl; intro k hk
    have := zn k (mem_range.mp hk); rw [z_b]; simp only [hρ]; field_simp
  have F3 : w0 t d (y / b) = (∏ k ∈ range d, ((b + 1 - ρ k) / b)) * w0 t d y := by
    rw [w0_prod, w0_prod, ← prod_mul_distrib]
    apply prod_congr rfl; intro k hk
    have := zn k (mem_range.mp hk); simp only [hρ]; field_simp; simp only [z]; field_simp; ring
  have P0 : 0 < qn b d := by
    have := qn_succ_pos b0 (d - 1); rwa [show d - 1 + 1 = d by omega] at this
  have el : (1 + -y) * ((∏ k ∈ range d, ρ k) - 1) = (b - 1) * qn b d * -y := by
    rw [F1] at hg
    have : ((1 + -y) * ((∏ k ∈ range d, ρ k) - 1) - (b - 1) * qn b d * -y) * w0 t d y = 0 := by
      linear_combination hg
    linarith [(mul_eq_zero.mp this).resolve_right f0]
  have r0 : 0 < -y := by linarith
  have l1 : 1 < ∏ k ∈ range d, ρ k := by
    have : 0 < (1 + -y) * ((∏ k ∈ range d, ρ k) - 1) := by rw [el]; positivity
    have := pos_of_mul_pos_right this (by linarith); linarith
  have R : Ratios b d m ρ := ratios_of hb ht hs hy (by omega) h1 h2 (by linarith)
  have A1 := R.sq_bound hb
  have A2 := R.inv_bound hb
  have A3 := R.lin_bound hb
  have A4 := R.inv_sharp hb
  set l := ∏ k ∈ range d, ρ k
  set H := ∏ k ∈ range d, ((b + 1) * ρ k - b)
  set v := ∏ k ∈ range d, ((b + 1 - ρ k) / b)
  have n1 := num1 (α := α) hb r0 l1 el A1 (par.imp id fun ⟨p1, p2, _⟩ => ⟨p1, p2, A3⟩)
  have n2 := num2 (α := α) (β := β) hb r0 l1 P0 hβ el A2 (par.imp id fun ⟨p1, p2, p3⟩ =>
    ⟨p1, p2, by rw [← pow_eq]; exact p3, by rw [← pow_eq]; exact pow_le_pow_right₀ hb.le (by omega), A4⟩)
  have W : 0 < w0 t d y ^ 2 := by positivity
  constructor
  · have E := stq_ev d hb α β t y
    rw [F1, F2] at E
    have : b * (b - 1) ^ 2 * -y * (ev (stq d b α β (cf t d)) d y * w0 t d y)
        = -(-(b * (b - 1) ^ 2 * (-y) ^ 2 * qn b d ^ 2 * α) + (b - α) * (b - 1) ^ 2 * qn b d * -y
      + α * (1 + b * -y) * (1 + -y) * (H - 2 * l + 1)) * w0 t d y ^ 2 := by
      linear_combination (-w0 t d y) * E
        + (w0 t d y ^ 2 * (b * (b - 1) * -y * (qn b d * α + β) - (b - α) * (b - 1))) * el
    exact pos_of_mul_pos_right (this ▸ mul_pos (neg_pos.mpr n1) W) (by positivity)
  · have E := stq_ev d hb α β t (y / b)
    rw [show b ^ 2 * (y / b) = b * y by field_simp, mul_div_cancel₀ _ b0.ne', F1, F3] at E
    have : b * (b * (b - 1) ^ 2 * (-y / b) * (ev (stq d b α β (cf t d)) d (y / b) * w0 t d y))
        = -((b - 1) ^ 2 * (-y) ^ 2 * qn b d * β * v - (b - 1) * -y * (-y + b) * (qn b d * α + β) * (1 - v)
      + -y * (-y + b) * α * (l - 2 + v) + (b + -y) * ((b - α) * (b - 1) * (1 - v) + α * (l - 2 + v)))
        * w0 t d y ^ 2 := by
      have e1 : b * (b * (b - 1) ^ 2 * (-y / b) * (ev (stq d b α β (cf t d)) d (y / b) * w0 t d y))
        = - (b * w0 t d y) * (b * (b - 1) ^ 2 * (y / b * ev (stq d b α β (cf t d)) d (y / b))) := by ring
      rw [e1, E]; field_simp; ring
    have p := this ▸ mul_pos (neg_pos.mpr n2) W
    exact pos_of_mul_pos_right (pos_of_mul_pos_right p b0.le) (by positivity)

lemma stq_one (d : ℕ) {b : ℝ} (hb : 1 < b) (α β : ℝ) (t : ℕ → ℝ) :
    ev (stq d b α β (cf t d)) d 1 = qn b d * β := by
  have := stq_ev d hb α β t 1
  have w : w0 t d 1 = 1 := by rw [w0_prod]; simp [z]
  rw [w] at this
  have h : b * (b - 1) ^ 2 ≠ 0 := by
    have : 0 < b - 1 := by linarith
    have : 0 < b := by linarith
    positivity
  apply mul_left_cancel₀ h; linear_combination this

/-- admissible biases for `b` -/
def AdmQ (b : ℝ) : Set (ℕ → ℝ) :=
  {t | (∀ k, t k ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ k, b * (t (k + 1) * (1 - t k)) ≤ t k * (1 - t (k + 1))}

lemma admQ_compact (b : ℝ) : IsCompact (AdmQ b) := by
  have h1 : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.Icc (0 : ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IsClosed {t : ℕ → ℝ | ∀ k, b * (t (k + 1) * (1 - t k)) ≤ t k * (1 - t (k + 1))} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_const.mul ((continuous_apply (i + 1)).mul (continuous_const.sub (continuous_apply i))))
      ((continuous_apply i).mul (continuous_const.sub (continuous_apply (i + 1))))
  convert h1.inter_right h2 using 1
  ext t; simp only [AdmQ, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies]

/-- **One step keeps coin tosses**, strict case. -/
lemma stepq_strict {d : ℕ} (hd : 0 < d) {b α β : ℝ} (hb : 1 < b) (ha : 0 ≤ α) (par : Par b α β d)
    (hβ : α * qn b (d - 1) < β) (hk : 0 ≤ bb b α β d 0 - cc b α d)
    {t : ℕ → ℝ} (ht : ∀ k, 0 < t k ∧ t k < 1) (hs : Spaced b t) :
    ∃ t' ∈ AdmQ b, ∀ y, ev (stq d b α β (cf t d)) d y
      = qn b d * β * ∏ k ∈ range d, (1 - t' k + t' k * y) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have b0 : 0 < b := by linarith
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hβ
  have β0 : 0 < β := lt_of_le_of_lt (mul_nonneg ha (qn_nonneg b0 M)) hβ
  have fp := cf_pos ht (M + 1)
  have sa := hs.anti hb ht
  set F := stq (M + 1) b α β (cf t (M + 1)) with hF
  have F0 : 0 < F 0 := by
    rw [hF]; simp [stq, cc]; exact fp 1 (by omega)
  have Ft : 0 < F (M + 1) := by
    have a := fp M (by omega)
    have b' := fp (M + 1) le_rfl
    have c : 0 < bb b α β (M + 1) M := by
      have := qn_strictMono b0 (Nat.lt_succ_self M)
      exact mul_pos (by simpa using this) (by linarith)
    have e : bb b α β (M + 1) (M + 1) = 0 := by simp [bb]
    rw [hF, stq, cf_top t (M + 1) (M + 1 + 1) (by omega), ite_eq_right (by omega), Nat.add_sub_cancel, e]
    have := mul_pos c a
    have := mul_nonneg hk b'.le
    simp only [Nat.succ_eq_add_one] at this
    linarith
  -- zeros of the product
  let ξ : ℕ → ℝ := fun k => 1 - 1 / t k
  have zx : ∀ y k, z t y k = t k * (y - ξ k) := by
    intro y k; have := (ht k).1.ne'; simp only [z, ξ]; field_simp; ring
  have ξneg : ∀ k, ξ k < 0 := fun k => by
    have : 1 < 1 / t k := by rw [lt_div_iff₀ (ht k).1]; linarith [(ht k).2]
    simp only [ξ]; linarith
  have ξanti : ∀ i j, i < j → ξ j < ξ i := fun i j h => by
    have := one_div_lt_one_div_of_lt (ht j).1 (sa h); simp only [ξ]; linarith
  have zneg : ∀ y k, y < ξ k → z t y k < 0 := fun y k h => by
    rw [zx]; exact mul_neg_of_pos_of_neg (ht k).1 (by linarith)
  have zpos : ∀ y k, ξ k < y → 0 < z t y k := fun y k h => by
    rw [zx]; exact mul_pos (ht k).1 (by linarith)
  -- the interlacing function
  let g : ℝ → ℝ := fun y => (b - 1) * qn b (M + 1) * y * w0 t (M + 1) y
    + (1 - y) * (w0 t (M + 1) (b * y) - w0 t (M + 1) y)
  have gc : Continuous g := by
    have h0 : Continuous (w0 t (M + 1)) := w_cont _ _ _
    have h1 : Continuous fun y => w0 t (M + 1) (b * y) := h0.comp (continuous_const.mul continuous_id)
    exact ((continuous_const.mul continuous_id).mul h0).add ((continuous_const.sub continuous_id).mul (h1.sub h0))
  have gs : ∀ k ≤ M, 0 < (-1 : ℝ) ^ (k + 1) * g (ξ k) := by
    intro k hk'
    have z0 : z t (ξ k) k = 0 := by rw [zx]; ring
    have e : g (ξ k) = (1 - ξ k) * ∏ j ∈ range (M + 1), z t (b * ξ k) j := by
      simp only [g]
      rw [w0_prod t _ (ξ k), prod_eq_zero (mem_range.mpr (by omega : k < M + 1)) z0, w0_prod]; ring
    have n := hs.next hb ht z0.ge
    have n' : ξ (k + 1) < b * ξ k := by
      rw [zx] at n; linarith [pos_of_mul_pos_right n (ht _).1.le]
    have s := prod_sign (t := t) (y := b * ξ k) (n := M + 1) (m := k + 1) (by omega)
      (fun j hj => zneg _ j (by
        have : b * ξ k < ξ k := by nlinarith [ξneg k]
        rcases Nat.lt_or_eq_of_le (show j ≤ k by omega) with h | h
        · linarith [ξanti j k h]
        · rw [h]; exact this))
      (fun j hj _ => zpos _ j (by
        rcases Nat.lt_or_eq_of_le hj with h | h
        · linarith [ξanti (k + 1) j h]
        · rw [← h]; exact n'))
    rw [e, mul_left_comm]
    exact mul_pos (by linarith [ξneg k]) s
  have ex : ∀ k, ∃ η, k < M → (ξ (k + 1) < η ∧ η < ξ k) ∧ g η = 0 := by
    intro k
    by_cases hk' : k < M
    · have a1 := gs k (by omega)
      have a2 := gs (k + 1) (by omega)
      have c : ContinuousOn (fun x => (-1 : ℝ) ^ (k + 1) * g x) (Set.Icc (ξ (k + 1)) (ξ k)) :=
        (gc.const_mul _).continuousOn
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo (ξanti k (k + 1) (by omega)).le c
        (show (0 : ℝ) ∈ _ from ⟨by rw [pow_succ] at a2; linarith, a1⟩)
      exact ⟨r, fun _ => ⟨hr, (mul_eq_zero.mp hr0).resolve_left (by simp)⟩⟩
    · exact ⟨0, fun h => absurd h hk'⟩
  choose η hη using ex
  have ηs : ∀ k < M, 0 < (-1 : ℝ) ^ (k + 1) * ev F (M + 1) (η k) ∧
      0 < (-1 : ℝ) ^ (k + 1) * ev F (M + 1) (η k / b) := by
    intro k hk'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hη k hk'
    have n1 : ∀ j ≤ k, z t (η k) j < 0 := fun j hj => zneg _ j (by
      rcases Nat.lt_or_eq_of_le hj with h | h
      · linarith [ξanti j k h]
      · rw [h]; exact h2)
    have n2 : ∀ j, k + 1 ≤ j → 0 < z t (η k) j := fun j hj => zpos _ j (by
      rcases Nat.lt_or_eq_of_le hj with h | h
      · linarith [ξanti (k + 1) j h]
      · rw [← h]; exact h1)
    obtain ⟨c1, c2⟩ := two_sign (d := M + 1) (m := k) hb β0 par ht hs (y := η k) (by linarith [ξneg k])
      (by omega) n1 (fun j hj _ => n2 j hj) h3
    have s := prod_sign (t := t) (y := η k) (n := M + 1) (m := k + 1) (by omega)
      (fun j hj => n1 j (by omega)) (fun j hj _ => n2 j hj)
    rw [← w0_prod] at s
    have sg : ∀ A : ℝ, 0 < A * w0 t (M + 1) (η k) → 0 < (-1 : ℝ) ^ (k + 1) * A := by
      intro A hA
      have e : ((-1 : ℝ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; simp
      have : 0 < ((-1 : ℝ) ^ (k + 1) * A) * ((-1) ^ (k + 1) * w0 t (M + 1) (η k)) := by
        have : ((-1 : ℝ) ^ (k + 1) * A) * ((-1) ^ (k + 1) * w0 t (M + 1) (η k))
          = ((-1 : ℝ) ^ (k + 1) * (-1) ^ (k + 1)) * (A * w0 t (M + 1) (η k)) := by ring
        rw [this, e, one_mul]; exact hA
      exact pos_of_mul_pos_left this s.le
    exact ⟨sg _ c1, sg _ c2⟩
  -- normalise and split
  let H : ℕ → ℝ := fun i => F i / F 0
  have Hev : ∀ y, ev F (M + 1) y = F 0 * ev H (M + 1) y := by
    intro y; rw [ev, ev, mul_sum]; apply sum_congr rfl; intros; simp only [H]; field_simp
  have Hs : ∀ m y, 0 < (-1 : ℝ) ^ m * ev F (M + 1) y → 0 < (-1 : ℝ) ^ m * ev H (M + 1) y := by
    intro m y h; rw [Hev, mul_left_comm] at h; exact pos_of_mul_pos_right h F0.le
  obtain ⟨L, hL, hLs⟩ := far_left H (M + 1) (by omega) (div_pos Ft F0) (if M = 0 then 0 else η (M - 1))
  let p : ℕ → ℝ := fun k => if k = 0 then 0 else if k = M + 1 then L else η (k - 1)
  obtain ⟨ρ, hρ, hprod⟩ := split_of_signs H M (by simp only [H]; field_simp) p (by simp [p])
    (by
      intro k hk'
      simp only [p]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      by_cases k0 : k = 0
      · subst k0; rw [ite_eq_left rfl]
        split_ifs with h1
        · have : M = 0 := by omega
          rw [ite_eq_left this] at hL; exact hL
        · linarith [(hη 0 (by omega)).1.2, ξneg 0]
      · rw [ite_eq_right k0, ite_eq_right (show k ≠ M + 1 by omega)]
        split_ifs with h1
        · have : k = M := by omega
          subst this; rwa [ite_eq_right k0] at hL
        · have a1 := (hη k (by omega)).1.2
          have a2 := (hη (k - 1) (by omega)).1.1
          rw [show k - 1 + 1 = k by omega] at a2; linarith)
    (by
      intro k hk'
      simp only [p]
      split_ifs with h1 h2
      · subst h1; simp [ev, sum_range_succ', H]; field_simp; norm_num
      · rw [h2]; exact hLs
      · have := Hs _ _ (ηs (k - 1) (by omega)).1
        rwa [show k - 1 + 1 = k by omega] at this)
  have pη : ∀ k < M, p (k + 1) = η k := fun k hk' => by simp only [p]; simp; omega
  have pn : ∀ k ≤ M, p k ≤ 0 := by
    intro k hk'; simp only [p]
    rw [ite_eq_right (show k ≠ M + 1 by omega)]
    split_ifs
    · exact le_rfl
    · linarith [(hη (k - 1) (by omega)).1.2, ξneg (k - 1)]
  have ρn : ∀ k ≤ M, ρ k < 0 := fun k hk' => lt_of_lt_of_le (hρ k hk').2 (pn k hk')
  have ρs : ∀ k, k + 1 < M + 1 → ρ (k + 1) < ρ k := fun k hk' =>
    (hρ (k + 1) (by omega)).2.trans (hρ k (by omega)).1
  have ρa := anti_lt ρs
  have gap : ∀ k < M, η k / b < ρ k := by
    intro k; induction k with
    | zero =>
      intro hk'
      by_contra hc; push Not at hc
      have s := Hs _ _ (ηs 0 hk').2
      rw [hprod] at s
      have ηn : η 0 < 0 := by linarith [(hη 0 hk').1.2, ξneg 0]
      have up : η 0 < η 0 / b := by rw [lt_div_iff₀ b0]; nlinarith
      have h1 := (hρ 1 (by omega)).2; rw [pη 0 hk'] at h1
      rcases hc.lt_or_eq with hc | hc
      · have := sign_prod ρ (M + 1) 0 (η 0 / b) (by omega) (fun k hk => ρn k (by omega)) (by simp)
          (fun j _ hj => by
            rcases j with _ | j
            · exact hc
            · rcases Nat.eq_zero_or_pos j with h | h
              · subst h; linarith
              · linarith [ρa (j + 1) 1 (by omega) (by omega)])
        simp only [pow_zero, one_mul, zero_add, pow_one] at this s
        linarith
      · rw [prod_eq_zero (mem_range.mpr (show 0 < M + 1 by omega)) (by
          rw [← hc, div_self (ρn 0 (by omega)).ne, sub_self])] at s
        simp at s
    | succ k ih =>
      intro hk'
      have i := ih (by omega)
      by_contra hc; push Not at hc
      have s := Hs _ _ (ηs (k + 1) hk').2
      rw [hprod] at s
      have ηn : η (k + 1) < 0 := by linarith [(hη (k + 1) hk').1.2, ξneg (k + 1)]
      have ηa : η (k + 1) < η k := by linarith [(hη (k + 1) hk').1.2, (hη k (by omega)).1.1]
      have up : η (k + 1) < η (k + 1) / b := by rw [lt_div_iff₀ b0]; nlinarith
      have dn : η (k + 1) / b < η k / b := div_lt_div_of_pos_right ηa b0
      have h1 := (hρ (k + 1 + 1) (by omega)).2; rw [pη (k + 1) hk'] at h1
      rcases hc.lt_or_eq with hc | hc
      · have := sign_prod ρ (M + 1) (k + 1) (η (k + 1) / b) (by omega) (fun k hk => ρn k (by omega))
          (fun j hj => by
            rcases Nat.lt_or_eq_of_le (show j ≤ k by omega) with h | h
            · linarith [ρa k j h (by omega)]
            · subst h; linarith)
          (fun j hj hj' => by
            rcases Nat.lt_or_eq_of_le hj with h | h
            · rcases Nat.lt_or_eq_of_le (show k + 1 + 1 ≤ j by omega) with h' | h'
              · linarith [ρa j (k + 1 + 1) h' (by omega)]
              · rw [← h']; linarith
            · rw [← h]; exact hc)
        rw [pow_succ] at s; linarith
      · rw [prod_eq_zero (mem_range.mpr (show k + 1 < M + 1 by omega)) (by
          rw [← hc, div_self (ρn (k + 1) (by omega)).ne, sub_self])] at s
        simp at s
  let t' : ℕ → ℝ := fun k => if k < M + 1 then 1 / (1 - ρ k) else 0
  refine ⟨t', ⟨fun k => ?_, fun k => ?_⟩, fun y => ?_⟩
  · simp only [t']; split_ifs with h
    · have := ρn k (by omega)
      exact ⟨by apply div_nonneg <;> linarith, by rw [div_le_one (by linarith)]; linarith⟩
    · simp
  · simp only [t']
    split_ifs with h1 h2
    · have a1 := ρn k (by omega)
      have a2 := ρn (k + 1) (by omega)
      have a3 := gap k (by omega)
      have a4 := (hρ (k + 1) (by omega)).2
      rw [pη k (by omega)] at a4
      rw [div_lt_iff₀ b0] at a3
      have c1 : 0 < 1 - ρ k := by linarith
      have c2 : 0 < 1 - ρ (k + 1) := by linarith
      have e1 : b * (1 / (1 - ρ (k + 1)) * (1 - 1 / (1 - ρ k))) = (-(ρ k * b)) / ((1 - ρ k) * (1 - ρ (k + 1))) := by
        field_simp; ring
      have e2 : 1 / (1 - ρ k) * (1 - 1 / (1 - ρ (k + 1))) = (-ρ (k + 1)) / ((1 - ρ k) * (1 - ρ (k + 1))) := by
        field_simp; ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · omega
    · have := ρn k (by omega)
      have : 0 ≤ 1 / (1 - ρ k) := by apply div_nonneg <;> linarith
      simpa using this
    · simp
  · have one := stq_one (M + 1) hb α β t
    rw [← hF, Hev, hprod] at one
    have P0 : ∏ k ∈ range (M + 1), (1 - 1 / ρ k) ≠ 0 := by
      apply prod_ne_zero_iff.mpr; intro k hk'
      have := ρn k (by have := mem_range.mp hk'; omega)
      have : 1 / ρ k < 0 := one_div_neg.mpr this
      linarith
    rw [Hev, hprod, ← one, mul_assoc, ← prod_mul_distrib]
    congr 1
    apply prod_congr rfl; intro k hk'
    have hk'' := mem_range.mp hk'
    have a := ρn k (by omega)
    have b : 1 - ρ k ≠ 0 := by linarith
    simp only [t', hk'', ite_true]
    have := a.ne
    field_simp; ring

/-- **One step keeps coin tosses**, for all admissible biases. -/
lemma stepq_all {d : ℕ} (hd : 0 < d) {b α β : ℝ} (hb : 1 < b) (ha : 0 ≤ α) (par : Par b α β d)
    (hβ : α * qn b (d - 1) < β) (hk : 0 ≤ bb b α β d 0 - cc b α d) {t : ℕ → ℝ} (ht : t ∈ AdmQ b) :
    ∃ t' ∈ AdmQ b, ∀ y, ev (stq d b α β (cf t d)) d y
      = qn b d * β * ∏ k ∈ range d, (1 - t' k + t' k * y) := by
  have b0 : 0 < b := by linarith
  let ε : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1)
  have e1 : ∀ N, 0 < ε N := fun N => by positivity
  have e0 : Filter.Tendsto ε Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let s : ℕ → ℕ → ℝ := fun N k => (t k + ε N * (1 / b ^ k)) / (1 + ε N * (b ^ k + 1 / b ^ k))
  have sl : Filter.Tendsto s Filter.atTop (nhds t) := by
    rw [tendsto_pi_nhds]; intro k
    have n := (tendsto_const_nhds (x := t k)).add (e0.mul_const (1 / b ^ k))
    have m := (tendsto_const_nhds (x := (1 : ℝ))).add (e0.mul_const (b ^ k + 1 / b ^ k))
    have := n.div m (by simp)
    rw [show (t k + 0 * (1 / b ^ k)) / (1 + 0 * (b ^ k + 1 / b ^ k)) = t k by simp] at this
    exact this
  have ex : ∀ N, ∃ t' ∈ AdmQ b, ∀ y, ev (stq d b α β (cf (s N) d)) d y
      = qn b d * β * ∏ k ∈ range d, (1 - t' k + t' k * y) := by
    intro N
    have p := e1 N
    set E := ε N with hE
    have den : ∀ k, 0 < 1 + E * (b ^ k + 1 / b ^ k) := fun k => by positivity
    have c1 : ∀ k, 1 - s N k = (1 - t k + E * b ^ k) / (1 + E * (b ^ k + 1 / b ^ k)) := fun k => by
      simp only [s, ← hE]; rw [eq_div_iff (den k).ne', sub_mul, div_mul_cancel₀ _ (den k).ne']; ring
    have n1 : ∀ k, 0 < t k + E * (1 / b ^ k) := fun k => by
      have := (ht.1 k).1; positivity
    have n2 : ∀ k, 0 < 1 - t k + E * b ^ k := fun k => by
      have : 0 ≤ 1 - t k := by linarith [(ht.1 k).2]
      positivity
    apply stepq_strict hd hb ha par hβ hk
    · intro k
      refine ⟨div_pos (n1 k) (den k), ?_⟩
      have : 0 < 1 - s N k := by rw [c1]; exact div_pos (n2 k) (den k)
      linarith
    · intro k
      have c2 : ∀ k, s N k = (t k + E * (1 / b ^ k)) / (1 + E * (b ^ k + 1 / b ^ k)) := fun k => rfl
      rw [c1, c1, c2, c2]
      clear_value E
      have l : ∀ A B C D X Y : ℝ, b * (A / Y * (B / X)) = b * (A * B) / (X * Y) := by intros; ring
      have r : ∀ C D X Y : ℝ, C / X * (D / Y) = (C * D) / (X * Y) := by intros; ring
      rw [l (t (k + 1) + E * (1 / b ^ (k + 1))) _ 0 0, r (t k + E * (1 / b ^ k))]
      apply div_lt_div_of_pos_right _ (mul_pos (den k) (den (k + 1)))
      have a := ht.2 k
      have t0 := (ht.1 k); have t1 := ht.1 (k + 1)
      have mono : t (k + 1) ≤ t k := by
        have := mul_nonneg t1.1 (by linarith [t0.2] : 0 ≤ 1 - t k)
        nlinarith
      have q0 : 0 < b ^ k := by positivity
      have inv : b * (1 / b ^ (k + 1)) = 1 / b ^ k := by rw [pow_succ]; field_simp
      set Q := b ^ k with hQ
      have pw : b ^ (k + 1) = Q * b := pow_succ b k
      set I := 1 / Q with hI
      have I0 : 0 < I := by positivity
      have QI : Q * I = 1 := by rw [hI]; field_simp
      set J := 1 / b ^ (k + 1)
      rw [pw]
      have h1 : 0 ≤ E * I * (t k - t (k + 1)) := mul_nonneg (by positivity) (by linarith)
      have h2 : 0 ≤ E * (Q * b) * (t k - t (k + 1)) := mul_nonneg (by positivity) (by linarith)
      have h3 : 0 < E ^ 2 * (b - 1) := mul_pos (by positivity) (by linarith)
      have l : b * ((t (k + 1) + E * J) * (1 - t k + E * Q))
          = b * (t (k + 1) * (1 - t k)) + E * (Q * b) * t (k + 1) + E * I * (1 - t k) + E ^ 2 * (Q * I) := by
        rw [← inv]; ring
      have r : (t k + E * I) * (1 - t (k + 1) + E * (Q * b))
          = t k * (1 - t (k + 1)) + E * (Q * b) * t k + E * I * (1 - t (k + 1)) + E ^ 2 * b * (Q * I) := by ring
      rw [l, r, QI]; nlinarith
  choose T hT hTe using ex
  obtain ⟨t', ht', φ, hφ, hl⟩ := (admQ_compact b).tendsto_subseq hT
  refine ⟨t', ht', fun y => ?_⟩
  have c1 : Continuous fun t : ℕ → ℝ => ev (stq d b α β (cf t d)) d y := by
    have h := cf_cont d
    have hs : ∀ i, Continuous fun t : ℕ → ℝ => stq d b α β (cf t d) i := by
      intro i
      by_cases h0 : i = 0
      · have e : (fun t : ℕ → ℝ => stq d b α β (cf t d) i) = fun t => cc b α (i + 1) * cf t d (i + 1)
            + (bb b α β d 0 - bb b α β d i - cc b α i) * cf t d i := by
          funext t; rw [stq, ite_eq_left h0, zero_add]
        rw [e]; exact (continuous_const.mul (h _)).add (continuous_const.mul (h _))
      · have e : (fun t : ℕ → ℝ => stq d b α β (cf t d) i) = fun t =>
            bb b α β d (i - 1) * cf t d (i - 1) + cc b α (i + 1) * cf t d (i + 1)
            + (bb b α β d 0 - bb b α β d i - cc b α i) * cf t d i := by
          funext t; rw [stq, ite_eq_right h0]
        rw [e]
        exact ((continuous_const.mul (h _)).add (continuous_const.mul (h _))).add (continuous_const.mul (h _))
    exact continuous_finsetSum _ fun i _ => (hs i).mul continuous_const
  have c2 : Continuous fun t : ℕ → ℝ => qn b d * β * ∏ k ∈ range d, (1 - t k + t k * y) := by
    have : Continuous fun t : ℕ → ℝ => ∏ k ∈ range d, (1 - t k + t k * y) :=
      continuous_finsetProd _ fun k _ => by
        have := continuous_apply (A := fun _ : ℕ => ℝ) k
        exact (continuous_const.sub this).add (this.mul continuous_const)
    exact continuous_const.mul this
  have l1 := (c1.tendsto t).comp (sl.comp hφ.tendsto_atTop)
  have l2 := (c2.tendsto t').comp hl
  refine tendsto_nhds_unique l1 (l2.congr fun N => ?_)
  exact (hTe (φ N) y).symm

section graph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} {b α β : ℝ}

lemma massq_succ (h : IsClassical G d b α β) (n : ℕ) (u : V) (i : ℕ) :
    mass G (n + 1) u i = stq d b α β (mass G n u) i := by
  have e : mass G (n + 1) u i = ∑ v, (G.adjMatrix ℝ ^ n) u v *
      ∑ w, (if G.Adj v w then (if G.dist u w = i then (1 : ℝ) else 0) else 0) := by
    simp only [mass, pow_succ, Matrix.mul_apply, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro v _
    apply sum_congr rfl; intro w _
    rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> ring
  rw [e, stq]
  simp only [mass]
  have cz : cc b α 0 = 0 := by simp [cc]
  have r : ∀ v, ∑ w, (if G.Adj v w then (if G.dist u w = i then (1 : ℝ) else 0) else 0)
      = (if i = 0 then 0 else bb b α β d (i - 1) * (if G.dist u v = i - 1 then 1 else 0))
        + cc b α (i + 1) * (if G.dist u v = i + 1 then 1 else 0)
        + (bb b α β d 0 - bb b α β d i - cc b α i) * (if G.dist u v = i then 1 else 0) := by
    intro v
    have := nbr_sum h (fun j => if j = i then (1 : ℝ) else 0) u v
    refine Eq.trans (by congr!) (this.trans ?_)
    set j := G.dist u v
    rcases i with _ | i
    · rcases j with _ | _ | j
      · simp [cz]
      · simp
      · simp
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      by_cases h1 : j = i
      · subst h1
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        ring
      · by_cases h2 : j = i + 1
        · rw [h2]; simp
        · by_cases h3 : j = i + 1 + 1
          · rw [h3]; simp [show ¬ i + 1 + 1 = i by omega]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h1, ite_eq_right h3]
            ring
  rw [sum_congr rfl fun v _ => by rw [r v]]
  split_ifs with h0
  · simp only [mul_sum, zero_add, ← sum_add_distrib]
    apply sum_congr rfl; intro v _; ring
  · simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro v _; ring

lemma massq_ev (h : IsClassical G d b α β) (n : ℕ) (u : V) (y : ℝ) :
    ∑ v, (G.adjMatrix ℝ ^ n) u v * y ^ G.dist u v = ev (mass G n u) d y := by
  simp only [ev, mass, sum_mul]
  rw [sum_comm]; apply sum_congr rfl; intro v _
  rw [sum_eq_single (G.dist u v)]
  · simp
  · intro j _ hj; rw [ite_eq_right (Ne.symm hj)]; ring
  · intro hn; exact absurd (mem_range.mpr (by have := h.le_diam u v; omega)) hn

lemma massq_top (h : IsClassical G d b α β) (n : ℕ) (u : V) (i : ℕ) (hi : d < i) : mass G n u i = 0 :=
  sum_eq_zero fun v _ => by rw [ite_eq_right (by have := h.le_diam u v; omega), mul_zero]

lemma stayq_nonneg (h : IsClassical G d b α β) (hd : 0 < d) : 0 ≤ bb b α β d 0 - cc b α d := by
  obtain ⟨u, v, hv⟩ := h.attained
  have := nbr_sum h (fun j => if j = d then (1 : ℝ) else 0) u v
  have p : 0 ≤ ∑ w, (if G.Adj v w then (if G.dist u w = d then (1 : ℝ) else 0) else 0) :=
    sum_nonneg fun w _ => by split_ifs <;> norm_num
  replace p := p.trans_eq (Eq.trans (by congr!) this)
  rw [hv] at p
  have e : bb b α β d d = 0 := by simp [bb]
  have e2 : ¬ d - 1 = d := by omega
  simpa [e, e2] using p

/-- **Random walk on Grassmann graphs and forms graphs.** Let `G` have classical parameters
`(d, b, α, β)` with `b > 1`, and let either `α ≥ b` (Grassmann graphs), or `α = b - 1`, `b ≥ 3` and
`b ^ d ≤ (b - 2) (β + 1)` (bilinear forms graphs over fields with at least three elements). The degree
is `[d] β`. For every `n` and every start `u`, the distance from `u` after `n` steps of the simple
random walk is distributed as the number of heads in `d` independent coin tosses. -/
theorem walk_coins_q (h : IsClassical G d b α β) (hd : 0 < d) (hb : 1 < b)
    (par : b ≤ α ∨ (α = b - 1 ∧ 3 ≤ b ∧ b ^ d ≤ (b - 2) * (β + 1))) (hβ : α * qn b (d - 1) < β)
    (n : ℕ) (u : V) :
    ∃ p : ℕ → ℝ, (∀ k, 0 ≤ p k ∧ p k ≤ 1) ∧ ∀ y : ℝ,
      (∑ v, (G.adjMatrix ℝ ^ n) u v * y ^ G.dist u v) / (qn b d * β) ^ n
        = ∏ k ∈ range d, (1 - p k + p k * y) := by
  have b00 : 0 < b := by linarith
  have ha : 0 ≤ α := by rcases par with h | ⟨h, _⟩ <;> linarith
  have P0 : 0 < qn b d := by
    have := qn_succ_pos b00 (d - 1); rwa [show d - 1 + 1 = d by omega] at this
  have b0 : 0 < qn b d * β := mul_pos P0 (lt_of_le_of_lt (mul_nonneg ha (qn_nonneg b00 _)) hβ)
  have key : ∃ t ∈ AdmQ b, ∀ i, mass G n u i = (qn b d * β) ^ n * cf t d i := by
    induction n with
    | zero =>
      refine ⟨fun _ => 0, ⟨fun _ => by simp, fun _ => by simp⟩, fun i => ?_⟩
      have : ∀ n i, cf (fun _ => 0) n i = if i = 0 then 1 else 0 := by
        intro n; induction n with
        | zero => intro i; rfl
        | succ n ih => intro i; rw [cf, ih]; ring
      rw [this, mass, sum_eq_single u]
      · simp [eq_comm]
      · intro v _ hv; simp [Matrix.one_apply_ne (Ne.symm hv)]
      · simp
    | succ n ih =>
      obtain ⟨t, ht, e⟩ := ih
      obtain ⟨t', ht', e'⟩ := stepq_all hd hb ha par hβ (stayq_nonneg h hd) ht
      refine ⟨t', ht', fun i => ?_⟩
      have s : ∀ i, mass G (n + 1) u i = (qn b d * β) ^ n * stq d b α β (cf t d) i := by
        intro i; rw [massq_succ h]; simp only [stq, e]; split_ifs <;> ring
      by_cases hi : i ≤ d
      · have := coeff_ext (f := stq d b α β (cf t d)) (g := fun i => qn b d * β * cf t' d i) (n := d) (by
          intro y; rw [e' y]
          have := w0_prod t' d y
          simp only [w0, ws, z, one_mul] at this
          rw [← this, ev, mul_sum]; apply sum_congr rfl; intros; ring) i hi
        rw [s, this, pow_succ]; ring
      · rw [massq_top h _ _ _ (by omega), cf_top _ _ _ (by omega), mul_zero]
  obtain ⟨t, ht, e⟩ := key
  refine ⟨t, fun k => ht.1 k, fun y => ?_⟩
  have := w0_prod t d y
  simp only [w0, ws, z, one_mul] at this
  rw [massq_ev h, ← this, ev, sum_div]
  apply sum_congr rfl; intro i _
  rw [e]; have := (pow_pos b0 n).ne'; field_simp

end graph

#print axioms walk_coins_q

end Gibbs
