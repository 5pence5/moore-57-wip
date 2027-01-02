import Gibbs.Zeros

/-! The eigenvalue polynomials, their factorisation, and the sign conditions. -/
namespace Gibbs
open Finset

noncomputable def cc (b α : ℝ) (i : ℕ) : ℝ := qn b i * (1 + α * qn b (i - 1))
noncomputable def bb (b α β : ℝ) (d i : ℕ) : ℝ := (qn b d - qn b i) * (β - α * qn b i)
/-- eigenvalue number `j`, with `D = d - j` -/
noncomputable def th (b α β : ℝ) (j D : ℕ) : ℝ := qn b D * (β - α * qn b j) - qn b j

/-- coefficients of the eigenvalue polynomial number `j`, with `D = d - j` -/
noncomputable def Fc (b α : ℝ) : ℕ → ℕ → ℝ → ℕ → ℝ
  | 0, D, β => g b α 1 β D
  | j + 1, D, β => fun i => b ^ i * Fc b α j D ((β - α) / b) i
      - (match i with | 0 => 0 | i + 1 => b ^ i * Fc b α j D ((β - α) / b) i)

structure Rec (b α β θ : ℝ) (d : ℕ) (f : ℕ → ℝ) : Prop where
  zero : f 0 = 1
  one : cc b α 1 * f 1 = (θ - bb b α β d 0 + bb b α β d 0 + cc b α 0) * f 0
  step : ∀ i, cc b α (i + 2) * f (i + 2)
    = (θ - bb b α β d 0 + bb b α β d (i + 1) + cc b α (i + 1)) * f (i + 1) - bb b α β d i * f i
  top : ∀ i, d < i → f i = 0

lemma rec_Fc {b α : ℝ} (hb : 0 < b) (ha : 0 ≤ α) (j D : ℕ) : ∀ β : ℝ,
    Rec b α β (th b α β j D) (j + D) (Fc b α j D β) := by
  induction j with
  | zero =>
    intro β
    rw [Nat.zero_add]
    have s := fun i => g_step (b := b) (a := α) (t := 1) (B := β) (D := D) hb ha i
    refine ⟨g_zero, ?_, ?_, fun i hi => g_vanish i hi⟩
    · have := s 0
      simp only [Fc, cc, bb, th, qn_zero, qn_one, g_zero] at *
      simp at *; linarith
    · intro i
      have s1 := s i
      have s2 := s (i + 1)
      simp only [Fc, cc, bb, th, qn_zero, Nat.add_sub_cancel, show i + 2 - 1 = i + 1 from rfl] at *
      have : i + 1 + 1 = i + 2 := rfl
      rw [this] at s2
      linear_combination s2 - s1
  | succ j ih =>
    intro β
    set β' := (β - α) / b with hβ'
    have hβ : β = b * β' + α := by rw [hβ']; field_simp; ring
    obtain ⟨h0, h1, h2, h3⟩ := ih β'
    set f := Fc b α j D β' with hf
    have F0 : Fc b α (j + 1) D β 0 = f 0 := by simp [Fc, hf, hβ']
    have FS : ∀ i, Fc b α (j + 1) D β (i + 1) = b ^ (i + 1) * f (i + 1) - b ^ i * f i := by
      intro i; simp [Fc, hf, hβ']
    have hd : j + 1 + D = (j + D) + 1 := by ring
    rw [hd]
    have qd := qn_succ b (j + D)
    have qj := qn_succ b j
    refine ⟨by rw [F0, h0], ?_, ?_, ?_⟩
    · rw [FS 0, F0]
      simp only [cc, bb, th, qn_zero, qn_one, h0, qd, qj, zero_add, pow_zero, pow_one,
        Nat.sub_self, Nat.zero_sub] at *
      rw [hβ]
      linear_combination b * h1
    · intro i
      rcases i with _ | i
      · have k2 := h2 0
        rw [FS 1, FS 0, F0]
        simp only [cc, bb, th, qn_zero, qn_one, h0, qd, qj, zero_add, pow_zero, pow_one,
          Nat.sub_self, Nat.zero_sub, qn_succ b 1, show 0 + 2 - 1 = 1 from rfl,
          show (2:ℕ) - 1 = 1 from rfl, show (2:ℕ) = 1 + 1 from rfl, Nat.add_sub_cancel] at *
        rw [hβ]
        linear_combination b ^ 2 * k2 - b * h1
      · have k2 := h2 (i + 1)
        have k1 := h2 i
        rw [FS (i + 2), FS (i + 1), FS i]
        have e1 := qn_succ b (i + 2)
        have e2 := qn_succ b (i + 1)
        have e3 := qn_succ b i
        simp only [cc, bb, th, qn_zero, qd, qj, Nat.add_sub_cancel,
          show i + 1 + 2 = i + 2 + 1 from rfl, show i + 2 = i + 1 + 1 from rfl] at *
        simp only [e1, e2, e3] at *
        rw [hβ]
        linear_combination b ^ (i + 3) * k2 - b ^ (i + 2) * k1
    · intro i hi
      rcases i with _ | i
      · omega
      · rw [FS, h3 i (by omega), h3 (i + 1) (by omega)]; ring

lemma g_scale {b a : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (t B : ℝ) (D i : ℕ) :
    b ^ i * g b a t B D i = g b a (b * t) (b * B) D i := by
  induction i with
  | zero => simp [g_zero]
  | succ i ih => rw [g, g, ← ih, pow_succ]; ring

lemma ev_Fc {b α : ℝ} (hb : 0 < b) (ha : 0 ≤ α) (j D : ℕ) : ∀ (β x : ℝ),
    ev (Fc b α j D β) (j + D) x
      = (∏ m ∈ range j, (1 - b ^ m * x)) * ev (g b α (b ^ j) (β - α * qn b j) D) D x := by
  induction j with
  | zero => intro β x; simp [Fc]
  | succ j ih =>
    intro β x
    have hv := (rec_Fc hb ha j D ((β - α) / b)).top (j + D + 1) (by omega)
    have h := ih ((β - α) / b) (b * x)
    have key := ev_rel (Fc b α (j + 1) D β) (fun i => b ^ i * Fc b α j D ((β - α) / b) i)
      (fun i => b ^ i * Fc b α j D ((β - α) / b) i) 1 (-1) (j + D) (by simp [Fc])
      (by intro i; simp [Fc]; ring) (by simp [hv]) x
    rw [ev_succ_top (f := fun i => b ^ i * Fc b α j D ((β - α) / b) i) (by simp [hv])] at key
    have e : ev (fun i => b ^ i * Fc b α j D ((β - α) / b) i) (j + D) x
        = ev (Fc b α j D ((β - α) / b)) (j + D) (b * x) := by
      apply sum_congr rfl; intros; rw [mul_pow]; ring
    have e2 : ev (g b α (b ^ j) ((β - α) / b - α * qn b j) D) D (b * x)
        = ev (g b α (b ^ (j + 1)) (β - α * qn b (j + 1)) D) D x := by
      apply sum_congr rfl; intro i _
      have := g_scale hb ha (b ^ j) ((β - α) / b - α * qn b j) D i
      have e3 : b * ((β - α) / b - α * qn b j) = β - α * qn b (j + 1) := by
        rw [qn_succ]; field_simp; ring
      rw [e3, ← pow_succ'] at this
      rw [← this, mul_pow]; ring
    rw [show j + 1 + D = j + D + 1 by ring, key, e, h, e2, prod_range_succ']
    have : ∏ m ∈ range j, (1 - b ^ m * (b * x)) = ∏ m ∈ range j, (1 - b ^ (m + 1) * x) := by
      apply prod_congr rfl; intros; ring
    rw [this]; ring

/-- sign pattern of the products `∏_{m<j} (1 - b^m y)` -/
lemma prod_signs {b : ℝ} (hb : 1 ≤ b) {d : ℕ} (hd : 0 < d) (y : ℝ) :
    (∀ j ≤ d, 0 ≤ ∏ m ∈ range j, (1 - b ^ m * y)) ↔
      (b ^ (d - 1) * y ≤ 1 ∨ ∃ m < d, b ^ m * y = 1) := by
  have mono : ∀ m n : ℕ, m ≤ n → b ^ n * y ≤ 1 → b ^ m * y ≤ 1 := by
    intro m n hmn h
    rcases le_total y 0 with hy | hy
    · have : 0 ≤ b ^ m := by positivity
      nlinarith [mul_nonneg this (neg_nonneg.mpr hy)]
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hmn) hy).trans h
  constructor
  · intro h
    by_cases hm : ∃ m < d, b ^ m * y = 1
    · exact Or.inr hm
    · left
      push Not at hm
      have pos : ∀ j ≤ d, 0 < ∏ m ∈ range j, (1 - b ^ m * y) := by
        intro j; induction j with
        | zero => simp
        | succ j ih =>
          intro hj
          refine lt_of_le_of_ne (h _ hj) ?_
          rw [prod_range_succ]
          refine (mul_ne_zero (ih (by omega)).ne' ?_).symm
          have := hm j (by omega)
          intro h'; apply this; linarith
      have a1 := pos (d - 1) (by omega)
      have a2 := pos (d - 1 + 1) (by omega)
      rw [prod_range_succ] at a2
      have := pos_of_mul_pos_right a2 a1.le
      linarith
  · rintro (h | ⟨m, hm, h⟩) j hj
    · apply prod_nonneg
      intro i hi
      have := mono i (d - 1) (by have := mem_range.mp hi; omega) h
      linarith
    · by_cases hjm : j ≤ m
      · apply prod_nonneg
        intro i hi
        have := mono i m (by have := mem_range.mp hi; omega) h.le
        linarith
      · rw [prod_eq_zero (mem_range.mpr (by omega : m < j))]
        rw [h, sub_self]

/-- For negative `x`: all the `G` are nonnegative exactly up to the first zero of the first one. -/
lemma chain {b a : ℝ} (hb : 1 ≤ b) (ha : 0 < a) : ∀ (D : ℕ) (t B : ℝ), 0 < t → a * t * qn b D < B →
    ∃ σ, Good b a t B (D + 1) σ ∧ ∀ x < 0,
      (σ 0 ≤ x ↔ ∀ j ≤ D + 1, 0 ≤ ev (g b a (b ^ j * t) (B - a * t * qn b j) (D + 1 - j)) (D + 1 - j) x) := by
  have hb0 : 0 < b := by linarith
  have e0 : ∀ (t B x : ℝ), ev (g b a t B 0) 0 x = 1 := by intros; simp [ev, g_zero]
  have nn : ∀ {D : ℕ} {t B : ℝ} {σ : ℕ → ℝ}, Good b a t B (D + 1) σ → ∀ x, σ 0 ≤ x →
      0 ≤ ev (g b a t B (D + 1)) (D + 1) x := by
    intro D t B σ H x hx
    rw [H.prod]
    apply prod_nonneg
    intro k hk
    have hk := mem_range.mp hk
    have h1 : σ k ≤ x := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; exact hx
      · linarith [anti_lt H.anti k 0 h hk]
    have : x / σ k ≤ 1 := by rw [div_le_iff_of_neg (H.neg k hk)]; linarith
    linarith
  intro D
  induction D with
  | zero =>
    intro t B ht hB
    have H := good_one (t := t) hb ha ht (show 0 < B by simpa using hB)
    refine ⟨_, H, fun x hx => ⟨fun h j hj => ?_, fun h => ?_⟩⟩
    · rcases j with _ | j
      · simpa using nn H x h
      · have : j = 0 := by omega
        subst this; simp [e0]
    · have h := h 0 (by omega)
      have hB' : 0 < B := by simpa using hB
      simp [ev, sum_range_succ, g] at h
      rw [div_le_iff₀ hB']; linarith
  | succ D ih =>
    intro t B ht hB
    obtain ⟨σ, hσ, hs⟩ := ih (b * t) (B - a * t) (by positivity) (by rw [qn_succ] at hB; linarith)
    obtain ⟨ρ, H, hl⟩ := good_step hb ha ht (Nat.succ_pos D) hB hσ
    have shift : ∀ j, g b a (b ^ j * (b * t)) (B - a * t - a * (b * t) * qn b j) (D + 1 - j)
        = g b a (b ^ (j + 1) * t) (B - a * t * qn b (j + 1)) (D + 1 + 1 - (j + 1)) := by
      intro j
      rw [show D + 1 + 1 - (j + 1) = D + 1 - j by omega, qn_succ]
      congr 1 <;> ring
    refine ⟨ρ, H, fun x hx => ⟨fun h j hj => ?_, fun h => ?_⟩⟩
    · rcases j with _ | j
      · simpa using nn H x h
      · have := (hs x hx).mp (by linarith [(hl 0 (by omega)).1]) j (by omega)
        rw [shift] at this
        rwa [show D + 1 + 1 - (j + 1) = D + 1 - j by omega] at this ⊢
    · have h1 : σ 0 ≤ x := by
        rw [hs x hx]
        intro j hj
        have := h (j + 1) (by omega)
        rw [shift]
        rwa [show D + 1 + 1 - (j + 1) = D + 1 - j by omega] at this ⊢
      by_contra hcon
      push Not at hcon
      have h2 := h 0 (by omega)
      have h3 := sign_prod ρ (D + 1 + 1) 1 x (by omega) H.neg
        (by intro k hk; have : k = 0 := by omega
            subst this; exact hcon)
        (by
          intro k hk hk'
          have h4 := (hl 0 (by omega)).2
          rcases Nat.lt_or_eq_of_le hk with h | h
          · linarith [anti_lt H.anti k 1 h hk']
          · subst h; simpa using lt_of_lt_of_le h4 h1)
      rw [← H.prod] at h3
      simp at h2 h3
      linarith

/-- explicit product when `a = 0` -/
lemma ev_g_zero {b B : ℝ} (hb : 0 < b) (hB : 0 < B) (D : ℕ) : ∀ t x : ℝ,
    ev (g b 0 t B D) D x = ∏ l ∈ range D, (1 + b ^ l * B * x) := by
  have ind : ∀ (t t' : ℝ) (D : ℕ), g b 0 t B D = g b 0 t' B D := by
    intro t t' D; funext i
    induction i with
    | zero => rfl
    | succ i ih => rw [g, g, ih]; simp
  have ind' : ∀ (t t' : ℝ) (D : ℕ), ng b 0 t B D = ng b 0 t' B D := by
    intro t t' D; funext i; rw [ng, ng, ind t t']
  induction D with
  | zero => intros; simp [ev, g_zero]
  | succ D ih =>
    intro t x
    have h0 := rel1 (b := b) (a := 0) (t := 0) (B := B) (D := D) hb le_rfl x
    have h1 := rel1 (b := b) (a := 0) (t := 1) (B := B) (D := D) hb le_rfl x
    rw [ind 1 0, ind' 1 0] at h1
    simp only [zero_mul, sub_zero, M1] at h0 h1
    rw [ih] at h0 h1
    rw [ind t 0, prod_range_succ']
    have E0 : 0 < qn b (D + 1) * B := mul_pos (qn_succ_pos hb D) hB
    have e : ∏ l ∈ range D, (1 + b ^ l * B * (b * x)) = ∏ l ∈ range D, (1 + b ^ (l + 1) * B * x) := by
      apply prod_congr rfl; intros; ring
    rw [e] at h0 h1
    set P := ∏ l ∈ range D, (1 + b ^ (l + 1) * B * x)
    set N := ev (ng b 0 0 B (D + 1)) (D + 1) x
    set V := ev (g b 0 0 B (D + 1)) (D + 1) x
    have hN : N = qn b (D + 1) * B * x * P := by
      apply mul_left_cancel₀ hb.ne'; linear_combination h0 - h1
    apply mul_left_cancel₀ E0.ne'
    rw [hN] at h0
    linear_combination h0

end Gibbs
