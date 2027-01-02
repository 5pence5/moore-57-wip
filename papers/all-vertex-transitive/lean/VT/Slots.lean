import VT.Round

/-! # Probabilities with denominator `2 ^ R` -/

open Finset Classical

namespace VT

variable {Λ : Type*} [Fintype Λ]

theorem slots (m : Λ → ℝ) (m0 : ∀ l, 0 ≤ m l) (m1 : ∑ l, m l = 1) (R : ℕ) :
    ∃ σ : Bt R → Λ, (∀ b, m (σ b) ≠ 0) ∧ ∀ φ : Λ → ℝ, (∀ l, |φ l| ≤ 1) →
      |av σ φ - ∑ l, m l * φ l| ≤ 2 * Fintype.card Λ / 2 ^ R := by
  have R0 : (0:ℝ) < 2 ^ R := by positivity
  let n : Λ → ℕ := fun l => ⌊2 ^ R * m l⌋₊
  have n1 : ∀ l, (n l : ℝ) ≤ 2 ^ R * m l := fun l => Nat.floor_le (mul_nonneg R0.le (m0 l))
  have n2 : ∀ l, 2 ^ R * m l < n l + 1 := fun l => Nat.lt_floor_add_one _
  have n3 : ∑ l, n l ≤ 2 ^ R := by
    have : ((∑ l, n l : ℕ) : ℝ) ≤ ((2 ^ R : ℕ) : ℝ) := by
      push_cast
      refine (sum_le_sum fun l _ => n1 l).trans ?_
      rw [← mul_sum, m1, mul_one]
    exact_mod_cast this
  obtain ⟨l0, hl0⟩ : ∃ l, m l ≠ 0 := by
    by_contra h; push Not at h; simp [h] at m1
  set r := 2 ^ R - ∑ l, n l with hr
  let n' : Λ → ℕ := fun l => n l + if l = l0 then r else 0
  have n4 : ∑ l, n' l = 2 ^ R := by
    simp only [n', sum_add_distrib, sum_ite_eq', mem_univ, if_true]; omega
  have hc : Fintype.card (Σ l, Fin (n' l)) = Fintype.card (Bt R) := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    rw [n4]; exact_mod_cast (card_bt R).symm
  let E := Fintype.equivOfCardEq hc
  refine ⟨fun b => (E.symm b).1, fun b h => ?_, fun φ hφ => ?_⟩
  · have h1 := (E.symm b).2.2
    have h2 : n (E.symm b).1 = 0 := by simp only [n, h]; simp
    have h3 : (E.symm b).1 ≠ l0 := fun h3 => hl0 (h3 ▸ h)
    have h4 : n' (E.symm b).1 = 0 := by simp [n', h2, h3]
    omega
  · have e1 : av (fun b => (E.symm b).1) φ = ∑ l, (n' l : ℝ) / 2 ^ R * φ l := by
      have : ∑ b, φ (E.symm b).1 = ∑ x : (Σ l, Fin (n' l)), φ x.1 := E.symm.sum_comp fun x => φ x.1
      rw [av, this, Fintype.sum_sigma, sum_div]
      refine sum_congr rfl fun l _ => ?_
      dsimp only; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hrr : (r : ℝ) ≤ Fintype.card Λ := by
      have h1 : (r : ℝ) = 2 ^ R - ∑ l, (n l : ℝ) := by rw [hr, Nat.cast_sub n3]; push_cast; ring
      have h2 : (2:ℝ) ^ R ≤ ∑ l, ((n l : ℝ) + 1) := by
        calc (2:ℝ) ^ R = ∑ l, 2 ^ R * m l := by rw [← mul_sum, m1, mul_one]
          _ ≤ _ := sum_le_sum fun l _ => (n2 l).le
      rw [sum_add_distrib] at h2; simp at h2
      rw [h1]; linarith
    rw [e1, ← sum_sub_distrib]
    calc _ ≤ ∑ l, (1 + if l = l0 then (r:ℝ) else 0) / 2 ^ R := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
          have e2 : (n' l : ℝ) / 2 ^ R * φ l - m l * φ l = (n' l - 2 ^ R * m l) / 2 ^ R * φ l := by field_simp
          rw [e2, abs_mul, abs_div, abs_of_pos R0]
          refine (mul_le_of_le_one_right (by positivity) (hφ l)).trans ?_
          gcongr
          have h1 := n1 l; have h2 := n2 l
          have h3 : (0:ℝ) ≤ if l = l0 then (r:ℝ) else 0 := by positivity
          have h4 : (n' l : ℝ) = n l + if l = l0 then (r:ℝ) else 0 := by simp only [n']; push_cast; rfl
          rw [h4, abs_le]; constructor <;> linarith
      _ = (Fintype.card Λ + r) / 2 ^ R := by
          rw [← sum_div, sum_add_distrib]; simp
      _ ≤ _ := by gcongr; linarith

variable {V : Type*} [Fintype V]

/-- A change of the weights by a factor at most `1 + ε`. -/
theorem Nm.pert {M : V → V → ℝ} {P Q : Finset V} {μ μ' ω ω' : V → ℝ} {ν τ : ℝ} (h : Nm M P Q μ ω ν)
    (hτ : 0 ≤ τ) (m0 : ∀ v, 0 ≤ μ v) (w0 : ∀ v, 0 ≤ ω v) (w0' : ∀ v, 0 ≤ ω' v)
    (h1 : ∀ v ∈ P, μ' v ≤ τ * μ v) (h2 : ∀ v ∈ Q, ω' v ≤ τ * ω v) : Nm M P Q μ' ω' (τ * ν) := by
  intro g
  have e : ∀ u, ∑ v ∈ Q, ω v * M u v * (ω' v / ω v * g v) = ∑ v ∈ Q, ω' v * M u v * g v := by
    intro u
    refine sum_congr rfl fun v hv => ?_
    rcases (w0 v).eq_or_lt with h0 | h0
    · have := h2 v hv; rw [← h0, mul_zero] at this
      rw [le_antisymm this (w0' v), ← h0]; simp
    · field_simp
  have k := h fun v => ω' v / ω v * g v
  simp only [e] at k
  calc _ ≤ ∑ u ∈ P, τ * (μ u * (∑ v ∈ Q, ω' v * M u v * g v) ^ 2) := by
        refine sum_le_sum fun u hu => ?_
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h1 u hu) (sq_nonneg _)
    _ = τ * ∑ u ∈ P, μ u * (∑ v ∈ Q, ω' v * M u v * g v) ^ 2 := by rw [mul_sum]
    _ ≤ τ * (ν ^ 2 * ∑ v ∈ Q, ω v * (ω' v / ω v * g v) ^ 2) := mul_le_mul_of_nonneg_left k hτ
    _ ≤ τ * (ν ^ 2 * (τ * ∑ v ∈ Q, ω' v * g v ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hτ
        rw [mul_sum]
        refine sum_le_sum fun v hv => ?_
        rcases (w0 v).eq_or_lt with h0 | h0
        · rw [← h0]; simp; exact mul_nonneg hτ (mul_nonneg (w0' v) (sq_nonneg _))
        · have : ω v * (ω' v / ω v * g v) ^ 2 = ω' v / ω v * (ω' v * g v ^ 2) := by field_simp
          rw [this]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (w0' v) (sq_nonneg _))
          rw [div_le_iff₀ h0]; exact h2 v hv
    _ = _ := by ring

end VT
