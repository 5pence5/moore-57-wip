import Close.Mix

/-!
# Few heavy vertices

If `Σ f²` is at most `κ q⁴`, then all but `η q³` vertices lose something, and nearly every line that
meets a gained incidence loses the point it should lose.
-/

namespace Close

open Finset

theorem num_few {η : ℝ} (hη : 0 < η) : ∃ κ > 0, ∃ Q : ℝ, ∀ q T F2 Sv M z X Y : ℝ, Q ≤ q → 1 ≤ q → q ^ 3 ≤ 150 * T →
    T ≤ 3 * q ^ 3 → 0 ≤ F2 → F2 ≤ κ * q ^ 4 → 0 ≤ z → z ≤ 5 * q ^ 3 →
    q ^ 2 * (2 * T) ≤ Sv + (q + 2) * (2 * T) + 2 * X + 3 * (q + 1) * F2 →
    (q ^ 2 + 1) * X ≤ 2 * T * T + (q ^ 2 + 1) * √(2 * q * F2 * F2) →
    M + Sv ≤ (q + 1) ^ 2 * (2 * T) → Sv ≤ q * (q + 1) * (2 * T) - Y →
    q * (T * z) ≤ (q ^ 2 + 1) * Y + (q ^ 2 + 1) * √(8 * q ^ 2 * z * F2) →
    z ≤ η * q ^ 3 ∧ M ≤ η * q ^ 5 := by
  set μ := min 1 (η / 10000)
  have μ0 : 0 < μ := lt_min one_pos (by positivity)
  have μ1 : μ ≤ 1 := min_le_left _ _
  have μη : 10000 * μ ≤ η := by have := min_le_right 1 (η / 10000); change μ ≤ _ at this; linarith
  refine ⟨μ ^ 2, by positivity, 50000 / η, fun q T F2 Sv M z X Y hQ q1 hT hT3 hF0 hF z0 z3 h1 h2 h3 h4 h5 => ?_⟩
  have q0 : 0 < q := by linarith
  have hQ' : 50000 ≤ η * q := by rw [div_le_iff₀ hη] at hQ; linarith
  have T0 : 0 ≤ T := by nlinarith [pow_pos q0 3]
  have μμ : μ ^ 2 ≤ μ := by nlinarith
  have r1 : √(2 * q * F2 * F2) ≤ 2 * q * F2 := by
    apply Real.sqrt_le_iff.2; constructor; positivity
    nlinarith [mul_nonneg (mul_nonneg q0.le (sq_nonneg F2)) (by linarith : (0 : ℝ) ≤ q - 1), mul_nonneg q0.le (sq_nonneg F2)]
  have r2 : √(8 * q ^ 2 * z * F2) ≤ 7 * μ * q ^ 5 := by
    apply Real.sqrt_le_iff.2; constructor; positivity
    have : 8 * q ^ 2 * z * F2 ≤ 8 * q ^ 2 * (5 * q ^ 3) * (μ ^ 2 * q ^ 4) := by gcongr
    have e : (μ * q ^ 5) ^ 2 = μ ^ 2 * q ^ 9 * q := by ring
    nlinarith [mul_le_mul_of_nonneg_left q1 (by positivity : 0 ≤ μ ^ 2 * q ^ 9)]
  have F2' : q * F2 ≤ μ * q ^ 5 := by
    have := mul_le_mul_of_nonneg_left (hF.trans (mul_le_mul_of_nonneg_right μμ (by positivity : 0 ≤ q ^ 4))) q0.le
    linarith
  have hX : X ≤ 18 * q ^ 4 + 2 * μ * q ^ 5 := by
    have p : 0 < q ^ 2 + 1 := by positivity
    refine le_of_mul_le_mul_left ?_ p
    have a1 : 2 * T * T ≤ 18 * q ^ 6 := by
      have := mul_le_mul hT3 hT3 T0 (by positivity); nlinarith
    have a2 := mul_le_mul_of_nonneg_left r1 p.le
    have a3 := mul_le_mul_of_nonneg_left F2' p.le
    have : 0 ≤ 18 * q ^ 4 := by positivity
    nlinarith
  have q34 : q ^ 3 ≤ q ^ 4 := pow_le_pow_right₀ q1 (by norm_num)
  have qT : q * T ≤ 3 * q ^ 4 := by nlinarith
  have D : q ^ 2 * (2 * T) - Sv ≤ 60 * q ^ 4 + 10 * μ * q ^ 5 := by nlinarith
  have hq5 : 50000 * q ^ 4 ≤ η * q ^ 5 := by
    have := mul_le_mul_of_nonneg_right hQ' (by positivity : 0 ≤ q ^ 4); linarith
  have μq : 10000 * (μ * q ^ 5) ≤ η * q ^ 5 := by
    have := mul_le_mul_of_nonneg_right μη (by positivity : 0 ≤ q ^ 5); linarith
  constructor
  · have hY : Y ≤ 70 * q ^ 4 + 10 * μ * q ^ 5 := by nlinarith
    have b1 : q * (T * z) ≤ 2 * q ^ 2 * (70 * q ^ 4 + 17 * μ * q ^ 5) := by
      have p : q ^ 2 + 1 ≤ 2 * q ^ 2 := by nlinarith
      calc _ ≤ (q ^ 2 + 1) * (70 * q ^ 4 + 10 * μ * q ^ 5 + 7 * μ * q ^ 5) := by
            rw [mul_add]; exact h5.trans (by gcongr)
        _ ≤ 2 * q ^ 2 * (70 * q ^ 4 + 10 * μ * q ^ 5 + 7 * μ * q ^ 5) := by gcongr
        _ = _ := by ring
    have b2 : q ^ 4 * z ≤ 150 * (q * (T * z)) := by
      have := mul_le_mul_of_nonneg_right hT (mul_nonneg q0.le z0); linarith
    have p : 0 < q ^ 4 := by positivity
    refine le_of_mul_le_mul_left ?_ p
    have b3 : 300 * q ^ 2 * (70 * q ^ 4 + 17 * μ * q ^ 5) ≤ q ^ 2 * (η * q ^ 5) := by
      have : 300 * (70 * q ^ 4 + 17 * μ * q ^ 5) ≤ η * q ^ 5 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ q ^ 2); linarith
    calc q ^ 4 * z ≤ q ^ 2 * (η * q ^ 5) := by linarith
      _ = _ := by ring
  · nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ}

theorem Quad.sides (hA : Quad A s q) (h0 : 0 < q) (b : Bool) : 2 * sd s b (f A B) = ∑ w, f A B w := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · simp [sd]
  have hx : ∃ x, s x = !b := by
    by_cases e : s x₀ = !b
    · exact ⟨x₀, e⟩
    · have : ∑ u, a A x₀ u ≠ 0 := by rw [hA.row]; positivity
      obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero this
      refine ⟨u, ?_⟩; rw [hA.side (of_a hu)]; cases h1 : s x₀ <;> cases b <;> simp_all
  obtain ⟨x, hx⟩ := hx
  rw [← hA.halves x, opp_eq, hx, Bool.not_not]

theorem sum_n2 (hA : Quad A s q) (h : V → ℤ) : ∑ x, n2 A q h x = q * (q + 1) * ∑ x, h x := by
  simp only [n2]; rw [sum_comm, mul_sum]
  exact sum_congr rfl fun y _ => by rw [← sum_mul, sum_congr rfl fun x _ => d2_symm x y, hA.d2_row]

theorem Quad.size2 (hA : Quad A s q) : (Fintype.card V : ℤ) ≤ 2 * ((q + 1) * (q ^ 2 + 1)) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp; positivity
  have := sum_sd (s := s) (fun _ : V => (1 : ℤ))
  rw [hA.sz, hA.sz] at this; simp at this; linarith

theorem few {η : ℝ} (hη : 0 < η) : ∃ κ > 0, ∃ Q : ℝ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ} {T : ℤ},
    Quad A s q → Quad B s q → Q ≤ q → 1 ≤ q → ∑ x, f A B x = 2 * T → (q : ℝ) ^ 3 ≤ 150 * T → (T : ℝ) ≤ 3 * q ^ 3 →
    ((∑ x, f A B x ^ 2 : ℤ) : ℝ) ≤ κ * q ^ 4 →
    ((∑ x, ind (f A B x = 0) : ℤ) : ℝ) ≤ η * q ^ 3 ∧ (miss A B q : ℝ) ≤ η * q ^ 5 := by
  obtain ⟨κ, hκ, Q, h⟩ := num_few hη
  refine ⟨κ, hκ, max Q 10, fun {V} _ _ {A B} _ _ {s q T} hA hB hQ h1 hT hT1 hT2 hF => ?_⟩
  have q0 : 0 < q := h1
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast h1
  have q10 : (10 : ℝ) ≤ q := (le_max_right _ _).trans hQ
  have sT : ∀ b, sd s b (f A B) = T := fun b => by have := hA.sides (B := B) q0 b; omega
  have i2 : ∀ x, ind (f A B x = 0) ^ 2 = ind (f A B x = 0) := fun x => by simp only [ind]; split_ifs <;> simp
  refine h q T ((∑ x, f A B x ^ 2 : ℤ) : ℝ) (S A B q) (miss A B q) ((∑ x, ind (f A B x = 0) : ℤ) : ℝ)
    ((∑ x, f A B x * nb B (f A B) x : ℤ) : ℝ) ((∑ x, ind (f A B x = 0) * n2 A q (f A B) x : ℤ) : ℝ)
    ((le_max_left _ _).trans hQ) q1 hT1 hT2 (by exact_mod_cast (sum_nonneg fun x _ => sq_nonneg (f A B x) : (0 : ℤ) ≤ ∑ x, f A B x ^ 2)) hF
    (by exact_mod_cast sum_nonneg fun x _ => ind_nonneg _) ?_ ?_ ?_ ?_ ?_ ?_
  · have h2 : ∑ x, ind (f A B x = 0) ≤ (Fintype.card V : ℤ) :=
      (sum_le_sum fun x _ => ind_le (f A B x = 0)).trans (by simp)
    have h3 : ((∑ x, ind (f A B x = 0) : ℤ) : ℝ) ≤ ((2 * ((q + 1) * (q ^ 2 + 1)) : ℤ) : ℝ) := by
      exact_mod_cast h2.trans hA.size2
    push_cast at h3 ⊢
    nlinarith [pow_pos (by linarith : (0 : ℝ) < q) 2]
  · have := hA.total hB
    rw [hT] at this; exact_mod_cast this
  · have := (abs_le.1 (hB.mix1 q0 (f A B) (f A B))).2
    have e : ∑ x, f A B x * opp s (f A B) x = 2 * T * T := by
      rw [← hT, sum_mul]; exact sum_congr rfl fun x _ => by rw [opp_eq, sT]
    rw [e] at this; push_cast at this ⊢; linarith
  · have := hA.miss_le hB
    rw [hT] at this; exact_mod_cast this
  · have h2 := hA.S_le hB
    have h3 : ∑ x, ind (f A B x ≠ 0) * n2 A q (f A B) x =
        q * (q + 1) * (2 * T) - ∑ x, ind (f A B x = 0) * n2 A q (f A B) x := by
      rw [← hT, ← sum_n2 hA, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by by_cases e : f A B x = 0 <;> simp [ind, e]
    rw [h3] at h2; exact_mod_cast h2
  · have := (abs_le.1 (hA.mix2 q0 (fun x => ind (f A B x = 0)) (f A B))).1
    have e : ∑ x, ind (f A B x = 0) * sameS s (f A B) x = T * ∑ x, ind (f A B x = 0) := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [sameS, sT]; ring
    simp only [i2] at this
    rw [e] at this; push_cast at this ⊢; linarith

end Close
