import Close.Heavy
import Close.NotFew
import Close.Rigid

/-!
# A quadrangle with regular points and lines is `2q³` away from every other quadrangle

`Regular A` says that all pairs of points and all pairs of lines of `A` are regular. The symplectic
quadrangle `W(q)`, `q` even, has this property.
-/

namespace Close

open Finset Equiv

theorem num_heavy {κ δ q F h : ℝ} (hq : 11200 / κ ≤ q) (q1 : 1 ≤ q) (hκ : 0 < κ) (h0 : 0 ≤ h)
    (h1 : κ * q ^ 4 < F) (h2 : F ≤ (q + 1) ^ 2 * h + 700 * q ^ 3) : κ / 8 * q ^ 2 ≤ h := by
  have q0 : 0 < q := by linarith
  rw [div_le_iff₀ hκ] at hq
  have h3 : 1400 * q ^ 3 ≤ κ * q ^ 4 := by
    have := mul_le_mul_of_nonneg_right hq (pow_pos q0 3).le
    have : 0 < q ^ 3 := by positivity
    nlinarith
  have h4 : (q + 1) ^ 2 * h ≤ 4 * q ^ 2 * h := mul_le_mul_of_nonneg_right (by nlinarith) h0
  have h5 : q ^ 2 * (κ / 8 * q ^ 2) ≤ q ^ 2 * h := by nlinarith
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- the theorem for a `B` that no exchange of two labels brings nearer to `A` -/
theorem sharp_stable {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ Q : ℝ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ} {T : ℤ},
    Quad A s q → Quad B s q → Regular A → Q ≤ q → ∑ x, f A B x = 2 * T → (q : ℝ) ^ 3 ≤ 150 * T →
    (∀ x z, x ≠ z → s x = s z → cr A B x z + cr A B z x ≤ cr A B x x + cr A B z z) → (2 - ε) * (q : ℝ) ^ 3 ≤ T := by
  classical
  obtain ⟨κ, hκ, Q1, h1⟩ := regular_not_few hε hε1
  have κ' : 0 < min (κ / 16) (1 / 8) := lt_min (by positivity) (by norm_num)
  obtain ⟨δ, δ0, δ1, Q2, h2⟩ := heavy_side (ε := ε / 2) (κ := min (κ / 16) (1 / 8)) (by positivity) (by linarith) κ'
  refine ⟨max (max Q1 Q2) (max (11200 / κ) 200), fun {V} _ _ {A B} _ _ {s q T} hA hB hr hQ hT hT1 stable => ?_⟩
  simp only [max_le_iff] at hQ
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hQ
  by_contra hlt
  push Not at hlt
  have q0 : (0 : ℝ) < q := by linarith
  have h0 : 0 < q := by exact_mod_cast q0
  have hT2 : (T : ℝ) ≤ 2 * q ^ 3 := by nlinarith [pow_pos q0 3]
  have T0 : 0 ≤ T := by have := sum_nonneg fun x (_ : x ∈ univ) => f_nonneg (A := A) (B := B) x; omega
  have big := h1 hA hB hr q1 (by omega) hT hT1 hlt.le
  set H : V → ℤ := fun v => if (f A B v : ℝ) ≤ δ * q then 0 else 1 with hH
  have H01 : ∀ v, H v = 0 ∨ H v = 1 := fun v => by simp only [hH]; split_ifs <;> simp
  have H0 : ∀ v, 0 ≤ H v := fun v => by rcases H01 v with h | h <;> simp [h]
  have Hl : ∀ v, H v = 0 → (f A B v : ℝ) ≤ δ * q := fun v h => by by_contra h'; simp [hH, h'] at h
  have Hh : ∀ v, H v = 1 → δ * q < f A B v := fun v h => by by_contra h'; simp [hH, not_lt.1 h'] at h
  have side := fun b => h2 (b := b) hA hB q2 hT hT2 stable H01 Hl Hh
  have sL2 := hA.light_sq hB (by exact_mod_cast q4) hT hT2 T0 H01 (fun v h => by
    have := Hl v h
    have : (4 * f A B v : ℝ) ≤ q := by nlinarith
    exact_mod_cast this)
  have sumH : ∑ x, H x = (∑ x, on s true H x) + ∑ x, on s false H x := sum_sd H
  have F2 : ((∑ x, f A B x ^ 2 : ℤ) : ℝ) ≤ (q + 1) ^ 2 * ((∑ x, H x : ℤ) : ℝ) + 700 * q ^ 3 := by
    have : ∑ x, f A B x ^ 2 ≤ (q + 1) ^ 2 * ∑ x, H x + ∑ x, ((1 - H x) * f A B x) ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]; refine sum_le_sum fun x _ => ?_
      have := pow_le_pow_left₀ (f_nonneg (A := A) (B := B) x) (hA.f_le (B := B) x) 2
      rcases H01 x with h | h <;> rw [h]
      · linarith
      · linarith
    have : ((∑ x, f A B x ^ 2 : ℤ) : ℝ) ≤ (q + 1) ^ 2 * ((∑ x, H x : ℤ) : ℝ) + ((∑ x, ((1 - H x) * f A B x) ^ 2 : ℤ) : ℝ) := by
      exact_mod_cast this
    linarith
  have many := num_heavy (δ := δ) q3 (by linarith) hκ (by exact_mod_cast sum_nonneg fun x _ => H0 x) big F2
  have q20 : (0 : ℝ) < q ^ 2 := by positivity
  have m1 : min (κ / 16) (1 / 8) * (q : ℝ) ^ 2 ≤ κ / 16 * q ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) q20.le
  have m2 : min (κ / 16) (1 / 8) * (q : ℝ) ^ 2 ≤ 1 / 8 * q ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) q20.le
  have start : ∃ b, min (κ / 16) (1 / 8) * (q : ℝ) ^ 2 ≤ ((∑ x, on s b H x : ℤ) : ℝ) := by
    by_contra h
    push Not at h
    have a1 := h true
    have a2 := h false
    rw [sumH, Int.cast_add] at many
    linarith
  obtain ⟨b, hb⟩ := start
  have s1 := side b hb
  have g1 := eg_heavy hA hB H01 b
  have c1 : sd s (!b) (fun t => H t * f A B t) ≤ (q + 1) * ∑ x, on s (!b) H x := by
    rw [sd, mul_sum]; refine sum_le_sum fun x _ => ?_
    have := hA.f_le (B := B) x
    have h3 : 0 ≤ on s (!b) H x := mul_nonneg (ind_nonneg _) (H0 x)
    have := mul_le_mul_of_nonneg_right this h3
    simp only [on] at this ⊢; linarith
  have hb' : min (κ / 16) (1 / 8) * (q : ℝ) ^ 2 ≤ ((∑ x, on s (!b) H x : ℤ) : ℝ) := by
    refine m2.trans ?_
    have h3 : (1 - ε / 2) * (q : ℝ) ^ 3 ≤ (q + 1) * ((∑ x, on s (!b) H x : ℤ) : ℝ) := s1.trans (by exact_mod_cast g1.trans c1)
    have h4 : 1 / 2 * (q : ℝ) ^ 3 ≤ (1 - ε / 2) * (q : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : ((q : ℝ) + 1) * (1 / 8 * q ^ 2) ≤ 1 / 2 * q ^ 3 := by nlinarith
    exact le_of_mul_le_mul_left (h5.trans (h4.trans h3)) (by linarith)
  have s2 := side (!b) hb'
  have g2 := eg_heavy hA hB H01 (!b)
  have g3 := sd_mono (s := s) (eg_le hA hB H01) b
  have tot : sd s b (fun v => (1 - H v) * f A B v) + sd s b (fun t => H t * f A B t) = T := by
    rw [← hA.opp_const h0 hT b, sd, sd, sd, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [Bool.not_not] at g2
  have : ((sd s b (eg A B H) : ℤ) : ℝ) + sd s (!b) (eg A B H) ≤ T := by exact_mod_cast (by linarith : sd s b (eg A B H) + sd s (!b) (eg A B H) ≤ T)
  linarith

/-- **The sharp order for quadrangles with regular points and lines.** For every `ε > 0` there is `Q` such that, for
`q ≥ Q`: if `A` and `B` are generalised quadrangles of order `(q,q)` with the same points and lines, all pairs of points
and of lines of `A` are regular, and no relabelling of the points and of the lines takes `A` to `B`, then at least
`(2 - ε) q³` incidences of `A` are missing from `B`. -/
theorem sharp_quadrangles {ε : ℝ} (hε : 0 < ε) : ∃ Q : ℝ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
    {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ},
    Quad A s q → Quad B s q → Regular A → Q ≤ q → (¬ ∃ σ : A ≃g B, ∀ v, s (σ v) = s v) →
    (2 - ε) * (q : ℝ) ^ 3 ≤ lost A B := by
  obtain ⟨Q, h⟩ := sharp_stable (ε := min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  refine ⟨max Q 300, fun {V} _ _ {A B} _ _ {s q} hA hB hr hQ hno => ?_⟩
  simp only [max_le_iff] at hQ
  have hq : 300 ≤ q := by exact_mod_cast hQ.2
  obtain ⟨σ, hσ, least⟩ := exists_min_image (univ.filter fun σ : Perm V => ∀ v, s (σ v) = s v) (fun σ => lost A (rel B σ))
    ⟨1, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hσ least
  have hC := rel_quad hB hσ
  have far : q ^ 3 ≤ 150 * lost A (rel B σ) := by
    by_contra h'
    have h' : 100 * lost A (rel B σ) < q ^ 3 := by omega
    obtain ⟨τ, hτ⟩ := close_quadrangles hA hC hq h'
    exact hno ⟨⟨τ.toEquiv.trans σ, fun {p r} => τ.map_rel_iff⟩, fun v => (hσ _).trans (hτ v)⟩
  have stable : ∀ x z, x ≠ z → s x = s z →
      cr A (rel B σ) x z + cr A (rel B σ) z x ≤ cr A (rel B σ) x x + cr A (rel B σ) z z := fun x z hxz hs => by
    have h1 := least (σ * swap x z) fun v => by
      rw [Perm.mul_apply, hσ, swap_apply_def]; split_ifs with e1 e2
      · rw [e1, hs]
      · rw [e2, hs]
      · rfl
    have h2 := exchange (A := A) (B := rel B σ) hxz
    have h3 := two_lost A (rel B σ)
    have h4 := two_lost A (rel (rel B σ) (swap x z))
    have h5 : lost A (rel (rel B σ) (swap x z)) = lost A (rel B (σ * swap x z)) := rfl
    have h6 : 0 ≤ a A x z * a (rel B σ) x z := mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
    omega
  have h1 := h hA hC hr hQ.1 (T := lost A (rel B σ)) (two_lost _ _).symm (by exact_mod_cast far) stable
  have h2 : lost A (rel B σ) ≤ lost A B := least 1 fun _ => rfl
  have h3 : (lost A (rel B σ) : ℝ) ≤ lost A B := by exact_mod_cast h2
  have h4 : (2 - ε) * (q : ℝ) ^ 3 ≤ (2 - min ε 1) * (q : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) (by positivity)
  push_cast at h1
  linarith

end Close
