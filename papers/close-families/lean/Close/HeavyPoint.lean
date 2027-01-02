import Close.HeavyParts

/-!
# One typical heavy vertex
-/

namespace Close

open Finset

set_option maxHeartbeats 1600000 in
/-- the numbers at one typical heavy vertex -/
theorem num_point {ε K μ δ q c U F1 h1 h2 F2 E2 cx M S : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 ≤ K) (hμ : 0 < μ) (hμ1 : 100 * μ ≤ ε)
    (hδ : 0 < δ) (hδ1 : 100 * (δ * K) ≤ ε) (hq : 1000 * K ≤ ε * q)
    (hc : c = q + 1 - h1) (h10 : 0 ≤ h1) (hh1 : h1 ≤ μ * q) (hF0 : 0 ≤ F1) (hF1 : F1 ≤ K * q)
    (hh2 : h2 ≤ μ * q ^ 2) (hF2 : F2 ≤ K * q ^ 2) (hE : E2 ≤ (1 - ε / 2) * q ^ 2)
    (hx0 : 0 ≤ cx) (hx : cx ≤ δ * q + 1) (hM : M ≤ 3 * δ * q)
    (hU : c ^ 2 - c - cx ^ 2 - M * F1 ≤ U) (hC : U * (q - 1) ≤ 2 * (q + 1) * (F1 + h2) + S)
    (hS : S ≤ (q + 2) * E2 + (δ * q + 1) * F2) : False := by
  have q0 : 1000 * K ≤ q := by
    have : 0 ≤ q := by by_contra h; push Not at h; nlinarith
    nlinarith
  have q1 : 1000 ≤ q := by linarith
  have qp : 0 < q := by linarith
  have q2 : 0 < q ^ 2 := by positivity
  have μ1 : μ ≤ 1 / 100 := by linarith
  have δ1 : δ ≤ 1 / 100 := by nlinarith
  have hq2 : 1000 * (K * q) ≤ ε * q ^ 2 := by nlinarith
  have hq3 : 1000 * q ≤ ε * q ^ 2 := by nlinarith
  have a1 : (1 - 2 * μ) * q ^ 2 ≤ c ^ 2 := by
    have : (1 - μ) * q ≤ c := by rw [hc]; nlinarith
    have := pow_le_pow_left₀ (by nlinarith) this 2
    nlinarith [sq_nonneg (μ * q)]
  have a2 : c ≤ 2 * q := by rw [hc]; linarith
  have a3 : cx ^ 2 ≤ δ * q ^ 2 + 2 * q := by
    have := pow_le_pow_left₀ hx0 hx 2
    have : (δ * q) ^ 2 ≤ δ * q ^ 2 := by nlinarith [mul_pos hδ q2]
    nlinarith
  have a4 : M * F1 ≤ 3 * (δ * K) * q ^ 2 := by
    calc M * F1 ≤ 3 * δ * q * F1 := mul_le_mul_of_nonneg_right hM hF0
      _ ≤ 3 * δ * q * (K * q) := mul_le_mul_of_nonneg_left hF1 (by positivity)
      _ = _ := by ring
  have δK : δ ≤ δ * K := by nlinarith
  have a5 : (1 - ε / 10) * q ^ 2 ≤ U := by nlinarith
  have b1 : (1 - ε / 10) * q ^ 2 * (q - 1) ≤ U * (q - 1) := mul_le_mul_of_nonneg_right a5 (by linarith)
  have b2 : 2 * (q + 1) * (F1 + h2) ≤ 2 * (q + 1) * (K * q + μ * q ^ 2) := by gcongr
  have b3 : (q + 2) * E2 ≤ (q + 2) * ((1 - ε / 2) * q ^ 2) := by gcongr
  have b4 : (δ * q + 1) * F2 ≤ (δ * q + 1) * (K * q ^ 2) := by gcongr
  have tot : (1 - ε / 10) * q ^ 2 * (q - 1) ≤ 2 * (q + 1) * (K * q + μ * q ^ 2) + (q + 2) * ((1 - ε / 2) * q ^ 2)
      + (δ * q + 1) * (K * q ^ 2) := by linarith
  have tot' : q * ((1 - ε / 10) * q * (q - 1)) ≤ q * (2 * (q + 1) * (K + μ * q) + (q + 2) * ((1 - ε / 2) * q)
      + (δ * q + 1) * (K * q)) := by linarith
  have t := le_of_mul_le_mul_left tot' qp
  have e1 : 2 * (q + 1) * (K + μ * q) ≤ 4 * (K * q) + 4 * (μ * q ^ 2) := by nlinarith
  have e2 : (δ * q + 1) * (K * q) ≤ ε / 100 * q ^ 2 + K * q := by nlinarith
  have e3 : μ * q ^ 2 ≤ ε / 100 * q ^ 2 := by nlinarith
  have e4 : (1 - ε / 10) * q ^ 2 - q ≤ (1 - ε / 10) * q * (q - 1) := by nlinarith [mul_pos hε qp]
  have e5 : (q + 2) * ((1 - ε / 2) * q) ≤ (1 - ε / 2) * q ^ 2 + 2 * q := by nlinarith [mul_pos hε qp]
  have e6 : 0 < ε * q ^ 2 := by positivity
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A B : SimpleGraph V} [DecidableRel A.Adj] [DecidableRel B.Adj] {s : V → Bool} {q : ℕ}

/-- marked neighbours gained by an unmarked vertex -/
def eg (A B : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel B.Adj] (H : V → ℤ) (p : V) : ℤ :=
  (1 - H p) * ∑ t, l B A p t * H t

theorem Quad.typical (hA : Quad A s q) (hB : Quad B s q)
    (stable : ∀ x z, x ≠ z → s x = s z → cr A B x z + cr A B z x ≤ cr A B x x + cr A B z z)
    {ε K μ δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 ≤ K) (hμ : 0 < μ) (hμ1 : 100 * μ ≤ ε)
    (hδ : 0 < δ) (hδ1 : 100 * (δ * K) ≤ ε) (hq : 1000 * K ≤ ε * q) (hq2 : 10 ≤ δ * q)
    {H : V → ℤ} (H01 : ∀ v, H v = 0 ∨ H v = 1) (Hl : ∀ v, H v = 0 → (f A B v : ℝ) ≤ δ * q) {x : V}
    (hx : (1 - δ) * q ≤ f A B x)
    (share : ∀ z, z ≠ x → s x = s z → δ * q ≤ f A B z → (f A B z : ℝ) ≤ (1 - δ) * q → (cr A B x z : ℝ) < 3 * δ * q)
    (hh1 : (nb A H x : ℝ) ≤ μ * q) (hh2 : (n2 A q H x : ℝ) ≤ μ * q ^ 2)
    (hF1 : (nb A (fun v => (1 - H v) * f A B v) x : ℝ) ≤ K * q)
    (hF2 : (n2 A q (fun v => (1 - H v) * f A B v) x : ℝ) ≤ K * q ^ 2)
    (hE : (n2 A q (eg A B H) x : ℝ) ≤ (1 - ε / 2) * q ^ 2) : False := by
  have H0 : ∀ v, 0 ≤ H v := fun v => by rcases H01 v with h | h <;> simp [h]
  have H1 : ∀ v, 0 ≤ 1 - H v := fun v => by rcases H01 v with h | h <;> simp [h]
  have qn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have δ1 : δ ≤ 1 / 100 := by nlinarith
  set L : V → ℤ := fun v => (1 - H v) * f A B v
  have L0 : ∀ v, 0 ≤ L v := fun v => mul_nonneg (H1 v) (f_nonneg v)
  set Y : Finset V := univ.filter fun y => A.Adj x y ∧ H y = 0
  have hY : ∀ y ∈ Y, A.Adj x y := fun y hy => (mem_filter.1 hy).2.1
  have sY : ∀ g : V → ℤ, ∑ y ∈ Y, g y = ∑ y, a A x y * ((1 - H y) * g y) := fun g => by
    rw [sum_filter]; refine sum_congr rfl fun y _ => ?_
    by_cases e : A.Adj x y <;> rcases H01 y with h | h <;> simp [e, h, a]
  have cY : (Y.card : ℤ) = q + 1 - nb A H x := by
    have := sY fun _ => 1
    rw [sum_const, nsmul_eq_mul, mul_one] at this
    rw [this, nb, ← hA.row x, ← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring
  have wY : ∑ y ∈ Y, f A B y = nb A L x := sY _
  have czr : ∀ z, cz B z Y ≤ cr A B x z := fun z => by
    rw [cz, cr]
    calc _ = ∑ y ∈ Y, a A x y * a B z y := sum_congr rfl fun y hy => by rw [a_of (hY y hy), one_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => mul_nonneg (a_nonneg _ _) (a_nonneg _ _)
  have cx : (cr A B x x : ℝ) ≤ δ * q + 1 := by
    have := hA.cr_self (B := B) x
    have : (cr A B x x : ℝ) = q + 1 - f A B x := by exact_mod_cast this
    linarith
  have crs : ∀ z, z ≠ x → (cr A B x z : ℝ) ≤ 3 * δ * q := fun z hz => by
    by_contra h
    push Not at h
    have hs : s x = s z := by
      by_contra hs
      have : cr A B x z = 0 := sum_eq_zero fun y _ => by
        by_cases e : A.Adj x y
        · rw [a_not (fun e' : B.Adj z y => hs (by have h1 := hA.side e; have h2 := hB.side e'; cases h3 : s x <;> cases h4 : s z <;> simp_all)), mul_zero]
        · rw [a_not e, zero_mul]
      rw [this] at h; push_cast at h; nlinarith
    have k1 : (cr A B x z : ℝ) + cr A B z x ≤ cr A B x x + cr A B z z := by exact_mod_cast stable x z (Ne.symm hz) hs
    have k2 : (cr A B x z : ℝ) + cr A B z z ≤ q + 2 := by exact_mod_cast cr_add hA hB (Ne.symm hz)
    have k3 : (cr A B z z : ℝ) = q + 1 - f A B z := by exact_mod_cast hA.cr_self (B := B) z
    have k4 : (0 : ℝ) ≤ cr A B z x := by exact_mod_cast cr_nonneg (A := A) (B := B) z x
    exact absurd (share z hz hs (by linarith) (by nlinarith)) (by linarith)
  have hM : ∀ z, z ≠ x → cz B z Y ≤ ⌊3 * δ * q⌋ := fun z hz => Int.le_floor.2 ((by exact_mod_cast czr z : (cz B z Y : ℝ) ≤ cr A B x z).trans (crs z hz))
  have hM0 : 0 ≤ ⌊3 * δ * (q : ℝ)⌋ := Int.floor_nonneg.2 (by positivity)
  have u1 := U_first hA hB hY hM hM0
  have u2 := hA.cost2 hB H01 hY
  have S : ∑ t, (f A B t + 1) * gt A B q H x t ≤ (q + 2) * n2 A q (eg A B H) x + ∑ t, (1 - H t) * (f A B t + 1) * gt A B q H x t := by
    have g0 : ∀ t, 0 ≤ gt A B q H x t := fun t => sum_nonneg fun p _ => mul_nonneg (mul_nonneg (hA.d2_nonneg _ _) (H1 _)) (l_nonneg _ _)
    have e : n2 A q (eg A B H) x = ∑ t, H t * gt A B q H x t := by
      simp only [n2, eg, gt, mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun t _ => sum_congr rfl fun p _ => by ring
    rw [e, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have := f_le (B := B) hA t
    rcases H01 t with h | h <;> rw [h]
    · linarith
    · have := mul_le_mul_of_nonneg_right (by linarith : f A B t + 1 ≤ q + 2) (g0 t); linarith
  have S2 : ((∑ t, (1 - H t) * (f A B t + 1) * gt A B q H x t : ℤ) : ℝ) ≤ (δ * q + 1) * n2 A q L x := by
    have g0 : ∀ t, 0 ≤ gt A B q H x t := fun t => sum_nonneg fun p _ => mul_nonneg (mul_nonneg (hA.d2_nonneg _ _) (H1 _)) (l_nonneg _ _)
    have e : n2 A q L x = ∑ t, gt A B q H x t := by
      simp only [n2, gt]; rw [sum_comm]
      exact sum_congr rfl fun p _ => by rw [← mul_sum, hA.row_l hB]; ring
    rw [e]; push_cast; rw [mul_sum]; refine sum_le_sum fun t _ => ?_
    have gr : (0 : ℝ) ≤ gt A B q H x t := by exact_mod_cast g0 t
    rcases H01 t with h | h
    · rw [h]; push_cast
      have := mul_le_mul_of_nonneg_right (by linarith [Hl t h] : (f A B t : ℝ) + 1 ≤ δ * q + 1) gr; linarith
    · rw [h]; push_cast; have : (0 : ℝ) ≤ (δ * q + 1) * gt A B q H x t := by positivity
      linarith
  rw [wY] at u1 u2
  refine num_point (c := (Y.card : ℤ)) (U := U B Y) (F1 := nb A L x) (h1 := nb A H x) (h2 := n2 A q H x) (F2 := n2 A q L x)
    (E2 := n2 A q (eg A B H) x) (cx := cz B x Y) (M := (⌊3 * δ * (q : ℝ)⌋ : ℤ)) (S := ((∑ t, (f A B t + 1) * gt A B q H x t : ℤ) : ℝ))
    hε hε1 hK hμ hμ1 hδ hδ1 hq (by rw [cY]; push_cast; ring) (by exact_mod_cast nb_nonneg H0 x) hh1 (by exact_mod_cast nb_nonneg L0 x) hF1 hh2 hF2 hE
    (by exact_mod_cast cz_nonneg x Y) ((by exact_mod_cast czr x : (cz B x Y : ℝ) ≤ cr A B x x).trans cx) (Int.floor_le _)
    (by exact_mod_cast u1) (by exact_mod_cast u2) ?_
  have S' : ((∑ t, (f A B t + 1) * gt A B q H x t : ℤ) : ℝ) ≤ (q + 2) * n2 A q (eg A B H) x + ((∑ t, (1 - H t) * (f A B t + 1) * gt A B q H x t : ℤ) : ℝ) := by
    exact_mod_cast S
  linarith

end Close
