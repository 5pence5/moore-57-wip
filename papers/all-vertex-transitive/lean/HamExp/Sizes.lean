import HamExp.Layers
import HamExp.Cut

/-! All sizes, with numbers. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false

/-- numbers of parts; `D` stands for (an upper bound of) `1/δ` and `p` for the logarithm -/
lemma params {p D : ℕ} (hp : 1 ≤ p) (hD : 1 ≤ D) :
    ∃ r sp T0 M N1 N2 : ℕ,
      M = 800 * D ∧ N1 = 167 * 10 ^ 6 * p * D ^ 3 ∧ N2 = 116 * 10 ^ 11 * p ^ 3 * D ^ 5 ∧
      2 ^ r ≤ 132 * 10 ^ 15 * p ^ 4 * D ^ 6 ∧
      7 * Fintype.card (Rem M N1 N2 p sp) + 8 * M + 20 ≤ T0 ∧
      Fintype.card (Role M N1 N2 p sp T0) = 2 ^ r := by
  set A := p ^ 4 * D ^ 5 with hA
  have hp' : 0 < p := hp
  have hD' : 0 < D := hD
  have a1 : D ≤ A := by
    calc D = 1 * D ^ 1 := by ring
      _ ≤ p ^ 4 * D ^ 5 := Nat.mul_le_mul (Nat.one_le_pow _ _ hp') (Nat.pow_le_pow_right hD' (by norm_num))
  have a2 : p * (p * D ^ 3) ≤ A := by
    calc p * (p * D ^ 3) = p ^ 2 * D ^ 3 := by ring
      _ ≤ p ^ 4 * D ^ 5 := Nat.mul_le_mul (Nat.pow_le_pow_right hp' (by norm_num)) (Nat.pow_le_pow_right hD' (by norm_num))
  have a3 : p * (p ^ 3 * D ^ 5) = A := by rw [hA]; ring
  have a4 : 1 ≤ A := le_trans hD a1
  set B := 66 * 10 ^ 15 * (A * D) with hB
  have hB1 : 1 < B := by have := Nat.mul_le_mul a4 hD; omega
  set r := Nat.clog 2 B with hr
  have r1 : B ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) _
  have r2 : 2 ^ r ≤ 2 * B := by
    have h1 : 2 ^ r.pred < B := Nat.pow_pred_clog_lt_self 2 hB1
    have h2 : 0 < r := Nat.clog_pos (b := 2) (by norm_num) hB1
    have h3 : r = r.pred + 1 := by rw [← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos h2]
    rw [h3, pow_succ]; omega
  have a5 : A ≤ A * D := Nat.le_mul_of_pos_right _ hD'
  set c0 := 2 * (3 * (800 * D) + 1) + p * (167 * 10 ^ 6 * p * D ^ 3) + p * (116 * 10 ^ 11 * p ^ 3 * D ^ 5) with hc0
  have b2 : p * (167 * 10 ^ 6 * p * D ^ 3) = 167 * 10 ^ 6 * (p * (p * D ^ 3)) := by ring
  have b3 : p * (116 * 10 ^ 11 * p ^ 3 * D ^ 5) = 116 * 10 ^ 11 * A := by rw [← a3]; ring
  have hc1 : c0 ≤ 11601 * 10 ^ 9 * A := by rw [hc0, b2, b3]; omega
  have hc2 : c0 ≤ 2 ^ r := by omega
  have hM0 : 0 < 800 * D := by omega
  refine ⟨r, (2 ^ r - c0) % (800 * D), (2 ^ r - c0) / (800 * D), 800 * D, _, _,
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  · refine r2.trans (le_of_eq ?_); rw [hB, hA]; ring
  · have hsp : (2 ^ r - c0) % (800 * D) < 800 * D := Nat.mod_lt _ hM0
    rw [Nat.le_div_iff_mul_le hM0]
    have h1 : Fintype.card (Rem (800 * D) (167 * 10 ^ 6 * p * D ^ 3) (116 * 10 ^ 11 * p ^ 3 * D ^ 5) p
        ((2 ^ r - c0) % (800 * D))) ≤ 11601 * 10 ^ 9 * A := by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
      rw [b2, b3]; omega
    have h2 : 7 * Fintype.card (Rem (800 * D) (167 * 10 ^ 6 * p * D ^ 3) (116 * 10 ^ 11 * p ^ 3 * D ^ 5) p
        ((2 ^ r - c0) % (800 * D))) + 8 * (800 * D) + 20 ≤ 8121 * 10 ^ 10 * A := by omega
    refine (Nat.mul_le_mul_right _ h2).trans ?_
    have h3 : 8121 * 10 ^ 10 * A * (800 * D) = 8121 * 10 ^ 10 * 800 * (A * D) := by ring
    rw [h3]; omega
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
    have := Nat.div_add_mod' (2 ^ r - c0) (800 * D)
    omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma part_deg {b A S q : ℝ} (hb : 0 < b) (hq : 0 ≤ q) (hqb : 10 ^ 5 * q ≤ b) (hA : |A - b| ≤ b / 50)
    (hA0 : 0 ≤ A) (hS : 0 ≤ S) (h : |√S - √A| ≤ 10 * √q) : |S - b| ≤ b / 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  obtain ⟨h3, h4⟩ := abs_le.1 hA
  have s1 := Real.sq_sqrt hS
  have s2 := Real.sq_sqrt hA0
  have s3 := Real.sq_sqrt hq
  have p1 := Real.sqrt_nonneg S
  have p2 := Real.sqrt_nonneg A
  have p3 := Real.sqrt_nonneg q
  set x := √S; set y := √A; set z := √q
  have h5 : 200 * z ≤ y := by nlinarith
  rw [abs_le]; constructor
  · nlinarith
  · nlinarith

set_option maxHeartbeats 1000000 in
/-- **Hamilton cycles in nearly regular bipartite graphs with a gap, with numbers.** -/
theorem ham_core {X Y : Finset V} {β δ : ℝ} {m p D : ℕ} {x0 y0 : V} {Z : Finset V}
    (hX : X.card = m) (hY : Y.card = m) (hx0 : x0 ∉ X) (hy0 : y0 ∉ Y)
    (hXY : Disjoint (insert x0 X) (insert y0 Y))
    (iX : ∀ x ∈ insert x0 X, ∀ y ∈ insert x0 X, ¬ G.Adj x y)
    (iY : ∀ x ∈ insert y0 Y, ∀ y ∈ insert y0 Y, ¬ G.Adj x y)
    (hβ : 0 < β) (hδ0 : 0 < δ) (hδ : δ ≤ 1)
    (hbil : ∀ f g : V → ℝ, |∑ x ∈ X, ∑ y ∈ Y, f x * (ad G x y - β) * g y|
      ≤ (1 - δ) * (β * m) * (√(∑ x ∈ X, f x ^ 2) * √(∑ y ∈ Y, g y ^ 2)))
    (dX : ∀ x ∈ insert x0 X, |(dg G x Y : ℝ) - β * m| ≤ δ / 1024 * (β * m))
    (dY : ∀ y ∈ insert y0 Y, |(dg G y X : ℝ) - β * m| ≤ δ / 1024 * (β * m))
    (hp : 8 * (Fintype.card V) ^ 2 < 4 ^ p) (hD : 1 / δ ≤ D)
    (hbig : 2 * 10 ^ 34 * (p:ℝ) ^ 8 * (D:ℝ) ^ 12 ≤ β * m)
    (hV : ∀ v, v ∈ insert x0 X ∨ v ∈ insert y0 Y ∨ v ∈ Z) (hZ : ∀ z ∈ Z, z ∉ insert x0 X ∧ z ∉ insert y0 Y)
    (hsp : (G.Adj x0 y0 ∧ Z = ∅) ∨ ∃ z, Z = {z} ∧ G.Adj x0 z ∧ G.Adj z y0) : G.IsHamiltonian := by
  classical
  have hV1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨x0⟩
  have hp1 : 1 ≤ p := by
    by_contra h
    have : p = 0 := by omega
    subst this; have := Nat.one_le_pow 2 _ hV1; omega
  have hV2 : Fintype.card V < 2 ^ p := by
    have : (Fintype.card V) ^ 2 < (2 ^ p) ^ 2 := by
      rw [← pow_mul, mul_comm p 2, pow_mul]; norm_num; omega
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
  have hDr : (1:ℝ) ≤ D := le_trans (by rw [le_div_iff₀ hδ0]; linarith) hD
  have hD1 : 1 ≤ D := by exact_mod_cast hDr
  have hpr : (1:ℝ) ≤ p := by exact_mod_cast hp1
  have hDδ : 1 ≤ D * δ := by rwa [div_le_iff₀ hδ0] at hD
  obtain ⟨r, sp, T0, M, N1, N2, hM, hN1, hN2, hr, hT0, hcard⟩ := params hp1 hD1
  have hN10 : 0 < N1 := by rw [hN1]; positivity
  have hN20 : 0 < N2 := by rw [hN2]; positivity
  set W : ℕ := 2 ^ r with hW
  have hW0 : 0 < W := by positivity
  have hWr : (W:ℝ) ≤ 132 * 10 ^ 15 * p ^ 4 * D ^ 6 := by exact_mod_cast hr
  have hW0r : (1:ℝ) ≤ W := by exact_mod_cast hW0
  have hbm : 0 < β * m := lt_of_lt_of_le (by positivity) hbig
  have hβ2 : β ≤ 2 := by
    have h1 := (abs_le.1 (dX x0 (mem_insert_self _ _))).1
    have h2 : (dg G x0 Y : ℝ) ≤ m := by
      have := card_le_card (filter_subset (fun y => G.Adj x0 y) Y)
      rw [hY] at this; exact_mod_cast this
    have hm : (0:ℝ) < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hbm; simp at hbm
      · exact_mod_cast h
    have h3 : β * m ≤ 2 * m := by nlinarith
    exact le_of_mul_le_mul_right h3 hm
  set e := m / W with he
  have e1 : W * e ≤ m := Nat.mul_div_le m W
  have e2 : m < W * (e + 1) := Nat.lt_mul_div_succ m hW0
  have e1r : (W:ℝ) * e ≤ m := by exact_mod_cast e1
  have e2r : (m:ℝ) < W * (e + 1) := by exact_mod_cast e2
  have hP1 : (1:ℝ) ≤ p ^ 4 * D ^ 6 := by
    have h1 := one_le_pow₀ hpr (n := 4); have h2 := one_le_pow₀ hDr (n := 6); nlinarith
  have hbe : 140 * 10 ^ 15 * ((p:ℝ) ^ 4 * D ^ 6) ≤ β * e := by
    by_contra h
    have h : β * e < 140 * 10 ^ 15 * ((p:ℝ) ^ 4 * D ^ 6) := lt_of_not_ge h
    have h1 : β * m ≤ W * (β * e + 2) := by nlinarith
    have h2 : W * (β * e + 2) ≤ (132 * 10 ^ 15 * ((p:ℝ) ^ 4 * D ^ 6)) * (140 * 10 ^ 15 * ((p:ℝ) ^ 4 * D ^ 6) + 2) := by
      apply mul_le_mul
      · linarith
      · linarith
      · positivity
      · positivity
    have h3 : 2 * 10 ^ 34 * (p:ℝ) ^ 8 * (D:ℝ) ^ 12 = 2 * 10 ^ 34 * ((p:ℝ) ^ 4 * D ^ 6) ^ 2 := by ring
    rw [h3] at hbig
    nlinarith
  have hWe : (W:ℝ) ≤ β * e := by linarith
  have hbe0 : 0 < β * e := lt_of_lt_of_le (by positivity) hbe
  have he0r : (0:ℝ) < e := by
    by_contra h; have : (e:ℝ) = 0 := le_antisymm (le_of_not_gt h) (by positivity)
    rw [this, mul_zero] at hbe0; exact lt_irrefl _ hbe0
  have he0 : 0 < e := by exact_mod_cast he0r
  have hp4 : (p:ℝ) ≤ p ^ 4 := by
    calc (p:ℝ) = p ^ 1 := (pow_one _).symm
      _ ≤ p ^ 4 := pow_le_pow_right₀ hpr (by norm_num)
  have hD6 : (D:ℝ) ^ 4 ≤ D ^ 6 := pow_le_pow_right₀ hDr (by norm_num)
  have hD61 : (D:ℝ) ≤ D ^ 6 := by
    calc (D:ℝ) = D ^ 1 := (pow_one _).symm
      _ ≤ D ^ 6 := pow_le_pow_right₀ hDr (by norm_num)
  have hpD : (p:ℝ) * D ^ 4 ≤ p ^ 4 * D ^ 6 := mul_le_mul hp4 hD6 (by positivity) (by positivity)
  have hpbe : 10 ^ 5 * (p:ℝ) ≤ β * e := by
    have : (p:ℝ) * 1 ≤ p * D ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hDr) (by positivity)
    nlinarith
  have hXY' : Disjoint X Y := disjoint_of_subset_left (subset_insert _ _) (disjoint_of_subset_right (subset_insert _ _) hXY)
  obtain ⟨P, Q, hP, hQ, dP, dQ, hgood, degP, degQ⟩ := cut_parts G (β := β) (δ := δ) (η := δ / 128) (m := m) (n := e)
    (r := r) (p := p) (X := X) (Y := Y) hX hY hXY'
    (fun x hx y hy => iX x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    (fun x hx y hy => iY x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)) hβ hδ0 hδ (by positivity) (by linarith)
    e1 e2 hbil
    (fun x hx => (dX x (mem_insert_of_mem hx)).trans (le_of_eq (by ring)))
    (fun x hx => (dY x (mem_insert_of_mem hx)).trans (le_of_eq (by ring))) hp
    (by
      have h1 : (1:ℝ) ≤ D ^ 4 * δ ^ 4 := by rw [← mul_pow]; exact one_le_pow₀ hDδ
      have h2 : 140 * 10 ^ 15 * ((p:ℝ) * D ^ 4) ≤ β * e := by linarith
      have h3 : 140 * 10 ^ 15 * (p:ℝ) ≤ δ ^ 4 * (β * e) := by
        calc 140 * 10 ^ 15 * (p:ℝ) ≤ 140 * 10 ^ 15 * (p:ℝ) * (D ^ 4 * δ ^ 4) := le_mul_of_one_le_right (by positivity) h1
          _ = δ ^ 4 * (140 * 10 ^ 15 * ((p:ℝ) * D ^ 4)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : δ ^ 2 * (δ / 128) ^ 2 * (β * e) = δ ^ 4 * (β * e) / 16384 := by ring
      rw [h4]; linarith)
  let ε : Role M N1 N2 p sp T0 ≃ Fin (2 ^ r) := Fintype.equivFinOfCardEq hcard
  have hrho : (rho ^ r) ^ 2 * W = 1 := by rw [hW]; exact_mod_cast rho_pow_sq r
  have hrho0 : 0 ≤ rho ^ r := pow_nonneg rho_pos.le _
  have degs : ∀ (Y : Finset V) (Q : Fin (2 ^ r) → Finset V) v,
      |(dg G v Y : ℝ) - β * m| ≤ δ / 1024 * (β * m) →
      (∀ i, |√(dg G v (Q i) : ℝ) - rho ^ r * √(dg G v Y : ℝ)| ≤ 10 * √p) →
      ∀ i, |(dg G v (Q i) : ℝ) - β * e| ≤ β * e / 4 := by
    intro Y Q v h1 h2 i
    have h3 : rho ^ r * √(dg G v Y : ℝ) = √((rho ^ r) ^ 2 * dg G v Y) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hrho0]
    have h4 := h2 i
    rw [h3] at h4
    refine part_deg hbe0 (by positivity) hpbe ?_ (by positivity) (by positivity) h4
    have h5 : |(dg G v Y : ℝ) - β * m| ≤ β * m / 1000 := h1.trans (by nlinarith)
    obtain ⟨h6, h7⟩ := abs_le.1 h5
    have h8 : β * m ≤ W * (β * e) * (1 + 1/1000) := by
      have t1 : β * m ≤ W * (β * e + 2) := by nlinarith
      have t2 : 2000 ≤ β * e := by nlinarith
      nlinarith
    have h9 : W * (β * e) ≤ β * m := by nlinarith
    set q := (rho ^ r) ^ 2
    have hq0 : 0 ≤ q := by positivity
    have h10 : q * (W * (β * e)) = β * e := by rw [← mul_assoc, hrho, one_mul]
    have u1 : q * dg G v Y ≤ q * (W * (β * e) * (1 + 1/1000) * (1 + 1/1000)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hq0
    have u2 : q * (W * (β * e) * (1 - 1/1000)) ≤ q * dg G v Y :=
      mul_le_mul_of_nonneg_left (by nlinarith) hq0
    have u3 : q * (W * (β * e) * (1 + 1/1000) * (1 + 1/1000)) = β * e * (1 + 1/1000) * (1 + 1/1000) := by
      linear_combination (1 + 1/1000) * (1 + 1/1000) * h10
    have u4 : q * (W * (β * e) * (1 - 1/1000)) = β * e * (1 - 1/1000) := by
      linear_combination (1 - 1/1000) * h10
    rw [u3] at u1; rw [u4] at u2
    rw [abs_le]; constructor <;> linarith
  have S : Sys G (insert x0 X) (insert y0 Y) β (δ / 2) (δ / 128) e M N1 N2 p sp T0 (fun ρ => P (ε ρ)) (fun ρ => Q (ε ρ)) :=
    { hXY := hXY
      iX := iX
      iY := iY
      hP := fun ρ => (hP _).trans (subset_insert _ _)
      hQ := fun ρ => (hQ _).trans (subset_insert _ _)
      dP := fun ρ ρ' h => dP _ _ (ε.injective.ne h)
      dQ := fun ρ ρ' h => dQ _ _ (ε.injective.ne h)
      good := fun ρ ρ' => hgood _ _
      degX := fun v hv ρ => degs Y Q v (dX v hv) (fun i => degQ v i) _
      degY := fun v hv ρ => degs X P v (dY v hv) (fun i => degP v i) _
      hβ := hβ
      hδ0 := by linarith
      hδ := by linarith
      hη0 := by linarith
      hη := by linarith
      he := he0
      hM := by omega
      hJ := hV2 }
  have left : ∀ (X : Finset V) (x0 : V) (P : Fin (2 ^ r) → Finset V), X.card = m → x0 ∉ X → (∀ i, P i ⊆ X) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (∀ i, (P i).card = e) →
      (((insert x0 X).filter fun v => ∀ ρ, v ∉ P (ε ρ)).card : ℝ) ≤ β * e := by
    intro X x0 P hX hx0 hP dP cP
    have h1 : ((insert x0 X).filter fun v => ∀ ρ, v ∉ P (ε ρ)) ⊆ insert x0 X \ univ.biUnion P := by
      intro v hv
      obtain ⟨h1, h2⟩ := mem_filter.1 hv
      refine mem_sdiff.2 ⟨h1, fun h => ?_⟩
      obtain ⟨i, _, h⟩ := mem_biUnion.1 h
      exact h2 (ε.symm i) (by rwa [Equiv.apply_symm_apply])
    have h2 : (univ.biUnion P).card = W * e := by
      rw [card_biUnion fun i _ j _ h => dP i j h]; simp [cP, hW]
    have h3 := card_le_card h1
    rw [card_sdiff_of_subset ((biUnion_subset.2 fun i _ => hP i).trans (subset_insert _ _)), h2,
      card_insert_of_notMem hx0, hX] at h3
    have h4 : ((insert x0 X).filter fun v => ∀ ρ, v ∉ P (ε ρ)).card ≤ W := by
      rw [mul_add] at e2; omega
    exact le_trans (by exact_mod_cast h4) hWe
  have hMr : (M:ℝ) = 800 * D := by rw [hM]; push_cast; ring
  have hinv : 33 / (δ / 2) ≤ 66 * D := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hN1r : (N1:ℝ) = 167 * 10 ^ 6 * p * D ^ 3 := by rw [hN1]; push_cast; ring
  have hN2r : (N2:ℝ) = 116 * 10 ^ 11 * p ^ 3 * D ^ 5 := by rw [hN2]; push_cast; ring
  have hpDD : (1:ℝ) ≤ p * D := by nlinarith
  have q0 : 33 / (δ / 2) * (2 * ((64 * D * p : ℕ):ℝ) + 3) ≤ 66 * D * (131 * (p * D)) := by
    refine mul_le_mul hinv ?_ (by positivity) (by positivity)
    push_cast; nlinarith
  refine ham_of_sys S (n := 64 * D * p) (x0 := x0) (y0 := y0) (Z := Z) ?_ hN10 hN20 ?_ ?_ ?_ ?_ ?_ hT0
    (left X x0 P hX hx0 hP dP fun i => (hgood i ⟨0, hW0⟩).cP) (left Y y0 Q hY hy0 hQ dQ fun i => (hgood ⟨0, hW0⟩ i).cQ)
    (by rw [card_insert_of_notMem hx0, card_insert_of_notMem hy0, hX, hY]) (mem_insert_self _ _) (mem_insert_self _ _)
    (fun ρ h => hx0 (hP _ h)) (fun ρ h => hy0 (hQ _ h)) hV hZ hsp
  · have h1 : (2:ℝ) ≤ (1 + δ / 2 / 32) ^ (64 * D) := by
      have := one_add_mul_le_pow (a := δ / 2 / 32) (by linarith) (64 * D)
      refine le_trans ?_ this
      push_cast; nlinarith
    have h2 : (2:ℝ) ^ p ≤ (1 + δ / 2 / 32) ^ (64 * D * p) := by
      calc (2:ℝ) ^ p ≤ ((1 + δ / 2 / 32) ^ (64 * D)) ^ p := pow_le_pow_left₀ (by norm_num) h1 _
        _ = _ := by rw [← pow_mul]
    have h3 : (Fintype.card V : ℝ) < 2 ^ p := by exact_mod_cast hV2
    linarith
  · rw [hMr, hN1r]
    have h1 : (3 * (800 * (D:ℝ)) + 1) * 8 ≤ 19208 * D := by linarith
    calc 33 / (δ / 2) * (2 * ((64 * D * p : ℕ):ℝ) + 3) * (3 * (800 * (D:ℝ)) + 1) * 8
        = 33 / (δ / 2) * (2 * ((64 * D * p : ℕ):ℝ) + 3) * ((3 * (800 * (D:ℝ)) + 1) * 8) := by ring
      _ ≤ 66 * D * (131 * (p * D)) * (19208 * D) := mul_le_mul q0 h1 (by positivity) (by positivity)
      _ = 166072368 * (p * D ^ 3) := by ring
      _ ≤ 167 * 10 ^ 6 * (p * D ^ 3) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  · rw [hMr, hN1r, hN2r]
    have t1 : (D:ℝ) ≤ p ^ 2 * D ^ 3 := by
      have a1 := one_le_pow₀ hpr (n := 2)
      have a2 : (D:ℝ) ^ 1 ≤ D ^ 3 := pow_le_pow_right₀ hDr (by norm_num)
      nlinarith
    have t2 : (1:ℝ) ≤ p ^ 2 * D ^ 3 := hDr.trans t1
    have h1 : (6 * (800 * (D:ℝ)) + 3 + p * (167 * 10 ^ 6 * p * D ^ 3)) * 8 ≤ 1336038424 * (p ^ 2 * D ^ 3) := by
      have : (p:ℝ) * (167 * 10 ^ 6 * p * D ^ 3) = 167 * 10 ^ 6 * (p ^ 2 * D ^ 3) := by ring
      rw [this]; linarith
    calc (33 / (δ / 2) * (2 * ((64 * D * p : ℕ):ℝ) + 3) * (6 * (800 * (D:ℝ)) + 3 + p * (167 * 10 ^ 6 * p * D ^ 3)) * (8:ℝ) : ℝ)
        = 33 / (δ / 2) * (2 * ((64 * D * p : ℕ):ℝ) + 3) * ((6 * (800 * (D:ℝ)) + 3 + p * (167 * 10 ^ 6 * p * D ^ 3)) * (8:ℝ)) := by ring
      _ ≤ 66 * D * (131 * (p * D)) * (1336038424 * (p ^ 2 * D ^ 3)) := mul_le_mul q0 h1 (by positivity) (by positivity)
      _ = 8646 * 1336038424 * (p ^ 3 * D ^ 5) := by ring
      _ ≤ 116 * 10 ^ 11 * (p ^ 3 * D ^ 5) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 116 * 10 ^ 11 * (p:ℝ) ^ 3 * (D:ℝ) ^ 5 := by ring
  · nlinarith
  · rw [hMr]; nlinarith
  · have h1 : β * e ≤ 2 * e := mul_le_mul_of_nonneg_right hβ2 he0r.le
    have h2 : (16 * M : ℝ) ≤ e := by
      rw [hMr]
      have : (D:ℝ) ≤ p ^ 4 * D ^ 6 := by
        have := one_le_pow₀ hpr (n := 4); nlinarith
      nlinarith
    exact_mod_cast h2

end HamExp
