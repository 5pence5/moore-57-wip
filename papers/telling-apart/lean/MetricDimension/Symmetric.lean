import MetricDimension.SignUpper
import MetricDimension.SymRich

/-! **Symmetric groups, both bounds.** For `m` large the number of probes needed to find a moving target in the multiplication table
of `S_m` is between `(3/4 - ε) m!` and `(3/4 + ε) m!`. -/

open Finset Equiv

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

/-- A lower bound for every group with a sign whose other representations are large. -/
theorem sign_lower {ε : ℝ} (hε : 0 < ε) : ∃ D n0 : ℕ, ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (φ : G → Bool),
    (∀ x y, φ (x * y) = (φ x ^^ φ y)) → (∃ g, φ g = true) → n0 ≤ Fintype.card G → Rich φ D →
    ∀ m ∈ probeNumbers (latinGraph (mt G)), (3 / 4 - ε) * (Fintype.card G : ℝ) ≤ m := by
  classical
  set η : ℝ := min (ε / 20) (1 / 2) with hη
  have h0 : 0 < η := by positivity
  have h1 : 20 * η ≤ ε := by linarith [min_le_left (ε / 20) (1 / 2)]
  have h2 : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨D, hD⟩ := exists_nat_gt (2 / η ^ 4)
  obtain ⟨n0, hn0⟩ := exists_nat_ge (2 / η ^ 2)
  refine ⟨D, n0, fun G _ _ _ φ hφ ⟨g, hg⟩ hn R m hm => ?_⟩
  have h := cls_sign hφ hg
  set n := Fintype.card G with hnd
  have nn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have big : 2 ≤ η ^ 2 * n := by
    have : 2 / η ^ 2 ≤ n := hn0.trans (by exact_mod_cast hn)
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  set a := ⌊η ^ 2 * n⌋₊ with ha
  set δ := ⌈η * n⌉₊ with hd
  have a1 : (a : ℝ) ≤ η ^ 2 * n := Nat.floor_le (by positivity)
  have a2 : 2 ≤ a := Nat.le_floor (by exact_mod_cast big)
  have a3 : η ^ 2 * n / 2 ≤ a := by
    have := Nat.lt_floor_add_one (η ^ 2 * (n : ℝ))
    rw [← ha] at this
    linarith
  have d1 : η * n ≤ δ := Nat.le_ceil _
  have d2 : (δ : ℝ) ≤ η * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have sq2 : η ^ 2 ≤ η / 2 := by nlinarith
  let κ : G → ZMod 2 := fun x => if φ x = true then 1 else 0
  have κi : ∀ x y, κ x = κ y → φ x = φ y := fun x y e => by
    simp only [κ] at e
    cases r : φ x <;> cases s : φ y <;> rw [r, s] at e <;> revert e <;> decide
  have κm : ∀ x y, κ (x * y) = κ x + κ y := fun x y => by
    simp only [κ]; rw [hφ]; cases φ x <;> cases φ y <;> decide
  have κ0 : ∀ x y z, κ x + κ y + κ z = 0 → φ z = (φ x ^^ φ y) := fun x y z e => by
    simp only [κ] at e
    cases r : φ x <;> cases s : φ y <;> cases t : φ z <;> rw [r, s, t] at e <;> revert e <;> decide
  have mix : ClassMixing (fun x y : G => x * y) (fun _ => κ) a δ := by
    intro d U p hU sp cU dU
    set X : ℝ := (U 0).card * (U 1).card * (U 2).card with hX
    have low : a * (η * n) ^ 2 ≤ X := by
      have gen : ∀ x y : ℕ, δ ≤ x → δ ≤ y → (a : ℝ) * (η * n) ^ 2 ≤ a * (x * y) := fun x y hx hy => by
        have hx : η * n ≤ x := d1.trans (by exact_mod_cast hx)
        have hy : η * n ≤ y := d1.trans (by exact_mod_cast hy)
        rw [pow_two]; gcongr
      fin_cases d
      · have := gen _ _ (dU 1 (by decide)) (dU 2 (by decide))
        have e : (U 0).card = a := cU
        rw [hX, e]; linarith
      · have := gen _ _ (dU 0 (by decide)) (dU 2 (by decide))
        have e : (U 1).card = a := cU
        rw [hX, e]; linarith
      · have := gen _ _ (dU 0 (by decide)) (dU 1 (by decide))
        have e : (U 2).card = a := cU
        rw [hX, e]; linarith
    have a0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have Xp : 0 < X := lt_of_lt_of_le (by positivity) low
    have ne : ∀ i, ∃ x, x ∈ U i := fun i => by
      have : (U i).card ≠ 0 := fun e => by
        have : X = 0 := by rw [hX]; fin_cases i <;> simp_all
        linarith
      exact card_pos.mp (Nat.pos_of_ne_zero this)
    obtain ⟨x, hx⟩ := ne 0
    obtain ⟨y, hy⟩ := ne 1
    have pr := products hφ (fun q => h.half 0 q) R (U 0) (U 1) (U 2) (φ x) (φ y)
      (fun i hi => κi _ _ ((hU 0 i hi).trans (hU 0 x hx).symm)) (fun i hi => κi _ _ ((hU 1 i hi).trans (hU 1 y hy).symm))
      (fun i hi => κ0 _ _ _ (by
        have e0 : κ x = p 0 := hU 0 x hx
        have e1 : κ y = p 1 := hU 1 y hy
        have e2 : κ i = p 2 := hU 2 i hi
        rw [e0, e1, e2]; exact sp))
    have bx : (((U 0) ×ˢ (U 1)).filter fun x => x.1 * x.2 ∈ U 2).card = (box (fun x y : G => x * y) U).card := by
      congr 1; ext z; simp only [box, mem_filter, mem_product, mem_univ, true_and, Fin.forall_fin_succ]
      simp [lab, and_assoc]
    rw [bx] at pr
    by_contra c
    push Not at c
    have c : ((box (fun x y : G => x * y) U).card : ℝ) ≤ a * a := by
      exact_mod_cast c.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have t : (a : ℝ) * a ≤ X / n := by
      rw [le_div_iff₀ nn]
      refine le_trans ?_ low
      have := mul_le_mul_of_nonneg_left a1 a0.le
      have := mul_le_mul_of_nonneg_right this nn.le
      calc _ ≤ _ := this
        _ = _ := by ring
    have f : X / n ≤ 2 * (U 0).card * (U 1).card * (U 2).card / n - (box (fun x y : G => x * y) U).card := by
      have : 2 * ((U 0).card : ℝ) * (U 1).card * (U 2).card / n = 2 * (X / n) := by rw [hX]; ring
      rw [this]; linarith
    have g1 : D * (X / n) ^ 2 ≤ n * X := by
      refine le_trans ?_ (pr.trans (le_of_eq (by rw [hX]; ring)))
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [← neg_sq (((box (fun x y : G => x * y) U).card : ℝ) - _), neg_sub]
      exact pow_le_pow_left₀ (by positivity) f 2
    have g2 : D * X ≤ n ^ 3 := by
      have e : (D : ℝ) * (X / n) ^ 2 = D * X * (X / n ^ 2) := by ring
      have e' : (n : ℝ) * X = n ^ 3 * (X / n ^ 2) := by field_simp
      rw [e, e'] at g1
      exact le_of_mul_le_mul_right g1 (by positivity)
    have g3 : η ^ 4 * n ^ 3 / 2 ≤ X := by
      refine le_trans ?_ low
      have := mul_le_mul_of_nonneg_right a3 (show 0 ≤ (η * n) ^ 2 by positivity)
      refine le_trans (le_of_eq ?_) this; ring
    have g4 : (D : ℝ) * (η ^ 4 * n ^ 3 / 2) ≤ n ^ 3 := (mul_le_mul_of_nonneg_left g3 (Nat.cast_nonneg _)).trans g2
    rw [div_lt_iff₀ (by positivity)] at hD
    have n3 : (0 : ℝ) < n ^ 3 := by positivity
    nlinarith
  have fin := group_lower (G := G) (φ := κ) (r := 1) (a := a) (δ := δ) (m := m) κm (fun q => by
      have z : φ 1 = false := by have := hφ 1 1; rw [mul_one] at this; revert this; cases φ 1 <;> decide
      have : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide
      rcases this q with rfl | rfl
      · exact ⟨1, by simp only [κ]; rw [z]; rfl⟩
      · exact ⟨g, by simp only [κ]; rw [hg]; rfl⟩) (by decide) (by rw [ZMod.card, pow_one]) a2 (by
      have : ((2 ^ 1 * a : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
      exact_mod_cast this) mix hm
  norm_num at fin
  nlinarith

/-- **The theorem for symmetric groups.** -/
theorem symmetric_number {ε : ℝ} (hε : 0 < ε) : ∃ m0 : ℕ, ∀ m ≥ m0,
    ⌊(3 / 4 + ε) * (m.factorial : ℝ)⌋₊ ∈ probeNumbers (latinGraph (mt (Perm (Fin m)))) ∧
    ∀ j ∈ probeNumbers (latinGraph (mt (Perm (Fin m)))), (3 / 4 - ε) * (m.factorial : ℝ) ≤ j := by
  obtain ⟨m1, h1⟩ := symmetric_upper hε
  obtain ⟨D, n0, h2⟩ := sign_lower hε
  refine ⟨m1 + n0 + 4 * D + 5, fun m hm => ⟨h1 m (by omega), fun j hj => ?_⟩⟩
  have c : Fintype.card (Perm (Fin m)) = m.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  have := h2 (Perm (Fin m)) sgc sgc_mul ⟨swap ⟨0, by omega⟩ ⟨1, by omega⟩, by
      unfold sgc; rw [Perm.sign_swap (by intro q; exact absurd (congrArg Fin.val q) (by norm_num))]; decide⟩
    (by rw [c]; exact (by omega : n0 ≤ m).trans (Nat.self_le_factorial _))
    (fun W a b d => (by omega : D ≤ m / 4).trans (sym_rich (by omega) W a b d)) j hj
  rwa [c] at this

end MetricDimension
