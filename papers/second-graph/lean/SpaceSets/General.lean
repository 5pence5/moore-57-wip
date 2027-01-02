/-
The exchange in every triangle-free strongly regular graph. `C` is a largest independent set (size
`m (k - r) / μ`), `β` lists as many sets of the same kind, each at the least possible distance from `C`,
with `k - r²` common vertices for any two differences. Replacing each `x ∈ C` by the vertices of `β x`
outside `C` gives a strongly regular graph with the same parameters. The new matrix is `B A Bᵀ` with `B`
orthogonal.
-/
import CocliqueOverlap.Basic

open Finset CocliqueOverlap Matrix

namespace SpaceSets.General

variable {V : Type*} [Fintype V] [DecidableEq V] {G G' : SimpleGraph V} [DecidableRel G.Adj]
  [DecidableRel G'.Adj] {v k u : ℕ} {C : Finset V} {β : V → Finset V}

/-- zero-one matrix of a graph, real -/
def ad (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ := of fun x y => if G.Adj x y then 1 else 0

omit [DecidableEq V] in
theorem ad_mul (x y : V) : (ad G * ad G) x y = #{z | G.Adj x z ∧ G.Adj y z} := by
  rw [Matrix.mul_apply]
  simp only [ad, of_apply, mul_ite, mul_one, mul_zero, ← ite_and]
  rw [sum_boole]; congr 2; ext z; simp [G.adj_comm]; tauto

omit [DecidableRel G'.Adj] in
theorem cn (x y : V) : Fintype.card (G.commonNeighbors x y) = #{z | G.Adj x z ∧ G.Adj y z} := by
  rw [← Set.toFinset_card]; congr 1; ext; rw [Set.mem_toFinset]; simp [SimpleGraph.mem_commonNeighbors]

omit [DecidableRel G'.Adj] in
/-- Strong regularity without triangles as one matrix equation. -/
theorem srg_iff (hV : Fintype.card V = v) : G.IsSRGWith v k 0 u ↔
    ∀ x y, (ad G * ad G) x y = ((k : ℝ) - u) * (if x = y then 1 else 0) + u - u * ad G x y := by
  have dg : ∀ x, G.degree x = #{z | G.Adj x z ∧ G.Adj x z} := fun x => by
    rw [← G.card_neighborFinset_eq_degree]; congr 1; ext; simp
  constructor
  · intro h x y
    rw [ad_mul]
    by_cases hxy : x = y
    · subst hxy; rw [← dg, h.regular.degree_eq]; simp [ad]
    · by_cases ha : G.Adj x y
      · rw [← cn, h.of_adj x y ha]; simp [ad, ha, hxy]
      · rw [← cn, h.of_not_adj hxy ha]; simp [ad, ha, hxy]
  · intro h
    refine ⟨hV, fun x => ?_, fun x y ha => ?_, fun x y hxy ha => ?_⟩
    · have := h x x; rw [ad_mul, ← dg] at this; simp [ad] at this; exact this
    · have := h x y; rw [ad_mul, ← cn] at this; simp only [ad, of_apply, ha, ha.ne, ite_true, ite_false] at this
      have t : (Fintype.card (G.commonNeighbors x y) : ℝ) = ((0 : ℕ) : ℝ) := by rw [this]; push_cast; ring
      exact Nat.cast_injective t
    · have := h x y; rw [ad_mul, ← cn] at this; simp only [ad, of_apply, ha, hxy, ite_false] at this
      have t : (Fintype.card (G.commonNeighbors x y) : ℝ) = (u : ℝ) := by rw [this]; ring
      exact Nat.cast_injective t

omit [Fintype V] in
theorem sum_boole_mul_sdiff_aux (C S : Finset V) :
    ∑ y ∈ C, (if y ∈ S then (0 : ℝ) else 1) = #(C \ S) := by
  rw [← filter_notMem_eq_sdiff, card_filter]; push_cast
  exact sum_congr rfl fun y _ => by by_cases h : y ∈ S <;> simp [h]

omit [Fintype V] in
theorem sum_boole_mul_inter_aux (C S T : Finset V) :
    ∑ y ∈ C, (if y ∈ S then (0 : ℝ) else 1) * (if y ∈ T then 0 else 1) = #((C \ S) ∩ (C \ T)) := by
  have : (C \ S) ∩ (C \ T) = {y ∈ C | y ∉ S ∧ y ∉ T} := by ext; simp; tauto
  rw [this, card_filter]; push_cast
  exact sum_congr rfl fun y _ => by by_cases h : y ∈ S <;> by_cases h' : y ∈ T <;> simp [h, h']

/-- **The exchange.** -/
theorem exchange (hG : G.IsSRGWith v k 0 u) (r m : ℤ) (h1 : (k : ℤ) - u = r * m) (h2 : -(u : ℤ) = r - m)
    (hu : 0 < u) (hr : 0 < r)
    (hC : G.IsIndepSet C) (hc : (u : ℤ) * #C = m * (k - r))
    (hD : ∀ x ∈ C, G.IsIndepSet (β x)) (hd : ∀ x ∈ C, (u : ℤ) * #(β x) = m * (k - r))
    (hm : ∀ x ∈ C, (u : ℤ) * #(C ∩ β x) = r * (k - m))
    (two : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (#((C \ β x) ∩ (C \ β y)) : ℤ) = k - r ^ 2)
    (same : ∀ a ∉ C, ∀ b ∉ C, (G'.Adj a b ↔ G.Adj a b))
    (new : ∀ x ∈ C, ∀ a ∉ C, (G'.Adj x a ↔ a ∈ β x))
    (ind : ∀ x ∈ C, ∀ y ∈ C, ¬ G'.Adj x y) : G'.IsSRGWith v k 0 u := by
  have h2' : ((0 : ℕ) : ℤ) - u = r - m := by push_cast; linarith
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hm0 : 0 < m := by linarith
  have hkr : (k : ℤ) ≠ r := fun e => by nlinarith
  -- sizes of the differences
  have size : ∀ x ∈ C, (#(C \ β x) : ℤ) = k := fun x hx => by
    have a := card_sdiff_add_card_inter C (β x)
    have b := hm x hx
    have : (u : ℤ) * #(C \ β x) = u * k := by
      have a' : (#(C \ β x) : ℤ) + #(C ∩ β x) = #C := by exact_mod_cast a
      have : (u : ℤ) * #(C \ β x) = m * (k - r) - r * (k - m) := by rw [← hc, ← b, ← a']; ring
      rw [this, show (u : ℤ) = m - r by linarith]; ring
    exact mul_left_cancel₀ hu'.ne' this
  -- neighbours of an outside vertex in a difference
  have nb : ∀ x ∈ C, ∀ a ∉ C, dg G (C \ β x) a = if a ∈ β x then m else u := fun x hx a ha => by
    split_ifs with h
    · have e1 := outside hG r m h1 h2' hu hC hc ha
      rw [← e1]; unfold dg; congr 2; ext y
      simp only [mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, fun hy =>
        hD x hx (mem_coe.2 h) (mem_coe.2 hy) h'.1.ne h'.1⟩⟩
    · rw [(outside_diff hG r m h1 h2' hC (hD x hx) hc (hd x hx) hu hkr (hm x hx)
        (by rw [mem_union, not_or]; exact ⟨ha, h⟩)).1]; linarith
  -- the real numbers
  have hR : (0 : ℝ) < r := by exact_mod_cast hr
  have hM : (0 : ℝ) < m := by exact_mod_cast hm0
  have R1 : (k : ℝ) - u = r * m := by exact_mod_cast h1
  have R2 : (u : ℝ) = m - r := by have : (u : ℤ) = m - r := by linarith
                                  exact_mod_cast this
  have R3 : (u : ℝ) * #C = m * (k - r) := by exact_mod_cast hc
  let K : V → V → ℝ := fun x y => if y ∈ β x then 0 else 1
  let t : ℝ := u / m
  have ht : t * m = u := div_mul_cancel₀ _ hM.ne'
  have htc : t * #C = k - r := by
    have : m * (t * #C) = m * (k - r) := by rw [← R3, ← ht]; ring
    exact mul_left_cancel₀ hM.ne' this
  let B : Matrix V V ℝ := of fun x y =>
    if x ∈ C then (if y ∈ C then (K x y - t) / r else 0) else if x = y then 1 else 0
  have B1 : ∀ x ∈ C, ∀ f : V → ℝ, ∑ y, B x y * f y = (∑ y ∈ C, (K x y - t) * f y) / r := fun x hx f => by
    rw [sum_div, ← sum_subset (subset_univ C) fun y _ hy => by simp [B, hx, hy]]
    exact sum_congr rfl fun y hy => by simp only [B, of_apply, hx, hy, ite_true]; ring
  have B2 : ∀ x ∉ C, ∀ f : V → ℝ, ∑ y, B x y * f y = f x := fun x hx f => by
    simp [B, hx]
  have sK : ∀ x ∈ C, ∑ y ∈ C, K x y = k := fun x hx => by
    have : ∑ y ∈ C, K x y = #(C \ β x) := by
      rw [← sum_boole_mul_sdiff_aux C (β x)]
    rw [this]; exact_mod_cast size x hx
  have rows : ∀ x, ∑ y, B x y = 1 := fun x => by
    by_cases hx : x ∈ C
    · have := B1 x hx fun _ => 1
      simp only [mul_one] at this
      rw [this, sum_sub_distrib, sK x hx, sum_const, nsmul_eq_mul, mul_comm, htc]; field_simp; ring
    · have := B2 x hx fun _ => 1
      simpa only [mul_one] using this
  have hBB : B * Bᵀ = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply]
    by_cases hx : x ∈ C
    · rw [B1 x hx fun z => B y z]
      by_cases hy : y ∈ C
      · have e : ∑ z ∈ C, (K x z - t) * B y z = (∑ z ∈ C, (K x z - t) * (K y z - t)) / r := by
          rw [sum_div]; exact sum_congr rfl fun z hz => by simp only [B, of_apply, hy, hz, ite_true]; ring
        have e2 : ∑ z ∈ C, K x z * K y z = #((C \ β x) ∩ (C \ β y)) := by
          rw [← sum_boole_mul_inter_aux C (β x) (β y)]
        have e3 : ∑ z ∈ C, (K x z - t) * (K y z - t) = #((C \ β x) ∩ (C \ β y)) - t * k - t * k
            + t * (t * #C) := by
          rw [← e2]; nth_rw 1 [← sK x hx]; rw [← sK y hy, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
            show t * (t * (#C : ℝ)) = ∑ z ∈ C, t * t by rw [sum_const, nsmul_eq_mul]; ring, ← sum_add_distrib]
          exact sum_congr rfl fun z _ => by ring
        have kt : t * (k + r) = k - r ^ 2 := by
          have : m * (t * (k + r)) = m * (k - r ^ 2) := by
            rw [show (m : ℝ) * (t * (k + r)) = (t * m) * (k + r) by ring, ht]
            have : (k : ℝ) = r * m + u := by linarith
            rw [this, R2]; ring
          exact mul_left_cancel₀ hM.ne' this
        rw [e, e3, htc]
        by_cases hxy : x = y
        · subst hxy
          have s : (#((C \ β x) ∩ (C \ β x)) : ℝ) = k := by rw [inter_self]; exact_mod_cast size x hx
          rw [s, if_pos rfl, div_div, div_eq_one_iff_eq (by positivity)]; linarith
        · have s : (#((C \ β x) ∩ (C \ β y)) : ℝ) = k - r ^ 2 := by exact_mod_cast two x hx y hy hxy
          rw [s, if_neg hxy, div_div, div_eq_zero_iff]; left; linarith
      · rw [if_neg (by rintro rfl; exact hy hx), div_eq_zero_iff]; left
        exact sum_eq_zero fun z hz => by
          have : y ≠ z := by rintro rfl; exact hy hz
          simp [B, hy, this]
    · rw [B2 x hx fun z => B y z]
      by_cases hy : y ∈ C
      · rw [if_neg (by rintro rfl; exact hx hy)]; simp [B, hx, hy]
      · simp [B, hy, eq_comm]
  have hBB' : Bᵀ * B = 1 := mul_eq_one_comm.1 hBB
  -- the new graph
  have hA : B * ad G * Bᵀ = ad G' := by
    have adC : ∀ x ∈ C, ∀ y ∈ C, ad G x y = 0 := fun x hx y hy => by
      have : ¬ G.Adj x y := fun h => hC (mem_coe.2 hx) (mem_coe.2 hy) h.ne h
      simp [ad, this]
    have BA : ∀ x y, (B * ad G) x y = ∑ z, B x z * ad G z y := fun x y => Matrix.mul_apply
    have b1 : ∀ x ∈ C, ∀ y ∈ C, (B * ad G) x y = 0 := fun x hx y hy => by
      rw [BA, B1 x hx fun z => ad G z y, sum_eq_zero fun z hz => by rw [adC z hz y hy, mul_zero], zero_div]
    have b2 : ∀ x ∈ C, ∀ y ∉ C, (B * ad G) x y = if y ∈ β x then 1 else 0 := fun x hx y hy => by
      have n1 : ∑ z ∈ C, K x z * ad G z y = (dg G (C \ β x) y : ℤ) := by
        have : (dg G (C \ β x) y : ℤ) = ∑ z ∈ C, if z ∉ β x ∧ G.Adj z y then (1 : ℤ) else 0 := by
          rw [sum_boole]; unfold dg; congr 2; ext z; simp [G.adj_comm]; tauto
        rw [this]; push_cast
        exact sum_congr rfl fun z _ => by by_cases a : z ∈ β x <;> by_cases b : G.Adj z y <;> simp [K, ad, a, b]
      have n2 : ∑ z ∈ C, ad G z y = m := by
        have e := outside hG r m h1 h2' hu hC hc hy
        have : (dg G C y : ℤ) = ∑ z ∈ C, if G.Adj z y then (1 : ℤ) else 0 := by
          rw [sum_boole]; unfold dg; congr 2; ext z; simp [G.adj_comm]; tauto
        rw [← e, this]; push_cast; rfl
      rw [BA, B1 x hx fun z => ad G z y]
      simp only [sub_mul]
      rw [sum_sub_distrib, ← mul_sum, n1, n2, ht, nb x hx y hy]
      split_ifs
      · rw [R2]; field_simp; ring
      · push_cast; simp
    have b3 : ∀ x ∉ C, ∀ y, (B * ad G) x y = ad G x y := fun x hx y => by
      rw [BA, B2 x hx fun z => ad G z y]
    ext x y
    have e : (B * ad G * Bᵀ) x y = ∑ z, B y z * (B * ad G) x z := by
      rw [Matrix.mul_apply]; exact sum_congr rfl fun z _ => by rw [transpose_apply, mul_comm]
    rw [e]
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · rw [B1 y hy fun z => (B * ad G) x z, sum_eq_zero fun z hz => by rw [b1 x hx z hz, mul_zero], zero_div]
      simp [ad, ind x hx y hy]
    · rw [B2 y hy fun z => (B * ad G) x z, b2 x hx y hy]; simp [ad, new x hx y hy]
    · rw [B1 y hy fun z => (B * ad G) x z]
      have s1 : ∀ z, ad G z x = ad G x z := fun z => by simp [ad, G.adj_comm]
      have := b2 y hy x hx
      rw [BA, B1 y hy fun z => ad G z x] at this
      rw [sum_congr rfl fun z _ => by rw [b3 x hx z, ← s1 z], this]
      simp [ad, G'.adj_comm x y, new y hy x hx]
    · rw [B2 y hy fun z => (B * ad G) x z, b3 x hx y]; simp [ad, same x hx y hy]
  rw [srg_iff hG.card]
  have hsq := (srg_iff hG.card).1 hG
  have M1 : ad G * ad G = ((k : ℝ) - u) • (1 : Matrix V V ℝ) + (u : ℝ) • (of fun _ _ => 1) - (u : ℝ) • ad G := by
    ext x y; rw [hsq x y]; simp [Matrix.one_apply]
  have hJ : B * (of fun _ _ => (1 : ℝ)) * Bᵀ = of fun _ _ => 1 := by
    ext x y
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, of_apply, mul_one, transpose_apply, rows, one_mul]
  have M2 : ad G' * ad G' = ((k : ℝ) - u) • (1 : Matrix V V ℝ) + (u : ℝ) • (of fun _ _ => 1) - (u : ℝ) • ad G' := by
    have : ad G' * ad G' = B * (ad G * ad G) * Bᵀ := by
      rw [← hA]
      calc B * ad G * Bᵀ * (B * ad G * Bᵀ) = B * ad G * (Bᵀ * B) * ad G * Bᵀ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hBB']; simp only [Matrix.mul_assoc, Matrix.one_mul]
    rw [this, M1]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hBB, hJ, hA]
  intro x y
  rw [M2]; simp [Matrix.one_apply]

end SpaceSets.General
