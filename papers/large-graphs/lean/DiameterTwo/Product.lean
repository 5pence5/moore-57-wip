import DiameterTwo.Semiprime
import DiameterTwo.Final
/-! The product of two polarity graphs, loops counted, has diameter two and degree `(q + 1) (r + 1)`. -/
open Finset Projectivization Real
open scoped Classical
namespace Copies
set_option linter.unusedSectionVars false

/-- Any two points, equal or not, are both orthogonal to some point. -/
theorem common (K : Type) [Field K] [Fintype K] (u v : Pt K) : ∃ z, orthogonal u z ∧ orthogonal z v := by
  by_cases h : u = v
  · subst h
    have : 0 < (univ.filter fun z => orthogonal u z).card := by rw [card_line]; omega
    obtain ⟨z, hz⟩ := card_pos.1 this
    have hz := (mem_filter.1 hz).2
    exact ⟨z, hz, orthogonal_comm.1 hz⟩
  · exact ⟨cross u v, orthogonal_cross_left h, cross_orthogonal_right h⟩

variable (K L : Type) [Field K] [Fintype K] [Field L] [Fintype L]

/-- Two pairs are linked when both coordinates are orthogonal. -/
def prodGraph : SimpleGraph (Pt K × Pt L) where
  Adj x y := x ≠ y ∧ orthogonal x.1 y.1 ∧ orthogonal x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, orthogonal_comm.1 h.2.1, orthogonal_comm.1 h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem diamTwo_prod : DiamTwo (prodGraph K L) := by
  intro x y h
  obtain ⟨a, a1, a2⟩ := common K x.1 y.1
  obtain ⟨b, b1, b2⟩ := common L x.2 y.2
  by_cases h1 : x = (a, b)
  · left; refine ⟨h, ?_, ?_⟩
    · rw [h1]; exact a2
    · rw [h1]; exact b2
  by_cases h2 : (a, b) = y
  · left; refine ⟨h, ?_, ?_⟩
    · rw [← h2]; exact a1
    · rw [← h2]; exact b1
  exact Or.inr ⟨(a, b), ⟨h1, a1, b1⟩, ⟨h2, a2, b2⟩⟩

theorem dg_prod (x : Pt K × Pt L) :
    dg (prodGraph K L) x ≤ (Fintype.card K + 1) * (Fintype.card L + 1) ∧
    (Fintype.card K + 1) * (Fintype.card L + 1) ≤ dg (prodGraph K L) x + 1 := by
  have h : ((univ.filter fun u => orthogonal x.1 u) ×ˢ (univ.filter fun u => orthogonal x.2 u)).card
      = (Fintype.card K + 1) * (Fintype.card L + 1) := by rw [card_product, card_line, card_line]
  rw [← h, ← card_nb]
  constructor
  · apply card_le_card
    intro y hy
    rw [mem_nb] at hy
    simp only [mem_product, mem_filter, mem_univ, true_and]
    exact hy.2
  · refine le_trans (card_le_card (t := insert x (nb (prodGraph K L) x)) ?_) (card_insert_le _ _)
    intro y hy
    simp only [mem_product, mem_filter, mem_univ, true_and] at hy
    rw [mem_insert, mem_nb]
    by_cases e : y = x
    · exact Or.inl e
    · exact Or.inr ⟨Ne.symm e, hy⟩

/-- A graph of diameter two whose degrees are `A` or `A - 1` gives a `D`-regular one with at least as many
vertices, for every `D ≥ A + 2`, if it has more than `9 D` vertices. -/
theorem regular_fill {V : Type} [Fintype V] (G : SimpleGraph V) (hG : DiamTwo G) (A D : ℕ)
    (hi : ∀ v, ∃ z, G.Adj v z) (h1 : ∀ v, dg G v ≤ A) (h2 : ∀ v, A ≤ dg G v + 1) (hD : A + 2 ≤ D)
    (big : 9 * D < Fintype.card V) : ∃ n, Fintype.card V ≤ n ∧ HasRegular D n := by
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have key : ∀ c : ℕ, c ≤ 1 → Even ((Fintype.card V + c) * D) → HasRegular D (Fintype.card V + c) := by
    intro c hc hev
    let w : V → ℕ := fun v => 1 + if v = v₀ then c else 0
    let H := copy G w
    have : DecidableRel G.Adj := Classical.decRel _
    have : DecidableRel H.Adj := Classical.decRel _
    have cardW : Fintype.card (Σ v, Fin (w v)) = Fintype.card V + c := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin, w, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one,
        sum_ite_eq', mem_univ, ite_true]
    have d1 : ∀ x : Σ v, Fin (w v), dg G x.1 ≤ dg H x ∧ dg H x ≤ dg G x.1 + 1 := by
      intro x
      have e : dg H x = dg G x.1 + ∑ u ∈ G.neighborFinset x.1, if u = v₀ then c else 0 := by
        rw [dg_eq, degree_copy, dg_eq]
        simp only [w, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
          SimpleGraph.card_neighborFinset_eq_degree]
      rw [e, sum_ite_eq']
      split_ifs <;> omega
    have sp : Fintype.card V * (D - A - 1) ≤ ∑ x, (D - dg H x) := by
      calc Fintype.card V * (D - A - 1) ≤ Fintype.card (Σ v, Fin (w v)) * (D - A - 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = ∑ _x : Σ v, Fin (w v), (D - A - 1) := by rw [sum_const, card_univ, smul_eq_mul]
        _ ≤ _ := sum_le_sum fun x _ => by have := (d1 x).2; have := h1 x.1; omega
    obtain ⟨G', g1, g2⟩ := exists_regular H D (D - A + 1)
      (fun x => by have := (d1 x).2; have := h1 x.1; omega)
      (fun x => by have := (d1 x).1; have := h2 x.1; omega)
      (by rw [cardW]; exact hev) (by
        refine lt_of_lt_of_le ?_ sp
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hD
        have e1 : A + 2 + s - A + 1 = s + 3 := by omega
        have e2 : A + 2 + s - A - 1 = s + 1 := by omega
        rw [e1, e2]
        calc 3 * (A + 2 + s) * (s + 3) ≤ 9 * (A + 2 + s) * (s + 1) := by nlinarith
          _ < _ := Nat.mul_lt_mul_of_pos_right big (by omega))
    exact ⟨_, inferInstance, G', Classical.decRel _,
      DiamTwo.mono g1 (diamTwo_copy G w hG hi (fun v => by simp only [w]; omega)), cardW,
      fun x => by rw [← dg_eq]; exact g2 x⟩
  by_cases hev : Even (Fintype.card V * D)
  · exact ⟨_, le_rfl, key 0 (by omega) hev⟩
  · refine ⟨_, Nat.le_succ _, key 1 le_rfl ?_⟩
    rw [Nat.even_mul, not_or] at hev
    rw [Nat.even_mul, Nat.even_add_one]
    exact Or.inl hev.1

/-- **Main theorem.** Suppose that, for some `β` in `(0, 1)`, almost all `n` have a prime in
`(n, n + n ^ β]`. Then there is a constant `C` such that for all large `D` there is a `D`-regular graph
of diameter two with at least `D ^ 2 - C D ^ (1 + 1 / (2 - β))` vertices. -/
theorem product_bound (β : ℝ) (h0 : 0 < β) (h1 : β < 1) (H : AlmostAllPrimeGap β) :
    ∃ (C : ℝ) (D₀ : ℕ), ∀ D ≥ D₀, ∃ n, HasRegular D n ∧
      (D : ℝ) ^ 2 - C * (D : ℝ) ^ (1 + 1 / (2 - β)) ≤ n := by
  obtain ⟨D₀, h⟩ := semiprime_below β h0 h1 H
  set κ := 1 / (2 - β) with hκ
  have k1 : 1 / 2 ≤ κ := by rw [hκ]; apply one_div_le_one_div_of_le <;> linarith
  have k2 : κ < 1 := by rw [hκ, div_lt_one] <;> linarith
  have t := (tendsto_rpow_neg_atTop (show 0 < 1 - κ by linarith)).eventually_le_const
    (show (0 : ℝ) < 1 / 1000 by norm_num)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 t
  refine ⟨200, D₀ + ⌈R⌉₊ + 1000, fun D hD => ?_⟩
  obtain ⟨q, r, hq, hr, b1, b2, b3, b4⟩ := h (D - 2) (by omega)
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have D1 : (1000 : ℝ) ≤ D := by exact_mod_cast (by omega : 1000 ≤ D)
  have x0 : (0 : ℝ) < D := by linarith
  have cast : ((D - 2 : ℕ) : ℝ) = D - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  set w := (D : ℝ) ^ κ with hw
  have w1 : 1 ≤ w := one_le_rpow (by linarith) (by linarith)
  have mono : ((D - 2 : ℕ) : ℝ) ^ κ ≤ w := by
    rw [cast]; exact rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have small : w ≤ D / 1000 := by
    have h6 : w = (D : ℝ) ^ (-(1 - κ)) * D := by
      rw [hw, ← rpow_add_one (by linarith)]; congr 1; ring
    have := hR D ((Nat.le_ceil R).trans (by exact_mod_cast (by omega : ⌈R⌉₊ ≤ D)))
    rw [h6]; nlinarith
  have mono' := mono
  rw [cast] at b2 mono'
  have b2' : (D : ℝ) ≤ (q + 1) * (r + 1) + 65 * w := by linarith
  have b3' : (q : ℝ) ≤ 8 * w := by linarith
  have b4' : (r : ℝ) ≤ 2 * w := by linarith
  have cK : Fintype.card (ZMod q) = q := ZMod.card q
  have cL : Fintype.card (ZMod r) = r := ZMod.card r
  have cV : Fintype.card (Pt (ZMod q) × Pt (ZMod r)) = (q ^ 2 + q + 1) * (r ^ 2 + r + 1) := by
    rw [Fintype.card_prod, card_pt, card_pt, cK, cL]
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set A : ℝ := (q + 1) * (r + 1) with hA
  have bA : A ≤ D := by
    have : (((q + 1) * (r + 1) : ℕ) : ℝ) ≤ ((D - 2 : ℕ) : ℝ) := by exact_mod_cast b1
    rw [cast] at this; push_cast at this; linarith
  have count : (D : ℝ) ^ 2 - 200 * (D * w) ≤ (((q ^ 2 + q + 1) * (r ^ 2 + r + 1) : ℕ) : ℝ) := by
    push_cast
    have c1 : A ^ 2 - A * (q + r + 2) ≤ ((q : ℝ) ^ 2 + q + 1) * (r ^ 2 + r + 1) := by
      rw [hA]; nlinarith [mul_nonneg q0 r0, mul_nonneg (mul_nonneg q0 r0) q0, mul_nonneg (mul_nonneg q0 r0) r0]
    have c2 : A * (q + r + 2) ≤ D * (12 * w) := mul_le_mul bA (by linarith) (by linarith) x0.le
    have c3 : ((D : ℝ) - 65 * w) ^ 2 ≤ A ^ 2 := by
      apply pow_le_pow_left₀ (by linarith); linarith
    nlinarith
  have big : 9 * D < Fintype.card (Pt (ZMod q) × Pt (ZMod r)) := by
    rw [cV]
    have : (9 : ℝ) * D < (((q ^ 2 + q + 1) * (r ^ 2 + r + 1) : ℕ) : ℝ) := by nlinarith
    exact_mod_cast this
  obtain ⟨n, hn, hreg⟩ := regular_fill (prodGraph (ZMod q) (ZMod r)) (diamTwo_prod _ _)
    ((q + 1) * (r + 1)) D (fun v => by
      have h2 := (dg_prod (ZMod q) (ZMod r) v).2
      rw [cK, cL, ← card_nb] at h2
      have h3 := hq.two_le; have h4 := hr.two_le
      have : 0 < (nb (prodGraph (ZMod q) (ZMod r)) v).card := by nlinarith
      obtain ⟨z, hz⟩ := card_pos.1 this
      exact ⟨z, (mem_nb _ _ _).1 hz⟩)
    (fun v => by have := (dg_prod (ZMod q) (ZMod r) v).1; rwa [cK, cL] at this)
    (fun v => by have := (dg_prod (ZMod q) (ZMod r) v).2; rwa [cK, cL] at this)
    (by omega) big
  refine ⟨n, hreg, ?_⟩
  have pow : (D : ℝ) ^ (1 + κ) = D * w := by rw [rpow_add x0, rpow_one]
  rw [pow]
  rw [cV] at hn
  have : (((q ^ 2 + q + 1) * (r ^ 2 + r + 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  linarith

end Copies
