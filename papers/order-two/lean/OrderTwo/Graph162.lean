import OrderTwo.FixedCount
/-! # A strongly regular graph with parameters (162, 21, 0, 3) has no automorphism of order two -/
set_option linter.unusedSectionVars false
namespace OrderTwo.G162
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem ad01 (x y : V) : ad G x y = 0 ∨ ad G x y = 1 := by unfold ad; split_ifs <;> simp
theorem ad_nonneg (x y : V) : 0 ≤ ad G x y := by rcases ad01 (G := G) x y with h | h <;> omega
theorem ad_one {x y : V} : ad G x y = 1 ↔ G.Adj x y := by unfold ad; split_ifs <;> simp [*]
theorem dg_nonneg (S : Finset V) (x : V) : 0 ≤ dg G S x := sum_nonneg fun _ _ => ad_nonneg _ _
theorem dg_swap (S T : Finset V) : ∑ x ∈ S, dg G T x = ∑ y ∈ T, dg G S y := by
  unfold dg; rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => ad_comm _ _

section
variable (h : G.IsSRGWith 162 21 0 3) (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v)
include h

/-- paths of length two -/
theorem sq' (x y : V) : ∑ z, ad G x z * ad G z y = (if x = y then 18 else 0) - 3 * ad G x y + 3 := by
  have := srg_sq h x y
  push_cast at this
  rw [this]; split_ifs <;> ring

theorem tri {x y z : V} (a : G.Adj x y) (b : G.Adj y z) (c : G.Adj x z) : False := by
  have h1 := sq' h x z
  rw [ad_one.2 c, ite_eq_right (SimpleGraph.ne_of_adj G c)] at h1
  have h2 : ad G x y * ad G y z ≤ ∑ w, ad G x w * ad G w z :=
    single_le_sum (fun w _ => mul_nonneg (ad_nonneg x w) (ad_nonneg w z)) (mem_univ y)
  rw [ad_one.2 a, ad_one.2 b] at h2; omega

/-- For any set `S`: the sum of `dg S` over the neighbours of `u`. -/
theorem nbr_sum (S : Finset V) (u : V) :
    ∑ z, ad G u z * dg G S z = (if u ∈ S then 18 else 0) - 3 * dg G S u + 3 * #S := by
  simp_rw [dg, mul_sum]
  rw [sum_comm]
  simp_rw [sq' h, sum_add_distrib, sum_sub_distrib]
  simp [mul_comm]

include h2

theorem inv (x y : V) : ad G (σ x) (σ y) = ad G x y := by
  unfold ad; exact if_congr σ.map_rel_iff rfl rfl
theorem inv1 (x y : V) : ad G (σ x) y = ad G x (σ y) := by rw [← inv h σ h2, h2]

theorem mem_fixed {x : V} : x ∈ fixed σ ↔ σ x = x := by simp

/-- common neighbours of a moved vertex and its image: the fixed ones, and pairs -/
theorem moved_eq {v : V} (hv : σ v ≠ v) :
    ∃ t : ℤ, 0 ≤ t ∧ dg G (fixed σ) v + 2 * t = 3 - 3 * ad G v (σ v) ∧
      t = ∑ z : Half σ, ad G v z * ad G z (σ v) := by
  refine ⟨_, sum_nonneg fun z _ => mul_nonneg (ad_nonneg _ _) (ad_nonneg _ _), ?_, rfl⟩
  have h1 := sq' h v (σ v)
  rw [sum_parts h2, ite_eq_right hv.symm] at h1
  have e1 : ∀ z : Half σ, ad G v (σ z) * ad G (σ z) (σ v) = ad G v z * ad G z (σ v) := fun z => by
    rw [inv h σ h2, ← inv1 h σ h2, ad_comm (σ v) z, ad_comm (z : V) v, mul_comm]
  have e2 : ∑ x : fixed σ, ad G v x * ad G x (σ v) = dg G (fixed σ) v := by
    rw [dg, ← sum_coe_sort (fixed σ)]
    refine sum_congr rfl fun z _ => ?_
    rw [← inv1 h σ h2, (mem_fixed h σ h2).1 z.2, ad_comm (z : V) v]
    rcases ad01 (G := G) v z with e | e <;> rw [e] <;> rfl
  simp_rw [e1, e2, ← two_mul, ← mul_sum] at h1
  omega

/-- the possible numbers of fixed neighbours of a moved vertex -/
theorem moved_cases {v : V} (hv : σ v ≠ v) :
    (ad G v (σ v) = 1 ∧ dg G (fixed σ) v = 0) ∨
      (ad G v (σ v) = 0 ∧ (dg G (fixed σ) v = 1 ∨ dg G (fixed σ) v = 3)) := by
  obtain ⟨t, h1, h3, -⟩ := moved_eq h σ h2 hv
  have := dg_nonneg (G := G) (fixed σ) v
  rcases ad01 (G := G) v (σ v) with e | e <;> rw [e] at h3 ⊢ <;> omega

/-- common fixed neighbours of two fixed vertices -/
theorem fixed_cases {x y : V} (hx : x ∈ fixed σ) (hy : y ∈ fixed σ) (hxy : x ≠ y) :
    (ad G x y = 1 ∧ ∑ z ∈ fixed σ, ad G x z * ad G z y = 0) ∨
      (ad G x y = 0 ∧ (∑ z ∈ fixed σ, ad G x z * ad G z y = 1 ∨
        ∑ z ∈ fixed σ, ad G x z * ad G z y = 3)) := by
  have hx' := (mem_fixed h σ h2).1 hx
  have hy' := (mem_fixed h σ h2).1 hy
  have h1 := sq' h x y
  rw [sum_parts h2, ite_eq_right hxy, sum_coe_sort (fixed σ) (fun z => ad G x z * ad G z y)] at h1
  have e1 : ∀ z : Half σ, ad G x (σ z) * ad G (σ z) y = ad G x z * ad G z y := fun z => by
    rw [inv1 h σ h2 z y, hy', ← inv1 h σ h2, hx']
  simp_rw [e1, ← two_mul, ← mul_sum] at h1
  have h3 : 0 ≤ ∑ z : Half σ, ad G x z * ad G z y :=
    sum_nonneg fun z _ => mul_nonneg (ad_nonneg _ _) (ad_nonneg _ _)
  have h4 : 0 ≤ ∑ z ∈ fixed σ, ad G x z * ad G z y :=
    sum_nonneg fun z _ => mul_nonneg (ad_nonneg _ _) (ad_nonneg _ _)
  rcases ad01 (G := G) x y with e | e <;> rw [e] at h1 ⊢ <;> omega

/-- every fixed vertex has an odd number of fixed neighbours -/
theorem fixed_odd {x : V} (hx : x ∈ fixed σ) : ∃ j : ℤ, 0 ≤ j ∧ j ≤ 10 ∧ dg G (fixed σ) x = 2 * j + 1 := by
  have hx' := (mem_fixed h σ h2).1 hx
  have h1 := srg_row h x
  rw [sum_parts h2, sum_coe_sort (fixed σ) (fun z => ad G x z)] at h1
  have e1 : ∀ z : Half σ, ad G x (σ z) = ad G x z := fun z => by rw [← inv1 h σ h2, hx']
  simp_rw [e1, ← two_mul, ← mul_sum] at h1
  have h3 : 0 ≤ ∑ z : Half σ, ad G x z := sum_nonneg fun z _ => ad_nonneg _ _
  have h4 := dg_nonneg (G := G) (fixed σ) x
  change dg G (fixed σ) x + _ = _ at h1
  push_cast at h1
  exact ⟨10 - ∑ z : Half σ, ad G x z, by omega, by omega, by omega⟩

/-- moved vertices with `j` fixed neighbours -/
def X (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → V) (j : ℤ) : Finset V :=
  univ.filter fun v => σ v ≠ v ∧ dg G (fixed σ) v = j

omit h h2 in
theorem mem_X {j : ℤ} {v : V} : v ∈ X G σ j ↔ σ v ≠ v ∧ dg G (fixed σ) v = j := by simp [X]

theorem split (g : V → ℤ) : ∑ v, g v =
    ∑ v ∈ fixed σ, g v + ∑ v ∈ X G σ 0, g v + ∑ v ∈ X G σ 1, g v + ∑ v ∈ X G σ 3, g v := by
  simp only [X, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases hv : σ v = v
  · simp [hv]
  · rcases moved_cases h σ h2 hv with ⟨-, e⟩ | ⟨-, e | e⟩ <;> simp [hv, e]

/-- neighbours of `u`, by kind -/
theorem nbrs (u : V) : dg G (fixed σ) u + dg G (X G σ 0) u + dg G (X G σ 1) u + dg G (X G σ 3) u = 21 := by
  have := srg_row h u
  rw [split h σ h2] at this; exact_mod_cast this

theorem nbrs_sum (u : V) : ∑ z ∈ fixed σ, ad G u z * dg G (fixed σ) z +
    dg G (X G σ 1) u + 3 * dg G (X G σ 3) u =
      (if u ∈ fixed σ then 18 else 0) - 3 * dg G (fixed σ) u + 3 * #(fixed σ) := by
  rw [← nbr_sum h, split h σ h2 (fun z => ad G u z * dg G (fixed σ) z)]
  have e : ∀ j : ℤ, ∑ z ∈ X G σ j, ad G u z * dg G (fixed σ) z = j * dg G (X G σ j) u := fun j => by
    rw [dg, mul_sum]
    exact sum_congr rfl fun z hz => by rw [((mem_X σ).1 hz).2, mul_comm]
  rw [e, e, e]; ring

/-- The sums over the fixed vertices of the degrees and of their squares. -/
theorem counts : (#(fixed σ) : ℤ) + #(X G σ 0) + #(X G σ 1) + #(X G σ 3) = 162 ∧
    ∑ x ∈ fixed σ, dg G (fixed σ) x + #(X G σ 1) + 3 * #(X G σ 3) = 21 * #(fixed σ) ∧
    ∑ x ∈ fixed σ, dg G (fixed σ) x ^ 2 + #(X G σ 1) + 9 * #(X G σ 3) =
      18 * #(fixed σ) - 3 * ∑ x ∈ fixed σ, dg G (fixed σ) x + 3 * (#(fixed σ) : ℤ) ^ 2 := by
  have e : ∀ (j : ℤ) (g : ℤ → ℤ), ∑ z ∈ X G σ j, g (dg G (fixed σ) z) = g j * #(X G σ j) := fun j g => by
    rw [sum_congr rfl fun z hz => by rw [((mem_X σ).1 hz).2], sum_const, nsmul_eq_mul, mul_comm]
  refine ⟨?_, ?_, ?_⟩
  · have := split h σ h2 (fun _ => 1)
    simp only [sum_const, card_univ, h.card, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this.symm
  · have h1 := split h σ h2 (fun z => dg G (fixed σ) z)
    have e' : ∀ j : ℤ, ∑ z ∈ X G σ j, dg G (fixed σ) z = j * #(X G σ j) := fun j => e j id
    rw [dg_swap, e', e', e'] at h1
    have h3 : ∀ y, dg G univ y = 21 := fun y => by have := srg_row h y; exact_mod_cast this
    simp only [h3, sum_const, nsmul_eq_mul] at h1
    linarith
  · have h1 := split h σ h2 (fun z => dg G (fixed σ) z ^ 2)
    rw [e 0 (· ^ 2), e 1 (· ^ 2), e 3 (· ^ 2)] at h1
    have h3 : ∑ z, dg G (fixed σ) z ^ 2 = ∑ x ∈ fixed σ, ∑ z, ad G x z * dg G (fixed σ) z := by
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [← sum_mul, pow_two]; congr 1
      exact sum_congr rfl fun x _ => ad_comm _ _
    rw [h3, sum_congr rfl fun x hx => by rw [nbr_sum h, ite_eq_left hx]] at h1
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, sum_const] at h1
    simp only [nsmul_eq_mul] at h1
    linarith

/-- The number of vertices adjacent to their image, from the characteristic polynomial. -/
theorem image_count : ∃ i : ℤ, 0 ≤ i ∧ 2 * i ≤ #(fixed σ) ∧
    (#(X G σ 0) : ℤ) = 18 + 18 * i - 6 * #(fixed σ) := by
  obtain ⟨i, h3, ⟨j, hj⟩, -, h4⟩ := fixed_count G h 3 (-6) (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) σ h2
  rw [Fintype.card_coe] at h3 h4
  have h5 : ∑ v, ad G v (σ v) = #(X G σ 0) := by
    have a0 : ∑ v ∈ fixed σ, ad G v (σ v) = 0 := sum_eq_zero fun v hv => by
      rw [(mem_fixed h σ h2).1 hv, ad_self]
    have a1 : ∑ v ∈ X G σ 0, ad G v (σ v) = #(X G σ 0) := by
      rw [sum_congr rfl (g := fun _ => (1 : ℤ))]
      · simp
      · intro v hv; have hv := (mem_X σ).1 hv
        rcases moved_cases h σ h2 hv.1 with a | a <;> omega
    have a2 : ∀ j : ℤ, j ≠ 0 → ∑ v ∈ X G σ j, ad G v (σ v) = 0 := fun j hj =>
      sum_eq_zero fun v hv => by
        have hv := (mem_X σ).1 hv
        rcases moved_cases h σ h2 hv.1 with a | a <;> omega
    rw [split h σ h2, a0, a1, a2 1 (by decide), a2 3 (by decide)]; ring
  rw [h5] at h4
  refine ⟨j, by omega, by omega, ?_⟩
  rw [h4, ite_eq_left (by decide : Odd 21), hj]; push_cast; ring

/-- The sum of the fixed degrees over the fixed neighbours of `x`, in terms of common neighbours. -/
theorem T_bounds {x : V} (hx : x ∈ fixed σ) :
    (#(fixed σ) : ℤ) - 1 ≤ ∑ z ∈ fixed σ, ad G x z * dg G (fixed σ) z ∧
    ∑ z ∈ fixed σ, ad G x z * dg G (fixed σ) z ≤
      dg G (fixed σ) x + 3 * (#(fixed σ) - 1 - dg G (fixed σ) x) := by
  have e1 : ∑ z ∈ fixed σ, ad G x z * dg G (fixed σ) z =
      ∑ y ∈ fixed σ, ∑ z ∈ fixed σ, ad G x z * ad G z y := by
    rw [sum_comm]; exact sum_congr rfl fun z _ => by rw [dg, mul_sum]
  have e2 : ∑ z ∈ fixed σ, ad G x z * ad G z x = dg G (fixed σ) x :=
    sum_congr rfl fun z _ => by rw [ad_comm z x, ad_sq]
  have e3 : ∑ y ∈ (fixed σ).erase x, ad G x y = dg G (fixed σ) x := by
    rw [dg, ← add_sum_erase _ _ hx, ad_self, zero_add]
  have e4 : ((#((fixed σ).erase x) : ℕ) : ℤ) = #(fixed σ) - 1 := by
    rw [card_erase_of_mem hx]; have := card_pos.2 ⟨x, hx⟩; omega
  rw [e1, ← add_sum_erase _ _ hx, e2]
  constructor
  · have : ∑ y ∈ (fixed σ).erase x, (1 - ad G x y) ≤
        ∑ y ∈ (fixed σ).erase x, ∑ z ∈ fixed σ, ad G x z * ad G z y :=
      sum_le_sum fun y hy => by
        have hy := mem_erase.1 hy
        rcases fixed_cases h σ h2 hx hy.2 hy.1.symm with a | a <;> omega
    rw [sum_sub_distrib, e3, sum_const, nsmul_eq_mul, mul_one, e4] at this
    linarith
  · have : ∑ y ∈ (fixed σ).erase x, ∑ z ∈ fixed σ, ad G x z * ad G z y ≤
        ∑ y ∈ (fixed σ).erase x, (3 - 3 * ad G x y) :=
      sum_le_sum fun y hy => by
        have hy := mem_erase.1 hy
        rcases fixed_cases h σ h2 hx hy.2 hy.1.symm with a | a <;> omega
    rw [sum_sub_distrib, ← mul_sum, e3, sum_const, nsmul_eq_mul, e4] at this
    linarith

theorem Q_eq : ∑ x ∈ fixed σ, ∑ z ∈ fixed σ, ad G x z * dg G (fixed σ) z =
    ∑ x ∈ fixed σ, dg G (fixed σ) x ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul, pow_two]; congr 1
  exact sum_congr rfl fun x _ => ad_comm _ _

theorem Q_facts : (#(fixed σ) : ℤ) * (#(fixed σ) - 1) ≤ ∑ x ∈ fixed σ, dg G (fixed σ) x ^ 2 ∧
    (∃ z : ℤ, ∑ x ∈ fixed σ, dg G (fixed σ) x ^ 2 = #(fixed σ) + 8 * z) ∧
    ∃ z : ℤ, ∑ x ∈ fixed σ, dg G (fixed σ) x = #(fixed σ) + 2 * z := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Q_eq h σ h2, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => (T_bounds h σ h2 hx).1
  · have : (8 : ℤ) ∣ ∑ x ∈ fixed σ, (dg G (fixed σ) x ^ 2 - 1) := dvd_sum fun x hx => by
      obtain ⟨j, -, -, hj⟩ := fixed_odd h σ h2 hx
      obtain ⟨c, hc⟩ := Int.even_mul_succ_self j
      exact ⟨c, by rw [hj]; linear_combination 4 * hc⟩
    obtain ⟨z, hz⟩ := this
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hz
    exact ⟨z, by linarith⟩
  · have : (2 : ℤ) ∣ ∑ x ∈ fixed σ, (dg G (fixed σ) x - 1) := dvd_sum fun x hx => by
      obtain ⟨j, -, -, hj⟩ := fixed_odd h σ h2 hx
      exact ⟨j, by rw [hj]; ring⟩
    obtain ⟨z, hz⟩ := this
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hz
    exact ⟨z, by linarith⟩

/-- No fixed vertex has exactly one fixed neighbour. -/
theorem no_leaf {x : V} (hx : x ∈ fixed σ) (hd : dg G (fixed σ) x = 1) : False := by
  obtain ⟨a, ha, hxa⟩ : ∃ a ∈ fixed σ, ad G x a = 1 := by
    by_contra! hc
    have : dg G (fixed σ) x = 0 := sum_eq_zero fun y hy => by
      have := hc y hy; rcases ad01 (G := G) x y with e | e <;> omega
    omega
  have hoth : ∀ y ∈ fixed σ, y ≠ a → ad G x y = 0 := fun y hy hya => by
    have h1 : ad G x a + ad G x y ≤ dg G (fixed σ) x := by
      rw [dg, ← sum_pair hya.symm]
      exact sum_le_sum_of_subset_of_nonneg (by simp [insert_subset_iff, ha, hy])
        fun _ _ _ => ad_nonneg _ _
    have := ad_nonneg (G := G) x y; omega
  have hT : ∑ z ∈ fixed σ, ad G x z * dg G (fixed σ) z = dg G (fixed σ) a := by
    rw [sum_eq_single_of_mem a ha fun y hy hya => by rw [hoth y hy hya, zero_mul], hxa, one_mul]
  have b1 := (T_bounds h σ h2 hx).1
  rw [hT] at b1
  have b2 := T_bounds h σ h2 ha
  have le : ∀ y ∈ fixed σ, dg G (fixed σ) y ≤ #(fixed σ) - 1 := fun y hy => by
    rw [dg, ← add_sum_erase _ _ hy, ad_self, zero_add]
    have : ∑ z ∈ (fixed σ).erase y, ad G y z ≤ ∑ z ∈ (fixed σ).erase y, (1 : ℤ) :=
      sum_le_sum fun z _ => by rcases ad01 (G := G) y z with e | e <;> omega
    rw [sum_const, card_erase_of_mem hy, nsmul_eq_mul, mul_one] at this
    have := card_pos.2 ⟨y, hy⟩; omega
  have hD : dg G (fixed σ) a = #(fixed σ) - 1 := le_antisymm (le a ha) b1
  have hall : ∀ y ∈ (fixed σ).erase a, ad G a y = 1 := by
    have h1 : ∑ y ∈ (fixed σ).erase a, (1 - ad G a y) = 0 := by
      have : dg G (fixed σ) a = ∑ y ∈ (fixed σ).erase a, ad G a y := by
        rw [dg, ← add_sum_erase _ _ ha, ad_self, zero_add]
      rw [sum_sub_distrib, ← this, sum_const, card_erase_of_mem ha, nsmul_eq_mul, hD]
      have := card_pos.2 ⟨a, ha⟩; push_cast [Nat.cast_sub this]; ring
    intro y hy
    have := (sum_eq_zero_iff_of_nonneg fun z _ => by
      rcases ad01 (G := G) a z with e | e <;> omega).1 h1 y hy
    omega
  have hS : ∑ y ∈ fixed σ, dg G (fixed σ) y = 2 * #(fixed σ) - 2 := by
    have e1 : ∑ z ∈ fixed σ, ad G a z * dg G (fixed σ) z =
        ∑ y ∈ (fixed σ).erase a, dg G (fixed σ) y := by
      rw [← add_sum_erase _ _ ha, ad_self, zero_mul, zero_add]
      exact sum_congr rfl fun y hy => by rw [hall y hy, one_mul]
    rw [e1, hD] at b2
    rw [← add_sum_erase _ _ ha, hD]
    linarith
  have hQ : ∑ y ∈ fixed σ, dg G (fixed σ) y ^ 2 ≤ (#(fixed σ) : ℤ) * (#(fixed σ) - 1) := by
    have h1 : 0 ≤ ∑ y ∈ fixed σ, (dg G (fixed σ) y - 1) * ((#(fixed σ) : ℤ) - 1 - dg G (fixed σ) y) :=
      sum_nonneg fun y hy => by
        obtain ⟨j, hj, -, hj'⟩ := fixed_odd h σ h2 hy
        exact mul_nonneg (by omega) (by linarith [le y hy])
    have h3 : ∑ y ∈ fixed σ, (dg G (fixed σ) y - 1) * ((#(fixed σ) : ℤ) - 1 - dg G (fixed σ) y) =
        #(fixed σ) * ∑ y ∈ fixed σ, dg G (fixed σ) y - ∑ y ∈ fixed σ, dg G (fixed σ) y ^ 2
          - #(fixed σ) * (#(fixed σ) - 1) := by
      rw [mul_sum, ← nsmul_eq_mul (#(fixed σ)) ((#(fixed σ) : ℤ) - 1), ← sum_const,
        ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun y _ => by ring
    rw [h3, hS] at h1; linarith
  have hQ' := le_antisymm hQ (Q_facts h σ h2).1
  obtain ⟨c1, c2, c3⟩ := counts h σ h2
  obtain ⟨i, i1, i2, i3⟩ := image_count h σ h2
  obtain ⟨j, j1, j2, j3⟩ := fixed_odd h σ h2 ha
  rw [hQ', hS] at c3
  rw [hS] at c2
  have hf : #(fixed σ) ≤ 22 := by omega
  have n0 : (0 : ℤ) ≤ #(X G σ 0) := by positivity
  have n1 : (0 : ℤ) ≤ #(X G σ 1) := by positivity
  have n3 : (0 : ℤ) ≤ #(X G σ 3) := by positivity
  generalize #(fixed σ) = f at *
  interval_cases f <;> norm_num at c1 c2 c3 i2 i3 <;> omega

theorem deg_ge {x : V} (hx : x ∈ fixed σ) : 3 ≤ dg G (fixed σ) x := by
  obtain ⟨j, j1, -, j3⟩ := fixed_odd h σ h2 hx
  by_contra hc
  exact no_leaf h σ h2 hx (by omega)

theorem S_ge : 3 * (#(fixed σ) : ℤ) ≤ ∑ x ∈ fixed σ, dg G (fixed σ) x ∧
    8 * ∑ x ∈ fixed σ, dg G (fixed σ) x ≤
      ∑ x ∈ fixed σ, dg G (fixed σ) x ^ 2 + 15 * #(fixed σ) := by
  constructor
  · have := sum_le_sum fun x hx => deg_ge h σ h2 (x := x) hx
    rw [sum_const, nsmul_eq_mul] at this; linarith
  · have : 0 ≤ ∑ x ∈ fixed σ, (dg G (fixed σ) x ^ 2 - 8 * dg G (fixed σ) x + 15) :=
      sum_nonneg fun x hx => by
        obtain ⟨j, j1, -, j3⟩ := fixed_odd h σ h2 hx
        have := deg_ge h σ h2 hx
        have h5 : 0 ≤ (j - 1) * (j - 2) := by
          rcases eq_or_ne j 1 with e | e
          · simp [e]
          · exact mul_nonneg (by omega) (by omega)
        rw [j3]; linarith
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at this
    linarith

/-- At most twenty fixed vertices: only ten survive the counting. -/
theorem small (hf : #(fixed σ) ≤ 20) : #(fixed σ) = 10 ∧ #(X G σ 0) = 12 ∧ #(X G σ 3) = 20 ∧
    ∑ x ∈ fixed σ, dg G (fixed σ) x = 30 := by
  obtain ⟨c1, c2, c3⟩ := counts h σ h2
  obtain ⟨i, i1, i2, i3⟩ := image_count h σ h2
  obtain ⟨q1, ⟨z, q2⟩, -⟩ := Q_facts h σ h2
  obtain ⟨s1, s2⟩ := S_ge h σ h2
  generalize ∑ x ∈ fixed σ, dg G (fixed σ) x ^ 2 = Q at *
  generalize ∑ x ∈ fixed σ, dg G (fixed σ) x = S at *
  generalize #(fixed σ) = f at *
  interval_cases f <;> norm_num at c1 c2 c3 i2 i3 q1 q2 s1 s2 ⊢ <;>
    first | omega | (have i4 : i ≤ 10 := by omega
                     interval_cases i <;> omega)

theorem not_ten (hf : #(fixed σ) = 10) (h0 : #(X G σ 0) = 12) (h3 : #(X G σ 3) = 20)
    (hS : ∑ x ∈ fixed σ, dg G (fixed σ) x = 30) : False := by
  have hd : ∀ x ∈ fixed σ, dg G (fixed σ) x = 3 := fun x hx => by
    have h1 : ∑ y ∈ fixed σ, (dg G (fixed σ) y - 3) = 0 := by
      rw [sum_sub_distrib, hS, sum_const, hf]; norm_num
    have := (sum_eq_zero_iff_of_nonneg fun z hz => by
      linarith [deg_ge h σ h2 hz]).1 h1 x hx
    omega
  have e : ∀ u, ∑ z ∈ fixed σ, ad G u z * dg G (fixed σ) z = 3 * dg G (fixed σ) u := fun u => by
    rw [dg, mul_sum]; exact sum_congr rfl fun z hz => by rw [hd z hz, mul_comm]
  have hX3 : ∀ u ∈ X G σ 3, 6 ≤ dg G (X G σ 0) u := fun u hu => by
    obtain ⟨m, d⟩ := (mem_X σ).1 hu
    have n1 := nbrs h σ h2 u
    have n2 := nbrs_sum h σ h2 u
    rw [e, ite_eq_right (fun a => m ((mem_fixed h σ h2).1 a)), hf, d] at n2
    have := dg_nonneg (G := G) (X G σ 3) u
    push_cast at n2; omega
  have hX0 : ∀ u ∈ X G σ 0, dg G (X G σ 3) u ≤ 10 ∧
      (dg G (X G σ 3) u = 10 → dg G (X G σ 0) u = 11) := fun u hu => by
    obtain ⟨m, d⟩ := (mem_X σ).1 hu
    have n1 := nbrs h σ h2 u
    have n2 := nbrs_sum h σ h2 u
    rw [e, ite_eq_right (fun a => m ((mem_fixed h σ h2).1 a)), hf, d] at n2
    have := dg_nonneg (G := G) (X G σ 1) u
    push_cast at n2; omega
  have hsum := dg_swap (G := G) (X G σ 0) (X G σ 3)
  have l1 := sum_le_sum hX3
  rw [sum_const, h3, ← hsum] at l1
  have hz : ∑ u ∈ X G σ 0, (10 - dg G (X G σ 3) u) = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun u hu => by linarith [(hX0 u hu).1])
    rw [sum_sub_distrib, sum_const, h0]; norm_num at l1 ⊢; linarith
  have h11 : ∀ u ∈ X G σ 0, dg G (X G σ 0) u = 11 := fun u hu => (hX0 u hu).2 (by
    have := (sum_eq_zero_iff_of_nonneg fun z hz => by linarith [(hX0 z hz).1]).1 hz u hu
    omega)
  obtain ⟨u, hu⟩ := card_pos.1 (h0 ▸ (by norm_num : 0 < 12))
  have n := nbr_sum h (X G σ 0) u
  have e2 : ∑ z, ad G u z * dg G (X G σ 0) z = ∑ z, dg G (X G σ 0) z * ad G z u :=
    sum_congr rfl fun z _ => by rw [ad_comm, mul_comm]
  have l2 : ∑ z ∈ X G σ 0, ad G u z * dg G (X G σ 0) z ≤ ∑ z, ad G u z * dg G (X G σ 0) z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => mul_nonneg (ad_nonneg _ _) (dg_nonneg _ _)
  rw [n, ite_eq_left hu, h11 u hu, h0, sum_congr rfl fun z hz => by rw [h11 z hz], ← sum_mul] at l2
  have := h11 u hu
  rw [dg] at this
  rw [this] at l2
  norm_num at l2

/-- a vertex adjacent to its image forces at most twenty fixed vertices -/
theorem X0_empty (hf : 20 < #(fixed σ)) : X G σ 0 = ∅ := by
  by_contra hc
  obtain ⟨u, hu⟩ := ne_empty_iff_nonempty.1 hc
  obtain ⟨m, d⟩ := (mem_X σ).1 hu
  have a : ad G u (σ u) = 1 := by
    rcases moved_cases h σ h2 m with a | a <;> omega
  have hu' : σ u ∈ X G σ 0 := (mem_X σ).2 ⟨fun e => m (σ.injective e), by
    rw [← d]; refine sum_congr rfl fun z hz => ?_
    rw [inv1 h σ h2, (mem_fixed h σ h2).1 hz]⟩
  have y0 : 1 ≤ dg G (X G σ 0) u := by
    rw [← a]; exact single_le_sum (fun z _ => ad_nonneg u z) hu'
  have n1 := nbrs h σ h2 u
  have n2 := nbrs_sum h σ h2 u
  have e : ∑ z ∈ fixed σ, ad G u z * dg G (fixed σ) z = 0 := by
    have := (sum_eq_zero_iff_of_nonneg fun z _ => ad_nonneg (G := G) u z).1 d
    exact sum_eq_zero fun z hz => by rw [this z hz, zero_mul]
  rw [e, ite_eq_right (fun a => m ((mem_fixed h σ h2).1 a)), d] at n2
  have := dg_nonneg (G := G) (X G σ 1) u
  omega

theorem dg_image (S : Finset V) (hS : S = fixed σ) (u : V) : dg G S (σ u) = dg G S u := by
  subst hS
  refine sum_congr rfl fun z hz => ?_
  rw [inv1 h σ h2, (mem_fixed h σ h2).1 hz]

/-- a common neighbour count over the moved vertices -/
theorem moved_common {v : V} (hv : σ v ≠ v) :
    dg G (fixed σ) v + ∑ z ∈ univ \ fixed σ, ad G v z * ad G z (σ v) = 3 - 3 * ad G v (σ v) := by
  have h1 := sq' h v (σ v)
  rw [ite_eq_right hv.symm, ← sum_sdiff (subset_univ (fixed σ))] at h1
  have e2 : ∑ x ∈ fixed σ, ad G v x * ad G x (σ v) = dg G (fixed σ) v := by
    refine sum_congr rfl fun z hz => ?_
    rw [← inv1 h σ h2, (mem_fixed h σ h2).1 hz, ad_comm z v]
    rcases ad01 (G := G) v z with e | e <;> rw [e] <;> rfl
  linarith

/-- For a moved vertex `w` with one fixed neighbour `e`, when no vertex is adjacent to its image:
`e` has many fixed neighbours, and there is another such `u` adjacent to `w`. -/
theorem one_nbr (hX : X G σ 0 = ∅) {w : V} (hw : w ∈ X G σ 1) :
    ∃ e ∈ fixed σ, ad G w e = 1 ∧ 3 * (#(fixed σ) : ℤ) - 59 ≤ dg G (fixed σ) e ∧
      ∃ u ∈ X G σ 1, ad G w u = 1 := by
  obtain ⟨m, d⟩ := (mem_X σ).1 hw
  have a : ad G w (σ w) = 0 := by rcases moved_cases h σ h2 m with a | a <;> omega
  obtain ⟨e, he, hwe⟩ : ∃ e ∈ fixed σ, ad G w e = 1 := by
    by_contra! hc
    have : dg G (fixed σ) w = 0 := sum_eq_zero fun y hy => by
      have := hc y hy; rcases ad01 (G := G) w y with e | e <;> omega
    omega
  have hoth : ∀ y ∈ fixed σ, y ≠ e → ad G w y = 0 := fun y hy hya => by
    have h1 : ad G w e + ad G w y ≤ dg G (fixed σ) w := by
      rw [dg, ← sum_pair hya.symm]
      exact sum_le_sum_of_subset_of_nonneg (by simp [insert_subset_iff, he, hy, -mem_filter])
        fun _ _ _ => ad_nonneg _ _
    have := ad_nonneg (G := G) w y; omega
  have hT : ∑ z ∈ fixed σ, ad G w z * dg G (fixed σ) z = dg G (fixed σ) e := by
    rw [sum_eq_single_of_mem e he fun y hy hya => by rw [hoth y hy hya, zero_mul], hwe, one_mul]
  obtain ⟨u, hu, hwu, huw⟩ : ∃ u, σ u ≠ u ∧ ad G w u = 1 ∧ ad G u (σ w) = 1 := by
    by_contra! hc
    have h1 := moved_common h σ h2 m
    rw [sum_eq_zero, d, a] at h1
    · omega
    · intro z hz
      have hz' : σ z ≠ z := fun e => (mem_sdiff.1 hz).2 ((mem_fixed h σ h2).2 e)
      rcases ad01 (G := G) w z with e | e
      · rw [e, zero_mul]
      · have := hc z hz' e
        rcases ad01 (G := G) z (σ w) with e' | e'
        · rw [e', mul_zero]
        · exact absurd e' this
  have hnot0 : ∀ v, σ v ≠ v → dg G (fixed σ) v ≠ 0 := fun v hv h0 => by
    have : v ∈ X G σ 0 := (mem_X σ).2 ⟨hv, h0⟩
    rw [hX] at this; exact absurd this (notMem_empty v)
  have hu1 : dg G (fixed σ) u = 1 := by
    have h1 := moved_common h σ h2 hu
    have h3 : 1 ≤ ∑ z ∈ univ \ fixed σ, ad G u z * ad G z (σ u) := by
      have := single_le_sum (f := fun z => ad G u z * ad G z (σ u))
        (fun z _ => mul_nonneg (ad_nonneg u z) (ad_nonneg z (σ u)))
        (mem_sdiff.2 ⟨mem_univ w, fun e => m ((mem_fixed h σ h2).1 e)⟩)
      rw [ad_comm u w, hwu, ← inv1 h σ h2 w u, ad_comm (σ w) u, huw] at this
      exact this
    have := hnot0 u hu
    rcases moved_cases h σ h2 hu with a | a <;> omega
  have huX : u ∈ X G σ 1 := (mem_X σ).2 ⟨hu, hu1⟩
  have huX' : σ u ∈ X G σ 1 := (mem_X σ).2 ⟨fun e => hu (σ.injective e), by
    rw [dg_image h σ h2 _ rfl, hu1]⟩
  have y1 : 2 ≤ dg G (X G σ 1) w := by
    have : ad G w u + ad G w (σ u) ≤ dg G (X G σ 1) w := by
      rw [dg, ← sum_pair hu.symm]
      exact sum_le_sum_of_subset_of_nonneg (by simp [insert_subset_iff, huX, huX'])
        fun _ _ _ => ad_nonneg _ _
    rw [hwu, ← inv1 h σ h2 w u, ad_comm (σ w) u, huw] at this
    exact this
  refine ⟨e, he, hwe, ?_, u, huX, hwu⟩
  have n1 := nbrs h σ h2 w
  have n2 := nbrs_sum h σ h2 w
  have y0 : dg G (X G σ 0) w = 0 := by rw [hX]; rfl
  rw [hT, ite_eq_right (fun a => m ((mem_fixed h σ h2).1 a)), d] at n2
  omega

theorem big (hf : 20 < #(fixed σ)) (hm : ∃ v, σ v ≠ v) : False := by
  have hX := X0_empty h σ h2 hf
  obtain ⟨c1, c2, c3⟩ := counts h σ h2
  obtain ⟨i, i1, i2, i3⟩ := image_count h σ h2
  obtain ⟨-, -, ⟨z, q3⟩⟩ := Q_facts h σ h2
  rw [hX, card_empty] at c1 i3
  by_cases hw : ∃ w, w ∈ X G σ 1
  · obtain ⟨w, hw⟩ := hw
    obtain ⟨e, he, hwe, hde, u, hu, hwu⟩ := one_nbr h σ h2 hX hw
    obtain ⟨e', he', hue, hde', -⟩ := one_nbr h σ h2 hX hu
    obtain ⟨j, -, j2, j3⟩ := fixed_odd h σ h2 he
    have hf24 : (#(fixed σ) : ℤ) = 24 := by push_cast at c1 i3; omega
    have hne : e ≠ e' := by
      rintro rfl
      exact tri h (ad_one.1 hwu) (ad_one.1 hue) (ad_one.1 hwe)
    rw [hf24] at hde hde'
    have pt : ∀ z, ad G e z + ad G e' z ≤ 1 + ad G e z * ad G z e' := fun z => by
      rw [ad_comm z e']
      rcases ad01 (G := G) e z with a | a <;> rcases ad01 (G := G) e' z with b | b <;>
        rw [a, b] <;> norm_num
    rcases fixed_cases h σ h2 he he' hne with ⟨-, b⟩ | ⟨a, b⟩
    · have := sum_le_sum fun z (_ : z ∈ fixed σ) => pt z
      rw [sum_add_distrib, sum_add_distrib, b, sum_const, nsmul_eq_mul, hf24] at this
      change dg G (fixed σ) e + dg G (fixed σ) e' ≤ _ at this
      omega
    · have he2 : e' ∈ (fixed σ).erase e := mem_erase.2 ⟨hne.symm, he'⟩
      have := sum_le_sum fun z (_ : z ∈ ((fixed σ).erase e).erase e') => pt z
      have k1 : ∀ g : V → ℤ, ∑ z ∈ fixed σ, g z =
          g e + (g e' + ∑ z ∈ ((fixed σ).erase e).erase e', g z) := fun g => by
        rw [add_sum_erase _ _ he2, add_sum_erase _ _ he]
      have k2 := k1 fun z => ad G e z
      have k3 := k1 fun z => ad G e' z
      have k4 := k1 fun z => ad G e z * ad G z e'
      have k5 := k1 fun _ => 1
      simp only [ad_self, a, ad_comm e' e, zero_mul, zero_add, sum_const, nsmul_eq_mul, mul_one,
        hf24] at k2 k3 k4 k5
      rw [sum_add_distrib, sum_add_distrib, ← k2, ← k3, ← k4, sum_const, nsmul_eq_mul] at this
      change dg G (fixed σ) e + dg G (fixed σ) e' ≤ _ at this
      rcases b with b | b <;> rw [b] at this <;> omega
  · have hX1 : X G σ 1 = ∅ := eq_empty_iff_forall_notMem.2 fun w a => hw ⟨w, a⟩
    rw [hX1, card_empty] at c1 c2 c3
    have hx3 : 0 < #(X G σ 3) := by
      obtain ⟨v, hv⟩ := hm
      have hv' := moved_cases h σ h2 hv
      refine card_pos.2 ⟨v, (mem_X σ).2 ⟨hv, ?_⟩⟩
      have n0 : dg G (fixed σ) v ≠ 0 := fun e => by
        have : v ∈ X G σ 0 := (mem_X σ).2 ⟨hv, e⟩
        rw [hX] at this; exact notMem_empty v this
      have n1 : dg G (fixed σ) v ≠ 1 := fun e => hw ⟨v, (mem_X σ).2 ⟨hv, e⟩⟩
      omega
    have cs := sq_sum_le_card_mul_sum_sq (s := fixed σ) (f := fun x => dg G (fixed σ) x)
    have hS : ∑ x ∈ fixed σ, dg G (fixed σ) x = 24 * #(fixed σ) - 486 := by push_cast at *; omega
    have hQ : ∑ x ∈ fixed σ, dg G (fixed σ) x ^ 2 = 3 * (#(fixed σ) : ℤ) ^ 2 - 45 * #(fixed σ) := by
      push_cast at *; linarith
    rw [hS, hQ] at cs
    have hf24 : #(fixed σ) = 24 := by
      by_contra hne
      have g1 : (28 : ℤ) ≤ #(fixed σ) := by push_cast at c1 i3; omega
      have g2 : (#(fixed σ) : ℤ) < 162 := by push_cast at c1; omega
      generalize (#(fixed σ) : ℤ) = f at *
      have : 0 < (162 - f) * ((f - 18) * (f - 27)) :=
        mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
      nlinarith
    rw [hf24] at hS
    obtain ⟨a, ha, hda⟩ : ∃ a ∈ fixed σ, dg G (fixed σ) a ≠ 3 := by
      by_contra! hc
      rw [sum_congr rfl hc, sum_const, hf24] at hS
      norm_num at hS
    have hno : dg G (X G σ 3) a = 0 := sum_eq_zero fun u hu => by
      by_contra hau
      have hau : ad G a u = 1 := by rcases ad01 (G := G) a u with e | e <;> omega
      obtain ⟨m, d⟩ := (mem_X σ).1 hu
      have n1 := nbrs h σ h2 u
      have n2 := nbrs_sum h σ h2 u
      have y0 : dg G (X G σ 0) u = 0 := by rw [hX]; rfl
      have y1 : dg G (X G σ 1) u = 0 := by rw [hX1]; rfl
      rw [ite_eq_right (fun a => m ((mem_fixed h σ h2).1 a)), d, y1, hf24] at n2
      have h1 : ∑ z ∈ fixed σ, ad G u z * (dg G (fixed σ) z - 3) = 0 := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
        change _ - dg G (fixed σ) u * 3 = 0
        rw [d]; push_cast at n2; omega
      have := (sum_eq_zero_iff_of_nonneg fun z hz =>
        mul_nonneg (ad_nonneg u z) (by linarith [deg_ge h σ h2 hz])).1 h1 a ha
      rw [ad_comm, hau] at this; omega
    have n1 := nbrs h σ h2 a
    have y0 : dg G (X G σ 0) a = 0 := by rw [hX]; rfl
    have y1 : dg G (X G σ 1) a = 0 := by rw [hX1]; rfl
    have t1 := (T_bounds h σ h2 ha).2
    have t2 : ∑ z ∈ fixed σ, ad G a z * 3 ≤ ∑ z ∈ fixed σ, ad G a z * dg G (fixed σ) z :=
      sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (deg_ge h σ h2 hz) (ad_nonneg a z)
    rw [← sum_mul] at t2
    change dg G (fixed σ) a * 3 ≤ _ at t2
    rw [hf24] at t1
    push_cast at t1
    omega

end

/-- **A strongly regular graph with parameters (162, 21, 0, 3) has no automorphism of order two.**
No published theorem is assumed. -/
theorem no_involution_162 (h : G.IsSRGWith 162 21 0 3) (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v) :
    ∀ v, σ v = v := by
  by_contra! hm
  by_cases hf : #(fixed σ) ≤ 20
  · obtain ⟨a, b, c, d⟩ := small h σ h2 hf
    exact not_ten h σ h2 a b c d
  · exact big h σ h2 (by omega) hm

end OrderTwo.G162
