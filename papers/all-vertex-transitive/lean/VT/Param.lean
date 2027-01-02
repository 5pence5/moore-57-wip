import VT.Part
import VT.Glue
import VT.Stage
import VT.Mader

/-! # The theorem, with all numbers as parameters -/

open Finset Classical

namespace VT

open UniformPaths HamExp HamJoin

variable {V ι : Type} [Fintype V] [Fintype ι] {G H : SimpleGraph V} {k J : ℕ} {P M : ι → Finset V}
  {F : ι → SimpleGraph V} {f : ι → V → V → ℝ} {x : ι → V → ℝ} {m : ι → ℝ} {x0 x1 f0 f1 ν : ℝ}

/-- Path covers of a part. -/
theorem part_cover (hS : Sys H k P M F f x m x0 x1 f0 f1 ν) {α ρ δ : ℝ} (hx0 : 0 < x0) (hf0 : 0 < f0)
    (hα : 0 < α) (h1 : α * f1 ≤ x0 ^ 2) (hρ : 0 < ρ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {ℓ : V → ι × Option (Fin J)} (hℓ : ∀ v, v ∈ P (ℓ v).1 ∪ M (ℓ v).1) (i : ι) {Γ : SimpleGraph V} (hΓ : Γ ≤ F i)
    (N1 : ∀ o, Nr Γ (α / m i) (ss ρ o * α) δ (δ / 2 ^ 14) (XL (P i) (i, o) ℓ) (XL (M i) (i, o) ℓ))
    (N2 : ∀ o, ∀ v ∈ XL (P i) (i, none) ℓ,
      |(dg Γ v (XL (M i) (i, o) ℓ) : ℝ) - ss ρ o * α| ≤ δ / 2 ^ 14 * (ss ρ o * α))
    (N3 : ∀ o, ∀ v ∈ XL (M i) (i, none) ℓ,
      |(dg Γ v (XL (P i) (i, o) ℓ) : ℝ) - ss ρ o * α| ≤ δ / 2 ^ 14 * (ss ρ o * α))
    (q1 : 2 ^ 17 ≤ δ * α) (q2 : J * ρ ≤ δ / 2 ^ 17) {n' K0 : ℕ} (q3 : (Fintype.card V : ℝ) < 2 * (1 + δ / 64) ^ n')
    (q4 : Fintype.card V < 2 ^ J) (q5 : 4000 * (2 * n' + 3) * (2 * K0 : ℝ) ≤ δ * (ρ * α)) {p D : ℕ}
    (q6 : 8 * (Fintype.card V + 1) ^ 2 < 4 ^ p) (q7 : 2 / δ ≤ D) (q8 : 4 * 10 ^ 34 * (p:ℝ) ^ 8 * (D:ℝ) ^ 12 ≤ α)
    (κ : Type) [Fintype κ] [Nonempty κ] (s e : κ → V) (hs : Function.Injective s) (he : Function.Injective e)
    (hse : ∀ j j', s j ≠ e j') (ps : ∀ j, (ℓ (s j)).1 = i) (pe : ∀ j, (ℓ (e j)).1 = i)
    (hK : ∀ v, (ℓ v).1 = i → #{j | (F i).Adj v (s j)} + #{j | (F i).Adj v (e j)} ≤ 2 * K0)
    (col : ∑ j, (sz (decide (s j ∈ P i)) + sz (decide (e j ∈ P i))) =
        2 * ((#{v | (ℓ v).1 = i ∧ decide (v ∈ P i) = true} : ℤ) - #{v | (ℓ v).1 = i ∧ decide (v ∈ P i) = false})) :
    ∃ L : κ → List V, (∀ j, IsP (F i) (s j) (e j) (L j)) ∧ (∀ j j' v, v ∈ L j → v ∈ L j' → j = j') ∧
        ∀ v, (ℓ v).1 = i ↔ ∃ j, v ∈ L j := by
  have m0 : 0 < m i := hα.trans_le (hS.mbig hx0 hf0 hα.le h1 i)
  have notP : ∀ v ∈ M i, v ∉ P i := fun v h h' => Finset.disjoint_left.1 (hS.disj i) h' h
  have mX : ∀ v, v ∈ XL (P i) (i, none) ℓ ↔ v ∈ P i ∧ (ℓ v).1 = i := fun v => by simp [XL, Sel]
  have mY : ∀ v, v ∈ XL (M i) (i, none) ℓ ↔ v ∈ M i ∧ (ℓ v).1 = i := fun v => by simp [XL, Sel]
  have mXY : ∀ v, v ∈ XL (P i) (i, none) ℓ ∪ XL (M i) (i, none) ℓ ↔ (ℓ v).1 = i := by
    intro v; rw [mem_union, mX, mY]
    constructor
    · rintro (h | h) <;> exact h.2
    · intro h; have := hℓ v; rw [h] at this
      exact (mem_union.1 this).imp (fun k => ⟨k, h⟩) fun k => ⟨k, h⟩
  have cX : #{v | (ℓ v).1 = i ∧ decide (v ∈ P i) = true} = #(XL (P i) (i, none) ℓ) := by
    congr 1; ext v; rw [mX]; simp [and_comm]
  have cY : #{v | (ℓ v).1 = i ∧ decide (v ∈ P i) = false} = #(XL (M i) (i, none) ℓ) := by
    congr 1; ext v; rw [mY]; simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not]
    constructor
    · rintro ⟨h, h'⟩; have := hℓ v; rw [h] at this; exact ⟨(mem_union.1 this).resolve_left h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨h', notP v h⟩
  rw [cX, cY] at col
  have dis : ∀ (A : Finset V) (j j' : Fin J), j ≠ j' → Disjoint (XL A (i, some j) ℓ) (XL A (i, some j') ℓ) := by
    intro A j j' h
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (mem_filter.1 h1).2.2; have b := (mem_filter.1 h2).2.2
    simp only [reduceCtorEq, false_or] at a b
    exact h (Option.some.inj (a.symm.trans b))
  have half : ∀ z y : ℝ, 0 < y → |z - y| ≤ δ / 2 ^ 14 * y → y / 2 ≤ z ∧ z ≤ 2 * y := by
    intro z y hy h
    have h2 := abs_le.1 h
    have : δ / 2 ^ 14 * y ≤ 1 / 2 * y := mul_le_mul_of_nonneg_right (by linarith) hy.le
    constructor <;> linarith
  obtain ⟨L, L1, L2, L3⟩ := local_cover (Γ := Γ) (c := fun v => decide (v ∈ P i)) (X := XL (P i) (i, none) ℓ)
    (Y := XL (M i) (i, none) ℓ) (β := α / m i) (a := α) (δ := δ) (η := δ / 2 ^ 14)
    (fun u v h => by
      rcases hS.sides i u v (hΓ h) with h2 | h2
      · simp [h2.1, notP v h2.2]
      · simp [h2.2, notP u h2.1])
    (fun v hv => by simpa using ((mX v).1 hv).1) (fun v hv => by simpa using notP v ((mY v).1 hv).1)
    (by have := N1 none; simpa only [ss, one_mul] using this) (div_pos hα m0) hα hδ (by linarith) (by positivity) le_rfl q1
    (fun j => XL (P i) (i, some j) ℓ) (fun j => XL (M i) (i, some j) ℓ) (fun j => XL_sub _ _ _ _)
    (fun j => XL_sub _ _ _ _) (dis (P i)) (dis (M i)) hρ q2 (fun j => N1 (some j))
    (fun v hv j => half _ _ (mul_pos hρ hα) (N2 (some j) v hv)) (fun v hv j => half _ _ (mul_pos hρ hα) (N3 (some j) v hv))
    hs he hse (fun j => (mXY _).2 (ps j)) (fun j => (mXY _).2 (pe j)) (K := 2 * K0) (fun v hv => by
      have h2 := hK v ((mXY v).1 hv)
      have h3 : #{j | Γ.Adj v (s j)} + #{j | Γ.Adj v (e j)} ≤ 2 * K0 := by
        refine le_trans (add_le_add (card_le_card fun j hj => ?_) (card_le_card fun j hj => ?_)) h2 <;>
          exact mem_filter.2 ⟨mem_univ _, hΓ (mem_filter.1 hj).2⟩
      exact_mod_cast h3) col q3 q4 (by exact_mod_cast q5) q6 q7 q8
  exact ⟨L, fun j => ⟨(L1 j).chain.imp fun a b h => hΓ h, (L1 j).head, (L1 j).last, (L1 j).nodup⟩, L2,
    fun v => (mXY v).symm.trans (L3 v)⟩

theorem sys_ham (hG : G.Connected) (hHG : H ≤ G) (trans : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y)
    (hS : Sys H k P M F f x m x0 x1 f0 f1 ν) (h3 : 3 ≤ Fintype.card V) (hι : Fintype.card ι ≤ Fintype.card V)
    (hk : 0 < k) {α ρ δ : ℝ} (hx0 : 0 < x0) (hf0 : 0 < f0) (hx1 : 0 < x1) (hx11 : x1 < 1)
    (hα : 0 < α) (h1 : α * f1 ≤ x0 ^ 2) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8)
    (hν : ν = 1 - 4 * δ)
    -- rounding
    {p R : ℕ} (hp : p ≠ 0)
    (a1 : 2 * ((Fintype.card ι * (J + 1) : ℕ) : ℝ) * Fintype.card V / 4 ^ p +
      (2 * ((Fintype.card ι * (J + 1) : ℕ) : ℝ) * Fintype.card V +
        ((Fintype.card ι * (J + 1) * (Fintype.card V + 2) : ℕ) : ℝ)) * (2 * Real.exp (-(4 * p))) ≤ 1 / 2)
    {ε' ε1 : ℝ} {κ c' : ℕ} (hκ2 : 2 * κ ≤ k) (hκ0 : 0 < κ) (hκ3 : (κ : ℝ) ≤ α / x1) (hc : 1 / x0 ≤ c')
    (a2 : 2048 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-(ε' ^ 2 / 2 * (κ / c' ^ 2 / 4))) ≤ 1) (hε' : 0 ≤ ε')
    (er : Fintype.card V * (2 * ((Fintype.card ι * (J + 1) : ℕ) : ℝ) / 2 ^ R) ≤ ε1) (er1 : ε1 ≤ 1)
    (er2 : 2 * ((Fintype.card ι * (J + 1) : ℕ) : ℝ) / 2 ^ R ≤ δ * (ρ * x0))
    -- thinning
    (n1 : R * √(8 * p) + 1 ≤ δ / 2 ^ 16 * √(ρ * α))
    (n2 : √(8 * p * (2 * x1 ^ 2 / f0)) + 1 ≤ δ / 2 ^ 16 * (ρ * α))
    (a3 : 2 * (((J + 1) * (J + 1) : ℕ) : ℝ) * ((Fintype.card V : ℝ) / 4 ^ p) +
      2 * (((J + 1) * (J + 1) : ℕ) : ℝ) * Fintype.card V * (2 * Real.exp (-(4 * p))) < 1)
    -- path covers
    (q1 : 2 ^ 17 ≤ δ * α) (q2 : J * ρ ≤ δ / 2 ^ 17) {n' K0 : ℕ} (q3 : (Fintype.card V : ℝ) < 2 * (1 + δ / 64) ^ n')
    (q4 : Fintype.card V < 2 ^ J) (q5 : 4000 * (2 * n' + 3) * (2 * K0 : ℝ) ≤ δ * (ρ * α)) {D : ℕ}
    (q6 : 8 * (Fintype.card V + 1) ^ 2 < 4 ^ p) (q7 : 2 / δ ≤ D) (q8 : 4 * 10 ^ 34 * (p:ℝ) ^ 8 * (D:ℝ) ^ 12 ≤ α)
    -- joining
    {r h l q : ℕ} (hr : (r:ℝ) ≤ α / 2) (hr0 : 0 < r) (hhr : h ≤ r) (hh : h + 2 ≤ κ) (hh0 : 0 < h) (hq : Fintype.card V ≤ 2 ^ q) {β : ℝ}
    (hβ : 0 ≤ β) (b1 : 6 * (R * ε' + ε1) ≤ β * (1 / k) * r) (hl : 1 ≤ l)
    (b2 : 98304 * l ≤ β * (1 / k * r * h / 2)) (b3 : 8192 * l * β * (2 * q + 3) ≤ 1 / 8)
    (b4 : 1000 * (Fintype.card V * Real.exp (1 - l)) ≤ 1)
    (b5 : Fintype.card ι * (Fintype.card V + 1) * Real.exp (-l) ≤ 1 / 8)
    (b6 : 65536 * l * β * (2 * q + 3) * k + l ≤ K0) : G.IsHamiltonian := by
  have : Nonempty V := hG.nonempty
  set n := Fintype.card V with hn
  have kr : (0:ℝ) < k := by exact_mod_cast hk
  have hR : Robust H κ := robust trans hS.reg hκ2
  have m0 : ∀ i, 0 < m i := fun i => hα.trans_le (hS.mbig hx0 hf0 hα.le h1 i)
  let C : ι → V → Prop := fun i v => v ∈ P i ∪ M i
  let c : ι → V → Bool := fun i v => decide (v ∈ P i)
  have hC : Copies H C c F := hS.cop
  have W := fun i u v => hS.w01 hx0 hf0 hα.le h1 (i := i) (u := u) (v := v)
  have size : ∀ i, κ ≤ #(P i ∪ M i) := by
    intro i
    have h2 : α ≤ #(P i) * x1 := by
      refine (hS.mbig hx0 hf0 hα.le h1 i).trans ?_
      rw [← hS.mP i, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun v _ => hS.xhi i v
    have h4 : (κ:ℝ) ≤ #(P i) := hκ3.trans (by rw [div_le_iff₀ hx1]; exact h2)
    have h5 : κ ≤ #(P i) := by exact_mod_cast h4
    exact h5.trans (card_le_card subset_union_left)
  have few : ∀ v, #{i | v ∈ P i ∪ M i} ≤ c' := by
    intro v
    have h2 : (#{i | v ∈ P i ∪ M i} : ℝ) * x0 ≤ 1 := by
      rw [← hS.one v, ← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun i hi => hS.xlo i v (mem_filter.1 hi).2).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => ?_)
      rw [hS.hx]; exact sum_nonneg fun y _ => hS.fnn hf0 i v y
    have h4 : (#{i | v ∈ P i ∪ M i} : ℝ) ≤ c' := by
      refine le_trans ?_ hc; rw [le_div_iff₀ hx0]; exact h2
    exact_mod_cast h4
  have hc0 : 0 < c' := by
    have : (0:ℝ) < c' := lt_of_lt_of_le (by positivity) hc
    exact_mod_cast this
  have J0 : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h0 | h0
    · rw [h0] at q4; omega
    · exact h0
  obtain ⟨ℓ, l1, l2, l3, l4, l5, l6⟩ := allot hS hx0 hf0 (by rw [hν]; linarith) hα h1 hρ hρ1 (by linarith : (J:ℝ) * ρ < 1) hp a1 hR hκ0 size hc0 few
    hι a2 hε' er er1 (τ := 1 + δ) (by linarith) (by linarith) (by linarith)
  let π : V → ι := fun v => (ℓ v).1
  let pp : V → Option ι := fun v => some (π v)
  have parts := fun i => part_graph hS hx0 hf0 hx1 hα h1 hρ hρ1 hδ (by linarith) hν hp rfl n1 n2 a3 i (fun o => l2 (i, o))
    (fun o => l3 (i, o)) (fun o => l4 (i, o)) (fun o => l5 (i, o))
  have nb : ∀ i v, C i v → r ≤ #{y | pp y = some i ∧ (F i).Adj v y} := by
    intro i v hv
    have h2 := l3 (i, none) v hv
    simp only [ss, one_mul] at h2
    have h4 := rel (sum_nonneg fun y _ => mul_nonneg (by split_ifs <;> norm_num) (W i v y).1) hα.le h2
      (n1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_of_le_one_left hα.le hρ1)) (by positivity)))
      (by positivity) (by rw [div_le_one (by positivity)]; linarith)
    have h5 := (abs_le.1 h4).1
    have h6 : 3 * (δ / 2 ^ 16) * α ≤ 1 / 2 * α := mul_le_mul_of_nonneg_right (by linarith) hα.le
    have h7 : ∑ y, (if Sel (i, none) (ℓ y) then 1 else 0) * wt α f x i v y ≤
        #{y | pp y = some i ∧ (F i).Adj v y} := by
      rw [← sum_boole]
      refine sum_le_sum fun y _ => ?_
      by_cases h8 : (F i).Adj v y
      · by_cases h9 : (ℓ y).1 = i
        · simpa [Sel, h9, pp, π, h8] using (W i v y).2
        · simp [Sel, h9, pp, π]
      · have : wt α f x i v y = 0 := by unfold wt; rw [hS.fz i v y h8]; simp
        rw [this, mul_zero]; split_ifs <;> norm_num
    have h8 : (r:ℝ) ≤ #{y | pp y = some i ∧ (F i).Adj v y} := by linarith
    exact_mod_cast h8
  have mem : ∀ v i, pp v = some i → C i v := fun v i h => by obtain rfl := Option.some.inj h; exact l1 v
  have hP : Parts H pp C c F r := hC.parts mem nb
  -- weights
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hu : ∀ x, #{y | H.Reachable x y} = #{y | H.Reachable v₀ y} := by
    intro x
    obtain ⟨σ, hσ, rfl⟩ := trans v₀ x
    have mp : ∀ (τ : Equiv.Perm V), (∀ a b, H.Adj (τ a) (τ b) ↔ H.Adj a b) → ∀ a b, H.Reachable a b → H.Reachable (τ a) (τ b) :=
      fun τ hτ a b h => h.map (⟨τ, fun h => (hτ _ _).2 h⟩ : H →g H)
    refine (card_bij (fun y _ => σ y) (fun y hy => ?_) (fun _ _ _ _ h => σ.injective h) fun y hy => ?_).symm
    · exact mem_filter.2 ⟨mem_univ _, mp σ hσ.2 _ _ (mem_filter.1 hy).2⟩
    · refine ⟨σ.symm y, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
      have := mp σ.symm (fun a b => by rw [← hσ.2]; simp) _ _ (mem_filter.1 hy).2
      simpa using this
  set u := #{y | H.Reachable v₀ y} with hud
  have uk : k ≤ u := by
    rw [← hS.reg v₀]; exact card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2.reachable⟩
  obtain ⟨s, st, s1, st0, sts, sta, std, stc⟩ := stage_weights trans u hu
  have hW := weights_of (G := G) (p := pp) hk hS.reg hu hHG (θ := 1 / k) (B := 0) (by positivity) le_rfl st0 sts sta std stc
    (Or.inl fun v => by simp [pp])
  have sq : s ≤ q + 1 := by
    by_contra h0; push Not at h0
    have h2 : 2 ^ (q + 2) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h0
    have h4 := h2.trans (s1.trans (Nat.mul_le_mul_left 2 hq))
    rw [pow_add] at h4
    have : 0 < 2 ^ q := by positivity
    omega
  have k' : 2 * (s:ℝ) + 1 / k * k ≤ 2 * q + 3 := by
    have : (s:ℝ) ≤ q + 1 := by exact_mod_cast sq
    rw [one_div_mul_cancel kr.ne']; linarith
  have k0' : 0 ≤ 2 * (s:ℝ) + 1 / k * k := by positivity
  have rk : r ≤ k := by
    obtain ⟨i⟩ : Nonempty ι := ⟨π v₀⟩
    obtain ⟨v, hv⟩ := hC.ne i
    refine (nb i v hv).trans ?_
    rw [← hS.reg v]
    exact card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, hC.le i v y (mem_filter.1 hy).2.2⟩
  have rr : (r:ℝ) ≤ k := by exact_mod_cast rk
  have r0 : (0:ℝ) < r := by exact_mod_cast hr0
  have h0r : (0:ℝ) < h := by exact_mod_cast hh0
  have lr : (0:ℝ) ≤ l := Nat.cast_nonneg _
  let K : ι × Option V → ℕ := fun j => if j.2 = none then ⌈65536 * l * β * (2 * s + 1 / k * k) * n + l⌉₊ else K0
  obtain ⟨S, hj⟩ := exists_joinsB hG hP hW hR hhr hh hr0 (fun v => by simp [pp]) (1 / k * r * h / 2) β (by positivity) le_rfl
    (by
      have h2 : (h:ℝ) ≤ u := by
        have : h ≤ u := by omega
        exact_mod_cast this
      have h4 : 1 / (k:ℝ) * r ≤ 1 := by rw [one_div_mul_eq_div, div_le_one kr]; exact rr
      have := mul_le_mul h4 h2 h0r.le zero_le_one
      linarith) (R * ε' + ε1) b1 (fun Y => by
      rw [bad_eq (fun v => by simp [pp]) mem]
      have e : ∀ ε, (#{x | (x, ε) ∈ XY pp c Y} : ℝ) = ∑ v, if nod c (π v) (v, ε) ∈ Y then 1 else 0 := by
        intro ε
        rw [sum_boole]; congr 2
        exact filter_congr fun v _ => mem_XY (p := pp) (b := (v, ε)) (i := π v) rfl
      rw [e, e, ← sum_sub_distrib]
      exact l6 Y) k0' l hl hβ b2 (le_trans (mul_le_mul_of_nonneg_left k' (by positivity)) b3) hι b4 K (by
      calc _ ≤ ∑ j : ι × Option V, Real.exp (-(l:ℝ)) := by
            refine sum_le_sum fun j _ => Real.exp_le_exp.2 ?_
            obtain ⟨i, o⟩ := j
            rcases o with _ | v
            · have h2 : (#{v | Nb pp F (i, none) v} : ℝ) ≤ n := by exact_mod_cast card_le_univ _
              have h4 := Nat.le_ceil (65536 * l * β * (2 * s + 1 / k * k) * n + l)
              have h5 : 65536 * l * β * (2 * s + 1 / k * k) * (#{v | Nb pp F (i, none) v} : ℝ) ≤
                65536 * l * β * (2 * s + 1 / k * k) * n := mul_le_mul_of_nonneg_left h2 (by positivity)
              simp only [K, if_true]
              linarith
            · have h2 : #{y | Nb pp F (i, some v) y} ≤ k := by
                rw [← hS.reg v]
                exact card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, hC.le i v y ((mem_filter.1 hy).2.2 v rfl)⟩
              have h2 : (#{y | Nb pp F (i, some v) y} : ℝ) ≤ k := by exact_mod_cast h2
              have h5 : 65536 * l * β * (2 * s + 1 / k * k) * (#{y | Nb pp F (i, some v) y} : ℝ) ≤
                65536 * l * β * (2 * q + 3) * k := mul_le_mul (mul_le_mul_of_nonneg_left k' (by positivity)) h2
                  (Nat.cast_nonneg _) (by positivity)
              simp only [K, reduceCtorEq, if_false]
              linarith
        _ = Fintype.card ι * (n + 1) * Real.exp (-(l:ℝ)) := by
            rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_option]; push_cast; ring
        _ ≤ _ := b5)
  have onto : ∀ i, ∃ v, π v = i := by
    intro i
    obtain ⟨v, hv⟩ := hC.ne i
    obtain ⟨y, hy⟩ := card_pos.1 (hr0.trans_le (nb i v hv))
    exact ⟨y, Option.some.inj (mem_filter.1 hy).2.1⟩
  refine glue (π := π) hHG (fun i u v h => hC.le i u v h) (fun _ => rfl) hj h3 ?_ ?_
  · obtain ⟨j, hj⟩ : ∃ j, j ≠ π v₀ := by
      by_contra h0; push Not at h0
      have h2 := hS.one v₀
      rw [sum_eq_single (π v₀) (fun j _ hj => absurd (h0 j) hj) (by simp)] at h2
      have := hS.xhi (π v₀) v₀; linarith
    obtain ⟨v, hv⟩ := onto j
    exact ⟨v, v₀, by rw [hv]; exact hj⟩
  · intro i κ' _ _ s e hs he hse ps pe hK col
    obtain ⟨Γ, g1, g2, g3, g4⟩ := parts i
    exact part_cover hS hx0 hf0 hα h1 hρ hδ (by linarith) l1 i g1 g2 g3 g4 q1 q2 q3 q4 q5 q6 q7 q8 κ' s e hs he hse ps pe
      (by simpa only [K, reduceCtorEq, if_false] using hK) col

end VT
