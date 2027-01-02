import VT.Template
import UniformPaths.Random

/-!
# Random copies of the template

`tp H P M`: the edges of `H` between `P` and `M`. For a symmetry `σ`, the pairs `x y` with
`(tp H P M).Adj (σ x) (σ y)` form a copy. About `n A / (#P + #M)` random copies contain every edge of `H`
between `A` and `96 A` times.
-/

open Finset Classical

namespace VT

open UniformPaths

variable {V : Type} [Fintype V] {G H : SimpleGraph V} {P M : Finset V}

def tp (H : SimpleGraph V) (P M : Finset V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ((x ∈ P ∧ y ∈ M) ∨ (x ∈ M ∧ y ∈ P))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun k => Or.inr ⟨k.2, k.1⟩) fun k => Or.inl ⟨k.2, k.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma tp_adj {x y : V} : (tp H P M).Adj x y ↔ H.Adj x y ∧ ((x ∈ P ∧ y ∈ M) ∨ (x ∈ M ∧ y ∈ P)) := Iff.rfl

lemma tp_count (O : SimpleGraph V) (hO : O ≤ H) (hPM : Disjoint P M) :
    #{e : V × V | O.Adj e.1 e.2 ∧ (tp H P M).Adj e.1 e.2} = 2 * eb O P M := by
  have e1 : ({e : V × V | O.Adj e.1 e.2 ∧ (tp H P M).Adj e.1 e.2} : Finset (V × V)) =
      ({e ∈ P ×ˢ M | O.Adj e.1 e.2} : Finset (V × V)) ∪ ({e ∈ P ×ˢ M | O.Adj e.1 e.2} : Finset (V × V)).image Prod.swap := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, mem_product, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq, tp_adj]
    constructor
    · rintro ⟨h1, h2, h3 | h3⟩
      · exact Or.inl ⟨h3, h1⟩
      · exact Or.inr ⟨y, x, ⟨⟨h3.2, h3.1⟩, h1.symm⟩, rfl, rfl⟩
    · rintro (⟨h1, h2⟩ | ⟨a, b, ⟨h1, h2⟩, rfl, rfl⟩)
      · exact ⟨h2, hO h2, Or.inl h1⟩
      · exact ⟨h2.symm, hO h2.symm, Or.inr ⟨h1.2, h1.1⟩⟩
  rw [e1, card_union_of_disjoint, card_image_of_injective _ Prod.swap_injective, eb, two_mul]
  rw [Finset.disjoint_left]
  rintro ⟨x, y⟩ h1 h2
  obtain ⟨⟨a, b⟩, h3, h4⟩ := mem_image.1 h2
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  simp only [mem_filter, mem_product] at h1 h3
  exact Finset.disjoint_left.1 hPM h1.1.1 h3.1.2

/-- The symmetries as a finite set. -/
noncomputable def SS (G : SimpleGraph V) : Finset (Equiv.Perm V) := {σ | σ ∈ Sym' G G}

lemma mem_SS {σ : Equiv.Perm V} : σ ∈ SS G ↔ σ ∈ Sym' G G := by simp [SS]

lemma SS_mul {σ τ : Equiv.Perm V} (h : σ ∈ SS G) (h' : τ ∈ SS G) : σ * τ ∈ SS G := by
  rw [mem_SS] at *
  exact ⟨fun x y => (h.1 _ _).trans (h'.1 x y), fun x y => (h.1 _ _).trans (h'.1 x y)⟩

lemma SS_inv {σ : Equiv.Perm V} (h : σ ∈ SS G) : σ⁻¹ ∈ SS G := by
  rw [mem_SS] at *
  have : ∀ x y, G.Adj (σ⁻¹ x) (σ⁻¹ y) ↔ G.Adj x y := fun x y => by rw [← h.1]; simp
  exact ⟨this, this⟩

lemma SS_one : (1 : Equiv.Perm V) ∈ SS G := by rw [mem_SS]; exact ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

lemma deg_const (trans : ∀ x y, ∃ σ ∈ Sym' G G, σ x = y) {O : SimpleGraph V} (hO : Inv (Sym' G G) O) (x y : V) :
    #{z | O.Adj x z} = #{z | O.Adj y z} := by
  obtain ⟨σ, hσ, rfl⟩ := trans x y
  refine card_bij (fun y _ => σ y) (fun y hy => ?_) (fun _ _ _ _ h => σ.injective h) ?_
  · exact mem_filter.2 ⟨mem_univ _, (hO σ hσ _ _).2 (mem_filter.1 hy).2⟩
  · intro y hy
    refine ⟨σ.symm y, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
    rw [← hO σ hσ]; simpa using (mem_filter.1 hy).2

/-- **The share of the copies that contain an edge.** -/
theorem share {d k : ℕ} {L : ℝ} (hT : Template G H P M d k L) (trans : ∀ x y, ∃ σ ∈ Sym' G G, σ x = y)
    {x y : V} (hxy : H.Adj x y) :
    ((#P + #M : ℝ)) * #(SS G) ≤ 8 * Fintype.card V * #{σ ∈ SS G | (tp H P M).Adj (σ x) (σ y)} ∧
    (Fintype.card V : ℝ) * #{σ ∈ SS G | (tp H P M).Adj (σ x) (σ y)} ≤ (#P + #M) * #(SS G) := by
  obtain ⟨O, aO⟩ : ∃ O : SimpleGraph V, ∀ a b, O.Adj a b ↔
      ∃ σ ∈ SS G, (σ x = a ∧ σ y = b) ∨ (σ x = b ∧ σ y = a) := ⟨
    { Adj := fun a b => ∃ σ ∈ SS G, (σ x = a ∧ σ y = b) ∨ (σ x = b ∧ σ y = a)
      symm := ⟨fun _ _ ⟨σ, h1, h2⟩ => ⟨σ, h1, h2.symm⟩⟩
      loopless := ⟨fun a ⟨σ, _, h2⟩ => hxy.ne (σ.injective (h2.elim (fun k => k.1.trans k.2.symm)
        fun k => k.1.trans k.2.symm))⟩ }, fun _ _ => Iff.rfl⟩
  have oH : O ≤ H := by
    intro a b hab
    obtain ⟨σ, h1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (aO _ _).1 hab
    · exact (hT.inv σ (mem_SS.1 h1) _ _).2 hxy
    · exact ((hT.inv σ (mem_SS.1 h1) _ _).2 hxy).symm
  have oI : Inv (Sym' G G) O := by
    intro τ hτ a b
    have hτ := mem_SS.2 hτ
    rw [aO, aO]
    constructor
    · rintro ⟨σ, h1, h2⟩
      refine ⟨τ⁻¹ * σ, SS_mul (SS_inv hτ) h1, ?_⟩
      simpa only [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] using h2
    · rintro ⟨σ, h1, h2⟩
      refine ⟨τ * σ, SS_mul hτ h1, ?_⟩
      simpa [Equiv.Perm.mul_apply] using h2
  set v := #{z | O.Adj x z} with hv
  have oR : ∀ a, #{z | O.Adj a z} = v := fun a => deg_const trans oI a x
  have hxyO : O.Adj x y := (aO _ _).2 ⟨1, SS_one, Or.inl ⟨rfl, rfl⟩⟩
  have v0 : 0 < v := card_pos.2 ⟨y, by simpa using hxyO⟩
  set q := #{σ ∈ SS G | (tp H P M).Adj (σ x) (σ y)} with hq
  have cnt : Fintype.card V * v * q = #(SS G) * (2 * eb O P M) := by
    have D : #{e : V × V | O.Adj e.1 e.2} = Fintype.card V * v := by
      rw [card_filter, Fintype.sum_prod_type]
      simp only [← card_filter, oR]; simp
    have t1 : ∑ e : V × V with O.Adj e.1 e.2, #{σ ∈ SS G | (tp H P M).Adj (σ e.1) (σ e.2)} =
        Fintype.card V * v * q := by
      rw [← D, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl ?_
      rintro ⟨a, b⟩ he
      obtain ⟨τ, hτ, h⟩ := (aO _ _).1 (mem_filter.1 he).2
      refine card_bij (fun σ _ => σ * τ) (fun σ hσ => ?_) (fun _ _ _ _ h => mul_right_cancel h) fun σ hσ => ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
        refine mem_filter.2 ⟨SS_mul h1 hτ, ?_⟩
        simp only [Equiv.Perm.mul_apply]
        rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp only [h3, h4] <;> first | exact h2 | exact h2.symm
      · obtain ⟨h1, h2⟩ := mem_filter.1 hσ
        refine ⟨σ * τ⁻¹, mem_filter.2 ⟨SS_mul h1 (SS_inv hτ), ?_⟩, by simp⟩
        simp only [Equiv.Perm.mul_apply]
        rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> dsimp only at h3 h4 ⊢ <;> rw [← h3, ← h4] 
        · simpa using h2
        · simpa using h2.symm
    have t2 : ∑ e : V × V with O.Adj e.1 e.2, #{σ ∈ SS G | (tp H P M).Adj (σ e.1) (σ e.2)} =
        #(SS G) * (2 * eb O P M) := by
      simp only [card_filter]
      rw [sum_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun σ hσ => ?_
      rw [← tp_count O oH hT.disj, ← card_filter, filter_filter]
      refine card_bij (fun e _ => (σ e.1, σ e.2)) (fun e he => ?_) (fun e _ e' _ h => ?_) fun e he => ?_
      · obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
        exact mem_filter.2 ⟨mem_univ _, (oI σ (mem_SS.1 hσ) _ _).2 h1, h2⟩
      · exact Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h))
      · obtain ⟨h1, h2⟩ := (mem_filter.1 he).2
        refine ⟨(σ⁻¹ e.1, σ⁻¹ e.2), mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, by simp⟩
        · rw [← oI σ (mem_SS.1 hσ)]; simpa using h1
        · simpa using h2
    rw [← t1, t2]
  have cnt' : (Fintype.card V : ℝ) * v * q = #(SS G) * (2 * eb O P M) := by exact_mod_cast cnt
  have v0' : (0:ℝ) < v := by exact_mod_cast v0
  have s0 : (0:ℝ) ≤ #(SS G) := Nat.cast_nonneg _
  constructor
  · have h1 := hT.dens O v oH oI oR
    refine le_of_mul_le_mul_left ?_ v0'
    have := mul_le_mul_of_nonneg_left h1 s0
    nlinarith
  · have h1 : (eb O P M : ℝ) ≤ v * #P := by
      rw [eb_sum, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun a _ => ?_
      rw [sum_boole, ← oR a]; gcongr; exact subset_univ _
    have h2 : (eb O P M : ℝ) ≤ v * #M := by
      rw [eb_sum, sum_comm, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun a _ => ?_
      rw [sum_boole, ← oR a]; gcongr
      intro b hb; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb).2.symm⟩
    refine le_of_mul_le_mul_left ?_ v0'
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) s0
    nlinarith

/-- **Random copies.** -/
theorem pick [Nonempty V] {d k : ℕ} {L : ℝ} (hT : Template G H P M d k L)
    (trans : ∀ x y, ∃ σ ∈ Sym' G G, σ x = y) {A : ℝ} (hA : 1 ≤ A)
    (hn : 2 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-A) < 1) (hm : 64 * A ≤ #P + #M) :
    ∃ (N : ℕ) (g : Fin N → Equiv.Perm V), N ≤ Fintype.card V ∧ (∀ i, g i ∈ Sym' G G) ∧
      ∀ x y, H.Adj x y → A ≤ #{i | (tp H P M).Adj (g i x) (g i y)} ∧
        (#{i | (tp H P M).Adj (g i x) (g i y)} : ℝ) ≤ 96 * A := by
  set n := Fintype.card V with hnV
  set m : ℝ := #P + #M with hmd
  have m0 : 0 < m := by linarith
  have mn : m ≤ n := by
    have := card_le_univ (P ∪ M)
    rw [card_union_of_disjoint hT.disj] at this
    rw [hmd]; exact_mod_cast this
  have n0 : (0:ℝ) < n := by linarith
  have s0 : (0:ℝ) < #(SS G) := by exact_mod_cast card_pos.2 ⟨1, SS_one⟩
  let N := ⌈32 * A * n / m⌉₊
  have N1 : 32 * A * n / m ≤ N := Nat.le_ceil _
  have N2 : (N:ℝ) < 32 * A * n / m + 1 := Nat.ceil_lt_add_one (by positivity)
  have N1' : 32 * A * n ≤ N * m := (div_le_iff₀ m0).1 N1
  have N2' : N * m ≤ 40 * A * n := by
    have : N * m ≤ (32 * A * n / m + 1) * m := by gcongr
    rw [add_mul, div_mul_cancel₀ _ m0.ne', one_mul] at this
    nlinarith
  let α := {σ // σ ∈ SS G}
  let μ : Fin N → α → ℝ := fun _ _ => 1 / #(SS G)
  have μ0 : ∀ i a, 0 ≤ μ i a := fun _ _ => by positivity
  have cα : (Fintype.card α : ℝ) = #(SS G) := by simp [α]
  have μ1 : ∀ i, ∑ a, μ i a = 1 := fun i => by
    simp only [μ]; rw [sum_const, card_univ, nsmul_eq_mul, cα]; field_simp
  let hit : V → V → α → Prop := fun x y σ => (tp H P M).Adj (σ.1 x) (σ.1 y)
  let c : V → V → (Fin N → α) → ℝ := fun x y ω => #{i | hit x y (ω i)}
  -- one pair, one parameter
  have one : ∀ x y, H.Adj x y → ∀ l : ℝ, ∃ q : ℝ, 32 * A * n ≤ 8 * n * (N * q) ∧ N * q * n ≤ 40 * A * n ∧
      Ex μ (fun ω => Real.exp (l * c x y ω)) ≤ Real.exp (N * q * (Real.exp l - 1)) := by
    intro x y hxy l
    obtain ⟨h1, h2⟩ := share hT trans hxy
    set q' : ℝ := (#{σ ∈ SS G | (tp H P M).Adj (σ x) (σ y)} : ℝ) with hq'
    have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
    refine ⟨q' / #(SS G), ?_, ?_, ?_⟩
    · have : m ≤ 8 * n * (q' / #(SS G)) := by rw [← mul_div_assoc, le_div_iff₀ s0]; exact h1
      nlinarith
    · have : n * (q' / #(SS G)) ≤ m := by rw [← mul_div_assoc, div_le_iff₀ s0]; exact h2
      nlinarith
    · have e1 : (fun ω => Real.exp (l * c x y ω)) =
          fun ω => ∏ i, if hit x y (ω i) then Real.exp l else 1 := by
        funext ω
        rw [prod_ite]; simp only [prod_const, prod_const_one, mul_one, c]
        rw [← Real.exp_nat_mul, mul_comm, one_pow, mul_one]
      rw [e1, Ex_prod μ fun _ σ => if hit x y σ then Real.exp l else 1]
      have e2 : ∀ i : Fin N, ∑ a, μ i a * (if hit x y a then Real.exp l else 1) =
          1 + q' / #(SS G) * (Real.exp l - 1) := by
        intro i
        have e3 : ∀ a : α, (if hit x y a then Real.exp l else 1) = 1 + if hit x y a then Real.exp l - 1 else 0 := by
          intro a; split_ifs <;> ring
        simp only [e3, mul_add, sum_add_distrib, mul_one, μ1]
        congr 1
        simp only [μ]
        rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
        have : (#{a : α | hit x y a} : ℝ) = q' := by
          rw [hq']; norm_cast
          refine card_bij (fun a _ => a.1) (fun a ha => mem_filter.2 ⟨a.2, (mem_filter.1 ha).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) fun σ hσ =>
            ⟨⟨σ, (mem_filter.1 hσ).1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hσ).2⟩, rfl⟩
        rw [this]; ring
      simp only [e2, prod_const, card_univ, Fintype.card_fin]
      have q1 : q' / #(SS G) ≤ 1 := by
        rw [div_le_one s0, hq']; exact_mod_cast card_filter_le _ _
      have q0 : 0 ≤ q' / #(SS G) := by positivity
      have p0 : 0 ≤ 1 + q' / #(SS G) * (Real.exp l - 1) := by nlinarith [Real.exp_pos l]
      calc _ ≤ Real.exp (q' / #(SS G) * (Real.exp l - 1)) ^ N :=
            pow_le_pow_left₀ p0 (by linarith [Real.add_one_le_exp (q' / #(SS G) * (Real.exp l - 1))]) _
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have e3 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (1:ℝ)
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have e4 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  let f : (Fin N → α) → ℝ := fun ω => ∑ e : V × V, if H.Adj e.1 e.2 then
    Real.exp A * Real.exp (-1 * c e.1 e.2 ω) + Real.exp (-(96 * A)) * Real.exp (1 * c e.1 e.2 ω) else 0
  have Ef : Ex μ f < 1 := by
    refine lt_of_le_of_lt ?_ hn
    simp only [f]
    rw [Ex_sum]
    calc _ ≤ ∑ e : V × V, 2 * Real.exp (-A) := by
          refine sum_le_sum fun e _ => ?_
          by_cases he : H.Adj e.1 e.2
          · simp only [he, if_true]
            rw [Ex_add, Ex_mul, Ex_mul]
            obtain ⟨q, h1, h2, h3⟩ := one _ _ he (-1)
            obtain ⟨q', h1', h2', h3'⟩ := one _ _ he 1
            have g1 : 4 * A ≤ N * q := by
              refine le_of_mul_le_mul_left ?_ n0; linarith
            have g2 : N * q' ≤ 40 * A := le_of_mul_le_mul_right h2' n0
            have g3 : 4 * A ≤ N * q' := by
              refine le_of_mul_le_mul_left ?_ n0; linarith
            have k1 : Real.exp A * Ex μ (fun ω => Real.exp (-1 * c e.1 e.2 ω)) ≤ Real.exp (-A) := by
              refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_
              rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
              nlinarith
            have k2 : Real.exp (-(96 * A)) * Ex μ (fun ω => Real.exp (1 * c e.1 e.2 ω)) ≤ Real.exp (-A) := by
              refine (mul_le_mul_of_nonneg_left h3' (Real.exp_pos _).le).trans ?_
              rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
              nlinarith
            linarith
          · simp only [he, if_false]; rw [Ex_const μ1]; positivity
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
  obtain ⟨ω, hω⟩ := Ex_exists μ0 μ1 Ef
  refine ⟨N, fun i => (ω i).1, ?_, fun i => mem_SS.1 (ω i).2, fun x y hxy => ?_⟩
  · have h1 : 32 * A * n / m ≤ n / 2 := by rw [div_le_iff₀ m0]; nlinarith
    have : (N:ℝ) ≤ n := by linarith
    exact_mod_cast this
  · have h1 : Real.exp A * Real.exp (-1 * c x y ω) + Real.exp (-(96 * A)) * Real.exp (1 * c x y ω) < 1 := by
      refine lt_of_le_of_lt ?_ hω
      have := single_le_sum (f := fun e : V × V => if H.Adj e.1 e.2 then
        Real.exp A * Real.exp (-1 * c e.1 e.2 ω) + Real.exp (-(96 * A)) * Real.exp (1 * c e.1 e.2 ω) else 0)
        (fun e _ => by split_ifs <;> positivity) (mem_univ (x, y))
      simpa only [hxy, if_true] using this
    have h2 : Real.exp A * Real.exp (-1 * c x y ω) < 1 := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) h1
    have h3 : Real.exp (-(96 * A)) * Real.exp (1 * c x y ω) < 1 := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) h1
    rw [← Real.exp_add, Real.exp_lt_one_iff] at h2 h3
    change A ≤ c x y ω ∧ c x y ω ≤ 96 * A
    constructor <;> linarith

end VT
