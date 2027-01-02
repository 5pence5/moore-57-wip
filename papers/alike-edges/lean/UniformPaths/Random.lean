import Mathlib

/-!
# A random choice of arcs and roles

Arcs are chosen independently, twice, and every vertex gets one of four roles. With positive
probability no vertex and no piece has many chosen arcs, and every cut is left by many chosen arcs
whose ends have the right roles. All averages are finite sums.
-/

open Finset Classical

namespace UniformPaths

section ex

variable {I α : Type*} [Fintype I] [DecidableEq I] [Fintype α]

/-- The average of `f` when the coordinates are independent and `i` has distribution `m i`. -/
noncomputable def Ex (m : I → α → ℝ) (f : (I → α) → ℝ) : ℝ := ∑ ω : I → α, (∏ i, m i (ω i)) * f ω

lemma Ex_prod (m g : I → α → ℝ) :
    Ex m (fun ω => ∏ i, g i (ω i)) = ∏ i, ∑ a, m i a * g i a := by
  unfold Ex
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun ω _ => prod_mul_distrib.symm

variable {m : I → α → ℝ}

lemma Ex_const (hm : ∀ i, ∑ a, m i a = 1) (c : ℝ) : Ex m (fun _ => c) = c := by
  have h := Ex_prod m (fun _ _ => (1 : ℝ))
  simp only [prod_const_one, mul_one, hm] at h
  unfold Ex at h ⊢
  rw [← sum_mul]; simp only [mul_one] at h; rw [h, one_mul]

lemma Ex_mono (h0 : ∀ i a, 0 ≤ m i a) {f g : (I → α) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    Ex m f ≤ Ex m g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (prod_nonneg fun i _ => h0 i _)

lemma Ex_add (f g : (I → α) → ℝ) : Ex m (fun ω => f ω + g ω) = Ex m f + Ex m g := by
  simp [Ex, mul_add, sum_add_distrib]

lemma Ex_sum {κ : Type*} (s : Finset κ) (f : κ → (I → α) → ℝ) :
    Ex m (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, Ex m (f k) := by
  simp only [Ex, mul_sum]; exact sum_comm

lemma Ex_mul (c : ℝ) (f : (I → α) → ℝ) : Ex m (fun ω => c * f ω) = c * Ex m f := by
  simp only [Ex, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma Ex_nonneg (h0 : ∀ i a, 0 ≤ m i a) {f : (I → α) → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ Ex m f :=
  sum_nonneg fun ω _ => mul_nonneg (prod_nonneg fun i _ => h0 i _) (h ω)

lemma Ex_exists (h0 : ∀ i a, 0 ≤ m i a) (hm : ∀ i, ∑ a, m i a = 1) {f : (I → α) → ℝ} {c : ℝ}
    (h : Ex m f < c) : ∃ ω, f ω < c := by
  by_contra hcon
  push Not at hcon
  have := Ex_mono h0 hcon
  rw [Ex_const hm] at this; linarith

/-- Average over the coordinates outside `S` first. -/
lemma Ex_split (S : I → Prop) (f : (I → α) → ℝ) :
    Ex m f = Ex (fun i : {i // S i} => m i) fun ω₁ => Ex (fun i : {i // ¬ S i} => m i) fun ω₂ =>
      f ((Equiv.piEquivPiSubtypeProd S (fun _ => α)).symm (ω₁, ω₂)) := by
  unfold Ex
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd S (fun _ => α)).symm _ _ ?_).symm
  rintro ⟨ω₁, ω₂⟩
  rw [← mul_assoc]
  congr 1
  rw [← Fintype.prod_subtype_mul_prod_subtype S]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    simp [Equiv.piEquivPiSubtypeProd, i.2]
  · refine prod_congr rfl fun i _ => ?_
    simp [Equiv.piEquivPiSubtypeProd, i.2]

end ex

lemma exp_le_half {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : Real.exp (-u) ≤ 1 - u / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg h0
  have hp : 0 < 1 + u + u ^ 2 / 2 := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ hp h).trans ?_
  rw [inv_le_iff_one_le_mul₀ hp]
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]

section coin

variable {A : Type*} [Fintype A] (b : A → ℝ)

/-- A coin for each arc. -/
noncomputable def coin : A → Bool → ℝ := fun a i => if i then b a else 1 - b a

variable {b}

omit [Fintype A] in
lemma coin_sum (a : A) : ∑ i, coin b a i = 1 := by simp [coin]

omit [Fintype A] in
lemma coin_nonneg (h0 : ∀ a, 0 ≤ b a) (h1 : ∀ a, b a ≤ 1) (a : A) (i : Bool) : 0 ≤ coin b a i := by
  unfold coin; split_ifs <;> linarith [h0 a, h1 a]

/-- The number of chosen members of `C`. -/
noncomputable def cnt (C : Finset A) (ω : A → Bool) : ℕ := #{a ∈ C | ω a = true}

lemma exp_cnt (C : Finset A) (l : ℝ) (ω : A → Bool) :
    Real.exp (l * cnt C ω) = ∏ a, if a ∈ C ∧ ω a = true then Real.exp l else 1 := by
  rw [prod_ite, prod_const_one, mul_one, prod_const, ← Real.exp_natCast_mul, mul_comm]
  congr 3
  unfold cnt; congr 1; ext a; simp

lemma coin_exp (C : Finset A) (l : ℝ) :
    Ex (coin b) (fun ω => Real.exp (l * cnt C ω)) =
      ∏ a, if a ∈ C then 1 + b a * (Real.exp l - 1) else 1 := by
  simp only [exp_cnt]
  have := Ex_prod (coin b) (fun a i => if a ∈ C ∧ i = true then Real.exp l else 1)
  rw [this]
  refine prod_congr rfl fun a _ => ?_
  by_cases h : a ∈ C <;> simp [h, coin]; ring

lemma upper (h0 : ∀ a, 0 ≤ b a) (C : Finset A) :
    Ex (coin b) (fun ω => Real.exp (cnt C ω)) ≤ Real.exp (2 * ∑ a ∈ C, b a) := by
  have h := coin_exp (b := b) C 1
  simp only [one_mul] at h
  rw [h, prod_ite_mem, univ_inter, mul_sum, Real.exp_sum]
  have he : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have he' : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine Finset.prod_le_prod₀ (fun a _ => by have := mul_nonneg (h0 a) he'; linarith) fun a _ => ?_
  have := Real.add_one_le_exp (2 * b a)
  nlinarith [h0 a]

lemma lower (h0 : ∀ a, 0 ≤ b a) (h1 : ∀ a, b a ≤ 1) (C : Finset A) {l : ℝ} (hl : 0 ≤ l)
    (hl1 : l ≤ 1) :
    Ex (coin b) (fun ω => Real.exp (-(l * cnt C ω))) ≤ Real.exp (-∑ a ∈ C, l / 2 * b a) := by
  have h := coin_exp (b := b) C (-l)
  simp only [neg_mul] at h
  rw [h, prod_ite_mem, univ_inter, ← sum_neg_distrib, Real.exp_sum]
  have he := exp_le_half hl hl1
  have he' := Real.exp_pos (-l)
  refine Finset.prod_le_prod₀ (fun a _ => by nlinarith [h0 a, h1 a]) fun a _ => ?_
  have := Real.add_one_le_exp (-(l / 2 * b a))
  nlinarith [h0 a]

end coin

section role

variable {V A : Type*} [Fintype V] [Fintype A]

/-- Four roles, equally likely. -/
noncomputable def die : V → Fin 4 → ℝ := fun _ _ => 1 / 4

omit [Fintype V] in
lemma die_sum (v : V) : ∑ i, die v i = 1 := by simp [die]

omit [Fintype V] in
lemma die_nonneg (v : V) (i : Fin 4) : 0 ≤ die v i := by unfold die; norm_num

/-- A vertex with weight `u v` counts when it has role `i`. -/
lemma one_role [DecidableEq V] {u : V → ℝ} (h0 : ∀ v, 0 ≤ u v) (h1 : ∀ v, u v ≤ 1) (i : Fin 4) :
    Ex (die (V := V)) (fun r => Real.exp (-∑ v, if r v = i then u v else 0)) ≤
      Real.exp (-∑ v, u v / 8) := by
  simp only [← sum_neg_distrib, Real.exp_sum]
  have := Ex_prod (die (V := V)) (fun v j => Real.exp (-if j = i then u v else 0))
  rw [this]
  refine Finset.prod_le_prod₀ (fun v _ => sum_nonneg fun j _ =>
    mul_nonneg (die_nonneg _ _) (Real.exp_pos _).le) fun v _ => ?_
  have e : ∑ j, die v j * Real.exp (-if j = i then u v else 0) = 3 / 4 + Real.exp (-u v) / 4 := by
    unfold die
    fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
  rw [e]
  have k1 := exp_le_half (h0 v) (h1 v)
  have k2 := Real.add_one_le_exp (-(u v / 8))
  linarith

/-- Some division into two sets has a quarter of the weight going from the first to the second. -/
lemma divide (x y : A → V) (hxy : ∀ a, x a ≠ y a) (c : A → ℝ) :
    ∃ S : V → Prop, ∑ a, c a ≤ 4 * ∑ a, if S (x a) ∧ ¬ S (y a) then c a else 0 := by
  by_contra hcon
  push Not at hcon
  let m : V → Bool → ℝ := fun _ _ => 1 / 2
  have hm0 : ∀ v i, 0 ≤ m v i := fun _ _ => by simp only [m]; norm_num
  have hm1 : ∀ v, ∑ i, m v i = 1 := fun _ => by simp [m]
  have one : ∀ a, Ex m (fun ω => if ω (x a) = true ∧ ¬ ω (y a) = true then (1 : ℝ) else 0) = 1 / 4 := by
    intro a
    have h := Ex_prod m (fun v i => if v = x a then (if i then 1 else 0) else
      if v = y a then (if i then 0 else 1) else 1)
    have e1 : ∀ ω : V → Bool, (∏ v, if v = x a then (if ω v then (1 : ℝ) else 0) else
        if v = y a then (if ω v then 0 else 1) else 1) =
        if ω (x a) = true ∧ ¬ ω (y a) = true then 1 else 0 := by
      intro ω
      rw [← mul_prod_erase univ _ (mem_univ (x a)),
        ← mul_prod_erase (univ.erase (x a)) _ (mem_erase.2 ⟨(hxy a).symm, mem_univ (y a)⟩),
        prod_eq_one]
      · have := (hxy a).symm
        by_cases h1 : ω (x a) <;> by_cases h2 : ω (y a) <;> simp [h1, h2, this]
      · intro v hv
        simp only [mem_erase, mem_univ, and_true] at hv
        simp [hv.1, hv.2]
    simp only [e1] at h
    rw [h, ← mul_prod_erase univ _ (mem_univ (x a)),
        ← mul_prod_erase (univ.erase (x a)) _ (mem_erase.2 ⟨(hxy a).symm, mem_univ (y a)⟩),
        prod_eq_one]
    · have := (hxy a).symm
      simp [m, this]; norm_num
    · intro v hv
      simp only [mem_erase, mem_univ, and_true] at hv
      simp [hv.1, hv.2, m]
  have h1 : Ex m (fun ω => 4 * ∑ a, if ω (x a) = true ∧ ¬ ω (y a) = true then c a else 0) =
      ∑ a, c a := by
    rw [Ex_mul, Ex_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have : (fun ω : V → Bool => if ω (x a) = true ∧ ¬ ω (y a) = true then c a else 0) =
        fun ω => c a * if ω (x a) = true ∧ ¬ ω (y a) = true then 1 else 0 := by
      ext ω; split_ifs <;> simp
    rw [this, Ex_mul, one]; ring
  obtain ⟨ω, hω⟩ : ∃ ω : V → Bool, ∑ a, c a ≤
      4 * ∑ a, if ω (x a) = true ∧ ¬ ω (y a) = true then c a else 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨ω₀⟩ : Nonempty (V → Bool) := ⟨fun _ => true⟩
    have hlt : Ex m (fun ω => 4 * ∑ a, if ω (x a) = true ∧ ¬ ω (y a) = true then c a else 0) <
        Ex m fun _ => ∑ a, c a := by
      unfold Ex
      refine sum_lt_sum_of_nonempty univ_nonempty fun ω _ => ?_
      exact mul_lt_mul_of_pos_left (hc ω) (prod_pos fun v _ => by simp only [m]; norm_num)
    rw [h1, Ex_const hm1] at hlt
    exact lt_irrefl _ hlt
  refine absurd hω (not_le.2 ?_)
  convert hcon fun v => ω v = true

omit [Fintype A] in
lemma glue (S : V → Prop) : ∃ g : ({v // S v} → Fin 4) → ({v // ¬ S v} → Fin 4) → V → Fin 4,
    (∀ ω₁ ω₂ v (h : S v), g ω₁ ω₂ v = ω₁ ⟨v, h⟩) ∧ (∀ ω₁ ω₂ v (h : ¬ S v), g ω₁ ω₂ v = ω₂ ⟨v, h⟩) ∧
    ∀ f : (V → Fin 4) → ℝ, Ex die f = Ex die fun ω₁ => Ex die fun ω₂ => f (g ω₁ ω₂) := by
  refine ⟨fun ω₁ ω₂ => (Equiv.piEquivPiSubtypeProd S (fun _ : V => Fin 4)).symm (ω₁, ω₂), ?_, ?_,
    fun f => Ex_split S f⟩
  · intro ω₁ ω₂ v h; simp [Equiv.piEquivPiSubtypeProd, h]
  · intro ω₁ ω₂ v h; simp [Equiv.piEquivPiSubtypeProd, h]

/-- Arcs whose tail has role `i` and whose head has role `j`. -/
lemma two_roles (x y : A → V) (hxy : ∀ a, x a ≠ y a) {c : A → ℝ} (h0 : ∀ a, 0 ≤ c a)
    (hx : ∀ v, ∑ a with x a = v, c a ≤ 1) (hy : ∀ v, ∑ a with y a = v, c a ≤ 1) (i j : Fin 4) :
    Ex (die (V := V)) (fun r => Real.exp (-∑ a, if r (x a) = i ∧ r (y a) = j then c a else 0)) ≤
      Real.exp (-∑ a, c a / 256) := by
  obtain ⟨S, hS⟩ := divide x y hxy c
  obtain ⟨g, e1, e2, e0⟩ := glue S
  rw [e0]
  -- weight that reaches `v`
  let c' : A → ℝ := fun a => if S (x a) ∧ ¬ S (y a) then c a else 0
  have c'0 : ∀ a, 0 ≤ c' a := fun a => by simp only [c']; split_ifs <;> simp [h0]
  have c'le : ∀ a, c' a ≤ c a := fun a => by simp only [c']; split_ifs <;> simp [h0]
  let good : ({v // S v} → Fin 4) → A → Prop := fun ω₁ a => ∃ h : S (x a), ω₁ ⟨x a, h⟩ = i
  let u : ({v // S v} → Fin 4) → {v // ¬ S v} → ℝ := fun ω₁ v =>
    ∑ a with y a = v, if good ω₁ a then c' a else 0
  have u0 : ∀ ω₁ v, 0 ≤ u ω₁ v := fun ω₁ v => sum_nonneg fun a _ => by split_ifs <;> simp [c'0]
  have u1 : ∀ ω₁ v, u ω₁ v ≤ 1 := fun ω₁ v => (sum_le_sum fun a _ => by
    split_ifs
    · exact c'le a
    · exact h0 a).trans (hy v)
  have step1 : ∀ ω₁, Ex die (fun ω₂ =>
      Real.exp (-∑ a, if g ω₁ ω₂ (x a) = i ∧ g ω₁ ω₂ (y a) = j then c a else 0)) ≤
      Real.exp (-∑ v, u ω₁ v / 8) := by
    intro ω₁
    refine le_trans (Ex_mono (fun _ _ => die_nonneg _ _) fun ω₂ => ?_)
      (one_role (V := {v // ¬ S v}) (u0 ω₁) (u1 ω₁) j)
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have : ∑ v, (if ω₂ v = j then u ω₁ v else 0) = ∑ v : {v // ¬ S v}, ∑ a with y a = (v : V),
        if good ω₁ a ∧ ω₂ v = j then c' a else 0 := by
      refine sum_congr rfl fun v _ => ?_
      by_cases h : ω₂ v = j <;> simp [h, u]
    rw [this]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    by_cases hya : S (y a)
    · rw [sum_eq_zero]
      · split_ifs <;> simp [h0]
      · intro v _
        have : y a ≠ v := fun h => v.2 (h ▸ hya)
        simp [this]
    · rw [sum_eq_single (⟨y a, hya⟩ : {v // ¬ S v})]
      · by_cases hg : good ω₁ a ∧ ω₂ ⟨y a, hya⟩ = j
        · obtain ⟨⟨hxa, h1⟩, h2⟩ := hg
          have h3 : g ω₁ ω₂ (x a) = i ∧ g ω₁ ω₂ (y a) = j :=
            ⟨(e1 _ _ _ hxa).trans h1, (e2 _ _ _ hya).trans h2⟩
          rw [ite_eq_left h3, ite_eq_left rfl]
          split_ifs
          · exact c'le a
          · exact h0 a
        · rw [ite_eq_left rfl, ite_eq_right hg]; split_ifs <;> simp [h0]
      · intro v _ hv
        have : y a ≠ v := fun h => hv (Subtype.ext h.symm)
        simp [this]
      · intro h; exact absurd (mem_univ _) h
  refine (Ex_mono (fun _ _ => die_nonneg _ _) step1).trans ?_
  let u' : {v // S v} → ℝ := fun v => ∑ a with x a = (v : V), c' a / 8
  have u'0 : ∀ v, 0 ≤ u' v := fun v => sum_nonneg fun a _ => by have := c'0 a; positivity
  have u'1 : ∀ v, u' v ≤ 1 := fun v => (sum_le_sum fun a _ => by
    have := c'0 a; have := c'le a; linarith).trans (hx v)
  have e3 : ∀ ω₁, ∑ v, u ω₁ v / 8 = ∑ v, if ω₁ v = i then u' v else 0 := by
    intro ω₁
    have k1 : ∑ v, u ω₁ v / 8 = ∑ a, if good ω₁ a then c' a / 8 else 0 := by
      simp only [u, sum_div, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      by_cases hya : S (y a)
      · have hc : c' a = 0 := by simp [c', hya]
        simp [hc]
      · rw [sum_eq_single (⟨y a, hya⟩ : {v // ¬ S v})]
        · simp only [ite_true]; split_ifs <;> simp
        · intro v _ hv
          have : y a ≠ v := fun h => hv (Subtype.ext h.symm)
          simp [this]
        · intro h; exact absurd (mem_univ _) h
    have k2 : ∑ v, (if ω₁ v = i then u' v else 0) = ∑ a, if good ω₁ a then c' a / 8 else 0 := by
      have : ∀ v, (if ω₁ v = i then u' v else 0) = ∑ a, if x a = (v : V) ∧ ω₁ v = i then
          c' a / 8 else 0 := by
        intro v
        by_cases h : ω₁ v = i <;> simp [h, u', sum_filter]
      rw [sum_congr rfl fun v _ => this v, sum_comm]
      refine sum_congr rfl fun a _ => ?_
      by_cases hxa : S (x a)
      · rw [sum_eq_single (⟨x a, hxa⟩ : {v // S v})]
        · simp [good, hxa]
        · intro v _ hv
          have : x a ≠ v := fun h => hv (Subtype.ext h.symm)
          simp [this]
        · intro h; exact absurd (mem_univ _) h
      · have hc : c' a = 0 := by simp [c', hxa]
        simp [hc]
    rw [k1, k2]
  simp only [e3]
  refine (one_role u'0 u'1 i).trans ?_
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have e4 : ∑ v, u' v / 8 = ∑ a, c' a / 64 := by
    simp only [u', sum_div, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    by_cases hxa : S (x a)
    · rw [sum_eq_single (⟨x a, hxa⟩ : {v // S v})]
      · simp; ring
      · intro v _ hv
        have : x a ≠ v := fun h => hv (Subtype.ext h.symm)
        simp [this]
      · intro h; exact absurd (mem_univ _) h
    · have hc : c' a = 0 := by simp [c', hxa]
      simp [hc]
  rw [e4, ← sum_div, ← sum_div]
  have : ∑ a, c a ≤ 4 * ∑ a, c' a := hS
  linarith

/-- Few chosen arcs with the right roles is unlikely. -/
lemma lower_roles (x y : A → V) (hxy : ∀ a, x a ≠ y a) {b : A → ℝ} (h0 : ∀ a, 0 ≤ b a)
    (h1 : ∀ a, b a ≤ 1) (hx : ∀ v, ∑ a with x a = v, b a ≤ 1)
    (hy : ∀ v, ∑ a with y a = v, b a ≤ 1) (i j : Fin 4) (C : Finset A) {l : ℝ} (hl : 0 ≤ l)
    (hl1 : l ≤ 1) :
    Ex (die (V := V)) (fun r => Ex (coin b) fun ω =>
      Real.exp (-(l * cnt {a ∈ C | r (x a) = i ∧ r (y a) = j} ω))) ≤
      Real.exp (-(l / 512 * ∑ a ∈ C, b a)) := by
  refine (Ex_mono (fun _ _ => die_nonneg _ _) fun r => lower h0 h1 _ hl hl1).trans ?_
  let c : A → ℝ := fun a => if a ∈ C then l / 2 * b a else 0
  have c0 : ∀ a, 0 ≤ c a := fun a => by
    simp only [c]; split_ifs
    · have := h0 a; positivity
    · exact le_rfl
  have c1 : ∀ a, c a ≤ b a := fun a => by
    simp only [c]; split_ifs
    · nlinarith [h0 a]
    · exact h0 a
  have h := two_roles x y hxy c0 (fun v => (sum_le_sum fun a _ => c1 a).trans (hx v))
    (fun v => (sum_le_sum fun a _ => c1 a).trans (hy v)) i j
  have e1 : ∀ r : V → Fin 4, ∑ a ∈ C with r (x a) = i ∧ r (y a) = j, l / 2 * b a =
      ∑ a, if r (x a) = i ∧ r (y a) = j then c a else 0 := by
    intro r
    have : ∀ a, (if r (x a) = i ∧ r (y a) = j then c a else 0) =
        if a ∈ C then (if r (x a) = i ∧ r (y a) = j then l / 2 * b a else 0) else 0 := by
      intro a; simp only [c]; split_ifs <;> rfl
    rw [sum_congr rfl fun a _ => this a, sum_ite_mem, univ_inter, sum_filter]
  simp only [e1]
  refine h.trans (le_of_eq ?_)
  congr 2
  have : ∑ a, c a = ∑ a ∈ C, l / 2 * b a := by simp [c]
  rw [← sum_div, this, ← mul_sum]; ring

lemma sum_or_le {b : A → ℝ} (h0 : ∀ a, 0 ≤ b a) (p q : A → Prop) :
    ∑ a with p a ∨ q a, b a ≤ ∑ a with p a, b a + ∑ a with q a, b a := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have := h0 a
  by_cases h1 : p a <;> by_cases h2 : q a <;> simp [h1, h2, this]

lemma small {κ : Type*} [Fintype κ] (f : κ → ℝ) (hf : ∑ k, Real.exp (f k) < 1) (k : κ) :
    f k < 0 := by
  rw [← Real.exp_lt_one_iff]
  exact (single_le_sum (f := fun k => Real.exp (f k)) (fun k _ => (Real.exp_pos (f k)).le)
    (mem_univ k)).trans_lt hf

/-- **The random choice.** `c Y` is the weight of the arcs out of the cut `Y`, and into it. -/
theorem choose_random {P T : Type*} [Fintype P] [Fintype T] (x y : A → V) (hxy : ∀ a, x a ≠ y a)
    (π : V → P) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (σ : ℝ) (hσ0 : 0 ≤ σ) (hx : ∀ v, ∑ a with x a = v, w a ≤ σ)
    (hy : ∀ v, ∑ a with y a = v, w a ≤ σ) (Out In : T → Finset A) (c : T → ℝ)
    (ho : ∀ Y, ∑ a ∈ Out Y, w a = c Y) (hi : ∀ Y, ∑ a ∈ In Y, w a = c Y)
    (l : ℕ) (hl : 1 ≤ l) (β : ℝ) (hβ : 0 ≤ β) (hσ : 2048 * l * β * σ ≤ 1 / 8)
    (ha : Fintype.card V * Real.exp (1 - l) ≤ 1 / 8) (h : ℕ) (hh : ∀ p, #{v | π v = p} ≤ h)
    (K : ℕ) (hK : Fintype.card P * Real.exp (16384 * l * β * σ * h - K) ≤ 1 / 8)
    (hc : ∀ Y, 8 * l ≤ β * c Y / 1024) (hsum : ∑ Y, Real.exp (-(β * c Y / 1024)) ≤ 1 / 4) :
    ∃ (S₁ S₂ : Finset A) (r : V → Fin 4),
      (∀ v, #{a ∈ S₁ | x a = v ∨ y a = v} + #{a ∈ S₂ | x a = v ∨ y a = v} ≤ l) ∧
      (∀ p, #{a ∈ S₁ | π (x a) = p ∨ π (y a) = p} + #{a ∈ S₂ | π (x a) = p ∨ π (y a) = p} ≤ K) ∧
      (∀ Y, 8 * l < #{a ∈ S₁ | a ∈ Out Y ∧ r (x a) = 0 ∧ r (y a) = 1}) ∧
      (∀ Y, l * #{a ∈ S₁ | a ∈ In Y} ≤ #{a ∈ S₂ | a ∈ Out Y ∧ r (x a) = 2 ∧ r (y a) = 3}) := by
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set β' : ℝ := 2048 * l * β with hβ'
  have hββ : β ≤ β' := by rw [hβ']; nlinarith
  have hβ'0 : 0 ≤ β' := hβ.trans hββ
  have wσ : ∀ a, w a ≤ σ := fun a => (single_le_sum (f := w) (fun a _ => hw a)
    (by simp : a ∈ ({b | x b = x a} : Finset A))).trans (hx (x a))
  let b₁ : A → ℝ := fun a => β * w a
  let b₂ : A → ℝ := fun a => β' * w a
  have b10 : ∀ a, 0 ≤ b₁ a := fun a => mul_nonneg hβ (hw a)
  have b20 : ∀ a, 0 ≤ b₂ a := fun a => mul_nonneg hβ'0 (hw a)
  have b12 : ∀ a, b₁ a ≤ b₂ a := fun a => mul_le_mul_of_nonneg_right hββ (hw a)
  have b21 : ∀ a, b₂ a ≤ 1 := fun a => by
    have := mul_le_mul_of_nonneg_left (wσ a) hβ'0
    simp only [b₂]; linarith
  have b11 : ∀ a, b₁ a ≤ 1 := fun a => (b12 a).trans (b21 a)
  have sx : ∀ v, ∑ a with x a = v, b₂ a ≤ β' * σ := fun v => by
    simp only [b₂]; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hx v) hβ'0
  have sy : ∀ v, ∑ a with y a = v, b₂ a ≤ β' * σ := fun v => by
    simp only [b₂]; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hy v) hβ'0
  let EE : ((V → Fin 4) → (A → Bool) → (A → Bool) → ℝ) → ℝ := fun f =>
    Ex die fun r => Ex (coin b₁) fun ω₁ => Ex (coin b₂) fun ω₂ => f r ω₁ ω₂
  have n1 := coin_nonneg b10 b11
  have n2 := coin_nonneg b20 b21
  -- a set of arcs, both choices
  have both : ∀ (C : Finset A) (k : ℝ), EE (fun _ ω₁ ω₂ => Real.exp (cnt C ω₁ + cnt C ω₂ - k)) ≤
      Real.exp (4 * ∑ a ∈ C, b₂ a - k) := by
    intro C k
    have e : EE (fun _ ω₁ ω₂ => Real.exp (cnt C ω₁ + cnt C ω₂ - k)) =
        Ex (coin b₁) (fun ω => Real.exp (cnt C ω)) * Ex (coin b₂) (fun ω => Real.exp (cnt C ω)) *
          Real.exp (-k) := by
      have e1 : ∀ ω₁ ω₂, Real.exp (cnt C ω₁ + cnt C ω₂ - k) =
          Real.exp (-k) * Real.exp (cnt C ω₁) * Real.exp (cnt C ω₂) := fun ω₁ ω₂ => by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e2 : ∀ ω₁ : A → Bool, Real.exp (-k) * Real.exp (cnt C ω₁) *
          Ex (coin b₂) (fun ω => Real.exp (cnt C ω)) =
          (Real.exp (-k) * Ex (coin b₂) (fun ω => Real.exp (cnt C ω))) * Real.exp (cnt C ω₁) :=
        fun _ => by ring
      simp only [EE, e1, Ex_mul, e2, Ex_const die_sum]; ring
    rw [e]
    have u1 := upper b10 C
    have u2 := upper b20 C
    have u3 : Real.exp (2 * ∑ a ∈ C, b₁ a) ≤ Real.exp (2 * ∑ a ∈ C, b₂ a) :=
      Real.exp_le_exp.2 (by have := sum_le_sum fun a (_ : a ∈ C) => b12 a; linarith)
    calc _ ≤ Real.exp (2 * ∑ a ∈ C, b₂ a) * Real.exp (2 * ∑ a ∈ C, b₂ a) * Real.exp (-k) := by
          gcongr
          · exact Ex_nonneg n2 fun _ => (Real.exp_pos _).le
          · exact u1.trans u3
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  let CV : V → Finset A := fun v => {a | x a = v ∨ y a = v}
  let CP : P → Finset A := fun p => {a | π (x a) = p ∨ π (y a) = p}
  let F₁ : T → (V → Fin 4) → Finset A := fun Y r => {a ∈ Out Y | r (x a) = 0 ∧ r (y a) = 1}
  let F₂ : T → (V → Fin 4) → Finset A := fun Y r => {a ∈ Out Y | r (x a) = 2 ∧ r (y a) = 3}
  let Φ : (V → Fin 4) → (A → Bool) → (A → Bool) → ℝ := fun r ω₁ ω₂ =>
    ((∑ v, Real.exp (cnt (CV v) ω₁ + cnt (CV v) ω₂ - l)) +
    ∑ p, Real.exp (cnt (CP p) ω₁ + cnt (CP p) ω₂ - K)) +
    ((∑ Y, Real.exp (8 * l - cnt (F₁ Y r) ω₁)) +
    ∑ Y, Real.exp (cnt (In Y) ω₁ - cnt (F₂ Y r) ω₂ / l))
  have hΦ : EE Φ < 1 := by
    have t1 : ∑ v, EE (fun _ ω₁ ω₂ => Real.exp (cnt (CV v) ω₁ + cnt (CV v) ω₂ - l)) ≤ 1 / 8 := by
      refine le_trans (sum_le_sum (g := fun _ => Real.exp (1 - l)) fun v _ => (both _ _).trans ?_)
        (by simpa using ha)
      rw [Real.exp_le_exp]
      have : ∑ a ∈ CV v, b₂ a ≤ ∑ a with x a = v, b₂ a + ∑ a with y a = v, b₂ a := by
        exact sum_or_le b20 _ _
      linarith [sx v, sy v]
    have t2 : ∑ p, EE (fun _ ω₁ ω₂ => Real.exp (cnt (CP p) ω₁ + cnt (CP p) ω₂ - K)) ≤ 1 / 8 := by
      refine le_trans (sum_le_sum (g := fun _ => Real.exp (16384 * l * β * σ * h - K))
        fun p _ => (both _ _).trans ?_) (by simpa using hK)
      rw [Real.exp_le_exp]
      have fib : ∀ z : A → V, (∀ v, ∑ a with z a = v, b₂ a ≤ β' * σ) →
          ∑ a with π (z a) = p, b₂ a ≤ h * (β' * σ) := by
        intro z hz
        have e : ∑ a with π (z a) = p, b₂ a = ∑ v with π v = p, ∑ a with z a = v, b₂ a := by
          rw [← sum_fiberwise_of_maps_to (s := ({a | π (z a) = p} : Finset A))
            (t := ({v | π v = p} : Finset V)) (g := z) (by intro a ha; simpa using ha)]
          refine sum_congr rfl fun v hv => ?_
          rw [filter_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext a
          simp only [mem_filter, mem_univ, true_and] at hv ⊢
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
        rw [e]
        refine (sum_le_card_nsmul _ _ _ fun v _ => hz v).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh p) (mul_nonneg hβ'0 hσ0)
      have : ∑ a ∈ CP p, b₂ a ≤ ∑ a with π (x a) = p, b₂ a + ∑ a with π (y a) = p, b₂ a := by
        exact sum_or_le b20 _ _
      have f1 := fib x sx
      have f2 := fib y sy
      have : (16384 : ℝ) * l * β * σ * h = 8 * (h * (β' * σ)) := by rw [hβ']; ring
      linarith
    have t3 : ∑ Y, EE (fun r ω₁ _ => Real.exp (8 * l - cnt (F₁ Y r) ω₁)) ≤ 1 / 4 := by
      refine le_trans (sum_le_sum fun Y _ => ?_) hsum
      have e1 : ∀ r ω₁, Real.exp (8 * l - cnt (F₁ Y r) ω₁) =
          Real.exp (8 * l) * Real.exp (-(1 * cnt (F₁ Y r) ω₁)) := fun r ω₁ => by
        rw [← Real.exp_add]; congr 1; ring
      simp only [EE, e1, Ex_const coin_sum, Ex_mul]
      have := lower_roles x y hxy b10 b11 (fun v => (sum_le_sum fun a _ => b12 a).trans
        ((sx v).trans (by linarith))) (fun v => (sum_le_sum fun a _ => b12 a).trans
        ((sy v).trans (by linarith))) 0 1 (Out Y) zero_le_one le_rfl
      refine (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      simp only [b₁]; rw [← mul_sum, ho]
      linarith [hc Y]
    have t4 : ∑ Y, EE (fun r ω₁ ω₂ => Real.exp (cnt (In Y) ω₁ - cnt (F₂ Y r) ω₂ / l)) ≤ 1 / 4 := by
      refine le_trans (sum_le_sum fun Y _ => ?_) hsum
      have e1 : ∀ r ω₁ ω₂, Real.exp (cnt (In Y) ω₁ - cnt (F₂ Y r) ω₂ / l) =
          Real.exp (cnt (In Y) ω₁) * Real.exp (-(1 / l * cnt (F₂ Y r) ω₂)) := fun r ω₁ ω₂ => by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : ∀ r, Ex (coin b₁) (fun ω₁ => Real.exp (cnt (In Y) ω₁) *
          Ex (coin b₂) fun ω₂ => Real.exp (-(1 / l * cnt (F₂ Y r) ω₂))) =
          Ex (coin b₁) (fun ω₁ => Real.exp (cnt (In Y) ω₁)) *
          Ex (coin b₂) fun ω₂ => Real.exp (-(1 / l * cnt (F₂ Y r) ω₂)) := fun r => by
        rw [mul_comm, ← Ex_mul]; congr 1; ext ω; ring
      simp only [EE, e1, Ex_mul, e2]
      have h3 := lower_roles x y hxy b20 b21 (fun v => (sx v).trans (by linarith))
        (fun v => (sy v).trans (by linarith)) 2 3 (Out Y) (l := 1 / l) (by positivity)
        (by rw [div_le_one (by linarith)]; exact hl0)
      have h4 := upper b10 (In Y)
      refine (mul_le_mul h4 h3 (Ex_nonneg (fun _ _ => die_nonneg _ _) fun _ =>
        Ex_nonneg n2 fun _ => (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      simp only [b₁, b₂]; rw [← mul_sum, ← mul_sum, ho, hi, hβ']
      have : 1 / (l : ℝ) / 512 * (2048 * l * β * c Y) = 4 * (β * c Y) := by field_simp; ring
      rw [this]
      have := hc Y
      linarith
    have : EE Φ = ((∑ v, EE (fun _ ω₁ ω₂ => Real.exp (cnt (CV v) ω₁ + cnt (CV v) ω₂ - l))) +
        ∑ p, EE (fun _ ω₁ ω₂ => Real.exp (cnt (CP p) ω₁ + cnt (CP p) ω₂ - K))) +
        ((∑ Y, EE (fun r ω₁ _ => Real.exp (8 * l - cnt (F₁ Y r) ω₁))) +
        ∑ Y, EE (fun r ω₁ ω₂ => Real.exp (cnt (In Y) ω₁ - cnt (F₂ Y r) ω₂ / l))) := by
      simp only [EE, Φ, Ex_add, Ex_sum]
    rw [this]; linarith
  obtain ⟨r, hr⟩ := Ex_exists (fun _ _ => die_nonneg _ _) die_sum hΦ
  obtain ⟨ω₁, h1⟩ := Ex_exists n1 coin_sum hr
  obtain ⟨ω₂, h2⟩ := Ex_exists n2 coin_sum h1
  have p1 : 0 ≤ ∑ v, Real.exp (cnt (CV v) ω₁ + cnt (CV v) ω₂ - l) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  have p2 : 0 ≤ ∑ p, Real.exp (cnt (CP p) ω₁ + cnt (CP p) ω₂ - K) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  have p3 : 0 ≤ ∑ Y, Real.exp (8 * l - cnt (F₁ Y r) ω₁) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  have p4 : 0 ≤ ∑ Y, Real.exp (cnt (In Y) ω₁ - cnt (F₂ Y r) ω₂ / l) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  simp only [Φ] at h2
  have q1 := small _ (show ∑ v, Real.exp (cnt (CV v) ω₁ + cnt (CV v) ω₂ - l) < 1 by linarith)
  have q2 := small _ (show ∑ p, Real.exp (cnt (CP p) ω₁ + cnt (CP p) ω₂ - K) < 1 by linarith)
  have q3 := small _ (show ∑ Y, Real.exp (8 * l - cnt (F₁ Y r) ω₁) < 1 by linarith)
  have q4 := small _ (show ∑ Y, Real.exp (cnt (In Y) ω₁ - cnt (F₂ Y r) ω₂ / l) < 1 by linarith)
  have tr : ∀ (ω : A → Bool) (C : Finset A) (p : A → Prop) [DecidablePred p], (∀ a, a ∈ C ↔ p a) →
      #{a ∈ ({a | ω a = true} : Finset A) | p a} = cnt C ω := by
    intro ω C p _ hp
    unfold cnt; congr 1; ext a; simp [hp, and_comm]
  refine ⟨({a | ω₁ a = true} : Finset A), ({a | ω₂ a = true} : Finset A), r, fun v => ?_,
    fun p => ?_, fun Y => ?_, fun Y => ?_⟩
  · rw [tr ω₁ (CV v) _ (by simp [CV]), tr ω₂ (CV v) _ (by simp [CV])]
    have := q1 v
    have : (cnt (CV v) ω₁ : ℝ) + cnt (CV v) ω₂ ≤ l := by linarith
    exact_mod_cast this
  · rw [tr ω₁ (CP p) _ (by simp [CP]), tr ω₂ (CP p) _ (by simp [CP])]
    have := q2 p
    have : (cnt (CP p) ω₁ : ℝ) + cnt (CP p) ω₂ ≤ K := by linarith
    exact_mod_cast this
  · rw [tr ω₁ (F₁ Y r) _ (by simp [F₁])]
    have := q3 Y
    have : (8 : ℝ) * l < cnt (F₁ Y r) ω₁ := by linarith
    exact_mod_cast this
  · rw [tr ω₁ (In Y) _ (by simp), tr ω₂ (F₂ Y r) _ (by simp [F₂])]
    have h3 := q4 Y
    have h4 : (cnt (In Y) ω₁ : ℝ) < cnt (F₂ Y r) ω₂ / l := by linarith
    rw [lt_div_iff₀ (by linarith)] at h4
    have : (l : ℝ) * cnt (In Y) ω₁ ≤ cnt (F₂ Y r) ω₂ := by linarith
    exact_mod_cast this

end role

end UniformPaths
