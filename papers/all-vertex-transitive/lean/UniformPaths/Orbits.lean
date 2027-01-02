import Mathlib

/-!
# Orbits of edges that join the pieces

`G` is connected, `H ≤ G`, and the permutations that preserve both are transitive on the vertices.
At most `log₂ n` orbits of edges of `G` join the pieces of `H`, and every proper union of pieces is
left by many edges of one of them.
-/

open Finset Classical

namespace UniformPaths

variable {V : Type*} [Fintype V]

/-- Permutations that preserve `G` and `H`. -/
def Sym' (G H : SimpleGraph V) : Set (Equiv.Perm V) :=
  {σ | (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) ∧ ∀ x y, H.Adj (σ x) (σ y) ↔ H.Adj x y}

def Inv (S : Set (Equiv.Perm V)) (K : SimpleGraph V) : Prop :=
  ∀ σ ∈ S, ∀ x y, K.Adj (σ x) (σ y) ↔ K.Adj x y

/-- No edge of `K` leaves `X`. -/
def Closed (K : SimpleGraph V) (X : Finset V) : Prop := ∀ x ∈ X, ∀ y, K.Adj x y → y ∈ X

/-- Twice the number of edges of `O` that leave `X`. -/
noncomputable def bd (O : SimpleGraph V) (X : Finset V) : ℕ :=
  #{e : V × V | O.Adj e.1 e.2 ∧ ¬(e.1 ∈ X ↔ e.2 ∈ X)}

section cut

variable {O K : SimpleGraph V} {X Y Z : Finset V}

lemma bd_sum (O : SimpleGraph V) (X : Finset V) :
    bd O X = ∑ e : V × V, if O.Adj e.1 e.2 ∧ ¬(e.1 ∈ X ↔ e.2 ∈ X) then 1 else 0 := by
  unfold bd; rw [card_filter]

lemma bd_inter_union : bd O (Y ∩ Z) + bd O (Y ∪ Z) ≤ bd O Y + bd O Z := by
  simp only [bd_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  simp only [mem_inter, mem_union]
  by_cases h0 : O.Adj e.1 e.2 <;> by_cases h1 : e.1 ∈ Y <;> by_cases h2 : e.2 ∈ Y <;>
    by_cases h3 : e.1 ∈ Z <;> by_cases h4 : e.2 ∈ Z <;> simp [h0, h1, h2, h3, h4]

lemma bd_tri (h : ∀ v, v ∈ X → (v ∈ Y ↔ v ∉ Z)) (h' : ∀ v, v ∉ X → (v ∈ Y ↔ v ∈ Z)) :
    bd O X ≤ bd O Y + bd O Z := by
  simp only [bd_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have a1 := h e.1; have a2 := h e.2; have b1 := h' e.1; have b2 := h' e.2
  by_cases h0 : O.Adj e.1 e.2 <;> by_cases h1 : e.1 ∈ X <;> by_cases h2 : e.2 ∈ X <;>
    by_cases h3 : e.1 ∈ Z <;> by_cases h4 : e.2 ∈ Z <;> simp_all

lemma Closed.compl (h : Closed K X) : ∀ x, x ∉ X → ∀ y, K.Adj x y → y ∉ X :=
  fun x hx y hxy hy => hx (h y hy x hxy.symm)

lemma Closed.inter (h : Closed K Y) (h' : Closed K Z) : Closed K (Y ∩ Z) := fun x hx y hxy =>
  mem_inter.2 ⟨h x (mem_inter.1 hx).1 y hxy, h' x (mem_inter.1 hx).2 y hxy⟩

lemma Closed.union (h : Closed K Y) (h' : Closed K Z) : Closed K (Y ∪ Z) := fun x hx y hxy =>
  (mem_union.1 hx).elim (fun k => mem_union_left _ (h x k y hxy))
    fun k => mem_union_right _ (h' x k y hxy)

lemma Closed.sdiff (h : Closed K Y) (h' : Closed K Z) : Closed K (Y \ Z) := fun x hx y hxy =>
  mem_sdiff.2 ⟨h x (mem_sdiff.1 hx).1 y hxy, h'.compl x (mem_sdiff.1 hx).2 y hxy⟩

lemma closed_iff_bd : Closed O X ↔ bd O X = 0 := by
  unfold bd Closed
  rw [card_eq_zero, filter_eq_empty_iff]
  constructor
  · rintro h ⟨x, y⟩ - ⟨h1, h2⟩
    exact h2 ⟨fun hx => h x hx y h1, fun hy => h y hy x h1.symm⟩
  · intro h x hx y hxy
    by_contra hy
    exact h (mem_univ (x, y)) ⟨hxy, by simp [hx, hy]⟩

lemma bd_image {S : Set (Equiv.Perm V)} (hO : Inv S O) {σ : Equiv.Perm V} (hσ : σ ∈ S) :
    bd O (X.image σ) = bd O X := by
  unfold bd
  symm
  refine card_bij (fun e _ => (σ e.1, σ e.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ h
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    rw [hO σ hσ]; simpa using h
  · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h; simpa using h
  · rintro ⟨x, y⟩ h
    refine ⟨(σ.symm x, σ.symm y), ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at h ⊢
    rw [← hO σ hσ]; simp only [Equiv.apply_symm_apply]
    refine ⟨h.1, fun k => h.2 ?_⟩
    have e : ∀ z, z ∈ X.image σ ↔ σ.symm z ∈ X := by
      intro z
      constructor
      · intro hz; obtain ⟨w, hw, rfl⟩ := mem_image.1 hz; simpa using hw
      · intro hz; exact mem_image.2 ⟨_, hz, by simp⟩
    rw [e, e]; exact k

lemma closed_image {S : Set (Equiv.Perm V)} (hK : Inv S K) {σ : Equiv.Perm V} (hσ : σ ∈ S)
    (h : Closed K X) : Closed K (X.image σ) := by
  rw [closed_iff_bd] at h ⊢; rw [bd_image hK hσ, h]

/-- **Cuts are large.** -/
lemma cut_large {S : Set (Equiv.Perm V)} (hK : Inv S K) (hO : Inv S O)
    (edge : ∀ x y x' y', O.Adj x y → O.Adj x' y' →
      ∃ σ ∈ S, (σ x = x' ∧ σ y = y') ∨ (σ x = y' ∧ σ y = x'))
    (v h : ℕ) (hv : ∀ x, #{y | O.Adj x y} = v) (hh : ∀ X, Closed K X → X.Nonempty → h ≤ #X)
    (hX : Closed K X) (hX' : ¬ Closed O X) : 2 * h * v ≤ bd O X := by
  let wt : Finset V → ℕ := fun Y => bd O Y * (Fintype.card V + 1) + #Y
  obtain ⟨Y, hY, hmin⟩ := exists_min_image
    (univ.filter fun Y : Finset V => Closed K Y ∧ bd O Y ≠ 0) wt
    ⟨X, mem_filter.2 ⟨mem_univ _, hX, fun h => hX' (closed_iff_bd.2 h)⟩⟩
  obtain ⟨-, hYK, hY0⟩ := mem_filter.1 hY
  have least : ∀ Z, Closed K Z → bd O Z ≠ 0 →
      bd O Y * (Fintype.card V + 1) + #Y ≤ bd O Z * (Fintype.card V + 1) + #Z :=
    fun Z h1 h2 => hmin Z (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
  have least' : ∀ Z, Closed K Z → bd O Z ≠ 0 → bd O Y ≤ bd O Z := by
    intro Z h1 h2
    have := least Z h1 h2
    have h3 : #Z ≤ Fintype.card V := card_le_univ Z
    by_contra hlt
    push Not at hlt
    have : (bd O Z + 1) * (Fintype.card V + 1) ≤ bd O Y * (Fintype.card V + 1) :=
      Nat.mul_le_mul_right _ hlt
    rw [add_mul] at this; omega
  have small : ∀ Z, Closed K Z → bd O Z = bd O Y → #Y ≤ #Z := by
    intro Z h1 h2
    have := least Z h1 (h2 ▸ hY0)
    rw [h2] at this; omega
  have inside : ∀ x ∈ Y, ∀ y, O.Adj x y → y ∉ Y := by
    intro x hx y hxy hy
    obtain ⟨x', hx', y', hxy', hy'⟩ : ∃ x' ∈ Y, ∃ y', O.Adj x' y' ∧ y' ∉ Y := by
      by_contra hcon
      push Not at hcon
      exact hY0 (closed_iff_bd.1 hcon)
    obtain ⟨σ, hσ, he⟩ := edge x y x' y' hxy hxy'
    set Z := Y.image σ with hZ
    have hx'Z : x' ∈ Z := by
      rcases he with ⟨h1, -⟩ | ⟨-, h1⟩
      · exact h1 ▸ mem_image_of_mem _ hx
      · exact h1 ▸ mem_image_of_mem _ hy
    have hy'Z : y' ∈ Z := by
      rcases he with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact h1 ▸ mem_image_of_mem _ hy
      · exact h1 ▸ mem_image_of_mem _ hx
    have hZc : #Z = #Y := card_image_of_injective _ σ.injective
    have hZK : Closed K Z := closed_image hK hσ hYK
    have hZb : bd O Z = bd O Y := bd_image hO hσ
    have c1 : #(Y ∩ Z) < #Y := by
      rw [← hZc]
      exact card_lt_card ⟨inter_subset_right, fun h => hy' (mem_inter.1 (h hy'Z)).1⟩
    have c2 : #(Y \ Z) < #Y :=
      card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.1 (h hx')).2 hx'Z⟩
    have t1 : bd O (Y \ Z) ≤ bd O Y + bd O (Y ∩ Z) :=
      bd_tri (fun v hv => by simp only [mem_sdiff, mem_inter] at *; tauto)
        (fun v hv => by simp only [mem_sdiff, mem_inter] at *; tauto)
    have t2 : bd O Y ≤ bd O (Y \ Z) + bd O (Y ∩ Z) :=
      bd_tri (fun v hv => by simp only [mem_sdiff, mem_inter] at *; tauto)
        (fun v hv => by simp only [mem_sdiff, mem_inter] at *; tauto)
    have t3 : bd O (Y \ Z) ≤ bd O Z + bd O (Y ∪ Z) :=
      bd_tri (fun v hv => by simp only [mem_sdiff, mem_union] at *; tauto)
        (fun v hv => by simp only [mem_sdiff, mem_union] at *; tauto)
    have t4 : bd O Z ≤ bd O (Y \ Z) + bd O (Y ∪ Z) :=
      bd_tri (fun v hv => by simp only [mem_sdiff, mem_union] at *; tauto)
        (fun v hv => by simp only [mem_sdiff, mem_union] at *; tauto)
    have t5 := bd_inter_union (O := O) (Y := Y) (Z := Z)
    by_cases z1 : bd O (Y ∩ Z) = 0
    · have := small _ (hYK.sdiff hZK) (by omega); omega
    by_cases z2 : bd O (Y ∪ Z) = 0
    · have := small _ (hYK.sdiff hZK) (by omega); omega
    have l1 := least' _ (hYK.inter hZK) z1
    have l2 := least' _ (hYK.union hZK) z2
    have := small _ (hYK.inter hZK) (by omega); omega
  have hYne : Y.Nonempty := by
    rw [← ne_empty_iff_nonempty]; rintro rfl; exact hY0 (by simp [bd])
  have count : 2 * (#Y * v) ≤ bd O Y := by
    let A : Finset (V × V) := univ.filter fun e => O.Adj e.1 e.2 ∧ e.1 ∈ Y
    have hA : #A = #Y * v := by
      have e1 : #A = ∑ x ∈ Y, #({e ∈ A | e.1 = x}) := card_eq_sum_card_fiberwise fun e he => by
        simpa [A] using (mem_filter.1 he).2.2
      rw [e1, sum_congr rfl fun x hx => ?_, sum_const, smul_eq_mul]
      rw [← hv x]
      refine card_bij (fun e _ => e.2) ?_ ?_ ?_
      · rintro ⟨a, b⟩ h
        simp only [A, mem_filter, mem_univ, true_and] at h ⊢
        obtain ⟨⟨h1, h2⟩, rfl⟩ := h; exact h1
      · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
        simp only [A, mem_filter, mem_univ, true_and] at h h' e
        rw [h.2, h'.2, e]
      · intro b h
        simp only [A, mem_filter, mem_univ, true_and] at h ⊢
        exact ⟨(x, b), ⟨⟨h, hx⟩, rfl⟩, rfl⟩
    have hdis : Disjoint A (A.image Prod.swap) := by
      rw [disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [A, mem_filter, mem_univ, true_and, mem_image, Prod.exists] at h1 h2
      obtain ⟨a, b, ⟨h3, h4⟩, h5⟩ := h2
      simp only [Prod.swap, Prod.mk.injEq] at h5
      obtain ⟨rfl, rfl⟩ := h5
      exact inside _ h1.2 _ h1.1 h4
    calc 2 * (#Y * v) = #(A ∪ A.image Prod.swap) := by
          rw [card_union_of_disjoint hdis, card_image_of_injective _ Prod.swap_injective, hA]; ring
      _ ≤ _ := by
          refine card_le_card ?_
          rintro ⟨x, y⟩ h
          simp only [A, mem_union, mem_filter, mem_univ, true_and, mem_image, Prod.exists] at h ⊢
          rcases h with ⟨h1, h2⟩ | ⟨a, b, ⟨h3, h4⟩, h5⟩
          · exact ⟨h1, by simp [h2, inside _ h2 _ h1]⟩
          · simp only [Prod.swap, Prod.mk.injEq] at h5
            obtain ⟨rfl, rfl⟩ := h5
            exact ⟨h3.symm, by simp [h4, inside _ h4 _ h3]⟩
  calc 2 * h * v = 2 * (h * v) := by ring
    _ ≤ 2 * (#Y * v) := by gcongr; exact hh Y hYK hYne
    _ ≤ bd O Y := count
    _ ≤ bd O X := least' X hX fun h => hX' (closed_iff_bd.2 h)

end cut

section stages

variable {G H : SimpleGraph V}

lemma sym_symm {σ : Equiv.Perm V} (h : σ ∈ Sym' G H) : σ.symm ∈ Sym' G H :=
  ⟨fun x y => by rw [← h.1]; simp, fun x y => by rw [← h.2]; simp⟩

lemma sym_mul {σ τ : Equiv.Perm V} (h : σ ∈ Sym' G H) (h' : τ ∈ Sym' G H) :
    τ.trans σ ∈ Sym' G H :=
  ⟨fun x y => by simp [h.1, h'.1], fun x y => by simp [h.2, h'.2]⟩

/-- The orbit of an edge. -/
def orbG (G H : SimpleGraph V) (a b : V) (hab : a ≠ b) : SimpleGraph V where
  Adj x y := ∃ σ ∈ Sym' G H, (σ a = x ∧ σ b = y) ∨ (σ a = y ∧ σ b = x)
  symm := ⟨fun _ _ ⟨σ, h, h'⟩ => ⟨σ, h, h'.symm⟩⟩
  loopless := ⟨fun x ⟨σ, _, h'⟩ => hab (by
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact σ.injective (h1.trans h2.symm))⟩

lemma orbG_inv {a b : V} (hab : a ≠ b) : Inv (Sym' G H) (orbG G H a b hab) := by
  have one : ∀ σ ∈ Sym' G H, ∀ x y, (orbG G H a b hab).Adj x y →
      (orbG G H a b hab).Adj (σ x) (σ y) := by
    rintro σ hσ x y ⟨τ, hτ, h⟩
    refine ⟨τ.trans σ, sym_mul hσ hτ, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  intro σ hσ x y
  exact ⟨fun h => by simpa using one _ (sym_symm hσ) _ _ h, one σ hσ x y⟩

lemma orbG_edge {a b : V} (hab : a ≠ b) (x y x' y' : V) (h : (orbG G H a b hab).Adj x y)
    (h' : (orbG G H a b hab).Adj x' y') :
    ∃ σ ∈ Sym' G H, (σ x = x' ∧ σ y = y') ∨ (σ x = y' ∧ σ y = x') := by
  obtain ⟨τ, hτ, h⟩ := h
  obtain ⟨ρ, hρ, h'⟩ := h'
  refine ⟨τ.symm.trans ρ, sym_mul hρ (sym_symm hτ), ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

lemma inv_reach {S : Set (Equiv.Perm V)} {K : SimpleGraph V} (hK : Inv S K) {σ : Equiv.Perm V}
    (hσ : σ ∈ S) {x y : V} : K.Reachable (σ x) (σ y) ↔ K.Reachable x y := by
  let f : K ≃g K := ⟨σ, fun {a b} => hK σ hσ a b⟩
  exact f.reachable_iff

lemma closed_reach {K : SimpleGraph V} {X : Finset V} (h : Closed K X) {x y : V} (hx : x ∈ X)
    (hxy : K.Reachable x y) : y ∈ X := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih (h _ hx _ e)

lemma comp_closed {K : SimpleGraph V} (x : V) : Closed K ({y | K.Reachable x y} : Finset V) := by
  intro y hy z hyz
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  exact hy.trans hyz.reachable

/-- What is known after `s` orbits. -/
def Stage (G H : SimpleGraph V) (h s : ℕ) (O : ℕ → SimpleGraph V) (v : ℕ → ℕ)
    (K : SimpleGraph V) : Prop :=
  (∀ i < s, O i ≤ G ∧ (∀ x, #{y | (O i).Adj x y} = v i) ∧ 1 ≤ v i ∧
    ∀ x y, (O i).Adj x y → ¬ H.Reachable x y) ∧ H ≤ K ∧ Inv (Sym' G H) K ∧
  (∀ X, Closed H X → ¬ Closed K X → ∃ i < s, 2 * h * v i ≤ bd (O i) X) ∧
  ∀ X, Closed K X → X.Nonempty → 2 ^ s ≤ #X

theorem stages' [Nonempty V]
    (trans : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y) (h : ℕ)
    (hh : ∀ X, Closed H X → X.Nonempty → h ≤ #X) :
    ∃ (s : ℕ) (O : ℕ → SimpleGraph V) (v : ℕ → ℕ), 2 ^ s ≤ Fintype.card V ∧
      (∀ i < s, O i ≤ G ∧ (∀ x, #{y | (O i).Adj x y} = v i) ∧ 1 ≤ v i ∧
        ∀ x y, (O i).Adj x y → ¬ H.Reachable x y) ∧
      ∀ X, Closed H X → ¬ Closed G X → ∃ i < s, 2 * h * v i ≤ bd (O i) X := by
  suffices key : ∀ s, (∃ t O v K, Stage G H h t O v K ∧
      ∀ X, Closed K X → Closed G X) ∨ ∃ O v K, Stage G H h s O v K by
    have fin : ∀ s O v K, Stage G H h s O v K → 2 ^ s ≤ Fintype.card V := by
      intro s O v K hS
      have := hS.2.2.2.2 univ (fun _ _ _ _ => mem_univ _) univ_nonempty
      rwa [card_univ] at this
    rcases key (Fintype.card V) with ⟨t, O, v, K, hS, hc⟩ | ⟨O, v, K, hS⟩
    · exact ⟨t, O, v, fin _ _ _ _ hS, hS.1, fun X h1 h2 => hS.2.2.2.1 X h1 fun h4 => h2 (hc X h4)⟩
    · have := fin _ _ _ _ hS
      have := (Nat.lt_two_pow_self (n := Fintype.card V)); omega
  intro s
  induction s with
  | zero =>
    refine Or.inr ⟨fun _ => ⊥, fun _ => 0, H, by simp, le_rfl, fun σ hσ => hσ.2,
      fun X h1 h2 => absurd h1 h2, fun X _ h2 => by simpa using card_pos.2 h2⟩
  | succ s ih =>
    rcases ih with ih | ⟨O, v, K, hS⟩
    · exact Or.inl ih
    by_cases hc : ∀ X, Closed K X → Closed G X
    · exact Or.inl ⟨s, O, v, K, hS, hc⟩
    refine Or.inr ?_
    push Not at hc
    obtain ⟨X, hXK, hXG⟩ := hc
    obtain ⟨a, ha, b, hab, hb⟩ : ∃ a ∈ X, ∃ b, G.Adj a b ∧ b ∉ X := by
      unfold Closed at hXG; push Not at hXG; exact hXG
    obtain ⟨s1, s2, s3, s4, s5⟩ := hS
    set N := orbG G H a b hab.ne with hN
    have hNinv : Inv (Sym' G H) N := orbG_inv _
    have hNab : N.Adj a b := ⟨Equiv.refl V, ⟨by simp, by simp⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hNG : N ≤ G := by
      rintro x y ⟨σ, hσ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hσ.1 _ _).2 hab
      · exact ((hσ.1 _ _).2 hab).symm
    have hnr : ¬ K.Reachable a b := fun h => hb (closed_reach hXK ha h)
    have hNr : ∀ x y, N.Adj x y → ¬ K.Reachable x y := by
      rintro x y ⟨σ, hσ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rwa [inv_reach s3 hσ]
      · intro h; exact hnr ((inv_reach s3 hσ).1 h.symm)
    have hdeg : ∀ x, #{y | N.Adj x y} = #{y | N.Adj a y} := by
      intro x
      obtain ⟨σ, hσ, rfl⟩ := trans a x
      symm
      refine card_bij (fun y _ => σ y) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      · intro y hy; simpa [hNinv σ hσ] using hy
      · intro y hy
        refine ⟨σ.symm y, ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and] at hy ⊢
        rw [← hNinv σ hσ]; simpa using hy
    have hpos : 1 ≤ #{y | N.Adj a y} := card_pos.2 ⟨b, by simpa using hNab⟩
    refine ⟨Function.update O s N, Function.update v s #{y | N.Adj a y}, K ⊔ N, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne hi.ne, Function.update_of_ne hi.ne]; exact s1 i hi
      · rw [Function.update_self, Function.update_self]
        exact ⟨hNG, hdeg, hpos, fun x y hxy h => hNr x y hxy (h.mono s2)⟩
    · exact s2.trans le_sup_left
    · intro σ hσ x y
      rw [SimpleGraph.sup_adj, SimpleGraph.sup_adj, s3 σ hσ, hNinv σ hσ]
    · intro Y hY hYK
      by_cases hYK' : Closed K Y
      · refine ⟨s, by omega, ?_⟩
        rw [Function.update_self, Function.update_self]
        refine cut_large s3 hNinv (orbG_edge _) _ h hdeg (fun Z h1 h2 => hh Z ?_ h2) hYK' ?_
        · exact fun x hx y hxy => h1 x hx y (s2 hxy)
        · intro h
          exact hYK fun x hx y hxy => hxy.elim (hYK' x hx y) (h x hx y)
      · obtain ⟨i, hi, h'⟩ := s4 Y hY hYK'
        refine ⟨i, by omega, ?_⟩
        rw [Function.update_of_ne hi.ne, Function.update_of_ne hi.ne]; exact h'
    · rintro Y hY ⟨x, hx⟩
      obtain ⟨y, hy⟩ : ∃ y, N.Adj x y := by
        have : 0 < #{y | N.Adj x y} := by rw [hdeg x]; exact hpos
        obtain ⟨y, hy⟩ := card_pos.1 this
        exact ⟨y, by simpa using hy⟩
      have hyY : y ∈ Y := hY x hx y (Or.inr hy)
      have hYK : Closed K Y := fun u hu w huw => hY u hu w (Or.inl huw)
      have hd : Disjoint ({z | K.Reachable x z} : Finset V) ({z | K.Reachable y z} : Finset V) := by
        rw [disjoint_left]
        intro z h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact hNr x y hy (h1.trans h2.symm)
      have k1 := s5 _ (comp_closed x) ⟨x, by simp⟩
      have k2 := s5 _ (comp_closed y) ⟨y, by simp⟩
      have k3 : ({z | K.Reachable x z} : Finset V) ∪ ({z | K.Reachable y z} : Finset V) ⊆ Y := by
        intro z hz
        simp only [mem_union, mem_filter, mem_univ, true_and] at hz
        exact hz.elim (closed_reach hYK hx) (closed_reach hYK hyY)
      have := card_le_card k3
      rw [card_union_of_disjoint hd] at this
      rw [pow_succ]; omega

theorem stages [Nonempty V] (hG : G.Connected)
    (trans : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y) (h : ℕ)
    (hh : ∀ X, Closed H X → X.Nonempty → h ≤ #X) :
    ∃ (s : ℕ) (O : ℕ → SimpleGraph V) (v : ℕ → ℕ), 2 ^ s ≤ Fintype.card V ∧
      (∀ i < s, O i ≤ G ∧ (∀ x, #{y | (O i).Adj x y} = v i) ∧ 1 ≤ v i ∧
        ∀ x y, (O i).Adj x y → ¬ H.Reachable x y) ∧
      ∀ X, Closed H X → X.Nonempty → X ≠ univ → ∃ i < s, 2 * h * v i ≤ bd (O i) X := by
  obtain ⟨s, O, v, h1, h2, h3⟩ := stages' trans h hh
  refine ⟨s, O, v, h1, h2, fun X hX ⟨x, hx⟩ hu => h3 X hX fun hc => hu ?_⟩
  exact eq_univ_iff_forall.2 fun y => closed_reach hc hx (hG.preconnected x y)

end stages

end UniformPaths
