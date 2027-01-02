import Mathlib

/-!
# Lines through the origin become subgroups

`A` is the set of points, `φ` a map to a group that respects nearly all sums, `St D Y y` says that
`y = Y` or that the line `Y y` has direction `D`.
-/

open Finset Classical

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

variable {A W Q : Type*} [Fintype A] [AddCommGroup Q] [Fintype Q]

/-- parallel lines, sums, and a map that respects the sums outside `Bad` -/
structure Affine (St : W → A → A → Prop) (O : A) (ad : A → A → A) (φ : A → Q) (U : Finset A)
    (Bad : Finset (A × A)) (n : ℕ) : Prop where
  card : Fintype.card A = n ^ 2
  refl : ∀ D Y, St D Y Y
  symm : ∀ {D Y y}, St D Y y → St D y Y
  trans : ∀ {D x y z}, St D x y → St D y z → St D x z
  ne : ∀ {D D' Y y}, D ≠ D' → St D Y y → St D' Y y → Y = y
  ln : ∀ D, #{c | St D O c} = n
  ex : ∀ {D Y y}, St D Y y → ¬ St D O Y → ∃ c, St D O c ∧ ad c Y = y
  st : ∀ {D c Y}, St D O c → ¬ St D O Y → St D Y (ad c Y)
  inj : Set.InjOn φ U
  ok : ∀ c Y, (c, Y) ∉ Bad → c ∈ U ∧ Y ∈ U ∧ ad c Y ∈ U ∧ φ (ad c Y) = φ c + φ Y

variable {St : W → A → A → Prop} {O : A} {ad : A → A → A} {φ : A → Q} {U : Finset A}
  {Bad : Finset (A × A)} {n : ℕ}

/-- adding `g` moves `Y` in direction `D` -/
def Mv (St : W → A → A → Prop) (φ : A → Q) (U : Finset A) (D : W) (g : Q) (Y : A) : Prop :=
  Y ∈ U ∧ ∃ y ∈ U, St D Y y ∧ φ y = φ Y + g

/-- the number of points that are not moved -/
def bd (St : W → A → A → Prop) (φ : A → Q) (U : Finset A) (D : W) (g : Q) : ℕ :=
  #{Y | ¬ Mv St φ U D g Y}

variable (H : Affine St O ad φ U Bad n)
include H

lemma bd_good (D : W) (g : Q) : #{Y | Mv St φ U D g Y} + bd St φ U D g = n ^ 2 := by
  rw [← H.card, ← card_univ]; exact card_filter_add_card_filter_not _

lemma bd_add (D : W) (g h : Q) : bd St φ U D (g + h) ≤ bd St φ U D g + bd St φ U D h := by
  have h1 : #{Y | Mv St φ U D g Y ∧ ¬ Mv St φ U D (g + h) Y} ≤ bd St φ U D h := by
    have hex : ∀ Y ∈ ({Y | Mv St φ U D g Y ∧ ¬ Mv St φ U D (g + h) Y} : Finset A),
        ∃ y, y ∈ U ∧ St D Y y ∧ φ y = φ Y + g ∧ ¬ Mv St φ U D h y := by
      intro Y hY
      obtain ⟨-, ⟨h1, y, h2, h3, h4⟩, h5⟩ := mem_filter.1 hY
      refine ⟨y, h2, h3, h4, fun ⟨_, z, h6, h7, h8⟩ => h5 ⟨h1, z, h6, H.trans h3 h7, ?_⟩⟩
      rw [h8, h4, add_assoc]
    have : Nonempty A := ⟨O⟩
    choose! f hf using hex
    refine card_le_card_of_injOn f (fun Y hY => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hf Y hY).2.2.2⟩)) ?_
    intro a ha b hb e
    have h1 := (hf a ha).2.2.1
    have h2 := (hf b hb).2.2.1
    rw [e, h2] at h1
    exact (H.inj (mem_filter.1 hb).2.1.1 (mem_filter.1 ha).2.1.1 (add_right_cancel h1)).symm
  have h2 : ({Y | ¬ Mv St φ U D (g + h) Y} : Finset A) ⊆ ({Y | ¬ Mv St φ U D g Y} : Finset A) ∪
      ({Y | Mv St φ U D g Y ∧ ¬ Mv St φ U D (g + h) Y} : Finset A) := by
    intro Y hY
    have hY := (mem_filter.1 hY).2
    by_cases h3 : Mv St φ U D g Y
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h3, hY⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3⟩)
  exact (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_left h1 _))

lemma bd_neg (D : W) (g : Q) : bd St φ U D (-g) ≤ bd St φ U D g := by
  have h1 : #{Y | Mv St φ U D g Y} ≤ #{Y | Mv St φ U D (-g) Y} := by
    have hex : ∀ Y ∈ ({Y | Mv St φ U D g Y} : Finset A), ∃ y, y ∈ U ∧ St D Y y ∧ φ y = φ Y + g :=
      fun Y hY => by
        obtain ⟨-, -, y, h2, h3, h4⟩ := mem_filter.1 hY; exact ⟨y, h2, h3, h4⟩
    have : Nonempty A := ⟨O⟩
    choose! f hf using hex
    refine card_le_card_of_injOn f (fun Y hY => ?_) ?_
    · obtain ⟨h1, h2, h3⟩ := hf Y hY
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1, Y, (mem_filter.1 hY).2.1, H.symm h2, by rw [h3]; abel⟩)
    · intro a ha b hb e
      have h1 := (hf a ha).2.2
      have h2 := (hf b hb).2.2
      rw [e, h2] at h1
      exact (H.inj (mem_filter.1 hb).2.1 (mem_filter.1 ha).2.1 (add_right_cancel h1)).symm
  have h2 := bd_good H D g
  have h3 := bd_good H D (-g)
  omega

/-- different directions: an element that moves most points in both is zero -/
lemma bd_zero {D D' : W} (hD : D ≠ D') {g : Q} (h1 : bd St φ U D g + bd St φ U D' g < n ^ 2) : g = 0 := by
  have h2 : ∃ Y, Mv St φ U D g Y ∧ Mv St φ U D' g Y := by
    by_contra hh
    push Not at hh
    have : (univ : Finset A) ⊆ ({Y | ¬ Mv St φ U D g Y} : Finset A) ∪ ({Y | ¬ Mv St φ U D' g Y} : Finset A) := by
      intro Y _
      by_cases h3 : Mv St φ U D g Y
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hh Y h3⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3⟩)
    have := (card_le_card this).trans (card_union_le _ _)
    rw [card_univ, H.card] at this
    exact absurd this (not_le.2 h1)
  obtain ⟨Y, ⟨h3, y, h4, h5, h6⟩, -, z, h7, h8, h9⟩ := h2
  obtain rfl : y = z := H.inj h4 h7 (h6.trans h9.symm)
  have : Y = y := H.ne hD h5 h8
  rw [this] at h6
  exact (add_eq_left.1 h6.symm)

/-- **The subgroup of a direction.** -/
theorem exists_sub (hn : 10000 ≤ n) (D : W)
    (hβ : 10000 * #{p ∈ Bad | St D O p.1} ≤ n ^ 3) :
    ∃ G : AddSubgroup Q, (∀ g ∈ G, 10 * bd St φ U D g ≤ n ^ 2) ∧
      n ^ 2 * #{c | St D O c ∧ φ c ∉ G} ≤ 100 * #{p ∈ Bad | St D O p.1} := by
  set β := #{p ∈ Bad | St D O p.1} with hβd
  set VS : Finset A := {c | St D O c ∧ 100 * #{Y | (c, Y) ∈ Bad} < n ^ 2} with hVS
  set NV : Finset A := {c | St D O c ∧ ¬ 100 * #{Y | (c, Y) ∈ Bad} < n ^ 2} with hNV
  have hn2 : 10000 * n ≤ n ^ 2 := by nlinarith
  have cV : #VS + #NV = n := by
    rw [← H.ln D, hVS, hNV, ← filter_filter, ← filter_filter]; exact card_filter_add_card_filter_not _
  have cN : n ^ 2 * #NV ≤ 100 * β := by
    have h1 : ∑ c ∈ NV, n ^ 2 ≤ ∑ c ∈ NV, 100 * #{Y | (c, Y) ∈ Bad} :=
      sum_le_sum fun c hc => not_lt.1 (mem_filter.1 hc).2.2
    rw [sum_const, smul_eq_mul, ← mul_sum, ← card_sigma, mul_comm] at h1
    refine h1.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun t => (t.1, t.2)) ?_ ?_))
    · rintro ⟨c, Y⟩ ht
      obtain ⟨h2, h3⟩ := mem_sigma.1 (mem_coe.1 ht)
      exact mem_coe.2 (mem_filter.2 ⟨(mem_filter.1 h3).2, (mem_filter.1 h2).2.1⟩)
    · rintro ⟨c, Y⟩ _ ⟨c', Y'⟩ _ e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl
  have cN' : 100 * #NV ≤ n := by
    refine Nat.le_of_mul_le_mul_left (c := n ^ 2) ?_ (by positivity)
    calc _ = 100 * (n ^ 2 * #NV) := by ring
      _ ≤ 100 * (100 * β) := Nat.mul_le_mul_left _ cN
      _ = 10000 * β := by ring
      _ ≤ n ^ 3 := hβ
      _ = _ := by ring
  have hVU : ∀ c ∈ VS, c ∈ U := by
    intro c hc
    have h1 := (mem_filter.1 hc).2.2
    have : ∃ Y, (c, Y) ∉ Bad := by
      by_contra hh
      push Not at hh
      rw [filter_true_of_mem fun Y _ => hh Y, card_univ, H.card] at h1
      omega
    obtain ⟨Y, hY⟩ := this
    exact (H.ok c Y hY).1
  have bV : ∀ c ∈ VS, 50 * bd St φ U D (φ c) ≤ n ^ 2 := by
    intro c hc
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
    have h3 : ({Y | ¬ Mv St φ U D (φ c) Y} : Finset A) ⊆ ({Y | (c, Y) ∈ Bad} : Finset A) ∪ ({Y | St D O Y} : Finset A) := by
      intro Y hY
      have hY := (mem_filter.1 hY).2
      by_contra hh
      simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at hh
      obtain ⟨a1, a2, a3, a4⟩ := H.ok c Y hh.1
      exact hY ⟨a2, _, a3, H.st h1 hh.2, by rw [a4, add_comm]⟩
    have h4 := (card_le_card h3).trans (card_union_le _ _)
    rw [H.ln] at h4
    change bd St φ U D (φ c) ≤ _ at h4
    omega
  have key : ∀ g, 5 * bd St φ U D g ≤ 3 * n ^ 2 → ∃ c ∈ VS, ∃ c' ∈ VS, φ c = g + φ c' := by
    intro g hg
    by_contra hh
    push Not at hh
    set T : Finset (A × A) := VS ×ˢ univ with hT
    let good : A × A → Prop := fun t => Mv St φ U D (g + φ t.1) t.2 ∧ ¬ St D O t.2
    have h1 : ∀ c' ∈ VS, n ^ 2 ≤ 3 * #{Y | good (c', Y)} := by
      intro c' hc'
      have a1 := bd_add H D g (φ c')
      have a2 := bV c' hc'
      have a3 := bd_good H D (g + φ c')
      have a4 : ({Y | Mv St φ U D (g + φ c') Y} : Finset A) ⊆ ({Y | good (c', Y)} : Finset A) ∪ ({Y | St D O Y} : Finset A) := by
        intro Y hY
        by_cases h : St D O Y
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hY).2, h⟩)
      have a5 := (card_le_card a4).trans (card_union_le _ _)
      rw [H.ln] at a5
      omega
    have h2 : #VS * n ^ 2 ≤ 3 * #(VS.sigma fun c' => ({Y | good (c', Y)} : Finset A)) := by
      rw [card_sigma, mul_sum, ← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ h1
    have h3 : #(VS.sigma fun c' => ({Y | good (c', Y)} : Finset A)) ≤ β + #NV * n ^ 2 := by
      have hex : ∀ t ∈ VS.sigma (fun c' => ({Y | good (c', Y)} : Finset A)), ∃ c, St D O c ∧
          t.2 ∈ U ∧ ad c t.2 ∈ U ∧ φ (ad c t.2) = φ t.2 + (g + φ t.1) := by
        rintro ⟨c', Y⟩ ht
        obtain ⟨-, ⟨a1, y, a2, a3, a4⟩, a5⟩ := (mem_filter.1 (mem_sigma.1 ht).2)
        obtain ⟨c, a6, a7⟩ := H.ex a3 a5
        exact ⟨c, a6, a1, a7 ▸ a2, by rw [a7]; exact a4⟩
      have : Nonempty A := ⟨O⟩
      choose! f hf using hex
      have h4 : #(VS.sigma fun c' => ({Y | good (c', Y)} : Finset A)) ≤
          #(({p ∈ Bad | St D O p.1} : Finset (A × A)) ∪ NV ×ˢ (univ : Finset A)) := by
        refine card_le_card_of_injOn (fun t => (f t, t.2)) (fun t ht => ?_) ?_
        · obtain ⟨b1, b2, b3, b4⟩ := hf t ht
          refine mem_coe.2 ?_
          by_cases h5 : (f t, t.2) ∈ Bad
          · exact mem_union_left _ (mem_filter.2 ⟨h5, b1⟩)
          · refine mem_union_right _ (mem_product.2 ⟨?_, mem_univ _⟩)
            have h6 := (H.ok _ _ h5).2.2.2
            rw [b4, add_comm] at h6
            have h7 := add_right_cancel h6
            by_contra h8
            have h9 : f t ∈ VS := by
              refine mem_filter.2 ⟨mem_univ _, b1, ?_⟩
              by_contra h10
              exact h8 (mem_filter.2 ⟨mem_univ _, b1, h10⟩)
            exact hh _ h9 _ (mem_sigma.1 ht).1 h7.symm
        · rintro ⟨c, Y⟩ ht ⟨c', Y'⟩ ht' e
          obtain ⟨e1, e2⟩ := Prod.mk.inj e
          have b := (hf _ ht).2.2.2
          have b' := (hf _ ht').2.2.2
          simp only at e1 e2 b b'
          subst e2
          rw [e1, b'] at b
          have := hVU _ (mem_sigma.1 (mem_coe.1 ht)).1
          have := hVU _ (mem_sigma.1 (mem_coe.1 ht')).1
          obtain rfl : c = c' := (H.inj ‹c' ∈ U› ‹c ∈ U› (add_left_cancel (add_left_cancel b))).symm
          rfl
      refine h4.trans ((card_union_le _ _).trans ?_)
      rw [card_product, card_univ, H.card]
    have h5 : 10000 * (#NV * n ^ 2) ≤ 100 * n ^ 3 := by
      calc _ = 100 * (100 * #NV) * n ^ 2 := by ring
        _ ≤ 100 * n * n ^ 2 := by gcongr
        _ = _ := by ring
    have h6 : 99 * n ≤ 100 * #VS := by omega
    have h7 : 99 * n ^ 3 ≤ 100 * (#VS * n ^ 2) := by
      calc _ = 99 * n * n ^ 2 := by ring
        _ ≤ 100 * #VS * n ^ 2 := by gcongr
        _ = _ := by ring
    have : 0 < n ^ 3 := by positivity
    omega
  have dich : ∀ g, 5 * bd St φ U D g ≤ 3 * n ^ 2 → 25 * bd St φ U D g ≤ n ^ 2 := by
    intro g hg
    obtain ⟨c, hc, c', hc', e⟩ := key g hg
    have e1 : g = φ c + -φ c' := by rw [e]; abel
    have a1 := bd_add H D (φ c) (-φ c')
    have a2 := bd_neg H D (φ c')
    have a3 := bV c hc
    have a4 := bV c' hc'
    rw [← e1] at a1
    omega
  obtain ⟨c₀, hc₀⟩ : VS.Nonempty := by rw [← card_pos]; omega
  let G : AddSubgroup Q :=
    { carrier := {g | 5 * bd St φ U D g ≤ 3 * n ^ 2}
      zero_mem' := by
        have a1 := bd_add H D (φ c₀) (-φ c₀)
        have a2 := bd_neg H D (φ c₀)
        have a3 := bV c₀ hc₀
        rw [add_neg_cancel] at a1
        change 5 * bd St φ U D 0 ≤ 3 * n ^ 2
        omega
      add_mem' := by
        intro g h hg hh
        have a1 := dich g hg
        have a2 := dich h hh
        have a3 := bd_add H D g h
        change 5 * bd St φ U D (g + h) ≤ 3 * n ^ 2
        omega
      neg_mem' := by
        intro g hg
        have a1 := bd_neg H D g
        have hg : 5 * bd St φ U D g ≤ 3 * n ^ 2 := hg
        change 5 * bd St φ U D (-g) ≤ 3 * n ^ 2
        omega }
  refine ⟨G, fun g hg => ?_, ?_⟩
  · have := dich g hg; omega
  · refine (Nat.mul_le_mul_left _ (card_le_card fun c hc => ?_)).trans cN
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
    refine mem_filter.2 ⟨mem_univ _, h1, fun h3 => h2 ?_⟩
    have := bV c (mem_filter.2 ⟨mem_univ _, h1, h3⟩)
    change 5 * bd St φ U D (φ c) ≤ 3 * n ^ 2
    omega

end

end DesarguesGap
