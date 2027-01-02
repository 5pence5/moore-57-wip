import HamiltonSRG.OneRing

/-! # The cycles of a permutation as closed lists -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Equiv.Perm

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem lk_toList (φ : Equiv.Perm V) {x y : V} (h : y ∈ φ.toList x) : Lk (φ.toList x) y (φ y) := by
  obtain ⟨sc, hx⟩ := mem_toList_iff.1 h
  have hy : y ∈ φ.supportFinset := (sc.mem_supportFinset_iff).1 hx
  have hy' : φ y ∈ φ.supportFinset := apply_mem_supportFinset.2 hy
  have len := length_toList_pos_of_mem_supportFinset φ _ hy'
  have ll := length_toList φ (φ y)
  refine ⟨φ.toList (φ y), (sc.trans (sameCycle_apply_right.2 (SameCycle.refl _ _))).toList_isRotated,
    ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem len, toList_getElem_zero _ _ hy']
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), getElem_toList]
    have a := pow_mod_card_supportFinset_cycleOf_self_apply φ (φ.toList (φ y)).length (φ y)
    rw [ll, Nat.mod_self, pow_zero, one_apply, ← ll] at a
    congr 1
    apply φ.injective
    rw [← mul_apply, ← pow_succ', Nat.sub_add_cancel len, ← a]

theorem ring_toList (φ : Equiv.Perm V) {x : V} (hx : x ∈ φ.supportFinset)
    (ad : ∀ y ∈ φ.supportFinset, G.Adj y (φ y)) : Ring G (φ.toList x) := by
  have len := length_toList_pos_of_mem_supportFinset φ _ hx
  refine ⟨List.length_pos_iff.1 len, fun u w h => ?_⟩
  have hu : u ∈ φ.toList x := Nx.mem (y := w) (Or.inl h)
  have sc := mem_toList_iff.1 hu
  have key := lk_toList φ hu
  have nd := nodup_toList φ x
  have : w = φ u := by
    obtain ⟨m, r, h1, h2⟩ := key
    have h := h.rot r
    have ndm := r.nodup_iff.1 nd
    rcases lk_iff.1 h with ⟨p, q, rfl⟩ | ⟨h3, h4⟩
    · exfalso
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_cons] at h2
      have := List.mem_of_getLast? h2
      rw [List.nodup_append'] at ndm
      exact (List.nodup_cons.1 ndm.2.1).1 this
    · rw [h1] at h3; exact (Option.some_inj.1 h3).symm
  rw [this]
  exact ad u ((sc.1.mem_supportFinset_iff).1 sc.2)

/-- The cycles of a permutation, as disjoint closed lists. -/
theorem exists_lists (φ : Equiv.Perm V) (ad : ∀ y ∈ φ.supportFinset, G.Adj y (φ y)) :
    ∃ Ls : List (List V), Ls.flatten.Nodup ∧ (∀ x, x ∈ Ls.flatten ↔ x ∈ φ.supportFinset) ∧
      (∀ l ∈ Ls, Ring G l) ∧ (∀ x ∈ φ.supportFinset, ∃ l ∈ Ls, Nx l x (φ x)) ∧
      ∀ l ∈ Ls, ∀ x ∈ l, ∀ n : ℕ, (φ ^ n) x ∈ l := by
  classical
  let st := SameCycle.setoid φ
  let rep : V → V := fun x => (Quotient.mk st x).out
  have hr : ∀ x, φ.SameCycle (rep x) x := fun x => Quotient.exact (s := st) (Quotient.out_eq _)
  have hrr : ∀ x y, φ.SameCycle x y → rep x = rep y := fun x y h => by
    simp only [rep]; rw [Quotient.sound (s := st) h]
  let R := φ.supportFinset.image rep
  have hR : ∀ x ∈ R, x ∈ φ.supportFinset ∧ rep x = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨((hr y).mem_supportFinset_iff).2 hy, hrr _ _ (hr y)⟩
  have mem : ∀ x, x ∈ φ.supportFinset → x ∈ φ.toList (rep x) := fun x hx =>
    mem_toList_iff.2 ⟨hr x, ((hr x).mem_supportFinset_iff).2 hx⟩
  have memR : ∀ x, x ∈ φ.supportFinset → rep x ∈ R := fun x hx => Finset.mem_image_of_mem _ hx
  refine ⟨R.toList.map φ.toList, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_flatten]
    constructor
    · intro l hl
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hl
      exact nodup_toList φ x
    · rw [List.pairwise_map]
      refine (Finset.nodup_toList R).imp_of_mem ?_
      intro a b ha hb ne z za zb
      have ha := hR a (Finset.mem_toList.1 ha)
      have hb := hR b (Finset.mem_toList.1 hb)
      refine ne ?_
      rw [← ha.2, ← hb.2]
      exact hrr _ _ ((mem_toList_iff.1 za).1.trans (mem_toList_iff.1 zb).1.symm)
  · intro x
    simp only [List.mem_flatten, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨_, ⟨a, _, rfl⟩, h⟩
      obtain ⟨h1, h2⟩ := mem_toList_iff.1 h
      exact (h1.mem_supportFinset_iff).1 h2
    · intro h
      exact ⟨_, ⟨rep x, memR x h, rfl⟩, mem x h⟩
  · intro l hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    exact ring_toList φ (hR x (Finset.mem_toList.1 hx)).1 ad
  · intro x hx
    exact ⟨_, List.mem_map.2 ⟨rep x, Finset.mem_toList.2 (memR x hx), rfl⟩,
      Or.inl (lk_toList φ (mem x hx))⟩
  · intro l hl x hx n
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hl
    obtain ⟨h1, h2⟩ := mem_toList_iff.1 hx
    exact mem_toList_iff.2 ⟨sameCycle_pow_right.2 h1, h2⟩

end HamSRG
