import Covers.Cut

/-!
# Strongly regular graphs: exactly when the bound fails

The theorem of Zhang and Li (arXiv 2612.07164) enters as the hypothesis `ZhangLi`.  It is not proved here.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `u - c - w` is an induced path. -/
def IsPath3 (G : SimpleGraph V) (u c w : V) : Prop := G.Adj c u ∧ G.Adj c w ∧ u ≠ w ∧ ¬ G.Adj u w

/-- The neighbours of a path outside it. -/
def pathNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (u c w : V) : Finset V :=
  (nb G c ∪ (nb G u ∪ nb G w)) \ {u, c, w}

/-- The published statement: a cut that leaves no vertex without a neighbour has at least
`2 k - 3 - l` vertices, and one with exactly that many consists of the neighbours of an induced path. -/
def ZhangLi (G : SimpleGraph V) [DecidableRel G.Adj] (k l : ℕ) : Prop :=
  ∀ S : Finset V, IsEdgeCut G S → 2 * k ≤ S.card + 3 + l ∧
    (2 * k = S.card + 3 + l → ∃ u c w, IsPath3 G u c w ∧ S = pathNbrs G u c w)

/-- The number of neighbours of an induced path. -/
lemma card_pathNbrs {k l m : ℕ} (reg : ∀ x, (nb G x).card = k)
    (adj : ∀ x y, G.Adj x y → (nb G x ∩ nb G y).card = l)
    (two : ∀ x y, x ≠ y → ¬ G.Adj x y → (nb G x ∩ nb G y).card = m) {u c w : V} (hp : IsPath3 G u c w) :
    (pathNbrs G u c w).card + 2 * l + m + 3 = 3 * k + (nb G c ∩ (nb G u ∩ nb G w)).card := by
  obtain ⟨e1, e2, hne, hn⟩ := hp
  have hsub : ({u, c, w} : Finset V) ⊆ nb G c ∪ (nb G u ∪ nb G w) := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> simp [e1, e2, e1.symm]
  have h3 : ({u, c, w} : Finset V).card = 3 := card_eq_three.mpr ⟨u, c, w, e1.ne', hne, e2.ne, rfl⟩
  have h1 := card_le_card hsub
  rw [pathNbrs, card_sdiff_of_subset hsub, h3]
  rw [h3] at h1
  have a1 := card_union_add_card_inter (nb G c) (nb G u ∪ nb G w)
  have a2 := card_union_add_card_inter (nb G u) (nb G w)
  have a3 := card_union_add_card_inter (nb G c ∩ nb G u) (nb G c ∩ nb G w)
  rw [inter_union_distrib_left] at a1
  rw [← inter_inter_distrib_left, adj c u e1, adj c w e2] at a3
  rw [two u w hne hn, reg, reg] at a2
  rw [reg] at a1
  omega

variable {k l m : ℕ} (reg : ∀ x, (nb G x).card = k)
  (adj : ∀ x y, G.Adj x y → (nb G x ∩ nb G y).card = l)
  (two : ∀ x y, x ≠ y → ¬ G.Adj x y → (nb G x ∩ nb G y).card = m)
include reg adj two

/-- If `l + m ≤ k - 1`, every cut that leaves no isolated vertex has at least `2 k - 2 - l` vertices. -/
theorem srg_bound (hZL : ZhangLi G k l) (hlm : l + m + 1 ≤ k) {S : Finset V} (hS : IsEdgeCut G S) :
    2 * k ≤ S.card + 2 + l := by
  obtain ⟨h1, h2⟩ := hZL S hS
  by_contra q
  obtain ⟨u, c, w, hp, rfl⟩ := h2 (by omega)
  have := card_pathNbrs reg adj two hp
  omega

/-- The bound fails exactly when the neighbours of some induced path form such a cut and its three
vertices have exactly `l + m - k` common neighbours. -/
theorem srg_fails_iff (hZL : ZhangLi G k l) :
    (∃ S, IsEdgeCut G S ∧ S.card + 2 + l < 2 * k) ↔
      ∃ u c w, IsPath3 G u c w ∧ IsEdgeCut G (pathNbrs G u c w) ∧
        (nb G c ∩ (nb G u ∩ nb G w)).card + k = l + m := by
  constructor
  · rintro ⟨S, hS, hlt⟩
    obtain ⟨h1, h2⟩ := hZL S hS
    obtain ⟨u, c, w, hp, rfl⟩ := h2 (by omega)
    have := card_pathNbrs reg adj two hp
    exact ⟨u, c, w, hp, hS, by omega⟩
  · rintro ⟨u, c, w, hp, hS, ht⟩
    have := card_pathNbrs reg adj two hp
    have := (hZL _ hS).1
    exact ⟨_, hS, by omega⟩

end Covers
