import PairCounts.Whole
import ErasedVertices.Main
import HSUnique.Main

/-!
# One statement that contains the Moore bound

`restore_all`: let `M ≥ max (l, m)` and `D = max (0, l + 2 - M)`, except that `D = 0` for a Moore
graph (`l = 0`, `m = M = 1`). Let `s = |S|`. If `M (s + 2) + (2 - D) min (l, (s - 2) / 2) + D (s - 1) < 2 k`,
the erased vertices are restored in only one way. For Moore graphs the condition is `s ≤ 2 k - 3`,
which is 111 at degree 57.
-/

namespace PairCounts

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {A B : SimpleGraph V} {S : Finset V} {k l m M D : ℕ}

theorem SRG.no_tri (hA : SRG A k 0 m) {u v w : V} (h1 : A.Adj u v) (h2 : A.Adj v w) (h3 : A.Adj u w) :
    False := by
  have := hA.adj u v h1
  rw [card_eq_zero, filter_eq_empty_iff] at this
  exact this (mem_univ w) ⟨h3.symm, h2.symm⟩

theorem SRG.one (hA : SRG A k 0 1) {u v p q : V} (h1 : A.Adj u p) (h2 : A.Adj p v) (h3 : A.Adj u q)
    (h4 : A.Adj q v) : u = v ∨ p = q := by
  by_cases e : u = v
  · exact .inl e
  · refine .inr ?_
    have := hA.non u v e fun h => hA.no_tri h1 h2 h
    obtain ⟨w, hw⟩ := card_eq_one.1 this
    have a1 : p ∈ ({w} : Finset V) := by rw [← hw]; simp [h1.symm, h2]
    have a2 : q ∈ ({w} : Finset V) := by rw [← hw]; simp [h3.symm, h4]
    rw [mem_singleton] at a1 a2; rw [a1, a2]

theorem SRG.ex (hA : SRG A k 0 1) {u v : V} (h : u ≠ v) (h' : ¬ A.Adj u v) :
    ∃ w, A.Adj w u ∧ A.Adj w v := by
  have := hA.non u v h h'
  obtain ⟨w, hw⟩ := card_pos.1 (by omega : 0 < #{w | A.Adj w u ∧ A.Adj w v})
  exact ⟨w, by simpa using hw⟩

/-- A strongly regular graph with `l = 0`, `m = 1` is a Moore graph. -/
theorem SRG.moore (hA : SRG A k 0 1) : ErasedVertices.Moore A k where
  tri _ _ _ h1 h2 h3 := hA.no_tri h1 h2 h3
  quad _ _ _ _ h1 h2 h3 h4 := hA.one h1 h2 h3 h4
  deg v := by rw [← hA.deg v]; congr 1; ext; simp [A.adj_comm]
  diam u v h h' := by obtain ⟨w, h1, h2⟩ := hA.ex h h'; exact ⟨w, h1.symm, h2⟩

theorem SRG.moore' (hA : SRG A k 0 1) : HSUnique.Moore A k where
  regular v := by
    rw [← hA.deg v, ← A.card_neighborFinset_eq_degree]; congr 1; ext; simp [A.adj_comm]
  tri h1 h2 h3 := hA.no_tri h1 h2 h3.symm
  ex h h' := hA.ex h h'
  uniq h h1 h2 h3 h4 := (hA.one h1.symm h2 h3.symm h4).resolve_left h

/-- **Erased vertices of a strongly regular graph, Moore graphs included.** -/
theorem restore_all (hA : SRG A k l m) (hB : SRG B k l m) (h : Agree A B S)
    (hl : l ≤ M) (hm : m ≤ M) (hD2 : D ≤ 2) (hD : l + 2 ≤ M + D ∨ (l = 0 ∧ m = 1 ∧ M = 1 ∧ D = 0))
    (hS : 2 * (M * (#S + 2)) + (2 - D) * min (2 * l) (#S - 2) + 2 * (D * (#S - 1)) < 4 * k) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) := by
  rcases hD with hD | ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨σ, h1, h2⟩ := restore_whole hB hA (fun u v hu hv => (h u v hu hv).symm) hl hm hD hD2 hS
    exact ⟨σ, h1, fun u v => (h2 u v).symm⟩
  · by_cases h3 : #S ≤ 3
    · exact restore_three hA hB h h3
    obtain ⟨v, -⟩ := card_pos.1 (by omega : 0 < #S)
    have : Nonempty V := ⟨v⟩
    by_cases h6 : k ≤ 6
    · exact absurd hA.moore' (HSUnique.no_four_five_six (by omega) h6)
    · exact ErasedVertices.restore_unique hA.moore hB.moore (by omega) (by omega) h

/-- At degree 57: any 111 erased vertices. -/
theorem restore_57 (hA : SRG A 57 0 1) (hB : SRG B 57 0 1) (h : Agree A B S) (hS : #S ≤ 111) :
    ∃ σ : Equiv.Perm V, (∀ u ∉ S, σ u = u) ∧ ∀ u v, A.Adj u v ↔ B.Adj (σ u) (σ v) :=
  restore_all hA hB h (M := 1) (D := 0) (by norm_num) le_rfl (by norm_num)
    (.inr ⟨rfl, rfl, rfl, rfl⟩) (by simp; omega)

end PairCounts
