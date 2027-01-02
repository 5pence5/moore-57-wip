import Gibbs.Main

/-! The definition is not empty: complete graphs have classical parameters `(1, 1, 0, n-1)`. -/
namespace Gibbs
open Finset

lemma dist_complete {n : ℕ} (u v : Fin n) : (⊤ : SimpleGraph (Fin n)).dist u v = if u = v then 0 else 1 := by
  split_ifs with h
  · subst h; simp
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr h

example (n : ℕ) : IsClassical (⊤ : SimpleGraph (Fin (n + 2))) 1 1 0 (n + 1) := by
  classical
  refine ⟨SimpleGraph.connected_top, fun u v => ?_, ⟨0, 1, ?_⟩, fun u v => ?_, fun u v => ?_⟩
  · rw [dist_complete]; split_ifs <;> simp
  · rw [dist_complete, ite_eq_right (by simp)]
  · by_cases h : u = v
    · subst h
      have : (univ.filter fun w => (⊤ : SimpleGraph (Fin (n + 2))).Adj u w ∧
          (⊤ : SimpleGraph (Fin (n + 2))).dist u w = (⊤ : SimpleGraph (Fin (n + 2))).dist u u + 1)
          = univ.erase u := by
        ext w; simp [dist_complete]; tauto
      have c := congrArg card this
      rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin] at c
      have c' : ((n + 2 - 1 : ℕ) : ℝ) = (qn 1 1 - qn 1 ((⊤ : SimpleGraph (Fin (n + 2))).dist u u))
          * (↑n + 1 - 0 * qn 1 ((⊤ : SimpleGraph (Fin (n + 2))).dist u u)) := by simp
      rw [← c', ← c]; congr!
    · have e : (⊤ : SimpleGraph (Fin (n + 2))).dist u v = 1 := by rw [dist_complete, ite_eq_right h]
      rw [e]
      have c : ((univ : Finset (Fin (n + 2))).filter fun w => (⊤ : SimpleGraph (Fin (n + 2))).Adj v w ∧
          (⊤ : SimpleGraph (Fin (n + 2))).dist u w = 1 + 1) = ∅ := filter_eq_empty_iff.mpr (by
        intro w _ hw
        have := hw.2
        rw [dist_complete] at this; split_ifs at this; omega)
      have c' := congrArg card c
      rw [card_empty] at c'
      have z : ((0 : ℕ) : ℝ) = (qn 1 1 - qn 1 1) * (↑n + 1 - 0 * qn 1 1) := by simp
      rw [← z, ← c']; congr!
  · by_cases h : u = v
    · subst h
      rw [SimpleGraph.dist_self]
      have c : ((univ : Finset (Fin (n + 2))).filter fun w => (⊤ : SimpleGraph (Fin (n + 2))).Adj u w ∧
          (⊤ : SimpleGraph (Fin (n + 2))).dist u w + 1 = 0) = ∅ := filter_eq_empty_iff.mpr (by intro w _ hw; omega)
      have c' := congrArg card c
      rw [card_empty] at c'
      have z : ((0 : ℕ) : ℝ) = qn 1 0 * (1 + 0 * qn 1 (0 - 1)) := by simp
      rw [← z, ← c']; congr!
    · have e : (⊤ : SimpleGraph (Fin (n + 2))).dist u v = 1 := by rw [dist_complete, ite_eq_right h]
      have : (univ.filter fun w => (⊤ : SimpleGraph (Fin (n + 2))).Adj v w ∧
          (⊤ : SimpleGraph (Fin (n + 2))).dist u w + 1 = 1) = {u} := by
        ext w; simp only [mem_filter, mem_univ, true_and, mem_singleton, dist_complete]
        constructor
        · rintro ⟨_, h2⟩; by_contra h3; rw [ite_eq_right (Ne.symm h3)] at h2; omega
        · rintro rfl; exact ⟨fun h3 => h h3.symm, by simp⟩
      have c := congrArg card this
      rw [card_singleton] at c
      have z : ((1 : ℕ) : ℝ) = qn 1 1 * (1 + 0 * qn 1 (1 - 1)) := by simp
      rw [e, ← z, ← c]; congr!

end Gibbs
