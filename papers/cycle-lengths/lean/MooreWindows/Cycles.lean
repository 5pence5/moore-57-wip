import MooreWindows.CycleMeaning
import MooreWindows.Through3248
import MooreWindows.ShortHamilton

/-! # Paper 9, Theorem 1.1

Every possible length occurs in a degree-57 Moore graph.
The two longest cycles are also proved separately in ShortHamilton.
-/

namespace MooreWindows.Short.Moore
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V)

theorem allCycles (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 3250) : HasCycle G n := by
  by_cases h : n ≤ 3248
  · exact G.through3248 n lo h
  rcases show n = 3249 ∨ n = 3250 by omega with rfl|rfl
  · exact G.topTwo.1
  · exact G.topTwo.2

/-- The possible lengths are exactly 5 to 3250, inclusive. -/
theorem spectrum (n : ℕ) : HasCycle G n ↔ 5 ≤ n ∧ n ≤ 3250 := by
  constructor
  · rintro ⟨C,rfl⟩
    exact C.bounds
  · exact fun h => G.allCycles _ h.1 h.2

/-- A statement expressed solely in terms of the original neighbourhoods. -/
theorem allPolygons (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 3250) :
    ∃ f : ℕ → V, f n = f 0 ∧ (∀ i < n, f (i+1) ∈ G.N (f i)) ∧
      ∀ i j, i < j → j < n → f i ≠ f j := by
  obtain ⟨C,rfl⟩ := G.allCycles n lo hi
  obtain ⟨f,h,e,d,_⟩ := C.tour
  exact ⟨f,h,fun i _ => e i,d⟩

end MooreWindows.Short.Moore
