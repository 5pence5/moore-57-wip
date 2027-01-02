import LevelThree.Bounds

/-! Smallest examples of degrees four and five. -/

namespace LevelThree

set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000

/-- Boolean test that no two rows share two columns. -/
def rectFree {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun p => (List.finRange n).all fun b => M p b == 0 ||
    (List.finRange n).all fun p' => p == p' || (M p' b == 0 ||
      (List.finRange n).all fun b' => b == b' || (M p b' == 0 || M p' b' == 0))

lemma rectFree_spec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} (h : rectFree M = true)
    (p p' b b' : Fin n) (hp : p ≠ p') (h1 : M p b ≠ 0) (h2 : M p' b ≠ 0) (h3 : M p b' ≠ 0)
    (h4 : M p' b' ≠ 0) : b = b' := by
  simp only [rectFree, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq] at h
  have h5 := (((h p b).resolve_left h1 p').resolve_left hp).resolve_left h2 b'
  exact h5.resolve_right (by simp [h3, h4])

/-- A level 3 example with `21` points and `21` lines. -/
def ex21Rows : List (List ℤ) := [
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1],
  [-1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0],
  [0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1],
  [0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0],
  [0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1],
  [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]]

def ex21 : Matrix (Fin 21) (Fin 21) ℤ := fun i j => ((ex21Rows.getD i []).getD j 0)

theorem ex21_isLevelThree : IsLevelThree 4 4 ex21 where
  entry := by
    have h : ∀ x : Fin 21 × Fin 21, ex21 x.1 x.2 = 0 ∨ ex21 x.1 x.2 = 1 ∨ ex21 x.1 x.2 = -1 := by
      decide +kernel
    exact fun p b => h (p, b)
  row := by decide +kernel
  col := by decide +kernel
  girth := rectFree_spec (by decide +kernel)
  cubic := by decide +kernel

/-- A level 3 example with `27` points and `27` lines. -/
def ex27Rows : List (List ℤ) := [
  [-1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1],
  [-1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0],
  [0, -1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0],
  [-1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  [0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0],
  [0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1],
  [-1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 0, 0, -1, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, -1, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, -1, -1]]

def ex27 : Matrix (Fin 27) (Fin 27) ℤ := fun i j => ((ex27Rows.getD i []).getD j 0)

theorem ex27_isLevelThree : IsLevelThree 5 5 ex27 where
  entry := by
    have h : ∀ x : Fin 27 × Fin 27, ex27 x.1 x.2 = 0 ∨ ex27 x.1 x.2 = 1 ∨ ex27 x.1 x.2 = -1 := by
      decide +kernel
    exact fun p b => h (p, b)
  row := by decide +kernel
  col := by decide +kernel
  girth := rectFree_spec (by decide +kernel)
  cubic := by decide +kernel

/-- `n` is the smallest number of points of a level 3 example of degree `k`. -/
def IsSmallest (k n : ℕ) : Prop :=
  (∃ M : Matrix (Fin n) (Fin n) ℤ, IsLevelThree k k M) ∧
    ∀ (P L : Type) [Fintype P] [Fintype L] [Nonempty P] (M : Matrix P L ℤ),
      IsLevelThree k k M → n ≤ Fintype.card P

theorem smallest_three : IsSmallest 3 10 := by
  classical
  refine ⟨?_, fun P L _ _ _ M h => h.three_min⟩
  obtain ⟨P, L, _, _, M, h, hP, hL⟩ := exists_levelThree 3 3 (by norm_num)
  have hP : Fintype.card P = 10 := by rw [hP]; decide
  have hL : Fintype.card L = 10 := by rw [hL]; decide
  exact ⟨_, h.reindex (Fintype.equivFinOfCardEq hP) (Fintype.equivFinOfCardEq hL)⟩

theorem smallest_four : IsSmallest 4 21 := by
  classical
  exact ⟨⟨_, ex21_isLevelThree⟩, fun P L _ _ _ M h => h.four_min⟩

theorem smallest_five : IsSmallest 5 27 := by
  classical
  exact ⟨⟨_, ex27_isLevelThree⟩, fun P L _ _ _ M h => h.five_min⟩

end LevelThree
