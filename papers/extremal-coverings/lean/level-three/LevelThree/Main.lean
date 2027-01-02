import LevelThree.Boundary

open Finset Matrix

namespace LevelThree

set_option linter.unusedSectionVars false

/-- A signed bipartite graph meeting the level 3 floor.
`P` are the points, `L` the lines, `M` the signed incidence matrix:
every point has `k` lines, every line has `l` points, there is no 4-cycle
(so the girth is at least six), and `M Mᵀ M = (k+l-1) M`, which says that every
eigenvalue of the signed graph has square `0` or `k+l-1`. -/
structure IsLevelThree {P L : Type*} [Fintype P] [Fintype L] (k l : ℕ)
    (M : Matrix P L ℤ) : Prop where
  entry : ∀ p b, M p b = 0 ∨ M p b = 1 ∨ M p b = -1
  row : ∀ p, #{b | M p b ≠ 0} = k
  col : ∀ b, #{p | M p b ≠ 0} = l
  girth : ∀ p p' b b', p ≠ p' → M p b ≠ 0 → M p' b ≠ 0 → M p b' ≠ 0 → M p' b' ≠ 0 → b = b'
  cubic : M * Mᵀ * M = ((k : ℤ) + l - 1) • M

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The boundary matrix from `(j+1)`-subsets to `j`-subsets. -/
def bdLevel (V : Type*) [Fintype V] [LinearOrder V] (j : ℕ) :
    Matrix {A : Finset V // #A = j} {B : Finset V // #B = j + 1} ℤ :=
  fun A B => bd A.1 B.1

lemma sum_level {f : Finset V → ℤ} (j : ℕ) (h : ∀ A, #A ≠ j → f A = 0) :
    ∑ A : {A : Finset V // #A = j}, f A.1 = ∑ A, f A := by
  have h1 : ∑ A : {A : Finset V // #A = j}, f A.1 = ∑ A ∈ univ.filter (fun A : Finset V => #A = j), f A :=
    (Finset.sum_subtype (univ.filter (fun A : Finset V => #A = j)) (by simp) f).symm
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  split_ifs with hA
  · rfl
  · exact (h A hA).symm

lemma card_of_bd {A B : Finset V} (h : bd A B ≠ 0) : #B = #A + 1 := by
  obtain ⟨x, hx, rfl⟩ := bd_ne_zero_iff.1 h
  exact card_insert_of_notMem hx

lemma bdLevel_cubic (j : ℕ) :
    bdLevel V j * (bdLevel V j)ᵀ * bdLevel V j = (Fintype.card V : ℤ) • bdLevel V j := by
  ext A B
  have h := congrFun (congrFun (bd_cubic (V := V)) A.1) B.1
  rw [Matrix.smul_apply] at h ⊢
  change _ = (Fintype.card V : ℤ) • bd A.1 B.1
  rw [← h]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, bdLevel]
  rw [sum_level (f := fun C => (∑ D : {B : Finset V // #B = j + 1}, bd A.1 D.1 * bd C D.1) *
    bd C B.1) j]
  · refine Finset.sum_congr rfl fun C _ => ?_
    congr 1
    refine sum_level (f := fun D => bd A.1 D * bd C D) (j + 1) fun D hD => ?_
    by_contra hc
    have := card_of_bd (left_ne_zero_of_mul hc)
    have := A.2
    omega
  · intro C hC
    by_contra hc
    have := card_of_bd (right_ne_zero_of_mul hc)
    have := B.2
    omega

theorem bdLevel_isLevelThree (k j : ℕ) (hV : Fintype.card V = k + j) :
    IsLevelThree k (j + 1) (bdLevel V j) where
  entry A B := by
    by_cases h : bd A.1 B.1 = 0
    · exact Or.inl h
    · obtain ⟨x, hx, hB⟩ := bd_ne_zero_iff.1 h
      right
      change bd A.1 B.1 = 1 ∨ bd A.1 B.1 = -1
      rw [← hB, bd_of_insert hx]
      exact neg_one_pow_eq_or ℤ _
  row A := by
    have hk : #(univ \ A.1) = k := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hV, A.2]; omega
    rw [← hk]
    symm
    refine card_bij (fun x hx => ⟨insert x A.1, by
      rw [card_insert_of_notMem (by simpa using hx), A.2]⟩) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and]
      exact bd_ne_zero_iff.2 ⟨x, by simpa using hx, rfl⟩
    · intro x hx y hy hxy
      have h1 : insert x A.1 = insert y A.1 := congrArg Subtype.val hxy
      have h2 : x ∈ insert y A.1 := h1 ▸ mem_insert_self x _
      have hx' : x ∉ A.1 := by simpa using hx
      simpa [hx'] using h2
    · intro B hB
      obtain ⟨x, hx, h⟩ := bd_ne_zero_iff.1 (mem_filter.1 hB).2
      exact ⟨x, by simpa using hx, Subtype.ext h⟩
  col B := by
    rw [← B.2]
    symm
    refine card_bij (fun x hx => ⟨B.1.erase x, by rw [card_erase_of_mem hx, B.2]; rfl⟩) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and]
      exact bd_ne_zero_iff.2 ⟨x, by simp, insert_erase hx⟩
    · intro x hx y hy hxy
      have h1 : B.1.erase x = B.1.erase y := congrArg Subtype.val hxy
      by_contra hne
      have h2 : x ∈ B.1.erase y := mem_erase.2 ⟨hne, hx⟩
      rw [← h1] at h2
      simp at h2
    · intro A hA
      obtain ⟨x, hx, h⟩ := bd_ne_zero_iff.1 (mem_filter.1 hA).2
      exact ⟨x, by rw [← h]; exact mem_insert_self x _, Subtype.ext (by
        change B.1.erase x = A.1
        rw [← h, erase_insert hx])⟩
  girth A A' B B' hne h1 h2 h3 h4 := by
    have key : ∀ C : {B : Finset V // #B = j + 1}, bd A.1 C.1 ≠ 0 → bd A'.1 C.1 ≠ 0 →
        C.1 = A.1 ∪ A'.1 := by
      intro C hC hC'
      obtain ⟨x, hx, h⟩ := bd_ne_zero_iff.1 hC
      obtain ⟨y, hy, h'⟩ := bd_ne_zero_iff.1 hC'
      symm
      refine eq_of_subset_of_card_le (union_subset (h ▸ subset_insert _ _)
        (h' ▸ subset_insert _ _)) ?_
      rw [C.2]
      have hss : A.1 ⊂ A.1 ∪ A'.1 := by
        refine ssubset_of_subset_of_ne subset_union_left fun he => hne ?_
        have : A'.1 ⊆ A.1 := by rw [he]; exact subset_union_right
        exact Subtype.ext (eq_of_subset_of_card_le this (by rw [A.2, A'.2])).symm
      have := card_lt_card hss
      have := A.2
      omega
    exact Subtype.ext ((key B h1 h2).trans (key B' h3 h4).symm)
  cubic := by
    rw [bdLevel_cubic, hV]; congr 1; push_cast; ring

/-- **Every pair of degrees occurs at level 3.** No prime power condition is needed. -/
theorem exists_levelThree (k l : ℕ) (hl : 1 ≤ l) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (M : Matrix P L ℤ),
      IsLevelThree k l M ∧ Fintype.card P = (k + l - 1).choose (l - 1) ∧
        Fintype.card L = (k + l - 1).choose l := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  refine ⟨_, _, inferInstance, inferInstance, bdLevel (Fin (k + j)) j,
    bdLevel_isLevelThree k j (by simp), ?_, ?_⟩
  · simp
  · simp [← add_assoc]

end LevelThree
