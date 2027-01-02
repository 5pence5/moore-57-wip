import PairCounts.Free

/-! # Incomplete pair counts, and distances between code words -/
namespace PairCounts
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
variable {X ι κ : Type*} [Fintype X] [Fintype ι] [Fintype κ]

/-- If two subfamilies of sets cover the same points of `Y` and share no index, both are large. -/
private lemma big {N : ι → Finset X} {Y : Finset X} {M n : ℕ}
    (hM : ∀ i j, i ≠ j → #(N i ∩ Y ∩ (N j ∩ Y)) ≤ M) (hn : ∀ i, n ≤ #(N i ∩ Y))
    {A B : Finset ι} (hd : Disjoint A B) (hA : A.Nonempty)
    (h : ∀ y ∈ Y, #{i ∈ A | y ∈ N i} = #{i ∈ B | y ∈ N i}) : n ≤ #B * M := by
  obtain ⟨a, ha⟩ := hA
  refine (hn a).trans (le_trans (card_le_card (t := B.biUnion fun b => N a ∩ Y ∩ (N b ∩ Y)) ?_)
    (card_biUnion_le_card_mul _ _ _ fun b hb =>
      hM a b fun e => (disjoint_left.1 hd ha (e ▸ hb))))
  intro y hy
  obtain ⟨h1, h2⟩ := mem_inter.1 hy
  have : 0 < #{i ∈ B | y ∈ N i} := by
    rw [← h y h2]; exact card_pos.2 ⟨a, mem_filter.2 ⟨ha, h1⟩⟩
  obtain ⟨b, hb⟩ := card_pos.1 this
  obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
  exact mem_biUnion.2 ⟨b, hb1, mem_inter.2 ⟨hy, mem_inter.2 ⟨hb2, h2⟩⟩⟩

/-- **Incomplete data.** Only the counts of pairs that meet a set `Y` of points are needed, if
every set has enough points in `Y`. -/
theorem unique_partial {N : ι → Finset X} {N' : κ → Finset X} {M n : ℕ} (Y : Finset X)
    (h : ∀ x, ∀ y ∈ Y, #{i | x ∈ N i ∧ y ∈ N i} = #{j | x ∈ N' j ∧ y ∈ N' j})
    (hM : ∀ i j, i ≠ j → #(N i ∩ Y ∩ (N j ∩ Y)) ≤ M) (hn : ∀ i, n ≤ #(N i ∩ Y))
    (h0 : ∀ j, (N' j ∩ Y).Nonempty) (hm : M * (Fintype.card ι + 2) < 2 * n) :
    ∃ σ : κ ≃ ι, ∀ j, N' j = N (σ j) := by
  obtain ⟨σ, hσ⟩ := unique_free (N := fun i => N i ∩ Y) (N' := fun j => N' j ∩ Y) (M := M) (n := n)
    (fun x y => by
      have := h x y
      by_cases hx : x ∈ Y <;> by_cases hy : y ∈ Y <;>
        simp_all [T, ← filter_and]) hM hn h0 hm
  refine ⟨σ, fun j => ?_⟩
  have key : ∀ x, ∀ y ∈ Y, #{i | x ∈ N i ∧ y ∈ N i} = #{i | x ∈ N' (σ.symm i) ∧ y ∈ N i} := by
    intro x y hy
    rw [h x y hy]
    refine card_bij (fun j _ => σ j) ?_ (fun _ _ _ _ e => σ.injective e)
      fun i hi => ⟨σ.symm i, ?_, by simp⟩
    · intro j hj
      have e := congrArg (y ∈ ·) (hσ j)
      simp only [mem_inter, hy, and_true, eq_iff_iff] at e
      simpa [← e] using hj
    · have e := congrArg (y ∈ ·) (hσ (σ.symm i))
      simp only [mem_inter, hy, and_true, eq_iff_iff, Equiv.apply_symm_apply] at e
      simpa [e] using hi
  have main : ∀ x i, x ∈ N' (σ.symm i) ↔ x ∈ N i := by
    intro x
    let A : Finset ι := {i | x ∈ N i ∧ x ∉ N' (σ.symm i)}
    let B : Finset ι := {i | x ∉ N i ∧ x ∈ N' (σ.symm i)}
    have dAB : Disjoint A B := disjoint_left.2 fun i h1 h2 => by simp [A, B] at h1 h2; exact h2.1 h1.1
    have e : ∀ y ∈ Y, #{i ∈ A | y ∈ N i} = #{i ∈ B | y ∈ N i} := by
      intro y hy
      have k := key x y hy
      let C : Finset ι := {i | (x ∈ N i ∧ x ∈ N' (σ.symm i)) ∧ y ∈ N i}
      have k1 : #{i | x ∈ N i ∧ y ∈ N i} = #{i ∈ A | y ∈ N i} + #C := by
        rw [← card_union_of_disjoint]
        · congr 1; ext i; simp [A, C]; tauto
        · exact disjoint_left.2 fun i h1 h2 => by simp [A, C] at h1 h2; tauto
      have k2 : #{i | x ∈ N' (σ.symm i) ∧ y ∈ N i} = #{i ∈ B | y ∈ N i} + #C := by
        rw [← card_union_of_disjoint]
        · congr 1; ext i; simp [B, C]; tauto
        · exact disjoint_left.2 fun i h1 h2 => by simp [B, C] at h1 h2; tauto
      omega
    have hc : #A + #B ≤ Fintype.card ι := by
      rw [← card_union_of_disjoint dAB]; exact card_le_univ _
    have both : A = ∅ ∧ B = ∅ := by
      by_contra hne
      have n0 : 0 < n := by omega
      have : A.Nonempty ∧ B.Nonempty := by
        rcases A.eq_empty_or_nonempty with a | a <;> rcases B.eq_empty_or_nonempty with b | b
        · exact absurd ⟨a, b⟩ hne
        · have := big hM hn dAB.symm b fun y hy => (e y hy).symm
          rw [a] at this; simp at this; omega
        · have := big hM hn dAB a e
          rw [b] at this; simp at this; omega
        · exact ⟨a, b⟩
      have h1 := big hM hn dAB this.1 e
      have h2 := big hM hn dAB.symm this.2 fun y hy => (e y hy).symm
      have : (#A + #B) * M ≤ Fintype.card ι * M := Nat.mul_le_mul_right _ hc
      nlinarith
    intro i
    have h1 : i ∉ A := by rw [both.1]; simp
    have h2 : i ∉ B := by rw [both.2]; simp
    simp [A, B] at h1 h2
    tauto
  ext x
  have := main x (σ j); simpa using this

private lemma two {α : Type*} [Fintype α] (u v z : α → Bool) (hz : ∀ i, z i = false) :
    2 * #{i | u i = true ∧ v i = true} + hammingDist u v = hammingDist u z + hammingDist v z := by
  simp only [hammingDist, card_filter, mul_sum, ← sum_add_distrib, hz]
  refine sum_congr rfl fun i _ => ?_
  cases u i <;> cases v i <;> simp

/-- **Words determined by their distances.** `c x` are words that include the zero word, and column
`i` is the set of `x` with a one in place `i`. If every column has at least `n` ones, two columns
share at most `M`, and `M (m + 2) < 2 n`, then any words `c'` of any length with the same distances,
also with a zero word at `o` and without zero columns, are the same up to the order of the places. -/
theorem words_unique {c : X → ι → Bool} {c' : X → κ → Bool} {M n : ℕ} (o : X)
    (ho : ∀ i, c o i = false) (ho' : ∀ j, c' o j = false)
    (hd : ∀ x y, hammingDist (c x) (c y) = hammingDist (c' x) (c' y))
    (hn : ∀ i, n ≤ #{x | c x i = true})
    (hM : ∀ i j, i ≠ j → #{x | c x i = true ∧ c x j = true} ≤ M)
    (h0 : ∀ j, ∃ x, c' x j = true) (hm : M * (Fintype.card ι + 2) < 2 * n) :
    ∃ σ : κ ≃ ι, ∀ x j, c' x j = c x (σ j) := by
  obtain ⟨σ, hσ⟩ := unique_free (N := fun i => ({x | c x i = true} : Finset X))
    (N' := fun j => ({x | c' x j = true} : Finset X)) (M := M) (n := n)
    (fun x y => by
      have h1 := two (c x) (c y) (c o) ho
      have h2 := two (c' x) (c' y) (c' o) ho'
      have a := hd x y; have b := hd x o; have d := hd y o
      simp only [T, ← filter_and, mem_filter, mem_univ, true_and]
      omega)
    (fun i j hij => by rw [← filter_and]; exact hM i j hij) hn
    (fun j => by obtain ⟨x, hx⟩ := h0 j; exact ⟨x, by simpa using hx⟩) hm
  refine ⟨σ, fun x j => ?_⟩
  have := congrArg (x ∈ ·) (hσ j)
  simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
  exact Bool.eq_iff_iff.2 this
end PairCounts
