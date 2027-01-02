import Mathlib
/-! # Countable graphs

Definition 1.3 of D. Conlon, J. Fox, B. Sudakov and Y. Zhao, *Which graphs can be counted in `C₄`-free graphs?*, arXiv:2106.03261 -/
set_option linter.unusedSectionVars false
namespace Countable
open Finset Classical

/-- No cycle of length four: two different points have at most one common neighbour. -/
def NoFour {V : Type*} (G : SimpleGraph V) : Prop := ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b

/-- Definition 1.3 of Conlon, Fox, Sudakov and Zhao. The number of points is `n`, and `√n ^ 3 = n^(3/2)`. The weights `H` form a symmetric matrix, so they
are a function of unordered pairs. If `G` is close to `H` in the cut norm, then `G` has at least as many homomorphic copies of `F` as `H` predicts, up to `ε`,
also when every point `w` of `F` has to go to a given set `A w`. -/
def IsCountable {W : Type} [Fintype W] (F : SimpleGraph W) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (H : Sym2 V → ℝ), NoFour G →
    (∀ l, 0 ≤ H l ∧ H l ≤ 1) →
    (∀ A B : Finset V, |(((A ×ˢ B).filter fun q => G.Adj q.1 q.2).card : ℝ) / √(Fintype.card V) ^ 3 -
      (∑ x ∈ A, ∑ y ∈ B, H s(x, y)) / (Fintype.card V : ℝ) ^ 2| ≤ δ) →
    ∀ A : W → Finset V,
      (∑ φ ∈ Fintype.piFinset A, ∏ l ∈ F.edgeFinset, H (l.map φ)) / (Fintype.card V : ℝ) ^ Fintype.card W - ε ≤
      ((Fintype.piFinset A).filter fun φ => ∀ u v, F.Adj u v → G.Adj (φ u) (φ v)).card /
        ((Fintype.card V : ℝ) ^ Fintype.card W / √(Fintype.card V) ^ F.edgeFinset.card)

/-- A check of the definition: a single line is countable. -/
theorem line_countable : IsCountable (⊤ : SimpleGraph (Fin 2)) := by
  intro ε ε0
  refine ⟨ε, ε0, fun V _ G H _ _ hd A => ?_⟩
  have he : ∀ I : Fintype (⊤ : SimpleGraph (Fin 2)).edgeSet, @SimpleGraph.edgeFinset _ ⊤ I = {s(0, 1)} := fun I => by
    ext l; induction l with | mk u v => ?_
    fin_cases u <;> fin_cases v <;> simp
  simp only [he, prod_singleton]
  let e : (Fin 2 → V) ≃ V × V := finTwoArrowEquiv V
  have m : ∀ q : V × V, e.symm q ∈ Fintype.piFinset A ↔ q ∈ A 0 ×ˢ A 1 := fun q => by simp [e, Fintype.mem_piFinset, finTwoArrowEquiv]
  have h1 : ∑ φ ∈ Fintype.piFinset A, H (s(0, 1).map φ) = ∑ x ∈ A 0, ∑ y ∈ A 1, H s(x, y) := by
    rw [← sum_product']
    refine sum_equiv e (fun φ => by rw [← m, Equiv.symm_apply_apply]) fun φ _ => by simp [e, finTwoArrowEquiv]
  have h2 : ((Fintype.piFinset A).filter fun φ => ∀ u v, (⊤ : SimpleGraph (Fin 2)).Adj u v → G.Adj (φ u) (φ v)).card = ((A 0 ×ˢ A 1).filter fun q => G.Adj q.1 q.2).card := by
    refine card_equiv e fun φ => ?_
    rw [mem_filter, mem_filter, ← m, Equiv.symm_apply_apply]
    refine and_congr Iff.rfl ⟨fun h => h 0 1 (by simp), fun h u v uv => ?_⟩
    fin_cases u <;> fin_cases v <;> first | exact (uv rfl).elim | exact h | exact h.symm
  have h3 := (abs_le.1 (hd (A 0) (A 1))).1
  rw [card_singleton, pow_one, Fintype.card_fin]
  have h4 : (Fintype.card V : ℝ) ^ 2 / √(Fintype.card V) = √(Fintype.card V) ^ 3 := by
    rcases (Real.sqrt_nonneg (Fintype.card V : ℝ)).eq_or_lt with h | h
    · have : (Fintype.card V : ℝ) = 0 := (Real.sqrt_eq_zero (Nat.cast_nonneg _)).1 h.symm
      simp [this]
    · rw [div_eq_iff h.ne']
      have := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V)
      calc _ = (√(Fintype.card V : ℝ) ^ 2) ^ 2 := by rw [this]
        _ = _ := by ring
  rw [h4]
  have g : (∑ φ ∈ Fintype.piFinset A, H (s(0, 1).map φ)) / (Fintype.card V : ℝ) ^ 2 - ε ≤
      ((Fintype.piFinset A).filter fun φ => ∀ u v, (⊤ : SimpleGraph (Fin 2)).Adj u v → G.Adj (φ u) (φ v)).card / √(Fintype.card V) ^ 3 := by
    rw [h1, h2]; linarith
  convert g

end Countable
