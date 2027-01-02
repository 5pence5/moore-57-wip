import HamExp.Good
import HamExp.Split

/-! Statement of the cutting theorem. To be proved in `HamExp/Cut.lean`. -/
open Finset
namespace HamExp

/-- Cut both sides of a nearly regular bipartite graph with an eigenvalue gap into `2 ^ r` parts of
size `n`, so that all pairs of parts are good. `K` is an absolute constant. -/
def CutParts (K : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {β δ η : ℝ} {m n r p : ℕ} {X Y : Finset V},
    X.card = m → Y.card = m → Disjoint X Y →
    (∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y) → (∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y) →
    0 < β → 0 < δ → δ ≤ 1 → 0 < η → η ≤ 1 →
    2 ^ r * n ≤ m → m < 2 ^ r * (n + 1) →
    (∀ f g : V → ℝ, |∑ x ∈ X, ∑ y ∈ Y, f x * (ad G x y - β) * g y|
      ≤ (1 - δ) * (β * m) * (√(∑ x ∈ X, f x ^ 2) * √(∑ y ∈ Y, g y ^ 2))) →
    (∀ x ∈ X, |(dg G x Y : ℝ) - β * m| ≤ η / 8 * (β * m)) →
    (∀ y ∈ Y, |(dg G y X : ℝ) - β * m| ≤ η / 8 * (β * m)) →
    8 * (Fintype.card V) ^ 2 < 4 ^ p →
    K * p ≤ δ ^ 2 * η ^ 2 * (β * n) →
    ∃ P Q : Fin (2 ^ r) → Finset V,
      (∀ i, P i ⊆ X) ∧ (∀ i, Q i ⊆ Y) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
      (∀ i j, Good G β (δ / 2) η n (P i) (Q j)) ∧
      (∀ v i, |√(dg G v (P i) : ℝ) - rho ^ r * √(dg G v X : ℝ)| ≤ 10 * √p) ∧
      (∀ v i, |√(dg G v (Q i) : ℝ) - rho ^ r * √(dg G v Y : ℝ)| ≤ 10 * √p)

end HamExp
