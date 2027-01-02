import HamExp.Main

/-! The theorems in the form used by `UNIFORM_PATHS_LEAN_20270102`, with `C = 10 ^ 47`, `a = 12`, `b = 8`. -/
open Finset
namespace HamExp

/-- A `d`-regular graph on `n` vertices whose other eigenvalues are at most `(1 - δ) d` in absolute
value has a Hamilton cycle if `d ≥ 10 ^ 47 δ ^ (-12) (log n) ^ 8`. -/
theorem spectral_ham (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (δ : ℝ) (hG : G.IsRegularOfDegree d) (h0 : 0 < δ) (h1 : δ < 1)
    (hs : ∀ f : V → ℝ, ∑ x, f x = 0 →
      |∑ x, ∑ y, if G.Adj x y then f x * f y else 0| ≤ (1 - δ) * d * ∑ x, f x ^ 2)
    (h : 10 ^ 47 * (1 / δ) ^ 12 * (Real.log (Fintype.card V)) ^ 8 ≤ d) : G.IsHamiltonian := by
  have := Fintype.card_pos (α := V)
  by_cases hn : Fintype.card V = 1
  · intro h2; exact absurd hn h2
  · exact ham_spectral (by omega) hG h0 h1 hs h

/-- The same for a graph with a two-colouring `c`, apart from the eigenvalue `-d`. -/
theorem spectral_ham_bip (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) (d : ℕ) (δ : ℝ) (hG : G.IsRegularOfDegree d)
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) (h0 : 0 < δ) (h1 : δ < 1)
    (hs : ∀ f : V → ℝ, (∀ i, ∑ x with c x = i, f x = 0) →
      |∑ x, ∑ y, if G.Adj x y then f x * f y else 0| ≤ (1 - δ) * d * ∑ x, f x ^ 2)
    (h : 10 ^ 47 * (1 / δ) ^ 12 * (Real.log (Fintype.card V)) ^ 8 ≤ d) : G.IsHamiltonian := by
  have := Fintype.card_pos (α := V)
  by_cases hn : Fintype.card V = 1
  · intro h2; exact absurd hn h2
  · exact ham_spectral_bip c (by omega) hG hc h0 h1 hs h

/-- as in `UniformPaths/Main.lean` -/
def SpectralHam (a b : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (δ : ℝ), G.IsRegularOfDegree d → 0 < δ → δ < 1 →
    (∀ f : V → ℝ, ∑ x, f x = 0 →
      |∑ x, ∑ y, if G.Adj x y then f x * f y else 0| ≤ (1 - δ) * d * ∑ x, f x ^ 2) →
    C * (1 / δ) ^ a * (Real.log (Fintype.card V)) ^ b ≤ d → G.IsHamiltonian

/-- as in `UniformPaths/Main.lean` -/
def SpectralHamBip (a b : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) (d : ℕ) (δ : ℝ), G.IsRegularOfDegree d →
    (∀ x y, G.Adj x y → c x ≠ c y) → 0 < δ → δ < 1 →
    (∀ f : V → ℝ, (∀ i, ∑ x with c x = i, f x = 0) →
      |∑ x, ∑ y, if G.Adj x y then f x * f y else 0| ≤ (1 - δ) * d * ∑ x, f x ^ 2) →
    C * (1 / δ) ^ a * (Real.log (Fintype.card V)) ^ b ≤ d → G.IsHamiltonian

theorem spectralHam : SpectralHam 12 8 := ⟨10 ^ 47, by norm_num, fun V _ _ _ G _ => spectral_ham V G⟩
theorem spectralHamBip : SpectralHamBip 12 8 := ⟨10 ^ 47, by norm_num, fun V _ _ _ G _ => spectral_ham_bip V G⟩

end HamExp

#print axioms HamExp.spectralHam
#print axioms HamExp.spectralHamBip
