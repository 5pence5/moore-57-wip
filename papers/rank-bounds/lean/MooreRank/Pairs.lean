import MooreRank.Gram
/-! # Corrected products of two vectors, and their pairing -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

def wedge (x y : V → K3) : Matrix V V K3 := vecMulVec x y - vecMulVec y x
/-- the same, kept only on the edges -/
def edgePart (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → K3) : Matrix V V K3 :=
  of fun p q => A G p q * (x p * y q - y p * x q)
/-- the corrected product -/
def E (G : SimpleGraph V) [DecidableRel G.Adj] (ξ η : V → K3) : Matrix V V K3 :=
  wedge ξ η + edgePart G (N G *ᵥ ξ) (N G *ᵥ η)
/-- number of edges, weighted by `f` and `g` -/
def e (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → K3) : K3 := f ⬝ᵥ (A G *ᵥ g)

theorem wedge_apply (x y : V → K3) (p q : V) : wedge x y p q = x p * y q - y p * x q := rfl
theorem wedge_T (x y : V → K3) : (wedge x y)ᵀ = -wedge x y := by
  ext p q; simp [wedge_apply]; ring
theorem edgePart_T (x y : V → K3) : (edgePart G x y)ᵀ = -edgePart G x y := by
  ext p q; simp only [edgePart, transpose_apply, of_apply, Matrix.neg_apply, A_symm q p]; ring
theorem E_T (ξ η : V → K3) : (E G ξ η)ᵀ = -E G ξ η := by
  rw [E, transpose_add, wedge_T, edgePart_T]; abel

theorem N_wedge (x y : V → K3) : N G * wedge x y * N G = wedge (N G *ᵥ x) (N G *ᵥ y) := by
  have h : ∀ z : V → K3, z ᵥ* N G = N G *ᵥ z := fun z => by rw [← mulVec_transpose, N_T]
  simp only [wedge, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul, h]

theorem e_symm (f g : V → K3) : e G f g = e G g f := by
  rw [e, e, dotProduct_mulVec, ← mulVec_transpose, A_T, dotProduct_comm]
theorem e_sum (f g : V → K3) : e G f g = ∑ p, ∑ q, A G p q * (f p * g q) := by
  simp only [e, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem gram_add_left (X X' Y : Matrix V V K3) : gram G (X + X') Y = gram G X Y + gram G X' Y := by
  simp only [gram, Matrix.add_apply, add_mul, sum_add_distrib]
theorem gram_add_right (X Y Y' : Matrix V V K3) : gram G X (Y + Y') = gram G X Y + gram G X Y' := by
  simp only [gram, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, mul_add, sum_add_distrib]
theorem gram_trace (X Y : Matrix V V K3) : gram G X Y = trace (Xᵀ * (N G * Y * N G)) := by
  rw [gram, trace]
  simp only [diag_apply, Matrix.mul_apply (M := Xᵀ), transpose_apply]
  exact sum_comm
theorem gram_symm (X Y : Matrix V V K3) : gram G X Y = gram G Y X := by
  rw [gram_trace, gram_trace, ← trace_transpose]
  simp only [transpose_mul, transpose_transpose, N_T]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

section
variable (hG : Moore G k) [Nonempty V] (hk : (k : K3) = 0)
include hG hk

/-- a flow on the edges is an eigenvector -/
theorem flow {u : Matrix V V K3} (hT : uᵀ = -u) (hs : ∀ p q, ¬ G.Adj p q → u p q = 0)
    (h0 : ∀ p, ∑ q, u p q = 0) {p q : V} (hpq : G.Adj p q) : (N G * u * N G) p q = -u p q := by
  have hT' : ∀ a b, u b a = -u a b := fun a b => congrFun (congrFun hT a) b
  have h0' : ∀ q, ∑ p, u p q = 0 := fun q => by
    simp only [hT' q, sum_neg_distrib, h0, neg_zero]
  have h1 : J V * u = 0 := by ext a b; simp [Matrix.mul_apply, h0']
  have h2 : u * J V = 0 := by ext a b; simp [Matrix.mul_apply, h0]
  have h3 : N G * u * N G = A G * u * A G - A G * u - u * A G + u := by
    have : N G * u = A G * u - u := by
      unfold N; rw [Matrix.add_mul, h1, Matrix.sub_mul, Matrix.one_mul, add_zero]
    rw [this]; unfold N
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc _ u (J V), h2]
    simp; abel
  have h4 : (A G * u) p q = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun r _ => ?_
    by_cases h : G.Adj p r
    · rw [hs r q fun h' => hG.tri h h' hpq.symm, mul_zero]
    · simp [h]
  have h5 : (u * A G) p q = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun r _ => ?_
    by_cases h : G.Adj r q
    · rw [hs p r fun h' => hG.tri h' h hpq.symm, zero_mul]
    · simp [h]
  have h6 : (A G * u * A G) p q = -u q p := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, sum_mul]
    have : ∀ s r, A G p r * u r s * A G s q = (if r = q then u q s else 0) +
        (if s = p then u r p else 0) - if r = q then if s = p then u q p else 0 else 0 := by
      intro s r
      by_cases hr : r = q
      · subst hr
        by_cases hp : s = p
        · subst hp; simp [hpq]
        · by_cases h : G.Adj r s
          · simp [hpq, h.symm, hp]
          · simp [hs r s h, hp]
      · by_cases hp : s = p
        · subst hp
          by_cases h : G.Adj s r
          · simp [hpq, h, hr]
          · simp [hs r s (fun h' => h h'.symm), hr]
        · simp only [hr, hp, ite_false, add_zero, sub_zero]
          by_cases h1 : G.Adj p r
          · by_cases h2 : G.Adj s q
            · rw [hs r s, mul_zero, zero_mul]
              intro h3
              have hrq : r ≠ q := hr
              exact hp (hG.uniq hrq h3.symm h2 h1 hpq)
            · simp [h2]
          · simp [h1]
    simp only [this, sum_add_distrib, sum_sub_distrib]
    simp [h0, h0']
  rw [h3, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, h4, h5, h6, hT' p q]
  generalize u p q = x; revert x; decide

theorem A_mulVec_N (ξ : V → K3) : A G *ᵥ (N G *ᵥ ξ) = N G *ᵥ ξ := by
  rw [mulVec_mulVec, AN hG hk]

theorem edgePart_flow (ξ η : V → K3) (p : V) :
    ∑ q, edgePart G (N G *ᵥ ξ) (N G *ᵥ η) p q = 0 := by
  have h : ∀ ξ : V → K3, ∑ q, A G p q * (N G *ᵥ ξ) q = (N G *ᵥ ξ) p := fun ξ =>
    congrFun (A_mulVec_N hG hk ξ) p
  calc ∑ q, edgePart G (N G *ᵥ ξ) (N G *ᵥ η) p q
      = (N G *ᵥ ξ) p * ∑ q, A G p q * (N G *ᵥ η) q -
        (N G *ᵥ η) p * ∑ q, A G p q * (N G *ᵥ ξ) q := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun q _ => by simp only [edgePart, of_apply]; ring
    _ = 0 := by rw [h, h]; ring

/-- A matrix supported on the edges is orthogonal to every corrected product. -/
theorem gram_edge {f : Matrix V V K3} (hf : ∀ p q, ¬ G.Adj p q → f p q = 0) (ζ τ : V → K3) :
    gram G f (E G ζ τ) = 0 := by
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases h : G.Adj p q
  · rw [E, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, N_wedge,
      flow hG hk (edgePart_T _ _) (fun a b hab => by simp [edgePart, hab])
        (edgePart_flow hG hk ζ τ) h]
    simp [edgePart, h, wedge_apply]
  · rw [hf p q h, zero_mul]

/-- **The pairing of two corrected products.** -/
theorem gram_E (ξ η ζ τ : V → K3) : gram G (E G ξ η) (E G ζ τ) =
    -((ξ ⬝ᵥ N G *ᵥ ζ) * (η ⬝ᵥ N G *ᵥ τ) - (ξ ⬝ᵥ N G *ᵥ τ) * (η ⬝ᵥ N G *ᵥ ζ)
      + e G ((N G *ᵥ ξ) * (N G *ᵥ ζ)) ((N G *ᵥ η) * (N G *ᵥ τ))
      - e G ((N G *ᵥ ξ) * (N G *ᵥ τ)) ((N G *ᵥ η) * (N G *ᵥ ζ))) := by
  have h1 : gram G (E G ξ η) (E G ζ τ) = gram G (wedge ξ η) (E G ζ τ) := by
    conv_lhs => rw [E]
    rw [gram_add_left, gram_edge hG hk (f := edgePart G _ _) (fun a b hab => by simp [edgePart, hab]),
      add_zero]
  have h2 : gram G (wedge ξ η) (wedge ζ τ) =
      2 * ((ξ ⬝ᵥ N G *ᵥ ζ) * (η ⬝ᵥ N G *ᵥ τ) - (ξ ⬝ᵥ N G *ᵥ τ) * (η ⬝ᵥ N G *ᵥ ζ)) := by
    rw [gram, N_wedge]
    simp only [wedge_apply]
    have : ∀ a b c d : V → K3, ∑ p, ∑ q, a p * b q * (c p * d q) = (a ⬝ᵥ c) * (b ⬝ᵥ d) :=
      fun a b c d => by
        simp only [dotProduct, sum_mul_sum]
        exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
    have hc : ∀ f : V → V → K3, ∑ p, ∑ q, (f p q + f q p) = 2 * ∑ p, ∑ q, f p q := fun f => by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun p q => f q p), two_mul]
    rw [← this, ← this, ← sum_sub_distrib]
    simp only [← sum_sub_distrib]
    rw [← hc]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have h3 : gram G (wedge ξ η) (edgePart G (N G *ᵥ ζ) (N G *ᵥ τ)) =
      2 * (e G ((N G *ᵥ ξ) * (N G *ᵥ ζ)) ((N G *ᵥ η) * (N G *ᵥ τ))
      - e G ((N G *ᵥ ξ) * (N G *ᵥ τ)) ((N G *ᵥ η) * (N G *ᵥ ζ))) := by
    rw [gram_symm, gram, N_wedge, e_sum, e_sum, ← sum_sub_distrib]
    simp only [edgePart, wedge_apply, of_apply, ← sum_sub_distrib, Pi.mul_apply]
    have hc : ∀ f : V → V → K3, ∑ p, ∑ q, (f p q + f q p) = 2 * ∑ p, ∑ q, f p q := fun f => by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun p q => f q p), two_mul]
    rw [← hc]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [A_symm q p]; ring
  rw [h1]
  conv_lhs => rw [E]
  rw [gram_add_right, h2, h3]
  have : (2 : K3) = -1 := by decide
  rw [this]; ring

end
end MooreRank
