import Covers.Spec

/-!
# Covers with fibres of two vertices: the antipodal map and the signed form
-/

open Finset

set_option linter.unusedSectionVars false

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {rel : V → V → Prop} [DecidableRel rel] {k a μ : ℕ}

/-- `σ` sends each vertex to the other vertex of its fibre. -/
structure Anti (G : SimpleGraph V) (rel : V → V → Prop) (σ : V → V) : Prop where
  ne : ∀ x, σ x ≠ x
  iff : ∀ x y, rel x y ↔ y = x ∨ y = σ x
  invol : ∀ x, σ (σ x) = x
  /-- of `z` and `σ z` exactly one is a neighbour of `x` -/
  flip : ∀ x z, z ≠ x → z ≠ σ x → (G.Adj x (σ z) ↔ ¬ G.Adj x z)
  na : ∀ x, ¬ G.Adj x (σ x)

lemma Cover.exists_anti (h : Cover G rel k a μ) (hr : ∀ x, (fib rel x).card = 2) :
    ∃ σ, Anti G rel σ := by
  have h1 : ∀ x, ∃ y, y ≠ x ∧ fib rel x = {x, y} := by
    intro x
    obtain ⟨u, v, huv, e⟩ := card_eq_two.mp (hr x)
    have hx : x ∈ fib rel x := by simpa using h.refl x
    rw [e] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨v, huv.symm, e⟩
    · exact ⟨u, huv, by rw [e, pair_comm]⟩
  choose σ h2 h3 using h1
  have iff : ∀ x y, rel x y ↔ y = x ∨ y = σ x := by
    intro x y
    have : y ∈ fib rel x ↔ y ∈ ({x, σ x} : Finset V) := by rw [h3 x]
    simpa using this
  have invol : ∀ x, σ (σ x) = x := by
    intro x
    have : rel (σ x) x := h.symm ((iff x (σ x)).mpr (Or.inr rfl))
    rcases (iff _ _).mp this with q | q
    · exact absurd q.symm (h2 x)
    · exact q.symm
  refine ⟨σ, h2, iff, invol, ?_, fun x => h.na ((iff _ _).mpr (Or.inr rfl))⟩
  intro x z hz1 hz2
  have nr : ¬ rel x z := fun q => by rcases (iff _ _).mp q with q | q <;> contradiction
  constructor
  · intro q1 q2
    exact h2 z (h.uniq q1 q2 (h.symm ((iff _ _).mpr (Or.inr rfl))))
  · intro q
    obtain ⟨w, h4, h5⟩ := h.ex x z nr
    rcases (iff _ _).mp h4 with rfl | rfl
    · exact absurd h5 q
    · exact h5

namespace Anti

variable {σ : V → V} (s : Anti G rel σ)
include s

lemma inj : Function.Injective σ := fun x y q => by rw [← s.invol x, q, s.invol]

/-- `σ` keeps adjacency. -/
lemma adj_iff (x y : V) : G.Adj (σ x) (σ y) ↔ G.Adj x y := by
  by_cases h1 : y = x
  · subst h1; simp
  by_cases h2 : y = σ x
  · subst h2; rw [s.invol, G.adj_comm]
  have h3 : x ≠ σ y := fun q => h2 (by rw [q, s.invol])
  rw [s.flip (σ x) y h2 (by rw [s.invol]; exact h1), G.adj_comm (σ x) y, s.flip y x (Ne.symm h1) h3, not_not,
    G.adj_comm]

/-- The sign of a pair: 0 in a fibre, 1 on an edge, -1 otherwise. -/
def sg (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → V) (x y : V) : ℝ :=
  (if G.Adj x y then 1 else 0) - (if G.Adj x (σ y) then 1 else 0)

lemma sg_adj {x y : V} (e : G.Adj x y) : sg G σ x y = 1 := by
  have h1 : y ≠ σ x := fun q => s.na x (q ▸ e)
  simp [sg, e, s.flip x y e.ne' h1]

lemma sg_self (x : V) : sg G σ x x = 0 := by simp [sg, s.na]

lemma sg_ge (x y : V) : -1 ≤ sg G σ x y := by
  unfold sg; split_ifs <;> norm_num

/-- The quadratic form of `g - g ∘ σ` in terms of signs. -/
lemma form (g : V → ℝ) :
    ∑ x, ∑ y, (if G.Adj x y then (g x - g (σ x)) * (g y - g (σ y)) else 0)
      = 2 * ∑ x, ∑ y, g x * g y * sg G σ x y := by
  let e : V ≃ V := ⟨σ, σ, s.invol, s.invol⟩
  have H : ∀ x, ∑ y, (if G.Adj x y then (g y - g (σ y)) else 0) = ∑ y, g y * sg G σ x y := by
    intro x
    have : ∑ y, (if G.Adj x y then g (σ y) else 0) = ∑ y, (if G.Adj x (σ y) then g y else 0) := by
      rw [← Equiv.sum_comp e]
      refine sum_congr rfl fun y _ => ?_
      simp [e, s.invol]
    have h2 : ∀ y, (if G.Adj x y then (g y - g (σ y)) else 0) =
        (if G.Adj x y then g y else 0) - (if G.Adj x y then g (σ y) else 0) := by
      intro y; split_ifs <;> ring
    simp_rw [h2]
    rw [sum_sub_distrib, this, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    unfold sg; split_ifs <;> ring
  have h1 : ∀ x, ∑ y, (if G.Adj x y then (g x - g (σ x)) * (g y - g (σ y)) else 0)
      = g x * (∑ y, g y * sg G σ x y) - g (σ x) * ∑ y, g y * sg G σ x y := by
    intro x
    rw [← H, ← sub_mul, mul_sum]
    refine sum_congr rfl fun y _ => by split_ifs <;> ring
  have h3 : ∑ x, g (σ x) * ∑ y, g y * sg G σ x y = - ∑ x, g x * ∑ y, g y * sg G σ x y := by
    rw [← Equiv.sum_comp e, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    change g (σ (σ x)) * ∑ y, g y * sg G σ (σ x) y = _
    rw [s.invol, ← mul_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    have a1 := s.adj_iff x (σ y)
    have a2 := s.adj_iff x y
    rw [s.invol] at a1
    unfold sg
    simp only [a1, a2]; ring
  simp_rw [h1]
  rw [sum_sub_distrib, h3, sub_neg_eq_add, two_mul]
  simp_rw [mul_sum, mul_assoc]

lemma norm (g : V → ℝ) (hg : ∀ x, g x * g (σ x) = 0) :
    ∑ x, (g x - g (σ x)) ^ 2 = 2 * ∑ x, g x ^ 2 := by
  let e : V ≃ V := ⟨σ, σ, s.invol, s.invol⟩
  have h1 : ∑ x, g (σ x) ^ 2 = ∑ x, g x ^ 2 := Equiv.sum_comp e fun x => g x ^ 2
  have h2 : ∀ x, (g x - g (σ x)) ^ 2 = g x ^ 2 + g (σ x) ^ 2 := by
    intro x; linear_combination -2 * hg x
  simp_rw [h2]; rw [sum_add_distrib, h1]; ring

lemma sum_zero (g : V → ℝ) : ∑ x, (g x - g (σ x)) = 0 := by
  let e : V ≃ V := ⟨σ, σ, s.invol, s.invol⟩
  rw [sum_sub_distrib, sub_eq_zero]; exact (Equiv.sum_comp e g).symm

/-- The signed form is at most `θ |g|²`. -/
lemma upper {θ : ℝ} (hθ : SecondLE G θ) (g : V → ℝ) (hg : ∀ x, g x * g (σ x) = 0) :
    ∑ x, ∑ y, g x * g y * sg G σ x y ≤ θ * ∑ x, g x ^ 2 := by
  have := hθ (fun x => g x - g (σ x)) (s.sum_zero g)
  beta_reduce at this
  rw [s.form, s.norm g hg] at this
  linarith

/-- The signed form is at least `-τ |g|²`. -/
lemma lower (h : Cover G rel k a μ) {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (h1 : θ * τ = k)
    (h2 : θ - τ = a - μ) (g : V → ℝ) (hg : ∀ x, g x * g (σ x) = 0) :
    -τ * ∑ x, g x ^ 2 ≤ ∑ x, ∑ y, g x * g y * sg G σ x y := by
  have := h.lower hθ hτ h1 h2 (fun x => g x - g (σ x)) (s.sum_zero g) (by
    ext x
    have e : univ.filter (fun y => rel x y) = {x, σ x} := by ext y; simp [s.iff]
    simp only [Matrix.mulVec, dotProduct, fibM, Matrix.of_apply, ite_mul, one_mul, zero_mul, Pi.zero_apply]
    rw [← sum_filter, e, sum_pair (s.ne x).symm, s.invol]; ring)
  beta_reduce at this
  rw [s.form, s.norm g hg] at this
  linarith

/-- Two completely joined sets: the signed form of `α 1_X + β 1_M`. -/
lemma two_sets {X M : Finset V} (hd : Disjoint X M) (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Adj x y)
    (hXM : ∀ x ∈ X, ∀ y ∈ M, G.Adj x y) (α β : ℝ) :
    let g : V → ℝ := fun x => (if x ∈ X then α else 0) + (if x ∈ M then β else 0)
    ∑ x, ∑ y, g x * g y * sg G σ x y = α ^ 2 * (X.card * (X.card - 1)) + 2 * α * β * (X.card * M.card)
        + β ^ 2 * ∑ x ∈ M, ∑ y ∈ M, sg G σ x y ∧
      ∑ x, g x ^ 2 = α ^ 2 * X.card + β ^ 2 * M.card := by
  intro g
  have sm : ∀ F : V → ℝ, ∑ x, g x * F x = α * ∑ x ∈ X, F x + β * ∑ x ∈ M, F x := by
    intro F
    simp only [g, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_mem, univ_inter, mul_sum]
  have sX : ∀ x ∈ X, ∑ y ∈ X, sg G σ x y = X.card - 1 := by
    intro x hx
    rw [← add_sum_erase X _ hx, s.sg_self, zero_add,
      sum_congr rfl (fun y hy => s.sg_adj (hX x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm)),
      sum_const, card_erase_of_mem hx, nsmul_eq_mul, mul_one, Nat.cast_sub (card_pos.mpr ⟨x, hx⟩)]
    simp
  have sXM : ∀ x ∈ X, ∑ y ∈ M, sg G σ x y = M.card := by
    intro x hx
    rw [sum_congr rfl (fun y hy => s.sg_adj (hXM x hx y hy))]; simp
  have sMX : ∀ y ∈ M, ∑ x ∈ X, sg G σ y x = X.card := by
    intro y hy
    rw [sum_congr rfl (fun x hx => s.sg_adj (hXM x hx y hy).symm)]; simp
  constructor
  · simp_rw [mul_assoc, ← mul_sum]
    rw [sm]
    simp_rw [sm]
    rw [sum_congr rfl (fun x hx => by rw [sX x hx, sXM x hx] : ∀ x ∈ X, _ = α * ((X.card : ℝ) - 1) + β * M.card),
      sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, sum_congr rfl sMX, sum_const, sum_const, sum_const]
    simp only [nsmul_eq_mul]; ring
  · have : ∀ x, g x ^ 2 = g x * g x := fun x => pow_two _
    simp_rw [this]
    rw [sm]
    have g1 : ∀ x ∈ X, g x = α := fun x hx => by simp [g, hx, disjoint_left.mp hd hx]
    have g2 : ∀ x ∈ M, g x = β := fun x hx => by simp [g, hx, disjoint_right.mp hd hx]
    rw [sum_congr rfl g1, sum_congr rfl g2]; simp; ring

end Anti
end Covers
