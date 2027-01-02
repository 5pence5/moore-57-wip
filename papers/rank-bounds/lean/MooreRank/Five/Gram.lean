import MooreRank.Gram
/-! # Moore graphs over `ZMod 5` and the corrected pairing on symmetric products -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank.Five
open Matrix Finset MooreRank

abbrev K5 := ZMod 5
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

abbrev A (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V K5 := G.adjMatrix K5
abbrev J (V : Type*) : Matrix V V K5 := of fun _ _ => 1
/-- `B = A - 2 I` over the field with five elements -/
def B (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V K5 := A G - 2

theorem A_symm (p q : V) : A G p q = A G q p := by simp [G.adj_comm]
theorem A_T : (A G)ᵀ = A G := by ext p q; exact A_symm _ _
theorem two_apply (p q : V) : (2 : Matrix V V K5) p q = if p = q then 2 else 0 := by
  rw [show (2 : Matrix V V K5) = (2 : K5) • 1 by rw [← one_add_one_eq_two, ← one_add_one_eq_two, add_smul, one_smul]]
  simp [Matrix.one_apply]
theorem B_apply (p q : V) : B G p q = A G p q - if p = q then 2 else 0 := by
  rw [B, Matrix.sub_apply, two_apply]
theorem B_T : (B G)ᵀ = B G := by
  ext p q; rw [transpose_apply, B_apply, B_apply, A_symm]; simp [eq_comm]
theorem A_apply (p q : V) : A G p q = if G.Adj p q then 1 else 0 := rfl

section
variable (hG : Moore G k) [Nonempty V] (hk : (k : K5) = 2)
include hG hk

theorem A_sq : A G * A G = J V - A G + 1 := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [A_apply, mul_ite, mul_one, mul_zero, sub_apply, Matrix.add_apply, of_apply,
    Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    have h := hG.regular p
    have : ∀ x, (if G.Adj x p then (if G.Adj p x then (1 : K5) else 0) else 0) =
        if G.Adj p x then 1 else 0 := fun x => by
      by_cases h : G.Adj p x <;> simp [h, G.adj_comm]
    simp only [this, sum_boole]
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h
    rw [h, hk]; simp; decide
  · by_cases hA : G.Adj p q
    · have : ∀ x, (if G.Adj x q then (if G.Adj p x then (1 : K5) else 0) else 0) = 0 := fun x => by
        split_ifs with h1 h2
        · exact (hG.tri h2 h1 hA.symm).elim
        all_goals rfl
      simp [this, hA, hpq]
    · obtain ⟨w, h1, h2⟩ := hG.ex hpq hA
      rw [sum_eq_single w]
      · simp [h1.symm, h2, hA, hpq]
      · intro x _ hx
        split_ifs with h3 h4
        · exact absurd (hG.uniq hpq h4.symm h3 h1 h2) hx
        all_goals rfl
      · simp

theorem row (p : V) : ∑ q, A G p q = 2 := by
  have h := hG.regular p
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h
  simp [A_apply, h, hk]
theorem A_1 : A G *ᵥ (1 : V → K5) = 2 := by
  ext p; have := row hG hk p; simpa [mulVec, dotProduct] using this
theorem B_1 : B G *ᵥ (1 : V → K5) = 0 := by
  ext p
  have := row hG hk p
  simp only [mulVec, dotProduct, B_apply, Pi.one_apply, mul_one, sum_sub_distrib, this]; simp
theorem card_V : (Fintype.card V : K5) = 0 := by
  rw [hG.card]; push_cast; rw [hk]; decide
theorem BB : B G * B G = J V := by
  have h : A G * 2 = A G + A G := by rw [mul_two]
  have h' : 2 * A G = A G + A G := by rw [two_mul]
  unfold B
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, A_sq hG hk, h, h']
  ext p q
  simp only [Matrix.sub_apply, Matrix.add_apply, of_apply,
    show (2 : Matrix V V K5) * 2 = 2 + 2 from mul_two _, two_apply, Matrix.one_apply]
  generalize A G p q = x
  split_ifs <;> revert x <;> decide
end

/-! ## The pairing -/

/-- `∑ X p q (B Y B) p q` -/
def gram (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Matrix V V K5) : K5 :=
  ∑ p, ∑ q, X p q * (B G * Y * B G) p q

theorem gram_rank {R S : Type*} [Fintype R] [Fintype S] (X : R → Matrix V V K5)
    (Y : S → Matrix V V K5) (hX : ∀ r, (X r)ᵀ = X r) (hY : ∀ s, (Y s)ᵀ = Y s) :
    2 * (of fun r s => gram G (X r) (Y s)).rank ≤ (B G).rank * ((B G).rank + 1) := by
  obtain ⟨d, hd, P, Q, h⟩ : ∃ d, (B G).rank = d ∧ ∃ (P : Matrix V (Fin d) K5)
    (Q : Matrix (Fin d) V K5), B G = P * Q := ⟨_, rfl, exists_factor _⟩
  rw [hd]
  let X' := fun r => Pᵀ * X r * P
  let Y' := fun s => Q * Y s * Qᵀ
  have hX' : ∀ r, (X' r)ᵀ = X' r := fun r => by
    simp only [X', transpose_mul, hX, transpose_transpose]; simp [Matrix.mul_assoc]
  have hY' : ∀ s, (Y' s)ᵀ = Y' s := fun s => by
    simp only [Y', transpose_mul, hY, transpose_transpose]; simp [Matrix.mul_assoc]
  have e1 : ∀ r s, gram G (X r) (Y s) = ∑ a, ∑ b, X' r a b * Y' s a b := fun r s => by
    have h1 : B G * Y s * B G = P * Y' s * Pᵀ := by
      have h0 : B G = Qᵀ * Pᵀ := by rw [← transpose_mul, ← h, B_T]
      calc B G * Y s * B G = P * Q * Y s * (Qᵀ * Pᵀ) := by rw [← h, ← h0]
        _ = _ := by simp only [Y', Matrix.mul_assoc]
    have h2 : gram G (X r) (Y s) = trace ((X r)ᵀ * (P * Y' s * Pᵀ)) := by
      rw [← h1, gram, trace]
      simp only [diag_apply, Matrix.mul_apply (M := (X r)ᵀ), transpose_apply]
      exact sum_comm
    have h3 : ∑ a, ∑ b, X' r a b * Y' s a b = trace ((X' r)ᵀ * Y' s) := by
      rw [trace]
      simp only [diag_apply, Matrix.mul_apply (M := (X' r)ᵀ), transpose_apply]
      exact sum_comm
    rw [h2, h3]
    simp only [X', transpose_mul, transpose_transpose]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  let I := {x : Fin d × Fin d // x.1 ≠ x.2 ∧ (x.1 : ℕ) < x.2}
  have e2 : (of fun r s => gram G (X r) (Y s)) =
      (of fun r => Sum.elim (fun x : I => 2 * X' r x.1.1 x.1.2) (fun a : Fin d => X' r a a)) *
        (of (Sum.elim (fun (x : I) s => Y' s x.1.1 x.1.2) (fun (a : Fin d) s => Y' s a a))) := by
    ext r s
    simp only [of_apply, e1, Matrix.mul_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    let f : Fin d × Fin d → K5 := fun x =>
      if x.1 ≠ x.2 ∧ (x.1 : ℕ) < x.2 then X' r x.1 x.2 * Y' s x.1 x.2 else 0
    let g : Fin d × Fin d → K5 := fun x => if x.1 = x.2 then X' r x.1 x.2 * Y' s x.1 x.2 else 0
    have h4 : ∀ x : Fin d × Fin d, X' r x.1 x.2 * Y' s x.1 x.2 = f x + f x.swap + g x := by
      rintro ⟨a, b⟩
      have hx := congrFun (congrFun (hX' r) a) b
      have hy := congrFun (congrFun (hY' s) a) b
      simp only [transpose_apply] at hx hy
      rcases lt_trichotomy a b with hab | rfl | hab
      · simp [f, g, hab.ne, hab, hab.le, hab.not_gt]
      · simp [f, g]
      · simp [f, g, hab.ne, hab.ne', hab, hab.le, hab.not_gt, hx, hy]
    have h5 : ∑ x : Fin d × Fin d, f x.swap = ∑ x, f x :=
      (Equiv.prodComm (Fin d) (Fin d)).sum_comp f
    have h6 : ∑ x, g x = ∑ a, X' r a a * Y' s a a := by
      rw [Fintype.sum_prod_type]; simp [g]
    rw [← Fintype.sum_prod_type' (f := fun a b => X' r a b * Y' s a b), sum_congr rfl
      (fun x _ => h4 x), sum_add_distrib, sum_add_distrib, h5, h6, ← two_mul, mul_sum]
    congr 1
    simp only [f, mul_ite, mul_zero]
    rw [← sum_filter, sum_subtype (p := fun x : Fin d × Fin d => x.1 ≠ x.2 ∧ (x.1 : ℕ) < x.2) _
      (by intro x; simp only [mem_filter, mem_univ, true_and])]
    exact sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  have e3 := two_card_lt (fun a b : Fin d => a ≠ b) (fun _ _ h => h.symm) (fun a h => h rfl)
    (fun a => (a : ℕ)) Fin.val_injective
  have e4 : (univ.filter fun x : Fin d × Fin d => x.1 ≠ x.2).card + d = d * d := by
    have := offDiag_card (univ : Finset (Fin d))
    rw [show (univ.filter fun x : Fin d × Fin d => x.1 ≠ x.2) = univ.offDiag by ext; simp, this]
    simp only [card_univ, Fintype.card_fin]
    exact Nat.sub_add_cancel (Nat.le_mul_self d)
  have e5 : (of fun r s => gram G (X r) (Y s)).rank ≤ Fintype.card I + d := by
    rw [e2]
    refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
    rw [Fintype.card_sum, Fintype.card_fin]
  have e6 : 2 * Fintype.card I + d = d * d := by rw [← e4, ← e3]
  nlinarith

/-! ## Corrected products -/

def sym (x y : V → K5) : Matrix V V K5 := vecMulVec x y + vecMulVec y x
theorem sym_apply (x y : V → K5) (p q : V) : sym x y p q = x p * y q + y p * x q := rfl
theorem sym_T (x y : V → K5) : (sym x y)ᵀ = sym x y := by
  ext p q; simp [sym_apply]; ring
theorem B_sym (x y : V → K5) : B G * sym x y * B G = sym (B G *ᵥ x) (B G *ᵥ y) := by
  have h : ∀ z : V → K5, z ᵥ* B G = B G *ᵥ z := fun z => by rw [← mulVec_transpose, B_T]
  simp only [sym, Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul, h]

/-- row sums of `x p * y q + y p * x q` over the edges -/
def t (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → K5) : V → K5 :=
  x * (A G *ᵥ y) + y * (A G *ᵥ x)
/-- minus the inverse of `A`, applied to `t` -/
def sg (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → K5) : V → K5 := fun p =>
  -((A G *ᵥ t G x y) p + t G x y p + 2 * ∑ q, t G x y q)
/-- the correction, supported on the edges -/
def cor (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → K5) : Matrix V V K5 :=
  of fun p q => A G p q * (3 * (x p * y q + y p * x q) + 3 * (sg G x y p + sg G x y q))
def E (G : SimpleGraph V) [DecidableRel G.Adj] (ξ η : V → K5) : Matrix V V K5 :=
  sym ξ η + cor G (B G *ᵥ ξ) (B G *ᵥ η)
def e (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → K5) : K5 := f ⬝ᵥ (A G *ᵥ g)

theorem cor_T (x y : V → K5) : (cor G x y)ᵀ = cor G x y := by
  ext p q; simp only [cor, transpose_apply, of_apply, A_symm q p]; ring
theorem E_T (ξ η : V → K5) : (E G ξ η)ᵀ = E G ξ η := by rw [E, transpose_add, sym_T, cor_T]
theorem e_symm (f g : V → K5) : e G f g = e G g f := by
  rw [e, e, dotProduct_mulVec, ← mulVec_transpose, A_T, dotProduct_comm]
theorem e_sum (f g : V → K5) : e G f g = ∑ p, ∑ q, A G p q * (f p * g q) := by
  simp only [e, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
theorem gram_add_left (X X' Y : Matrix V V K5) : gram G (X + X') Y = gram G X Y + gram G X' Y := by
  simp only [gram, Matrix.add_apply, add_mul, sum_add_distrib]
theorem gram_add_right (X Y Y' : Matrix V V K5) : gram G X (Y + Y') = gram G X Y + gram G X Y' := by
  simp only [gram, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, mul_add, sum_add_distrib]
theorem gram_trace (X Y : Matrix V V K5) : gram G X Y = trace (Xᵀ * (B G * Y * B G)) := by
  rw [gram, trace]
  simp only [diag_apply, Matrix.mul_apply (M := Xᵀ), transpose_apply]
  exact sum_comm
theorem gram_symm (X Y : Matrix V V K5) : gram G X Y = gram G Y X := by
  rw [gram_trace, gram_trace, ← trace_transpose]
  simp only [transpose_mul, transpose_transpose, B_T]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

section
variable (hG : Moore G k) [Nonempty V] (hk : (k : K5) = 2)
include hG

/-- a symmetric matrix on the edges, read back on an edge -/
theorem read {f : Matrix V V K5} (hT : fᵀ = f) (hs : ∀ p q, ¬ G.Adj p q → f p q = 0)
    {p q : V} (hpq : G.Adj p q) :
    (B G * f * B G) p q = ∑ r, f p r + ∑ r, f q r + 3 * f p q := by
  have hT' : ∀ a b, f b a = f a b := fun a b => congrFun (congrFun hT a) b
  have h3 : B G * f * B G = A G * f * A G - 2 • (A G * f) - 2 • (f * A G) + 4 • f := by
    unfold B
    have e1 : ∀ X : Matrix V V K5, X * 2 = 2 • X := fun X => by rw [mul_two, two_smul]
    have e2 : ∀ X : Matrix V V K5, 2 * X = 2 • X := fun X => by rw [two_mul, two_smul]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, e1, e2, smul_sub, smul_smul,
      Matrix.smul_mul]
    abel
  have h4 : (A G * f) p q = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun r _ => ?_
    by_cases h : G.Adj p r
    · rw [hs r q fun h' => hG.tri h h' hpq.symm, mul_zero]
    · simp [h]
  have h5 : (f * A G) p q = 0 := by
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun r _ => ?_
    by_cases h : G.Adj r q
    · rw [hs p r fun h' => hG.tri h' h hpq.symm, zero_mul]
    · simp [h]
  have h6 : (A G * f * A G) p q = ∑ r, f p r + ∑ r, f q r - f p q := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, sum_mul]
    have : ∀ s r, A G p r * f r s * A G s q = (if r = q then f q s else 0) +
        (if s = p then f r p else 0) - if r = q then if s = p then f q p else 0 else 0 := by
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
    simp [hT' p]; ring
  rw [h3]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, h4, h5, h6]
  simp; ring

include hk
theorem A_sg (x y : V → K5) : A G *ᵥ sg G x y = -t G x y := by
  have h : sg G x y = -(A G *ᵥ t G x y + t G x y + (2 * ∑ q, t G x y q) • (1 : V → K5)) := by
    ext p; simp [sg]
  rw [h, mulVec_neg, mulVec_add, mulVec_add, mulVec_smul, A_1 hG hk, mulVec_mulVec, A_sq hG hk,
    add_mulVec, sub_mulVec, one_mulVec]
  congr 1
  ext p
  have : (J V *ᵥ t G x y) p = ∑ q, t G x y q := by simp [mulVec, dotProduct]
  simp only [Pi.add_apply, Pi.sub_apply, this, Pi.smul_apply, smul_eq_mul, Pi.ofNat_apply]
  generalize ∑ q, t G x y q = z; generalize (A G *ᵥ t G x y) p = z'
  have h5 : (5 : K5) = 0 := by decide
  linear_combination z * h5

theorem cor_sum (x y : V → K5) (p : V) : ∑ q, cor G x y p q = sg G x y p := by
  have h1 : ∑ q, cor G x y p q = 3 * (x p * ∑ q, A G p q * y q + y p * ∑ q, A G p q * x q) +
      3 * (sg G x y p * ∑ q, A G p q + ∑ q, A G p q * sg G x y q) := by
    simp only [mul_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by simp only [cor, of_apply]; ring
  have h2 : ∑ q, A G p q * sg G x y q = -t G x y p := congrFun (A_sg hG hk x y) p
  have h3 : x p * ∑ q, A G p q * y q + y p * ∑ q, A G p q * x q = t G x y p := rfl
  rw [h1, h2, h3, row hG hk]
  have h5 : (5 : K5) = 0 := by decide
  linear_combination (sg G x y p) * h5

/-- A matrix supported on the edges is orthogonal to every corrected product. -/
theorem gram_edge {f : Matrix V V K5} (hf : ∀ p q, ¬ G.Adj p q → f p q = 0) (ζ τ : V → K5) :
    gram G f (E G ζ τ) = 0 := by
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases h : G.Adj p q
  · rw [E, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, B_sym,
      read hG (cor_T _ _) (fun a b hab => by simp [cor, hab]) h, cor_sum hG hk, cor_sum hG hk]
    simp only [cor, of_apply, sym_apply, A_apply, h, ite_true]
    have h5 : (5 : K5) = 0 := by decide
    linear_combination (f p q * (2 * ((B G *ᵥ ζ) p * (B G *ᵥ τ) q + (B G *ᵥ τ) p * (B G *ᵥ ζ) q)
      + 2 * (sg G (B G *ᵥ ζ) (B G *ᵥ τ) p + sg G (B G *ᵥ ζ) (B G *ᵥ τ) q))) * h5
  · rw [hf p q h, zero_mul]

/-- **The pairing of two corrected products.** -/
theorem gram_E (ξ η ζ τ : V → K5) : gram G (E G ξ η) (E G ζ τ) =
    2 * ((ξ ⬝ᵥ B G *ᵥ ζ) * (η ⬝ᵥ B G *ᵥ τ) + (ξ ⬝ᵥ B G *ᵥ τ) * (η ⬝ᵥ B G *ᵥ ζ))
      + e G ((B G *ᵥ ξ) * (B G *ᵥ ζ)) ((B G *ᵥ η) * (B G *ᵥ τ))
      + e G ((B G *ᵥ ξ) * (B G *ᵥ τ)) ((B G *ᵥ η) * (B G *ᵥ ζ))
      + t G (B G *ᵥ ξ) (B G *ᵥ η) ⬝ᵥ sg G (B G *ᵥ ζ) (B G *ᵥ τ) := by
  have h1 : gram G (E G ξ η) (E G ζ τ) = gram G (sym ξ η) (E G ζ τ) := by
    conv_lhs => rw [E]
    rw [gram_add_left, gram_edge hG hk (f := cor G _ _) (fun a b hab => by simp [cor, hab]),
      add_zero]
  have hc : ∀ f : V → V → K5, ∑ p, ∑ q, (f p q + f q p) = 2 * ∑ p, ∑ q, f p q := fun f => by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun p q => f q p), two_mul]
  have h2 : gram G (sym ξ η) (sym ζ τ) =
      2 * ((ξ ⬝ᵥ B G *ᵥ ζ) * (η ⬝ᵥ B G *ᵥ τ) + (ξ ⬝ᵥ B G *ᵥ τ) * (η ⬝ᵥ B G *ᵥ ζ)) := by
    rw [gram, B_sym]
    simp only [sym_apply]
    have : ∀ a b c d : V → K5, ∑ p, ∑ q, a p * b q * (c p * d q) = (a ⬝ᵥ c) * (b ⬝ᵥ d) :=
      fun a b c d => by
        simp only [dotProduct, sum_mul_sum]
        exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
    rw [← this, ← this, ← sum_add_distrib]
    simp only [← sum_add_distrib]
    rw [← hc]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have h3 : ∀ x y z w : V → K5, ∑ p, ∑ q, cor G z w p q * (x p * y q + y p * x q) =
      e G (x * z) (y * w) + e G (x * w) (y * z) + t G x y ⬝ᵥ sg G z w := fun x y z w => by
    have a1 : ∑ p, ∑ q, cor G z w p q * (x p * y q + y p * x q) =
        3 * (2 * (e G (x * z) (y * w) + e G (x * w) (y * z))) +
        3 * (2 * (t G x y ⬝ᵥ sg G z w)) := by
      have a2 : t G x y ⬝ᵥ sg G z w =
          ∑ p, ∑ q, A G p q * (x p * y q + y p * x q) * sg G z w p := by
        simp only [dotProduct, ← sum_mul]
        refine sum_congr rfl fun p _ => ?_
        congr 1
        simp only [t, Pi.add_apply, Pi.mul_apply, mulVec, dotProduct, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun q _ => by ring
      rw [a2, e_sum, e_sum, ← sum_add_distrib]
      simp only [← sum_add_distrib]
      rw [← hc, ← hc, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      simp only [cor, of_apply, Pi.mul_apply, A_symm q p]; ring
    rw [a1]
    have h5 : (5 : K5) = 0 := by decide
    linear_combination (e G (x * z) (y * w) + e G (x * w) (y * z) + t G x y ⬝ᵥ sg G z w) * h5
  rw [h1]
  conv_lhs => rw [E]
  rw [gram_add_right, h2, gram_symm, gram, B_sym]
  simp only [sym_apply]
  rw [h3]; ring

end
end MooreRank.Five
