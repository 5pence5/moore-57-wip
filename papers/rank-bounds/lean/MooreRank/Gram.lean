import MooreRank.BlockRank
/-! # Moore graphs over `ZMod 3` and the corrected pairing on pairs of vectors -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace MooreRank
open Matrix Finset

/-- A Moore graph of diameter two and degree `k`: `k`-regular, adjacent vertices have no common
neighbour, distinct nonadjacent vertices have exactly one. -/
structure Moore {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) : Prop where
  regular : G.IsRegularOfDegree k
  tri : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False
  ex : ∀ {p q}, p ≠ q → ¬ G.Adj p q → ∃ w, G.Adj w p ∧ G.Adj w q
  uniq : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w'

abbrev K3 := ZMod 3
instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Ordered pairs `p < q` in a symmetric relation are half of all pairs. -/
theorem two_card_lt {α : Type*} [Fintype α] [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] (hs : ∀ a b, r a b → r b a) (hi : ∀ a, ¬ r a a) (e : α → ℕ)
    (he : Function.Injective e) :
    2 * Fintype.card {x : α × α // r x.1 x.2 ∧ e x.1 < e x.2} =
      (univ.filter fun x : α × α => r x.1 x.2).card := by
  rw [Fintype.card_subtype]
  have h1 : (univ.filter fun x : α × α => r x.1 x.2 ∧ e x.1 < e x.2).card =
      (univ.filter fun x : α × α => r x.1 x.2 ∧ e x.2 < e x.1).card := by
    apply card_bij (fun x _ => x.swap)
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨hs _ _ hx.1, hx.2⟩
    · intro x _ y _ h; exact Prod.swap_injective h
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
      exact ⟨x.swap, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hs _ _ hx.1, hx.2⟩,
        Prod.swap_swap x⟩
  rw [two_mul]
  nth_rewrite 2 [h1]
  rw [← card_union_of_disjoint]
  · congr 1; ext x
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases lt_trichotomy (e x.1) (e x.2) with h' | h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact absurd h (by rw [he h']; exact hi _)
      · exact Or.inr ⟨h, h'⟩
  · rw [disjoint_filter]; intro x _ h h'; omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

abbrev A (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V K3 := G.adjMatrix K3
abbrev J (V : Type*) : Matrix V V K3 := of fun _ _ => 1
/-- `N = A - I + J` over the field with three elements -/
def N (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V K3 := A G - 1 + J V

theorem A_symm (p q : V) : A G p q = A G q p := by simp [G.adj_comm]
theorem A_T : (A G)ᵀ = A G := by ext p q; exact A_symm _ _
theorem N_T : (N G)ᵀ = N G := by
  ext p q; simp [N, Matrix.one_apply, G.adj_comm, eq_comm]
theorem A_apply (p q : V) : A G p q = if G.Adj p q then 1 else 0 := rfl

theorem N_apply (p q : V) : N G p q = A G p q - (if p = q then 1 else 0) + 1 := by
  simp [N, Matrix.one_apply]
theorem N_self (p : V) : N G p p = 0 := by simp [N_apply]
theorem N_adj {p q : V} (h : G.Adj p q) : N G p q = -1 := by
  simp [N_apply, h, h.ne]; decide
theorem N_far {p q : V} (h : p ≠ q) (h' : ¬ G.Adj p q) : N G p q = 1 := by
  simp [N_apply, h, h']

section
variable (hG : Moore G k) [Nonempty V] (hk : (k : K3) = 0)
include hG

theorem Moore.card : Fintype.card V = k ^ 2 + 1 := by
  have hc : ∀ p, (∑ x, if G.Adj p x then (1 : ℤ) else 0) = k := fun p => by
    have h := hG.regular p
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h
    rw [sum_boole, h]
  obtain ⟨p⟩ := ‹Nonempty V›
  have h1 : ∀ q, (∑ w, (if G.Adj p w then (1 : ℤ) else 0) * if G.Adj w q then 1 else 0) =
      1 - (if G.Adj p q then 1 else 0) + if p = q then (k : ℤ) - 1 else 0 := fun q => by
    by_cases hpq : p = q
    · subst hpq
      simp only [G.irrefl, ite_true, ite_false, ← hc p]
      have : ∀ w, ((if G.Adj p w then (1 : ℤ) else 0) * if G.Adj w p then 1 else 0) =
          if G.Adj p w then 1 else 0 := fun w => by
        by_cases h : G.Adj p w <;> simp [h, G.adj_comm]
      simp only [this]; simp
    · by_cases hA : G.Adj p q
      · rw [sum_eq_zero]
        · simp [hA, hpq]
        · intro w _
          by_cases h1 : G.Adj p w <;> by_cases h2 : G.Adj w q <;> simp [h1, h2]
          exact hG.tri h1 h2 hA.symm
      · obtain ⟨w, h1, h2⟩ := hG.ex hpq hA
        rw [sum_eq_single w]
        · simp [h1.symm, h2, hA, hpq]
        · intro x _ hx
          by_cases h3 : G.Adj p x <;> by_cases h4 : G.Adj x q <;> simp [h3, h4]
          exact hx (hG.uniq hpq h3.symm h4 h1 h2)
        · simp
  have h2 : ∑ q, (∑ w, (if G.Adj p w then (1 : ℤ) else 0) * if G.Adj w q then 1 else 0) =
      (k : ℤ) * k := by
    rw [sum_comm]
    simp only [← mul_sum, hc, ← sum_mul]
  simp only [h1, sum_add_distrib, sum_sub_distrib, hc] at h2
  simp at h2
  zify; linarith

include hk
theorem A_sq : A G * A G = J V - A G - 1 := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [A_apply, mul_ite, mul_one, mul_zero, sub_apply, of_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    have h := hG.regular p
    have : ∀ x, (if G.Adj x p then (if G.Adj p x then (1 : K3) else 0) else 0) =
        if G.Adj p x then 1 else 0 := fun x => by
      by_cases h : G.Adj p x <;> simp [h, G.adj_comm]
    simp only [this, sum_boole]
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h
    rw [h, hk]; simp
  · by_cases hA : G.Adj p q
    · have : ∀ x, (if G.Adj x q then (if G.Adj p x then (1 : K3) else 0) else 0) = 0 := fun x => by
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

theorem A_one : A G *ᵥ (fun _ => 1) = 0 := by
  ext p
  have h := hG.regular p
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h
  simp [mulVec, dotProduct, A_apply, h, hk]

theorem card_V : (Fintype.card V : K3) = 1 := by
  rw [hG.card]; push_cast; rw [hk]; simp

theorem AJ : A G * J V = 0 := by
  ext p q
  have := congrFun (A_one hG hk) p
  simpa [mulVec, dotProduct, Matrix.mul_apply] using this

theorem JA : J V * A G = 0 := by
  have := congrArg transpose (AJ hG hk)
  rw [transpose_mul, A_T] at this
  simpa [show (J V)ᵀ = J V from rfl] using this

theorem JJ : J V * J V = J V := by
  ext p q; simp [Matrix.mul_apply, card_V hG hk]

theorem three (X : Matrix V V K3) : X + X + X = 0 := by
  ext p q; simp only [Matrix.add_apply, Matrix.zero_apply]
  generalize X p q = x; revert x; decide

theorem AN : A G * N G = N G := by
  have h := three hG hk (A G)
  unfold N
  rw [Matrix.mul_add, Matrix.mul_sub, A_sq hG hk, AJ hG hk, Matrix.mul_one]
  have : J V - A G - 1 - A G + 0 = A G - 1 + J V - (A G + A G + A G) := by abel
  rw [this, h, sub_zero]

theorem NA : N G * A G = N G := by
  have := congrArg transpose (AN hG hk)
  rwa [transpose_mul, A_T, N_T] at this

theorem JN : J V * N G = 0 := by
  unfold N; rw [Matrix.mul_add, Matrix.mul_sub, JA hG hk, JJ hG hk]; simp

theorem NJ : N G * J V = 0 := by
  have := congrArg transpose (JN hG hk)
  rw [transpose_mul, N_T] at this
  simpa [show (J V)ᵀ = J V from rfl] using this

theorem NN : N G * N G = 0 := by
  conv_lhs => enter [1]; unfold N
  rw [Matrix.add_mul, Matrix.sub_mul, AN hG hk, JN hG hk]; simp

theorem A_cube : A G * (A G * A G) = 1 - J V := by
  rw [A_sq hG hk, Matrix.mul_sub, Matrix.mul_sub, AJ hG hk, A_sq hG hk]; simp; abel

end

/-! ## The pairing on skew matrices -/

/-- `∑ X p q (N Y N) p q` -/
def gram (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Matrix V V K3) : K3 :=
  ∑ p, ∑ q, X p q * (N G * Y * N G) p q

theorem skew_diag {m : Type*} {X : Matrix m m K3} (h : Xᵀ = -X) (a : m) : X a a = 0 := by
  have := congrFun (congrFun h a) a
  simp only [transpose_apply, Matrix.neg_apply] at this
  revert this; generalize X a a = x; revert x; decide

theorem gram_rank {R S : Type*} [Fintype R] [Fintype S] (X : R → Matrix V V K3)
    (Y : S → Matrix V V K3) (hX : ∀ r, (X r)ᵀ = -X r) (hY : ∀ s, (Y s)ᵀ = -Y s) :
    2 * (of fun r s => gram G (X r) (Y s)).rank ≤ (N G).rank * ((N G).rank - 1) := by
  obtain ⟨d, hd, P, Q, h⟩ : ∃ d, (N G).rank = d ∧ ∃ (P : Matrix V (Fin d) K3)
    (Q : Matrix (Fin d) V K3), N G = P * Q := ⟨_, rfl, exists_factor _⟩
  rw [hd]
  let X' := fun r => Pᵀ * X r * P
  let Y' := fun s => Q * Y s * Qᵀ
  have hX' : ∀ r, (X' r)ᵀ = -X' r := fun r => by
    simp only [X', transpose_mul, hX, transpose_transpose]; simp [Matrix.mul_assoc]
  have hY' : ∀ s, (Y' s)ᵀ = -Y' s := fun s => by
    simp only [Y', transpose_mul, hY, transpose_transpose]; simp [Matrix.mul_assoc]
  have e1 : ∀ r s, gram G (X r) (Y s) = ∑ a, ∑ b, X' r a b * Y' s a b := fun r s => by
    have h1 : N G * Y s * N G = P * Y' s * Pᵀ := by
      have h0 : N G = Qᵀ * Pᵀ := by rw [← transpose_mul, ← h, N_T]
      calc N G * Y s * N G = P * Q * Y s * (Qᵀ * Pᵀ) := by rw [← h, ← h0]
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
      (of fun r (x : I) => 2 * X' r x.1.1 x.1.2) * (of fun (x : I) s => Y' s x.1.1 x.1.2) := by
    ext r s
    simp only [of_apply, e1, Matrix.mul_apply]
    let f : Fin d × Fin d → K3 := fun x =>
      if x.1 ≠ x.2 ∧ (x.1 : ℕ) < x.2 then X' r x.1 x.2 * Y' s x.1 x.2 else 0
    have h4 : ∀ x : Fin d × Fin d, X' r x.1 x.2 * Y' s x.1 x.2 = f x + f x.swap := by
      rintro ⟨a, b⟩
      have hx := congrFun (congrFun (hX' r) a) b
      have hy := congrFun (congrFun (hY' s) a) b
      simp only [transpose_apply, Matrix.neg_apply] at hx hy
      rcases lt_trichotomy a b with hab | rfl | hab
      · simp [f, hab.ne, hab, hab.le, hab.not_gt]
      · simp [f, skew_diag (hX' r)]
      · simp [f, hab.ne, hab, hab.le, hab.not_gt, hx, hy]
    have h5 : ∑ x : Fin d × Fin d, f x.swap = ∑ x, f x := (Equiv.prodComm (Fin d) (Fin d)).sum_comp f
    rw [← Fintype.sum_prod_type' (f := fun a b => X' r a b * Y' s a b), sum_congr rfl
      (fun x _ => h4 x), sum_add_distrib, h5, ← two_mul, mul_sum]
    simp only [f, mul_ite, mul_zero]
    rw [← sum_filter, sum_subtype (p := fun x : Fin d × Fin d => x.1 ≠ x.2 ∧ (x.1 : ℕ) < x.2) _
      (by intro x; simp only [mem_filter, mem_univ, true_and])]
    exact sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
  have e3 := two_card_lt (fun a b : Fin d => a ≠ b) (fun _ _ h => h.symm) (fun a h => h rfl)
    (fun a => (a : ℕ)) Fin.val_injective
  have e4 : (univ.filter fun x : Fin d × Fin d => x.1 ≠ x.2).card = d * (d - 1) := by
    have := offDiag_card (univ : Finset (Fin d))
    rw [show (univ.filter fun x : Fin d × Fin d => x.1 ≠ x.2) = univ.offDiag by ext; simp, this]
    simp [Nat.mul_sub]
  rw [← e4, ← e3, e2]
  exact Nat.mul_le_mul_left _ ((rank_mul_le_left _ _).trans (rank_le_card_width _))

end MooreRank
