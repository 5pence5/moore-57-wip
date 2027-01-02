import MooreRank.Five.Root
import MooreRank.Main
/-! # The rank of `A - 2 I` over the field with five elements -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace MooreRank.Five
open Matrix Finset MooreRank
universe u'
variable {V : Type u'} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

theorem gram_sum_right {ι : Type*} (s : Finset ι) (X : Matrix V V K5) (Y : ι → Matrix V V K5)
    (φ : ι → K5) : gram G X (∑ i ∈ s, φ i • Y i) = ∑ i ∈ s, φ i * gram G X (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gram]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, gram_add_right, ih]
    congr 1
    simp only [gram, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem full_rank {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K5)
    (h : ∀ φ, M *ᵥ φ = 0 → φ = 0) : M.rank = Fintype.card n := by
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 : LinearMap.ker M.mulVecLin = ⊥ := (LinearMap.ker_eq_bot').2 h
  rw [h2, finrank_bot, finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at h1
  exact h1

/-! ### Symmetric matrices from functions on unordered pairs -/
section pairs
variable {r : V → V → Prop} {o : V → ℕ}
abbrev Pr (r : V → V → Prop) (o : V → ℕ) := {x : V × V // r x.1 x.2 ∧ o x.1 < o x.2}
def unit (x : Pr r o) : Matrix V V K5 := sym (u x.1.1) (u x.1.2)
def Fm [DecidableRel r] (φ : Pr r o → K5) : Matrix V V K5 := ∑ x, φ x • unit x

theorem unit_apply (x : Pr r o) (p q : V) : unit x p q =
    (if p = x.1.1 ∧ q = x.1.2 then 1 else 0) + if p = x.1.2 ∧ q = x.1.1 then 1 else 0 := by
  simp only [unit, sym_apply, u_apply]
  rw [ite_zero_mul_ite_zero, ite_zero_mul_ite_zero, one_mul]

variable [DecidableRel r]
theorem Fm_apply (φ : Pr r o → K5) (p q : V) : Fm φ p q = ∑ x, φ x * unit x p q := by
  simp [Fm, Matrix.sum_apply]
theorem Fm_T (φ : Pr r o → K5) : (Fm φ)ᵀ = Fm φ := by
  ext p q; rw [transpose_apply, Fm_apply, Fm_apply]
  exact sum_congr rfl fun x _ => by rw [show unit x q p = unit x p q from
    congrFun (congrFun (sym_T _ _) p) q]
theorem Fm_off (hs : ∀ a b, r a b → r b a) (φ : Pr r o → K5) {p q : V} (h : ¬ r p q) :
    Fm φ p q = 0 := by
  rw [Fm_apply]
  refine sum_eq_zero fun x _ => ?_
  have h1 : ¬ (p = x.1.1 ∧ q = x.1.2) := by rintro ⟨rfl, rfl⟩; exact h x.2.1
  have h2 : ¬ (p = x.1.2 ∧ q = x.1.1) := by rintro ⟨rfl, rfl⟩; exact h (hs _ _ x.2.1)
  rw [unit_apply, ite_eq_right h1, ite_eq_right h2, add_zero, mul_zero]
theorem Fm_self (φ : Pr r o → K5) (x : Pr r o) : Fm φ x.1.1 x.1.2 = φ x := by
  rw [Fm_apply, sum_eq_single x]
  · have : x.1.1 ≠ x.1.2 := fun h => by have := x.2.2; rw [h] at this; exact lt_irrefl _ this
    simp [unit_apply, this]
  · rintro ⟨⟨p, q⟩, h3⟩ _ hne
    obtain ⟨⟨p', q'⟩, h4⟩ := x
    have a1 : ¬ (p' = p ∧ q' = q) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    have a2 : ¬ (p' = q ∧ q' = p) := by
      rintro ⟨rfl, rfl⟩; exact absurd h3.2 (not_lt.2 h4.2.le)
    rw [unit_apply, ite_eq_right a1, ite_eq_right a2, add_zero, mul_zero]
  · simp
theorem Fm_total (φ : Pr r o → K5) : ∑ p, ∑ q, Fm φ p q = 2 * ∑ x, φ x := by
  have h : ∀ x : Pr r o, ∑ p, ∑ q, unit x p q = 2 := fun x => by
    simp [unit, sym_apply, sum_add_distrib, u_apply]; decide
  have h2 : ∑ p, ∑ q, Fm φ p q = ∑ x, φ x * ∑ p, ∑ q, unit x p q := by
    simp only [Fm_apply, mul_sum]
    rw [sum_congr rfl (fun p _ => sum_comm), sum_comm]
  rw [h2, mul_sum]; exact sum_congr rfl fun x _ => by rw [h, mul_comm]
/-- what holds on all pairs written once holds on all pairs -/
theorem all_pairs (hs : ∀ a b, r a b → r b a) (hi : ∀ a, ¬ r a a) (ho : Function.Injective o)
    {P : V → V → Prop} (hP : ∀ p q, P p q → P q p) (h : ∀ x : Pr r o, P x.1.1 x.1.2) {p q : V}
    (hpq : r p q) : P p q := by
  rcases lt_trichotomy (o p) (o q) with h1 | h1 | h1
  · exact h ⟨(p, q), hpq, h1⟩
  · exact absurd hpq (by rw [ho h1]; exact hi _)
  · exact hP _ _ (h ⟨(q, p), hs _ _ hpq, h1⟩)
end pairs

theorem gram_unit {r : V → V → Prop} {o : V → ℕ} (x : Pr r o) {Y : Matrix V V K5} (hY : Yᵀ = Y) :
    gram G (unit x) Y = 2 * (B G * Y * B G) x.1.1 x.1.2 := by
  have h1 : (B G * Y * B G)ᵀ = B G * Y * B G := by
    simp only [transpose_mul, hY, B_T]; simp [Matrix.mul_assoc]
  have h2 : (B G * Y * B G) x.1.2 x.1.1 = (B G * Y * B G) x.1.1 x.1.2 :=
    congrFun (congrFun h1 x.1.1) x.1.2
  rw [gram]
  simp only [unit_apply, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, ite_and]
  simp [h2]; ring

section
variable (hG : Moore G k) [Nonempty V] (hk : (k : K5) = 2)
include hG hk

theorem edge_full (o : V → ℕ) (ho : Function.Injective o) :
    (of fun x y : Pr G.Adj o => gram G (unit x) (unit y)).rank = Fintype.card (Pr G.Adj o) := by
  apply full_rank
  intro φ hφ
  set σ : V → K5 := fun p => ∑ q, Fm φ p q with hσ
  have h0 : ∀ p q, ¬ G.Adj p q → Fm φ p q = 0 := fun p q h => Fm_off (fun _ _ h => h.symm) φ h
  have hs : ∀ p q, Fm φ q p = Fm φ p q := fun p q => congrFun (congrFun (Fm_T φ) p) q
  have h1 : ∀ x : Pr G.Adj o, σ x.1.1 + σ x.1.2 + 3 * Fm φ x.1.1 x.1.2 = 0 := fun x => by
    have h2 : gram G (unit x) (Fm φ) = 0 := by
      have h3 := congrFun hφ x
      rw [Fm, gram_sum_right, ← Pi.zero_apply (M := fun _ => K5) x, ← h3]
      simp only [mulVec, dotProduct, of_apply]
      exact sum_congr rfl fun y _ => mul_comm _ _
    rw [gram_unit x (Fm_T φ), read hG (Fm_T φ) h0 x.2.1] at h2
    exact (mul_eq_zero.1 h2).resolve_left (by decide)
  have h2 : ∀ p q, G.Adj p q → σ p + σ q + 3 * Fm φ p q = 0 := fun p q hpq =>
    all_pairs (P := fun p q => σ p + σ q + 3 * Fm φ p q = 0) (fun _ _ h => h.symm)
      (fun a => G.irrefl) ho (fun p q h => by rw [hs, add_comm (σ q)]; exact h) h1 hpq
  have h3 : A G *ᵥ σ = 0 := by
    ext p
    have h4 : ∑ q, A G p q * (σ p + σ q + 3 * Fm φ p q) = 0 := sum_eq_zero fun q _ => by
      by_cases h : G.Adj p q
      · rw [h2 p q h, mul_zero]
      · simp [h]
    have h5 : ∑ q, A G p q * Fm φ p q = σ p := sum_congr rfl fun q _ => by
      by_cases h : G.Adj p q
      · simp [h]
      · rw [h0 p q h, mul_zero]
    have h6 : ∑ q, A G p q * (σ p + σ q + 3 * Fm φ p q) =
        (∑ q, A G p q) * σ p + ∑ q, A G p q * σ q + 3 * ∑ q, A G p q * Fm φ p q := by
      rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by ring
    rw [h6, h5, row hG hk] at h4
    change ∑ q, A G p q * σ q = 0
    linear_combination h4 - (σ p) * five
  have h4 : ∀ p, σ p = -∑ q, σ q := fun p => by
    have h5 : A G *ᵥ (A G *ᵥ σ) = 0 := by rw [h3, mulVec_zero]
    rw [mulVec_mulVec, A_sq hG hk, add_mulVec, sub_mulVec, h3, one_mulVec, sub_zero] at h5
    have h6 := congrFun h5 p
    have h7 : (J V *ᵥ σ) p = ∑ q, σ q := by simp [mulVec, dotProduct]
    rw [Pi.add_apply, h7] at h6
    exact eq_neg_of_add_eq_zero_right h6
  have h5 : ∑ q, σ q = 0 := by
    have h6 := h4
    obtain ⟨p⟩ := ‹Nonempty V›
    have h7 : ∑ q, A G p q * σ q = 0 := congrFun h3 p
    rw [sum_congr rfl fun q _ => by rw [h4 q], ← sum_mul, row hG hk] at h7
    have h8 : (2 : K5) * -∑ q, σ q = 0 := h7
    exact neg_eq_zero.1 ((mul_eq_zero.1 h8).resolve_left (by decide))
  ext x
  have h6 := h1 x
  rw [h4, h4, h5, Fm_self] at h6
  simp only [neg_zero, zero_add] at h6
  exact (mul_eq_zero.1 h6).resolve_left (by decide)

/-- two different neighbours of `v` -/
abbrev Rn (G : SimpleGraph V) (v p q : V) : Prop := G.Adj v p ∧ G.Adj v q ∧ p ≠ q

theorem pair_full (v : V) (o : V → ℕ) (ho : Function.Injective o) :
    (of fun x y : Pr (Rn G v) o =>
      gram G (E G (u x.1.1) (u x.1.2)) (E G (u y.1.1) (u y.1.2))).rank =
    Fintype.card (Pr (Rn G v) o) := by
  apply full_rank
  intro φ hφ
  have rs : ∀ a b, Rn G v a b → Rn G v b a := fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩
  have ri : ∀ a, ¬ Rn G v a a := fun _ h => h.2.2 rfl
  set σ : V → K5 := fun p => ∑ q, Fm φ p q with hσ
  set τ : K5 := ∑ x, φ x with hτ
  have h0 : ∀ p q, ¬ Rn G v p q → Fm φ p q = 0 := fun p q h => Fm_off rs φ h
  have hs : ∀ p q, Fm φ q p = Fm φ p q := fun p q => congrFun (congrFun (Fm_T φ) p) q
  have hrow : ∀ p, σ p = ∑ x, φ x * ∑ q, unit x p q := fun p => by
    simp only [hσ, Fm_apply, mul_sum]; exact sum_comm
  have h1 : ∀ x : Pr (Rn G v) o, τ - σ x.1.1 - σ x.1.2 + 4 * Fm φ x.1.1 x.1.2 = 0 := fun x => by
    have h3 : ∑ y, gram G (E G (u x.1.1) (u x.1.2)) (E G (u y.1.1) (u y.1.2)) * φ y = 0 :=
      congrFun hφ x
    rw [← h3, hrow, hrow, Fm_apply, hτ, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [pair_pair hG hk x.2.1.1 x.2.1.2.1 x.2.1.2.2 y.2.1.1 y.2.1.2.1 y.2.1.2.2]
    simp only [unit]; ring
  have h2 : ∀ p q, Rn G v p q → τ - σ p - σ q + 4 * Fm φ p q = 0 := fun p q hpq =>
    all_pairs (P := fun p q => τ - σ p - σ q + 4 * Fm φ p q = 0) rs ri ho
      (fun p q h => by rw [hs]; linear_combination h) h1 hpq
  have hT : ∑ q, A G v q * σ q = 2 * τ := by
    rw [hτ, ← Fm_total]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : G.Adj v q
    · simp [h, hσ]
    · rw [sum_eq_zero fun p _ => h0 q p fun h' => h h'.1]; simp [h]
  have h3 : ∀ j, G.Adj v j → σ j = -τ := fun j hj => by
    have h4 : ∑ q, A G v q * (τ - σ j - σ q + 4 * Fm φ j q) = τ - 2 * σ j := by
      rw [sum_eq_single j]
      · rw [h0 j j (ri j)]; simp [hj]; ring
      · intro q _ hq
        by_cases h : G.Adj v q
        · rw [h2 j q ⟨hj, h, hq.symm⟩, mul_zero]
        · simp [h]
      · simp
    have h5 : ∑ q, A G v q * Fm φ j q = σ j := sum_congr rfl fun q _ => by
      by_cases h : G.Adj v q
      · simp [h]
      · rw [h0 j q fun h' => h h'.2.1, mul_zero]
    have h6 : ∑ q, A G v q * (τ - σ j - σ q + 4 * Fm φ j q) =
        (∑ q, A G v q) * (τ - σ j) - ∑ q, A G v q * σ q + 4 * ∑ q, A G v q * Fm φ j q := by
      rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by ring
    rw [h6, h5, hT, row hG hk] at h4
    linear_combination (-1 : K5) * h4 + (σ j) * five
  have h4 : τ = 0 := by
    have h5 := hT
    rw [sum_congr rfl fun q _ => show A G v q * σ q = A G v q * -τ by
      by_cases h : G.Adj v q
      · rw [h3 q h]
      · simp [h], ← sum_mul, row hG hk] at h5
    linear_combination h5 + τ * five
  ext x
  have h6 := h1 x
  rw [h3 _ x.2.1.1, h3 _ x.2.1.2.1, h4, Fm_self] at h6
  simp only [neg_zero, zero_add, sub_zero] at h6
  exact (mul_eq_zero.1 h6).resolve_left (by decide)

/-! ### The space at the root -/

/-- the vector at `p`, moved into the space of the root -/
def omg (G : SimpleGraph V) [DecidableRel G.Adj] (v p : V) : V → K5 :=
  u p + (a G v * (fun q => 3 * b G p q + 3 * (2 * b G p v + 3)) + (2 * b G p v + 3) • u v)

theorem omg_van (v p : V) : Van G v (omg G v p) := by
  set γ : K5 := 2 * b G p v + 3 with hγ
  have hB : ∀ j, (B G *ᵥ omg G v p) j = b G p j +
      (b G j ⬝ᵥ (a G v * (fun q => 3 * b G p q + 3 * γ)) + γ * b G v j) := fun j => by
    rw [omg, mulVec_add, mulVec_add, mulVec_smul, B_u, B_u]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    rw [← B_u j, ← B_dot, u_dot]
  have h2 : a G v ⬝ᵥ b G p = 2 * b G p v + 1 := by
    rw [← A_u, ← A_dot, A_b hG hk, u_dot]; simp
  have h3 : ∑ q, a G v q = 2 := by
    have := one_dot_a hG hk v; simpa [dotProduct] using this
  constructor
  · have h1 : b G v ⬝ᵥ (a G v * (fun q => 3 * b G p q + 3 * γ)) =
        3 * (a G v ⬝ᵥ b G p) + 3 * γ * ∑ q, a G v q := by
      rw [dotProduct, dotProduct, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      simp only [Pi.mul_apply]
      by_cases hq : G.Adj q v
      · rw [b_adj hq]; simp [a, hq]
      · simp [a, hq]
    rw [hB, h1, h2, h3, b_self, hγ]
    linear_combination (3 * b G p v + 3) * five
  · intro j hj
    have h1 : b G j ⬝ᵥ (a G v * (fun q => 3 * b G p q + 3 * γ)) = -2 * (3 * b G p j + 3 * γ) := by
      rw [dotProduct, sum_eq_single j]
      · rw [b_self]; simp [a, hj.symm]
      · intro q _ hq
        by_cases h : G.Adj q v
        · rw [b_far hq fun h' => hG.tri hj h'.symm h]; simp
        · simp [a, h]
      · simp
    rw [hB, h1, b_adj hj.symm]
    linear_combination (-(b G p j) - γ) * five

theorem omg_gram (v p q : V) : omg G v p ⬝ᵥ (B G *ᵥ omg G v q) = (B G *ᵥ omg G v q) p := by
  have h := omg_van hG hk v q
  conv_lhs => rw [omg]
  rw [add_dotProduct, add_dotProduct, u_dot, smul_dotProduct, u_dot, h.root]
  have : (a G v * (fun q => 3 * b G p q + 3 * (2 * b G p v + 3))) ⬝ᵥ (B G *ᵥ omg G v q) = 0 :=
    sum_eq_zero fun i _ => by
      by_cases hi : G.Adj i v
      · rw [h.nb i hi.symm, mul_zero]
      · simp [a, hi]
  rw [this]; simp

theorem card_nbr (v : V) : (univ.filter fun q => G.Adj v q).card = k := by
  have h := hG.regular v
  rwa [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter] at h

theorem omg_rank (v : V) : (B G).rank ≤
    (of fun p q => omg G v p ⬝ᵥ (B G *ᵥ omg G v q)).rank + (k + 1) := by
  let R : Matrix V V K5 := of fun q p =>
    (a G v * (fun q => 3 * b G p q + 3 * (2 * b G p v + 3)) + (2 * b G p v + 3) • u v) q
  have h1 : (of fun p q => omg G v p ⬝ᵥ (B G *ᵥ omg G v q)) = B G + B G * R := by
    ext p q
    rw [of_apply, omg_gram hG hk, omg, mulVec_add, B_u]; rfl
  have h2 : R.rank ≤ k + 1 := by
    have hc : (insert v (univ.filter fun q => G.Adj v q)).card = k + 1 := by
      rw [card_insert_of_notMem (by simp), card_nbr hG hk]
    rw [← hc]
    refine rank_le_card_of_support_subset R _ fun q hq => ?_
    simp only [coe_insert, coe_filter, mem_univ, true_and, Set.mem_insert_iff, Set.mem_ofPred_eq]
    by_contra h
    rw [not_or] at h
    apply hq
    ext p; simp [R, a, G.adj_comm q v, h.2, u_apply, h.1]
  have h3 := rank_sub_le' (B G) (-(B G * R))
  rw [sub_neg_eq_add, rank_neg'] at h3
  rw [h1]
  exact h3.trans (Nat.add_le_add_left ((rank_mul_le_right _ _).trans h2) _)

theorem blk_rank {v : V} {ι : Type*} [Fintype ι] (ω : ι → V → K5) (hω : ∀ p, Van G v (ω p))
    (f : ι → V → K5) {i : V} (hi : G.Adj v i) :
    (of fun p q => (a G i * (B G *ᵥ ω q)) ⬝ᵥ f p).rank ≤ k - 2 := by
  let X : Matrix ι V K5 := of fun q y => a G i y * (B G *ᵥ ω q) y
  have h1 : (of fun p q => (a G i * (B G *ᵥ ω q)) ⬝ᵥ f p) = (X * of fun y p => f p y)ᵀ := by
    ext p q; rfl
  rw [h1, rank_transpose]
  refine (rank_mul_le_left _ _).trans ((rank_zero_sum X
    ((univ.filter fun q => G.Adj i q).erase v) ?_ ?_).trans ?_)
  · intro p y hy
    simp only [mem_erase, mem_filter, mem_univ, true_and, not_and] at hy
    by_cases hv : y = v
    · subst hv; simp [X, (hω p).root]
    · simp [X, a, G.adj_comm y i, hy hv]
  · intro p
    have := one_dot_q hG hk (hω p) hi
    simpa [dotProduct, X] using this
  · rw [card_erase_of_mem (by simp [hi.symm]), card_nbr hG hk]; omega

/-- **All the information together.** Here `d` is the rank of `B`, `w` the dimension of the space
at a root and `h` the rank of the completed matrix. -/
theorem summary : ∃ w h : ℕ, (B G).rank ≤ w + (k + 1) ∧
    k * w ^ 2 ≤ h * (w + (k - 1) * (k - 2)) ∧
    Fintype.card V * k + k * (k - 1) + 2 * h ≤ (B G).rank * ((B G).rank + 1) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have : Nonempty V := ⟨v⟩
  let Nb := {x // G.Adj v x}
  have hNb : Fintype.card Nb = k := by rw [Fintype.card_subtype, card_nbr hG hk]
  let ω := omg G v
  have hω : ∀ p, Van G v (ω p) := omg_van hG hk v
  let o : V → ℕ := fun x => (Fintype.equivFin V x : ℕ)
  have ho : Function.Injective o := fun x y h => (Fintype.equivFin V).injective (Fin.ext h)
  let K : Matrix (Nb × V) (Nb × V) K5 :=
    of fun x y => gram G (row' G v x.1 (ω x.2)) (col' G v y.1 (ω y.2))
  let Γ : Matrix V V K5 := of fun p q => ω p ⬝ᵥ (B G *ᵥ ω q)
  let 𝓔 : Matrix (Pr G.Adj o) (Pr G.Adj o) K5 := of fun x y => gram G (unit x) (unit y)
  let 𝓟 : Matrix (Pr (Rn G v) o) (Pr (Rn G v) o) K5 := of fun x y =>
      gram G (E G (u x.1.1) (u x.1.2)) (E G (u y.1.1) (u y.1.2))
  refine ⟨Γ.rank, K.rank, omg_rank hG hk v, ?_, ?_⟩
  · have hK1 : ∀ i, blk K i i = Γ := fun i => by
      ext p q
      change gram G (row' G v i (ω p)) (col' G v i (ω q)) = Γ p q
      rw [entry hG hk (hω p) (hω q) i.2 i.2, ite_eq_left rfl]; rfl
    have hK2 : ∀ i m, i ≠ m → (blk K i m).rank ≤ k - 2 := fun i m him => by
      have : blk K i m = of fun p q' => (a G i * (B G *ᵥ ω q')) ⬝ᵥ
          (A G *ᵥ (a G m * (B G *ᵥ (ω p + (3 : K5) • q G i (ω p)))) +
            (2 : K5) • (B G *ᵥ ω p)) := by
        ext p q'
        change gram G (row' G v i (ω p)) (col' G v m (ω q')) = _
        rw [entry hG hk (hω p) (hω q') i.2 m.2, ite_eq_right fun h => him (Subtype.ext h)]; rfl
      rw [this]; exact blk_rank hG hk ω hω _ i.2
    have good : Good.{u'} K5 K.rank (Γ.rank + (k - 1) * (k - 2)) Γ.rank k := by
      refine ⟨Nb, V, V, inferInstance, inferInstance, inferInstance, K, le_rfl, hNb, ?_, ?_⟩
      · intro i; rw [hK1]
      · intro i
        rw [← add_sum_erase _ _ (mem_univ i), hK1]
        refine Nat.add_le_add_left ((sum_le_card_nsmul _ _ (k - 2) fun m hm =>
          hK2 i m (ne_of_mem_erase hm).symm).trans ?_) _
        rw [card_erase_of_mem (mem_univ i), card_univ, hNb, smul_eq_mul]
    exact good.bound
  · let L : Pr G.Adj o ⊕ (Pr (Rn G v) o ⊕ (Nb × V)) → Matrix V V K5 :=
      Sum.elim unit (Sum.elim (fun x => E G (u x.1.1) (u x.1.2)) fun x => row' G v x.1 (ω x.2))
    let R : Pr G.Adj o ⊕ (Pr (Rn G v) o ⊕ (Nb × V)) → Matrix V V K5 :=
      Sum.elim unit (Sum.elim (fun x => E G (u x.1.1) (u x.1.2)) fun x => col' G v x.1 (ω x.2))
    have hL : ∀ x, (L x)ᵀ = L x := by
      rintro (x | x | x)
      · exact sym_T _ _
      · exact E_T _ _
      · simp only [L, Sum.elim_inr, row', transpose_add, E_T]
    have hR : ∀ x, (R x)ᵀ = R x := by
      rintro (x | x | x)
      · exact sym_T _ _
      · exact E_T _ _
      · simp only [R, Sum.elim_inr, col', transpose_add, E_T]
    have h1 := gram_rank (G := G) L R hL hR
    have off : ∀ (x : Pr G.Adj o) p q, ¬ G.Adj p q → unit x p q = 0 := fun x p q h => by
      have h1 : ¬ (p = x.1.1 ∧ q = x.1.2) := by rintro ⟨rfl, rfl⟩; exact h x.2.1
      have h2 : ¬ (p = x.1.2 ∧ q = x.1.1) := by rintro ⟨rfl, rfl⟩; exact h x.2.1.symm
      rw [unit_apply, ite_eq_right h1, ite_eq_right h2, add_zero]
    let C : Matrix (Nb × V) (Pr (Rn G v) o) K5 :=
      of fun x y => gram G (row' G v x.1 (ω x.2)) (E G (u y.1.1) (u y.1.2))
    have h2 : (of fun x y => gram G (L x) (R y)) = fromBlocks 𝓔 0 0 (fromBlocks 𝓟 0 C K) := by
      ext (x | x | x) (y | y | y)
      · rfl
      · exact gram_edge hG hk (off x) _ _
      · change gram G (unit x) (col' G v y.1 (ω y.2)) = 0
        rw [col', gram_add_right, gram_edge hG hk (off x), gram_edge hG hk (off x), add_zero]
      · exact (gram_symm _ _).trans (gram_edge hG hk (off y) _ _)
      · rfl
      · exact pair_col hG hk (hω _) x.2.1.1 x.2.1.2.1 x.2.1.2.2 y.1.2
      · change gram G (row' G v x.1 (ω x.2)) (unit y) = 0
        rw [gram_symm, row', gram_add_right, gram_add_right, gram_edge hG hk (off y),
          gram_edge hG hk (off y), gram_edge hG hk (off y), add_zero, add_zero]
      · rfl
      · rfl
    have h4 := rank_lower 𝓔 0 (fromBlocks 𝓟 0 C K)
    have h5 := rank_lower 𝓟 C K
    have h6 : 𝓔.rank = _ := edge_full hG hk o ho
    have h7 : 𝓟.rank = _ := pair_full hG hk v o ho
    have h9 : 2 * Fintype.card (Pr G.Adj o) = Fintype.card V * k := by
      rw [two_card_lt G.Adj (fun _ _ h => h.symm) (fun a => G.irrefl) o ho]
      rw [card_filter, Fintype.sum_prod_type]
      simp only [← card_filter, card_nbr hG hk]
      rw [sum_const, card_univ, smul_eq_mul]
    have h10 : 2 * Fintype.card (Pr (Rn G v) o) = k * (k - 1) := by
      rw [two_card_lt (Rn G v) (fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩) (fun _ h => h.2.2 rfl) o ho]
      have : (univ.filter fun x : V × V => Rn G v x.1 x.2) =
          (univ.filter fun q => G.Adj v q).offDiag := by
        ext x; simp [mem_offDiag]
      rw [this, offDiag_card, card_nbr hG hk, Nat.mul_sub, mul_one]
    rw [h2] at h1
    omega

end

theorem B_rank_ge (hG : Moore G 57) [Nonempty V] : 440 ≤ (B G).rank := by
  have hk : ((57 : ℕ) : K5) = 2 := by decide
  obtain ⟨w, h, h1, h2, h3⟩ := summary hG hk
  rw [hG.card] at h3
  norm_num at h2 h3
  generalize (B G).rank = d at *
  by_contra hd
  have h5 : 433 < d := by
    by_contra h6
    have : d * (d + 1) ≤ 433 * 434 := Nat.mul_le_mul (by omega) (by omega)
    norm_num at this
    linarith
  have h7 : ∀ C w0 : ℕ, h ≤ C → w0 ≤ w → C * (w0 + 3080) < 57 * w0 ^ 2 →
      C ≤ 114 * w0 → False := fun C w0 c1 c2 c3 c4 => by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le c2
    have c5 : h * (w0 + x + 3080) ≤ C * (w0 + x + 3080) := Nat.mul_le_mul_right _ c1
    have c6 := Nat.mul_le_mul_right x c4
    nlinarith
  have h8 : d < 440 := by omega
  interval_cases d <;> norm_num at h3
  · exact h7 174 376 (by omega) (by omega) (by norm_num) (by norm_num)
  · exact h7 609 377 (by omega) (by omega) (by norm_num) (by norm_num)
  · exact h7 1045 378 (by omega) (by omega) (by norm_num) (by norm_num)
  · exact h7 1482 379 (by omega) (by omega) (by norm_num) (by norm_num)
  · exact h7 1920 380 (by omega) (by omega) (by norm_num) (by norm_num)
  · exact h7 2359 381 (by omega) (by omega) (by norm_num) (by norm_num)

/-- **The rank of `A - 2 I` modulo five is at least 440** for a Moore graph of degree 57. -/
theorem rank_ge (hG : Moore G 57) [Nonempty V] : 440 ≤ (G.adjMatrix (ZMod 5) - 2).rank :=
  B_rank_ge hG

end MooreRank.Five
