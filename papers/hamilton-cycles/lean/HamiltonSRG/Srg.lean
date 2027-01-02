import HamiltonSRG.Miss

/-! # Counting in strongly regular graphs -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v k l μ : ℕ}

/-- sum of `f` over the neighbours of `y` -/
def nb (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (y : V) : ℝ :=
  ∑ x, if G.Adj x y then f x else 0

theorem common_card (hs : G.IsSRGWith v k l μ) (x z : V) :
    ((∑ y, if G.Adj x y ∧ G.Adj z y then 1 else 0 : ℕ) : ℝ) =
      (if x = z then (k : ℝ) - μ else 0) + μ + (if G.Adj x z then (l : ℝ) - μ else 0) := by
  have e : (∑ y, if G.Adj x y ∧ G.Adj z y then 1 else 0 : ℕ) = #(G.neighborFinset x ∩ G.neighborFinset z) := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    congr 1; ext y; simp
  rw [e]
  by_cases h : x = z
  · subst h; rw [inter_self, G.card_neighborFinset_eq_degree, hs.regular.degree_eq]; simp
  · by_cases a : G.Adj x z
    · have := hs.of_adj x z a
      rw [← Set.toFinset_card] at this
      have e : #(G.neighborFinset x ∩ G.neighborFinset z) = l := by
        rw [← this]; congr 1; ext y; simp [mem_commonNeighbors]
      rw [e]; simp [h, a]
    · have := hs.of_not_adj h a
      rw [← Set.toFinset_card] at this
      have e : #(G.neighborFinset x ∩ G.neighborFinset z) = μ := by
        rw [← this]; congr 1; ext y; simp [mem_commonNeighbors]
      rw [e]; simp [h, a]

theorem sum_nb (hs : G.IsSRGWith v k l μ) (f : V → ℝ) : ∑ y, nb G f y = k * ∑ x, f x := by
  unfold nb
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 2
  rw [← hs.regular.degree_eq x, ← G.card_neighborFinset_eq_degree]
  congr 1; ext y; simp

/-- The identity `A² = (k-μ)I + μJ + (l-μ)A`, applied to two functions. -/
theorem quad (hs : G.IsSRGWith v k l μ) (f g : V → ℝ) : ∑ y, nb G f y * nb G g y =
    (k - μ) * ∑ x, f x * g x + μ * ((∑ x, f x) * ∑ x, g x) + (l - μ) * ∑ y, nb G f y * g y := by
  have e : ∑ y, nb G f y * nb G g y = ∑ x, ∑ z, f x * g z *
      ((∑ y, if G.Adj x y ∧ G.Adj z y then 1 else 0 : ℕ) : ℝ) := by
    unfold nb
    simp only [sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases a : G.Adj x y <;> by_cases b : G.Adj z y <;> simp [a, b]
  rw [e]
  simp only [common_card hs, mul_add, sum_add_distrib]
  congr 1
  · congr 1
    · rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp [mul_ite]; ring
    · rw [sum_mul_sum, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
  · unfold nb
    simp only [sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases a : G.Adj z x
    · simp [a]; ring
    · simp [a]

theorem param (hs : G.IsSRGWith v k l μ) (v0 : 0 < v) :
    (k : ℝ) * (k - l - 1) = (v - k - 1) * μ := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by rw [hs.card]; exact v0)
  have q := quad hs (fun _ => 1) (fun _ => 1)
  have s := sum_nb hs (fun _ => 1)
  have n1 : ∀ y, nb G (fun _ => 1) y = k := fun y => by
    unfold nb
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← hs.regular.degree_eq y,
      ← G.card_neighborFinset_eq_degree]
    congr 2; ext x; simp [G.adj_comm]
  simp only [n1, sum_const, card_univ, hs.card, nsmul_eq_mul, mul_one] at q
  have v0' : (v : ℝ) ≠ 0 := by positivity
  have : (v : ℝ) * (k * k) = v * ((k - μ) + μ * v + (l - μ) * k) := by linarith
  have := mul_left_cancel₀ v0' this
  linarith

/-- the indicator of `T` -/
def ind (T : Finset V) (x : V) : ℝ := if x ∈ T then 1 else 0

theorem nb_ind (T : Finset V) (y : V) : nb G (ind T) y = #{x ∈ T | G.Adj x y} := by
  unfold nb ind
  rw [card_filter]; push_cast
  rw [← sum_filter_add_sum_filter_not univ (· ∈ T)]
  rw [add_eq_left.2]
  · rw [filter_mem_eq_inter, univ_inter]; exact sum_congr rfl fun x hx => by simp [hx]
  · exact sum_eq_zero fun x hx => by simp [(mem_filter.1 hx).2]

theorem sum_ind (T : Finset V) : ∑ x, ind T x = #T := by simp [ind]

/-- Two sets with no edges between them cannot both be large. -/
theorem separate (hs : G.IsSRGWith v k l μ) (S T : Finset V) (hS : 0 < #S) (hT : 0 < #T)
    (d : Disjoint S T) (n : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    4 * (μ : ℝ) * (#S * #T) ≤ (v - #S - #T) * (((l : ℝ) - μ) ^ 2 + 4 * (k - μ)) := by
  have v0 : 0 < v := by
    rw [← hs.card]; exact hS.trans_le (card_le_univ S)
  have v0' : (0 : ℝ) < v := by exact_mod_cast v0
  let g : V → ℝ := fun x => v * ind T x - #T
  have hv : ∑ _x : V, (1 : ℝ) = v := by simp [hs.card]
  have i2 : ∀ (U : Finset V) x, ind U x * ind U x = ind U x := fun U x => by simp [ind]
  have g0 : ∑ x, g x = 0 := by
    simp only [g, sum_sub_distrib, ← mul_sum, sum_ind, sum_const, card_univ, hs.card, nsmul_eq_mul]
    ring
  have sq : ∀ U : Finset V, ∑ x, (v * ind U x - #U) * (v * ind U x - #U) = v * #U * (v - #U) := by
    intro U
    have : ∀ x, ((v : ℝ) * ind U x - #U) * (v * ind U x - #U) =
        (v * v - 2 * v * #U) * ind U x + (#U * #U) := fun x => by
      linear_combination (v : ℝ) * v * i2 U x
    simp only [this, sum_add_distrib, ← mul_sum, sum_ind, sum_const, card_univ, hs.card,
      nsmul_eq_mul]
    ring
  let W : V → ℝ := fun y => 2 * nb G g y - (l - μ) * g y
  have W0 : ∑ y, W y = 0 := by
    simp only [W, sum_sub_distrib, ← mul_sum, sum_nb hs, g0]; ring
  have W2 : ∑ y, W y * W y = (((l : ℝ) - μ) ^ 2 + 4 * (k - μ)) * (v * #T * (v - #T)) := by
    have q := quad hs g g
    rw [g0, sq T] at q
    have : ∀ y, W y * W y = 4 * (nb G g y * nb G g y) - 4 * (l - μ) * (nb G g y * g y) +
        (l - μ) ^ 2 * (g y * g y) := fun y => by simp only [W]; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [q, sq T]; ring
  have WS : ∑ y, ind S y * W y = - (#S * #T * (2 * k - (l - μ))) := by
    have : ∀ y, ind S y * W y = ind S y * (- (#T * (2 * k - (l - μ)))) := by
      intro y
      by_cases hy : y ∈ S
      · have a1 : nb G g y = - (k * #T) := by
          have : nb G g y = v * nb G (ind T) y - #T * nb G (ind univ) y := by
            simp only [nb, g, mul_sum, ← sum_sub_distrib]
            exact sum_congr rfl fun x _ => by split_ifs <;> simp [ind]
          rw [this, nb_ind, nb_ind]
          have e1 : #{x ∈ T | G.Adj x y} = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]
            exact fun x hx a => n y hy x hx a.symm
          have e2 : #{x | G.Adj x y} = k := by
            rw [← hs.regular.degree_eq y, ← G.card_neighborFinset_eq_degree]
            congr 1; ext x; simp [G.adj_comm]
          rw [e1, e2]; push_cast; ring
        have a2 : ind T y = 0 := by simp [ind, disjoint_left.1 d hy]
        simp only [W, a1, g, a2]; ring
      · simp [ind, hy]
    simp only [this, ← sum_mul, sum_ind]; ring
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun y => v * ind S y - #S) W
  have e1 : ∑ y, (v * ind S y - #S) * W y = v * (- (#S * #T * (2 * k - (l - μ)))) := by
    rw [← WS, mul_sum]
    have : ∀ y, (v * ind S y - #S) * W y = v * (ind S y * W y) - #S * W y := fun y => by ring
    simp only [this, sum_sub_distrib, ← mul_sum, W0]; ring
  rw [e1] at cs
  simp only [pow_two (_ : ℝ)] at cs
  simp only [sq S, W2] at cs
  have p := param hs v0
  have s0 : (0 : ℝ) < #S := by exact_mod_cast hS
  have t0 : (0 : ℝ) < #T := by exact_mod_cast hT
  have pos : (0 : ℝ) < v * v * (#S * #T) := by positivity
  have key : (v : ℝ) * v * (#S * #T) * (#S * #T * (2 * k - (l - μ)) ^ 2) ≤
      v * v * (#S * #T) * ((v - #S) * (v - #T) * (((l : ℝ) - μ) ^ 2 + 4 * (k - μ))) := by
    nlinarith [cs]
  have key := le_of_mul_le_mul_left key pos
  have e2 : (2 * (k : ℝ) - (l - μ)) ^ 2 = (((l : ℝ) - μ) ^ 2 + 4 * (k - μ)) + 4 * v * μ := by
    linear_combination 4 * p
  rw [e2] at key
  have : (v : ℝ) * (4 * (μ : ℝ) * (#S * #T)) ≤
      v * ((v - #S - #T) * (((l : ℝ) - μ) ^ 2 + 4 * (k - μ))) := by nlinarith [key]
  exact le_of_mul_le_mul_left this v0'

/-- Cauchy–Schwarz for an independent set. -/
theorem indep_bound (hs : G.IsSRGWith v k l μ) (S : Finset V) (hS : 0 < #S)
    (n : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    (k : ℝ) ^ 2 * #S ≤ (v - #S) * ((k - μ) + μ * #S) := by
  have z : ∀ y ∈ S, nb G (ind S) y = 0 := fun y hy => by
    rw [nb_ind, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    exact fun x hx => n x hx y hy
  have q := quad hs (ind S) (ind S)
  have e0 : ∑ y, nb G (ind S) y * ind S y = 0 := sum_eq_zero fun y _ => by
    by_cases hy : y ∈ S
    · rw [z y hy]; ring
    · simp [ind, hy]
  have i2 : ∀ x, ind S x * ind S x = ind S x := fun x => by simp [ind]
  rw [e0] at q
  simp only [i2, sum_ind] at q
  have s := sum_nb hs (ind S)
  rw [sum_ind] at s
  have s' : ∑ y ∈ univ \ S, nb G (ind S) y = k * #S := by
    rw [← s, ← sum_sdiff (subset_univ S), sum_eq_zero (s := S) z, add_zero]
  have cs := sq_sum_le_card_mul_sum_sq (s := univ \ S) (f := nb G (ind S))
  have le : ∑ y ∈ univ \ S, nb G (ind S) y ^ 2 ≤ ∑ y, nb G (ind S) y * nb G (ind S) y := by
    simp only [← pow_two]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have c : (#(univ \ S) : ℝ) = v - #S := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hs.card, Nat.cast_sub]
    rw [← hs.card]; exact card_le_univ _
  rw [s', c] at cs
  have c0 : (0 : ℝ) ≤ v - #S := by rw [← c]; positivity
  have := cs.trans (mul_le_mul_of_nonneg_left le c0)
  rw [q] at this
  have s0 : (0 : ℝ) < #S := by exact_mod_cast hS
  refine le_of_mul_le_mul_left (a := (#S : ℝ)) ?_ s0
  nlinarith [this]

end HamSRG
