import Halving.Number

/-!
# Halving a degree-57 Moore graph

Every half-and-half split has a vertex whose neighbours differ by at least 7, and some split has
all differences at most 19.
-/

open Finset

namespace Halving

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The sum of `x w * x v` over ordered pairs of neighbours. -/
def pr (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℤ :=
  ∑ w, ∑ v ∈ G.neighborFinset w, sg X w * sg X v

/-- The total weight, with the balance term rewritten by `sum_sq`. -/
lemma weight_eq (hG : G.IsSRGWith 3250 57 0 1) (X : Finset V) :
    (∑ w, phi (p G X w) : ℤ) + 41250 * tot X ^ 2 =
      ∑ w, (cost (p G X w) : ℤ) + 41250 * pr G X
        - 41250 * 182000 := by
  have h1 : ∀ w, (cost (p G X w) : ℤ) = phi (p G X w) + 41250 * df G X w ^ 2 := by
    intro w
    rw [df_p hG, cost]; push_cast
    rcases le_total 57 (2 * p G X w) with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  have h2 : pr G X = ∑ w, sg X w * df G X w := by
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum, df_eq]; congr 1
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.neighborFinset_eq_filter, sum_filter]
  simp_rw [h1, sum_add_distrib, ← mul_sum]
  rw [h2]; linarith [sum_sq hG X]

omit [Fintype V] in
lemma sg_mul (X : Finset V) (w v : V) :
    sg X w * sg X v = 2 * ((if (w ∈ X ↔ v ∈ X) then 1 else 0 : ℕ) : ℤ) - 1 := by
  unfold sg; by_cases a : w ∈ X <;> by_cases b : v ∈ X <;> simp [a, b]

section
variable (hG : G.IsSRGWith 3250 57 0 1)
include hG

lemma base_big : 2 ^ Fintype.card V < base := by
  rw [hG.card, base]; exact Nat.pow_lt_pow_right (by norm_num) (by norm_num)

lemma law_count (w : V) (j : ℕ) :
    ∑ S ∈ powersetCard 1625 (univ : Finset V), (if p G (maj G S) w = j then 1 else 0) = N j := by
  rw [count_digit base 1625 _ (fun S => by split_ifs <;> simp) (base_big hG)
    (by rw [hG.card]; norm_num), law_gen hG]; rfl

lemma pair_count {w v : V} (h : G.Adj w v) :
    ∑ S ∈ powersetCard 1625 (univ : Finset V),
      (if (w ∈ maj G S ↔ v ∈ maj G S) then 1 else 0) = dig (pairSum base) := by
  rw [count_digit base 1625 _ (fun S => by split_ifs <;> simp) (base_big hG)
    (by rw [hG.card]; norm_num), pair_gen hG _ h]; rfl

/-- Sums of a function of the number of red neighbours. -/
lemma fun_count (w : V) (g : ℕ → ℕ) :
    ∑ S ∈ powersetCard 1625 (univ : Finset V), g (p G (maj G S) w) =
      ∑ j ∈ range 58, g j * N j := by
  simp_rw [← law_count hG w, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have := p_le hG (maj G S) w
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq, ite_eq_left (by rw [mem_range]; omega)]

/-- Some set `S` of 1,625 vertices gives a majority set of small weight. -/
theorem exists_light : ∃ S : Finset V,
    (∑ w, phi (p G (maj G S) w) : ℤ) + 41250 * tot (maj G S) ^ 2 < 304000000 := by
  obtain ⟨M, P, fc, pc, num⟩ : ∃ (M : ℕ → ℕ) (P : ℕ),
      (∀ (w : V) (g : ℕ → ℕ), ∑ S ∈ powersetCard 1625 (univ : Finset V), g (p G (maj G S) w) =
        ∑ j ∈ range 58, g j * M j) ∧
      (∀ w v : V, G.Adj w v → ∑ S ∈ powersetCard 1625 (univ : Finset V),
        (if (w ∈ maj G S ↔ v ∈ maj G S) then 1 else 0) = P) ∧
      3250 * ∑ j ∈ range 58, cost j * M j + 41250 * 185250 * 2 * P <
        (304000000 + 41250 * (182000 + 185250)) * ∑ j ∈ range 58, M j :=
    ⟨N, dig (pairSum base), fun_count hG, fun _ _ h => pair_count hG h, numbers⟩
  by_contra! h
  set F := powersetCard 1625 (univ : Finset V) with hF
  have c1 : ((#F : ℕ) : ℤ) = ∑ j ∈ range 58, (M j : ℤ) := by
    have hne : Nonempty V := Fintype.card_pos_iff.1 (by rw [hG.card]; norm_num)
    have := fc hne.some fun _ => 1
    simp only [sum_const, smul_eq_mul, mul_one, one_mul] at this
    exact_mod_cast this
  have h1 : (304000000 : ℤ) * #F ≤
      ∑ S ∈ F, ((∑ w, phi (p G (maj G S) w) : ℤ) + 41250 * tot (maj G S) ^ 2) := by
    rw [mul_comm, ← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun S _ => h S
  simp_rw [weight_eq hG, sum_sub_distrib, sum_add_distrib, ← mul_sum] at h1
  have h2 : ∑ S ∈ F, ∑ w, (cost (p G (maj G S) w) : ℤ) =
      3250 * ∑ j ∈ range 58, (cost j : ℤ) * M j := by
    rw [sum_comm]
    have : ∀ w, ∑ S ∈ F, (cost (p G (maj G S) w) : ℤ) = ∑ j ∈ range 58, (cost j : ℤ) * M j :=
      fun w => by exact_mod_cast fc w cost
    simp_rw [this]; simp [hG.card]
  have h3 : ∑ S ∈ F, pr G (maj G S) =
      185250 * (2 * (P : ℤ) - #F) := by
    unfold pr
    rw [sum_comm]
    have : ∀ w, ∑ S ∈ F, ∑ v ∈ G.neighborFinset w, sg (maj G S) w * sg (maj G S) v =
        57 * (2 * (P : ℤ) - #F) := by
      intro w
      rw [sum_comm]
      have : ∀ v ∈ G.neighborFinset w, ∑ S ∈ F, sg (maj G S) w * sg (maj G S) v =
          2 * (P : ℤ) - #F := by
        intro v hv
        rw [← pc w v (by simpa using hv)]
        simp_rw [sg_mul, sum_sub_distrib, ← mul_sum]
        push_cast; simp [hF]
      rw [sum_congr rfl this, sum_const, SimpleGraph.card_neighborFinset_eq_degree, hG.regular w]
      simp
    simp_rw [this]; simp [hG.card]; ring
  rw [h2, h3] at h1
  have h4 : (3250 * ∑ j ∈ range 58, (cost j : ℤ) * M j +
      41250 * 185250 * 2 * (P : ℤ)) <
      (304000000 + 41250 * (182000 + 185250)) * ∑ j ∈ range 58, (M j : ℤ) := by
    exact_mod_cast num
  rw [← c1] at h4
  simp only [sum_const, nsmul_eq_mul] at h1
  linarith

/-- **Theorem.** The vertices can be cut into two sets of 1,625 so that every vertex has between
19 and 38 neighbours in each. -/
theorem halving_19 : ∃ Y : Finset V, #Y = 1625 ∧ ∀ w, |df G Y w| ≤ 19 := by
  obtain ⟨S, hS⟩ := exists_light hG
  set X := maj G S
  have hc := card_compl_add_card X
  rw [hG.card] at hc
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (tot X = 2 * t ∨ tot X = -(2 * t)) := by
    have := tot_eq X; rw [hG.card] at this
    rcases le_total 1625 #X with h | h
    · exact ⟨#X - 1625, Or.inl (by rw [this]; omega)⟩
    · exact ⟨1625 - #X, Or.inr (by rw [this]; omega)⟩
  have h1 := tot_eq X
  rw [hG.card] at h1
  have h2 : tot X ^ 2 = 4 * (t:ℤ)^2 := by rcases ht with h | h <;> rw [h] <;> ring
  rw [h2] at hS
  have h3 : ∑ w, phi (p G X w) + 165000 * t^2 < 304000000 := by zify; linarith
  obtain ⟨Y, a, b⟩ := good_half hG (X := X) (t := t) (by omega) (by omega) h3
  refine ⟨Y, a, fun w => ?_⟩
  rw [df_p hG, abs_le]; have := b w; omega

/-- **Both limits.** -/
theorem halving : (∀ X : Finset V, ∃ w, 7 ≤ |df G X w|) ∧
    ∃ Y : Finset V, #Y = 1625 ∧ ∀ w, |df G Y w| ≤ 19 :=
  ⟨seven_le hG, halving_19 hG⟩

end
end Halving
