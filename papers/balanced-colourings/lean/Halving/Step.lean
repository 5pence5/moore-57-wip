import Mathlib

/-!
# One recolouring

`X` is the set of red vertices and `p G X w` the number of red neighbours of `w`.
`low` vertices have at most 19 red neighbours. The weight `q` is `10^6` on low vertices and
falls quickly; `Q` is its sum. Removing a suitable vertex from `X` raises `Q` only slightly.
-/

open Finset

namespace Halving

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Number of neighbours of `w` in `X`. -/
def p (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (w : V) : ℕ :=
  #(G.neighborFinset w ∩ X)

def q (i : ℕ) : ℕ := [1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 200000, 41585, 8970, 2004, 463, 111, 28, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1].getD i 1

def Q (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℕ := ∑ w, q (p G X w)

lemma q_low {i : ℕ} (h : i ≤ 19) : q i = 1000000 := by interval_cases i <;> rfl

lemma q_big {i : ℕ} (h : 38 ≤ i) : q i = 1 := by
  by_cases h' : i < 40
  · interval_cases i <;> rfl
  · exact List.getD_eq_default _ _ (by simpa using h')

lemma q_facts : ∀ i < 40, q (i+1) ≤ q i ∧ (19 ≤ i → q i - q (i+1) ≤ 4 * q (i+1) ∧
    (i+1) * (q i - q (i+1)) ≤ 80 * q (i+1)) := by decide +kernel

lemma q_anti_succ (i : ℕ) : q (i+1) ≤ q i := by
  by_cases h : i < 40
  · exact (q_facts i h).1
  · rw [q_big (by omega), q_big (by omega)]

lemma q_anti : Antitone q := antitone_nat_of_succ_le q_anti_succ

lemma q_four {i : ℕ} (h : 20 ≤ i) : q (i-1) - q i ≤ 4 * q i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  by_cases h' : j < 40
  · exact ((q_facts j h').2 (by omega)).1
  · simp [q_big (show 38 ≤ j by omega), q_big (show 38 ≤ j+1 by omega)]

lemma q_eighty {i : ℕ} (h : 20 ≤ i) : i * (q (i-1) - q i) ≤ 80 * q i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  by_cases h' : j < 40
  · exact ((q_facts j h').2 (by omega)).2
  · simp [q_big (show 38 ≤ j by omega), q_big (show 38 ≤ j+1 by omega)]

def low (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V := {y | p G X y ≤ 19}

lemma p_erase {X : Finset V} {u : V} (hu : u ∈ X) (y : V) :
    p G (X.erase u) y = if G.Adj u y then p G X y - 1 else p G X y := by
  unfold p
  rw [inter_erase]
  split_ifs with h
  · rw [card_erase_of_mem]; simp [hu, h.symm]
  · rw [erase_eq_of_notMem]; simp [G.adj_comm, h]

/-- The rise of `Q`. -/
lemma Q_erase {X : Finset V} {u : V} (hu : u ∈ X) :
    Q G (X.erase u) = Q G X + ∑ y, if G.Adj u y then q (p G X y - 1) - q (p G X y) else 0 := by
  unfold Q; rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [p_erase hu]; split_ifs
  · have := q_anti (Nat.sub_le (p G X y) 1); omega
  · rfl

/-- Averaging over a set `U` of candidates, none next to a low vertex. -/
lemma exists_cheap {X U : Finset V} (hX : U ⊆ X) (hU : ∀ u ∈ U, ∀ y ∈ low G X, ¬ G.Adj u y)
    {C : ℕ} (hC : ∀ y, y ∉ low G X →
      #(G.neighborFinset y ∩ U) * (q (p G X y - 1) - q (p G X y)) ≤ C * q (p G X y))
    (hne : U.Nonempty) :
    ∃ u ∈ U, #U * (Q G (X.erase u) - Q G X) ≤ C * (Q G X - 1000000 * #(low G X)) := by
  set r : V → ℕ := fun u => ∑ y, if G.Adj u y then q (p G X y - 1) - q (p G X y) else 0 with hr
  have h1 : ∑ u ∈ U, r u ≤ C * (Q G X - 1000000 * #(low G X)) := by
    have e1 : ∑ u ∈ U, r u = ∑ y, #(G.neighborFinset y ∩ U) * (q (p G X y - 1) - q (p G X y)) := by
      rw [hr, sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      congr 2; ext u; simp [G.adj_comm, and_comm]
    have e2 : Q G X = 1000000 * #(low G X) + ∑ y ∈ univ \ low G X, q (p G X y) := by
      unfold Q; rw [← sum_sdiff (subset_univ (low G X)), add_comm]; congr 1
      rw [sum_congr rfl fun y hy => q_low (by simpa [low] using hy), sum_const, smul_eq_mul, mul_comm]
    rw [e1, e2, Nat.add_sub_cancel_left, mul_sum, ← sum_sdiff (subset_univ (low G X))]
    have e3 : ∑ y ∈ low G X, #(G.neighborFinset y ∩ U) * (q (p G X y - 1) - q (p G X y)) = 0 := by
      refine sum_eq_zero fun y hy => ?_
      have : G.neighborFinset y ∩ U = ∅ := by
        ext u; simp only [mem_inter, SimpleGraph.mem_neighborFinset, notMem_empty, iff_false]
        exact fun h => hU u h.2 y hy h.1.symm
      simp [this]
    rw [e3, add_zero]
    exact sum_le_sum fun y hy => hC y (mem_sdiff.1 hy).2
  obtain ⟨u, hu, h⟩ := exists_min_image U r hne
  refine ⟨u, hu, ?_⟩
  rw [Q_erase (hX hu), Nat.add_sub_cancel_left]
  refine le_trans ?_ h1
  rw [← smul_eq_mul]; exact card_nsmul_le_sum U r _ h

lemma low_mul_le (X : Finset V) : 1000000 * #(low G X) ≤ Q G X := by
  unfold Q; refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (low G X)))
  rw [mul_comm, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun y hy => (q_low (by simpa [low] using hy)).ge

section
variable (hG : G.IsSRGWith 3250 57 0 1)
include hG

lemma common_le {y w : V} (h : y ≠ w) : #(G.neighborFinset w ∩ G.neighborFinset y) ≤ 1 := by
  have e : #(G.neighborFinset w ∩ G.neighborFinset y) = Fintype.card (G.commonNeighbors w y) := by
    rw [← Set.toFinset_card]; congr 1; ext z
    rw [Set.mem_toFinset]; simp [SimpleGraph.commonNeighbors]
  rw [e]
  by_cases a : G.Adj w y
  · rw [hG.of_adj w y a]; omega
  · exact (hG.of_not_adj h.symm a).le

/-- Repairing a vertex with at least 39 red neighbours. -/
theorem repair {X : Finset V} {w : V} (hw : 39 ≤ p G X w) (hQ : Q G X < 39 * 1000000) :
    ∃ u ∈ X, G.Adj u w ∧ (∀ y, G.Adj u y → 20 ≤ p G X y) ∧
      39 * Q G (X.erase u) ≤ 43 * Q G X := by
  set U := (G.neighborFinset w ∩ X).filter (fun u => ∀ y ∈ low G X, ¬ G.Adj u y) with hU
  have hl := low_mul_le (G := G) X
  have hwl : w ∉ low G X := by simp [low]; omega
  have hc : 39 ≤ #U + #(low G X) := by
    refine hw.trans ?_
    have : G.neighborFinset w ∩ X ⊆
        U ∪ (low G X).biUnion fun y => G.neighborFinset w ∩ G.neighborFinset y := by
      intro u hu
      by_cases h : ∀ y ∈ low G X, ¬ G.Adj u y
      · exact mem_union_left _ (mem_filter.2 ⟨hu, h⟩)
      · push Not at h; obtain ⟨y, hy, a⟩ := h
        refine mem_union_right _ (mem_biUnion.2 ⟨y, hy, ?_⟩)
        simpa [a.symm] using (mem_inter.1 hu).1
    refine (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine card_biUnion_le.trans ?_
    rw [card_eq_sum_ones]
    exact sum_le_sum fun y hy => common_le hG fun e => hwl (e ▸ hy)
  obtain ⟨u, hu, h⟩ := exists_cheap (G := G) (X := X) (U := U) (C := 4)
    (fun u hu => (mem_inter.1 (mem_filter.1 hu).1).2) (fun u hu => (mem_filter.1 hu).2) (by
      intro y hy
      by_cases e : y = w
      · subst e; simp [q_big (show 38 ≤ p G X y by omega), q_big (show 38 ≤ p G X y - 1 by omega)]
      · have h1 : #(G.neighborFinset y ∩ U) ≤ 1 := by
          refine (card_le_card ?_).trans (common_le hG (Ne.symm e))
          exact inter_subset_inter_left fun u hu => (mem_inter.1 (mem_filter.1 hu).1).1
        have h2 := q_four (i := p G X y) (by simp [low] at hy; omega)
        exact (Nat.mul_le_mul_right _ h1).trans (by simpa using h2)) (card_pos.1 (by omega))
  have hu' := mem_filter.1 hu
  have hu2 := mem_inter.1 hu'.1
  refine ⟨u, hu2.2, by simpa [G.adj_comm] using hu2.1, fun y a => ?_, ?_⟩
  · by_contra h'; exact hu'.2 y (by simp [low]; omega) a
  · have mono : Q G X ≤ Q G (X.erase u) := by rw [Q_erase hu2.2]; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le mono
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hl
    rw [hd, Nat.add_sub_cancel_left] at h
    have hzz : Q G X - 1000000 * #(low G X) = z := by omega
    rw [hzz] at h
    rw [hd]
    set a := #(low G X)
    have h3 : (39 - (a:ℤ)) * d ≤ 4 * z := by
      have : (39 - (a:ℤ)) ≤ #U := by omega
      calc (39 - (a:ℤ)) * d ≤ #U * d := by gcongr
        _ ≤ 4 * z := by exact_mod_cast h
    have h4 : (0:ℤ) < 39 - a := by omega
    have h5 : (39 - (a:ℤ)) * (39 * d) ≤ (39 - (a:ℤ)) * (4 * Q G X) := by
      have hz' : (Q G X : ℤ) = 1000000 * a + z := by exact_mod_cast hz
      have hQ' : (Q G X : ℤ) < 39 * 1000000 := by exact_mod_cast hQ
      have : (0:ℤ) ≤ a * (39 * 1000000 - Q G X) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have := le_of_mul_le_mul_left h5 h4
    zify; linarith

omit hG in
/-- Removing a vertex from a set of more than 1,625. -/
theorem balance {X : Finset V} (hX : 1625 < #X) (hQ : 19 * Q G X < 1625 * 1000000) :
    ∃ u ∈ X, (∀ y, G.Adj u y → 20 ≤ p G X y) ∧ 325 * Q G (X.erase u) ≤ 341 * Q G X := by
  set U := X.filter (fun u => ∀ y ∈ low G X, ¬ G.Adj u y) with hU
  have hl := low_mul_le (G := G) X
  have hc : #X ≤ #U + 19 * #(low G X) := by
    have : X ⊆ U ∪ (low G X).biUnion fun y => G.neighborFinset y ∩ X := by
      intro u hu
      by_cases h : ∀ y ∈ low G X, ¬ G.Adj u y
      · exact mem_union_left _ (mem_filter.2 ⟨hu, h⟩)
      · push Not at h; obtain ⟨y, hy, a⟩ := h
        refine mem_union_right _ (mem_biUnion.2 ⟨y, hy, ?_⟩)
        simp [hu, a.symm]
    refine (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine card_biUnion_le.trans ?_
    rw [mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y hy => (mem_filter.1 hy).2
  obtain ⟨u, hu, h⟩ := exists_cheap (G := G) (X := X) (U := U) (C := 80)
    (fun u hu => (mem_filter.1 hu).1) (fun u hu => (mem_filter.1 hu).2) (by
      intro y hy
      have h1 : #(G.neighborFinset y ∩ U) ≤ p G X y :=
        card_le_card (inter_subset_inter_left (filter_subset _ _))
      exact (Nat.mul_le_mul_right _ h1).trans (q_eighty (by simp [low] at hy; omega)))
    (card_pos.1 (by omega))
  have hu' := mem_filter.1 hu
  refine ⟨u, hu'.1, fun y a => ?_, ?_⟩
  · by_contra h'; exact hu'.2 y (by simp [low]; omega) a
  · have mono : Q G X ≤ Q G (X.erase u) := by rw [Q_erase hu'.1]; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le mono
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hl
    rw [hd, Nat.add_sub_cancel_left] at h
    have hzz : Q G X - 1000000 * #(low G X) = z := by omega
    rw [hzz] at h
    rw [hd]
    set a := #(low G X)
    have h3 : (1625 - 19 * (a:ℤ)) * d ≤ 80 * z := by
      have : (1625 - 19 * (a:ℤ)) ≤ #U := by omega
      calc (1625 - 19 * (a:ℤ)) * d ≤ #U * d := by gcongr
        _ ≤ 80 * z := by exact_mod_cast h
    have h4 : (0:ℤ) < 1625 - 19 * a := by omega
    have h5 : (1625 - 19 * (a:ℤ)) * (325 * d) ≤ (1625 - 19 * (a:ℤ)) * (16 * Q G X) := by
      have hz' : (Q G X : ℤ) = 1000000 * a + z := by exact_mod_cast hz
      have hQ' : 19 * (Q G X : ℤ) < 1625 * 1000000 := by exact_mod_cast hQ
      have : (0:ℤ) ≤ a * (1625 * 1000000 - 19 * Q G X) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have := le_of_mul_le_mul_left h5 h4
    zify; linarith

end
end Halving
