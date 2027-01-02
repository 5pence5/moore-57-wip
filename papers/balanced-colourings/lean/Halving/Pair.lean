import Halving.Majority

/-!
# Two neighbours after the majority step
-/

open Finset

namespace Halving

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Subsets of a 56-set for which the rule keeps (`t = true`) or rejects a vertex, where `s` says
whether that vertex is in the set and `d` whether its special neighbour is. -/
def H (s : Bool) (d : ℕ) (t : Bool) (b : ℕ) : ℕ :=
  ∑ r ∈ range 57, Nat.choose 56 r * if T s (d+r) = t then b^r else 0

def pairSum (b : ℕ) : ℕ := (1+b)^3136 *
  ((H false 0 true b * H false 0 true b + H false 0 false b * H false 0 false b) +
   2 * b * (H true 0 true b * H false 1 true b + H true 0 false b * H false 1 false b) +
   b^2 * (H true 1 true b * H true 1 true b + H true 1 false b * H true 1 false b))

lemma four_split {A B R U : Finset V} (h1 : Disjoint A (B ∪ R)) (h2 : Disjoint B R)
    (hU : U = A ∪ (B ∪ R)) (f g h : Finset V → ℕ) :
    ∑ S ∈ U.powerset, f (S ∩ A) * (g (S ∩ B) * h (S ∩ R)) =
      (∑ S ∈ A.powerset, f S) * ((∑ S ∈ B.powerset, g S) * ∑ S ∈ R.powerset, h S) := by
  rw [← sum_split h2 rfl g h, ← sum_split h1 hU f fun S => g (S ∩ B) * h (S ∩ R)]
  refine sum_congr rfl fun S _ => ?_
  rw [inter_assoc, inter_assoc, inter_eq_right.2 subset_union_left,
    inter_eq_right.2 subset_union_right]

attribute [irreducible] H

section
variable (hG : G.IsSRGWith 3250 57 0 1)
include hG

lemma H_sum {A : Finset V} (hA : #A = 56) (s : Bool) (d : ℕ) (t : Bool) (b : ℕ) :
    ∑ S ∈ A.powerset, b^#S * (if T s (d+#S) = t then 1 else 0) = H s d t b := by
  rw [sum_size A fun r => b^r * (if T s (d+r) = t then 1 else 0), hA]
  unfold H; exact sum_congr rfl fun r _ => by simp

/-- One of the four cases for which of `w`, `v` lie in `S`. -/
lemma case_sum {w v : V} (b : ℕ) {A B R U : Finset V} (h1 : Disjoint A (B ∪ R)) (h2 : Disjoint B R)
    (hU : U = A ∪ (B ∪ R)) (hA : #A = 56) (hB : #B = 56)
    (f : Finset V → Finset V) (s t : Bool)
    (hf : ∀ S ⊆ U, #(f S) = #S + s.toNat + t.toNat ∧ decide (w ∈ f S) = s ∧ decide (v ∈ f S) = t ∧
      p G (f S) w = t.toNat + #(S ∩ A) ∧ p G (f S) v = s.toNat + #(S ∩ B)) :
    ∑ S ∈ U.powerset, b^#(f S) * (if (w ∈ maj G (f S) ↔ v ∈ maj G (f S)) then 1 else 0) =
      b^(s.toNat + t.toNat) * (1+b)^#R *
        (H s t.toNat true b * H t s.toNat true b + H s t.toNat false b * H t s.toNat false b) := by
  have e : ∀ S ∈ U.powerset,
      b^#(f S) * (if (w ∈ maj G (f S) ↔ v ∈ maj G (f S)) then 1 else 0) =
      b^(s.toNat + t.toNat) *
       ((b^#(S ∩ A) * (if T s (t.toNat + #(S ∩ A)) = true then 1 else 0)) *
        ((b^#(S ∩ B) * (if T t (s.toNat + #(S ∩ B)) = true then 1 else 0)) * b^#(S ∩ R)) +
       (b^#(S ∩ A) * (if T s (t.toNat + #(S ∩ A)) = false then 1 else 0)) *
        ((b^#(S ∩ B) * (if T t (s.toNat + #(S ∩ B)) = false then 1 else 0)) * b^#(S ∩ R))) := by
    intro S hS
    have hS := mem_powerset.1 hS
    obtain ⟨a1, a2, a3, a4, a5⟩ := hf S hS
    have c : #S = #(S ∩ A) + (#(S ∩ B) + #(S ∩ R)) := by
      rw [← card_union_of_disjoint (h2.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, ← card_union_of_disjoint (h1.mono inter_subset_right
          inter_subset_right), ← inter_union_distrib_left, ← hU, inter_eq_left.2 hS]
    have m1 : w ∈ maj G (f S) ↔ T s (t.toNat + #(S ∩ A)) = true := by
      rw [maj, mem_filter, a2, a4]; simp
    have m2 : v ∈ maj G (f S) ↔ T t (s.toNat + #(S ∩ B)) = true := by
      rw [maj, mem_filter, a3, a5]; simp
    rw [a1, c]; simp only [m1, m2]
    cases T s (t.toNat + #(S ∩ A)) <;> cases T t (s.toNat + #(S ∩ B)) <;> simp <;> ring
  rw [sum_congr rfl e, ← mul_sum, sum_add_distrib, four_split h1 h2 hU
      (fun S => b^#S * (if T s (t.toNat + #S) = true then 1 else 0))
      (fun S => b^#S * (if T t (s.toNat + #S) = true then 1 else 0)) (fun S => b^#S),
    four_split h1 h2 hU
      (fun S => b^#S * (if T s (t.toNat + #S) = false then 1 else 0))
      (fun S => b^#S * (if T t (s.toNat + #S) = false then 1 else 0)) (fun S => b^#S),
    H_sum hG hA, H_sum hG hB, H_sum hG hA, H_sum hG hB]
  have hr : ∑ S ∈ R.powerset, b^#S = (1+b)^#R := by
    rw [sum_size R fun r => b^r, add_comm 1 b, add_pow]
    exact sum_congr rfl fun r _ => by simp [mul_comm]
  rw [hr]; ring

/-- How often two adjacent vertices are treated alike, by size of `S`. -/
theorem pair_gen (b : ℕ) {w v : V} (h : G.Adj w v) :
    ∑ S : Finset V, b^#S * (if (w ∈ maj G S ↔ v ∈ maj G S) then 1 else 0) = pairSum b := by
  set A := C G v w with hAd
  set B := C G w v with hBd
  have hne : w ≠ v := h.ne
  set R := (univ : Finset V) \ insert w (insert v (A ∪ B)) with hRd
  set U := A ∪ (B ∪ R) with hU
  have hA : #A = 56 := card_C hG h.symm
  have hB : #B = 56 := card_C hG h
  have wA : w ∉ A := u_notMem_C v w
  have vA : v ∉ A := by simp [hAd, C]
  have vB : v ∉ B := u_notMem_C w v
  have wB : w ∉ B := by simp [hBd, C]
  have dAB : Disjoint A B := by
    rw [disjoint_left]; intro z hz hz'
    simp only [hAd, hBd, C, mem_erase, SimpleGraph.mem_neighborFinset] at hz hz'
    exact no_tri hG hz.2 hz'.2.symm h
  have dBR : Disjoint B R := by
    rw [disjoint_left]; intro z hz hz'; simp [hRd, hz] at hz'
  have dA : Disjoint A (B ∪ R) := by
    rw [disjoint_union_right]; refine ⟨dAB, ?_⟩
    rw [disjoint_left]; intro z hz hz'; simp [hRd, hz] at hz'
  have hR : #R = 3136 := by
    have c0 : #(insert w (insert v (A ∪ B))) = 114 := by
      rw [card_insert_of_notMem (by simp [hne, wA, wB]), card_insert_of_notMem (by simp [vA, vB]),
        card_union_of_disjoint dAB, hA, hB]
    rw [hRd, card_sdiff_of_subset (subset_univ _), c0, card_univ, hG.card]
  have wU : w ∉ U := by simp [hU, wA, wB, hRd]
  have vU : v ∉ U := by simp [hU, vA, vB, hRd]
  have un : (univ : Finset V) = insert w (insert v U) := by
    symm; rw [eq_univ_iff_forall]; intro z
    simp only [hU, hRd, mem_insert, mem_union, mem_sdiff, mem_univ, true_and]; tauto
  have wU' : w ∉ insert v U := by simp [hne, wU]
  have nw : ∀ S ⊆ U, G.neighborFinset w ∩ S = S ∩ A := by
    intro S hS; ext z
    simp only [hAd, C, mem_inter, mem_erase]
    exact ⟨fun a => ⟨a.2, fun e => vU (e ▸ hS a.2), a.1⟩, fun a => ⟨a.2.2, a.1⟩⟩
  have nv : ∀ S ⊆ U, G.neighborFinset v ∩ S = S ∩ B := by
    intro S hS; ext z
    simp only [hBd, C, mem_inter, mem_erase]
    exact ⟨fun a => ⟨a.2, fun e => wU (e ▸ hS a.2), a.1⟩, fun a => ⟨a.2.2, a.1⟩⟩
  have iA : ∀ S : Finset V, S ∩ A ⊆ A := fun S => inter_subset_right
  have c00 := case_sum hG (w := w) (v := v) b dA dBR hU hA hB (fun S => S) false false (by
    intro S hS
    have a : w ∉ S := fun h => wU (hS h)
    have c : v ∉ S := fun h => vU (hS h)
    simp [a, c, p, nw S hS, nv S hS])
  have c01 := case_sum hG (w := w) (v := v) b dA dBR hU hA hB (fun S => insert v S) false true (by
    intro S hS
    have a : w ∉ S := fun h => wU (hS h)
    have c : v ∉ S := fun h => vU (hS h)
    have c' : v ∉ S ∩ A := fun h => c (mem_inter.1 h).1
    refine ⟨by simp [c], by simp [a, hne], by simp, ?_, ?_⟩
    · unfold p
      rw [inter_insert_of_mem (by simpa using h), nw S hS, card_insert_of_notMem c']
      simp [add_comm]
    · unfold p
      rw [inter_insert_of_notMem (by simp), nv S hS]; simp)
  have c10 := case_sum hG (w := w) (v := v) b dA dBR hU hA hB (fun S => insert w S) true false (by
    intro S hS
    have a : w ∉ S := fun h => wU (hS h)
    have c : v ∉ S := fun h => vU (hS h)
    have c' : w ∉ S ∩ B := fun h => a (mem_inter.1 h).1
    refine ⟨by simp [a], by simp, by simp [c, hne.symm], ?_, ?_⟩
    · unfold p
      rw [inter_insert_of_notMem (by simp), nw S hS]; simp
    · unfold p
      rw [inter_insert_of_mem (by simpa using h.symm), nv S hS, card_insert_of_notMem c']
      simp [add_comm])
  have c11 := case_sum hG (w := w) (v := v) b dA dBR hU hA hB
    (fun S => insert w (insert v S)) true true (by
    intro S hS
    have a : w ∉ S := fun h => wU (hS h)
    have c : v ∉ S := fun h => vU (hS h)
    have c' : v ∉ S ∩ A := fun h => c (mem_inter.1 h).1
    have c2 : w ∉ S ∩ B := fun h => a (mem_inter.1 h).1
    refine ⟨?_, by simp, by simp, ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [a, hne]), card_insert_of_notMem c]; rfl
    · unfold p
      rw [inter_insert_of_notMem (by simp), inter_insert_of_mem (by simpa using h), nw S hS,
        card_insert_of_notMem c']
      simp [add_comm]
    · unfold p
      rw [inter_insert_of_mem (by simpa using h.symm), inter_insert_of_notMem (by simp), nv S hS,
        card_insert_of_notMem c2]
      simp [add_comm])
  rw [← powerset_univ, un, sum_point wU', sum_point vU, sum_point vU, c00, c01, c10, c11, hR, pairSum]
  simp only [Bool.toNat_false, Bool.toNat_true]
  generalize (1+b)^3136 = Z
  generalize H false 0 true b = h1, H false 0 false b = h2, H true 0 true b = h3,
    H true 0 false b = h4, H false 1 true b = h5, H false 1 false b = h6, H true 1 true b = h7,
    H true 1 false b = h8
  ring

end
end Halving
