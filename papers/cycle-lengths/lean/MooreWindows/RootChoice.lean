import MooreWindows.ShortDegrees

/-!
# A root for 26 deleted vertices

Some remaining vertex r has the property that each remaining neighbour of r
has at most three deleted neighbours, and each deleted neighbour at most two.
Count the pairs of deleted vertices at each vertex where this fails.
-/
namespace MooreWindows.Short.Moore
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V)

theorem exists_root (S : Finset V) (hS : #S ≤ 26) :
    ∃ r, r ∉ S ∧ ∀ c ∈ G.N r, (c ∉ S → #(G.N c ∩ S) ≤ 3) ∧ (c ∈ S → #(G.N c ∩ S) ≤ 2) := by
  let A : Finset V := univ.filter fun c => c ∉ S ∧ 4 ≤ #(G.N c ∩ S)
  let B : Finset V := univ.filter fun c => c ∈ S ∧ 3 ≤ #(G.N c ∩ S)
  let X : Finset V := S ∪ (A.biUnion (fun c => G.N c \ S) ∪ B.biUnion fun c => G.N c \ S)
  have key (c : V) : (if c ∈ A then (12:ℤ) else 0) + (if c ∈ B then (9:ℤ) else 0) ≤
      (G.d S c ^ 2 - G.d S c) + if c ∈ S then G.d S c else 0 := by
    have hd : G.d S c = ((#(G.N c ∩ S) : ℕ) : ℤ) := rfl
    have pos : 0 ≤ G.d S c := by rw [hd]; positivity
    have sq : 0 ≤ G.d S c ^ 2 - G.d S c := by
      rcases pos.eq_or_lt with h|h
      · rw [← h]; norm_num
      · nlinarith
    by_cases hc : c ∈ S
    · have hA : c ∉ A := fun h => (mem_filter.mp h).2.1 hc
      rw [ite_eq_right hA,ite_eq_left hc]
      split
      next hb =>
        have : 3 ≤ G.d S c := by rw [hd]; exact_mod_cast (mem_filter.mp hb).2.2
        nlinarith
      next => linarith
    · have hB : c ∉ B := fun h => hc (mem_filter.mp h).2.1
      rw [ite_eq_right hB,ite_eq_right hc]
      split
      next hb =>
        have : 4 ≤ G.d S c := by rw [hd]; exact_mod_cast (mem_filter.mp hb).2.2
        nlinarith
      next => linarith
  have pairs : 12 * (#A:ℤ) + 9 * #B ≤ (#S:ℤ)^2 - #S := by
    have h := sum_le_sum (s := univ) fun c _ => key c
    simp only [sum_add_distrib,sum_sub_distrib,G.second,G.first,sum_ite_mem,univ_inter,sum_const,
      nsmul_eq_mul] at h
    linarith
  have size (c : V) : #(G.N c \ S) + #(G.N c ∩ S) = 57 := by
    rw [card_sdiff_add_card_inter,G.reg]
  have hA : #(A.biUnion fun c => G.N c \ S) ≤ #A * 53 := card_biUnion_le_card_mul _ _ _ (by
    intro c hc
    have := (mem_filter.mp hc).2.2
    have := size c
    omega)
  have hB : #(B.biUnion fun c => G.N c \ S) ≤ #B * 54 := card_biUnion_le_card_mul _ _ _ (by
    intro c hc
    have := (mem_filter.mp hc).2.2
    have := size c
    omega)
  have small : #X < #(univ : Finset V) := by
    rw [card_univ,G.order]
    have h := card_union_le S (A.biUnion (fun c => G.N c \ S) ∪ B.biUnion fun c => G.N c \ S)
    have h' := card_union_le (A.biUnion fun c => G.N c \ S) (B.biUnion fun c => G.N c \ S)
    have b : #B ≤ #S := card_le_card fun c hc => (mem_filter.mp hc).2.1
    have q : 12 * #A + 9 * #B ≤ 650 := by
      have b : (#S:ℤ) ≤ 26 := by exact_mod_cast hS
      have p : (0:ℤ) ≤ #S := by positivity
      have : 12 * (#A:ℤ) + 9 * #B ≤ 650 := by nlinarith
      exact_mod_cast this
    have most : #A * 53 + #B * 54 ≤ 3206 := by
      have b : #B ≤ 26 := b.trans hS
      generalize #A = x at q
      generalize #B = y at q b
      interval_cases y <;> omega
    change #S + _ ≥ #X at h
    omega
  obtain ⟨r,_,hr⟩ := exists_of_ssubset (ssubset_univ_iff.mpr (fun h => by rw [h] at small; omega) : X ⊂ univ)
  have hrS : r ∉ S := fun h => hr (mem_union_left _ h)
  refine ⟨r,hrS,fun c hc => ⟨fun h => ?_,fun h => ?_⟩⟩ <;> by_contra! h'
  · exact hr (mem_union_right _ (mem_union_left _ (mem_biUnion.mpr
      ⟨c,mem_filter.mpr ⟨mem_univ _,h,h'⟩,mem_sdiff.mpr ⟨G.symm hc,hrS⟩⟩)))
  · exact hr (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr
      ⟨c,mem_filter.mpr ⟨mem_univ _,h,h'⟩,mem_sdiff.mpr ⟨G.symm hc,hrS⟩⟩)))

end MooreWindows.Short.Moore
