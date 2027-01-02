import MooreWindows.ShortDegrees

/-!
# A root for 18 deleted vertices

Some remaining vertex r has the property that each remaining neighbour of r
has at most two deleted neighbours, and each deleted neighbour at most one.
-/
namespace MooreWindows.Short.Moore
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V)

theorem exists_root (S : Finset V) (hS : #S ≤ 18) :
    ∃ r, r ∉ S ∧ ∀ c ∈ G.N r, (c ∉ S → #(G.N c ∩ S) ≤ 2) ∧ (c ∈ S → #(G.N c ∩ S) ≤ 1) := by
  let Bad : Finset V := univ.filter fun c =>
    (c ∉ S ∧ 3 ≤ #(G.N c ∩ S)) ∨ (c ∈ S ∧ 2 ≤ #(G.N c ∩ S))
  let X : Finset V := S ∪ Bad.biUnion fun c => G.N c \ S
  have key (c : V) : (if c ∈ Bad then ((#(G.N c \ S) : ℕ) : ℤ) else 0) ≤
      9 * (G.d S c ^ 2 - G.d S c) + if c ∈ S then 9 * G.d S c + 19 else 0 := by
    have h := card_sdiff_add_card_inter (G.N c) S
    rw [G.reg] at h
    have hd : G.d S c = ((#(G.N c ∩ S) : ℕ) : ℤ) := rfl
    have e : ((#(G.N c \ S) : ℕ) : ℤ) = 57 - G.d S c := by rw [hd]; omega
    have pos : 0 ≤ G.d S c := by rw [hd]; positivity
    have sq : 0 ≤ G.d S c ^ 2 - G.d S c := by
      rcases pos.eq_or_lt with h|h
      · rw [← h]; norm_num
      · nlinarith
    split
    next hb =>
      rcases (mem_filter.mp hb).2 with ⟨h1,h2⟩|⟨h1,h2⟩
      · have : 3 ≤ G.d S c := by rw [hd]; exact_mod_cast h2
        rw [e,ite_eq_right h1]
        nlinarith
      · have : 2 ≤ G.d S c := by rw [hd]; exact_mod_cast h2
        rw [e,ite_eq_left h1]
        nlinarith
    next => split <;> nlinarith
  have total : ((#(Bad.biUnion fun c => G.N c \ S) : ℕ) : ℤ) ≤
      9 * (#S:ℤ)^2 + 10 * #S := by
    have h1 : ((#(Bad.biUnion fun c => G.N c \ S) : ℕ) : ℤ) ≤ ∑ c ∈ Bad, ((#(G.N c \ S) : ℕ) : ℤ) := by
      exact_mod_cast card_biUnion_le
    have h2 := sum_le_sum (s := univ) fun c _ => key c
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,← mul_sum,sum_sub_distrib,
      G.second,G.first,sum_ite_mem,univ_inter,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h2
    linarith
  have size : #X < #(univ : Finset V) := by
    rw [card_univ,G.order]
    have h := card_union_le S (Bad.biUnion fun c => G.N c \ S)
    have b : (#S:ℤ) ≤ 18 := by exact_mod_cast hS
    have p : (0:ℤ) ≤ #S := by positivity
    have : ((#X : ℕ) : ℤ) ≤ 3114 := by
      have h' : ((#X : ℕ) : ℤ) ≤ #S + ((#(Bad.biUnion fun c => G.N c \ S) : ℕ) : ℤ) := by exact_mod_cast h
      nlinarith
    omega
  obtain ⟨r,_,hr⟩ := exists_of_ssubset (ssubset_univ_iff.mpr (fun h => by rw [h] at size; omega) : X ⊂ univ)
  have hrS : r ∉ S := fun h => hr (mem_union_left _ h)
  have good (c : V) (hc : c ∈ G.N r) (hb : c ∈ Bad) : False :=
    hr (mem_union_right _ (mem_biUnion.mpr ⟨c,hb,mem_sdiff.mpr ⟨G.symm hc,hrS⟩⟩))
  refine ⟨r,hrS,fun c hc => ⟨fun h => ?_,fun h => ?_⟩⟩ <;> by_contra! h'
  · exact good c hc (mem_filter.mpr ⟨mem_univ _,.inl ⟨h,h'⟩⟩)
  · exact good c hc (mem_filter.mpr ⟨mem_univ _,.inr ⟨h,h'⟩⟩)

end MooreWindows.Short.Moore
