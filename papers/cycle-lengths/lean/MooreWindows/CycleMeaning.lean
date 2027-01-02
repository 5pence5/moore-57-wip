import MooreWindows.ShortCycle

/-!
# Reading an orbit cycle as an explicit cyclic tour

Starting at any vertex, iteration visits exactly the specified vertices,
once each before returning to the start.
-/
namespace MooreWindows.Short.Cycle
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} (C : Cycle G)

theorem tour :
    ∃ f : ℕ → V, f #C.S = f 0 ∧ (∀ i, f (i+1) ∈ G.N (f i)) ∧
      (∀ i j, i < j → j < #C.S → f i ≠ f j) ∧ (range #C.S).image f = C.S := by
  have hn : 0 < #C.S := by have := C.length; omega
  obtain ⟨x,hx⟩ := card_pos.mp hn
  let v := fun i : ℕ => C.next^[i] x
  have succ (i : ℕ) : v (i+1) = C.next (v i) := Function.iterate_succ_apply' _ _ _
  have inside (i : ℕ) : v i ∈ C.S := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [succ]
      exact C.closed _ ih
  have distinct' {i j : ℕ} (hij : i < j) (hj : j < #C.S) : v i ≠ v j := by
    intro he
    let T := (range j).image v
    have m : x ∈ T := mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    have sub : C.S ⊆ T := by
      refine C.orbit (fun t => t ∈ T) ⟨x,hx,m⟩ ?_
      intro t _ ht
      obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
      rw [← succ]
      have := mem_range.mp hk
      by_cases h : k+1 = j
      · exact mem_image.mpr ⟨i,mem_range.mpr hij,by rwa [h]⟩
      exact mem_image.mpr ⟨k+1,mem_range.mpr (by omega),rfl⟩
    have hh := (card_le_card sub).trans card_image_le
    rw [card_range] at hh
    omega
  have inj' : Set.InjOn v ↑(range #C.S) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (distinct' lt (mem_range.mp hj) he).elim
    · exact eq
    · exact (distinct' gt (mem_range.mp hi) he.symm).elim
  have equal : (range #C.S).image v = C.S := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => inside i))
    rw [card_image_iff.mpr inj',card_range]
  have full : v #C.S = v 0 := by
    have h := inside #C.S
    have hm : v #C.S ∈ (range #C.S).image v := by rwa [equal]
    obtain ⟨i,hi,he⟩ := mem_image.mp hm
    cases i with
    | zero => exact he.symm
    | succ i =>
      have hlt := mem_range.mp hi
      have hh : C.next (v i) = C.next (v (#C.S - 1)) := by
        rw [← succ,← succ,Nat.sub_add_cancel hn]; exact he
      exact (distinct' (show i < #C.S-1 by omega) (by omega)
        (C.inj (inside i) (inside _) hh)).elim
  refine ⟨v,full,?_,fun _ _ => distinct',equal⟩
  intro i
  rw [succ]
  exact C.edge _ (inside i)

theorem bounds : 5 ≤ #C.S ∧ #C.S ≤ 3250 := by
  refine ⟨?_,(card_le_univ _).trans G.order.le⟩
  obtain ⟨f,hf,step,ne,_⟩ := C.tour
  have length := C.length
  have middle : f 1 ∈ G.N (f 2) := G.symm (step 1)
  have h3 : #C.S ≠ 3 := by
    intro h
    rw [h] at hf
    have e : f 3 ∈ G.N (f 2) := step 2
    rw [hf] at e
    exact G.apart (step 0) middle (G.symm e)
  have h4 : #C.S ≠ 4 := by
    intro h
    rw [h] at hf
    have e : f 4 ∈ G.N (f 3) := step 3
    rw [hf] at e
    exact ne 1 3 (by decide) (by omega)
      (G.unique (ne 0 2 (by decide) (by omega)) (step 0) middle (G.symm e) (step 2))
  omega

end MooreWindows.Short.Cycle
