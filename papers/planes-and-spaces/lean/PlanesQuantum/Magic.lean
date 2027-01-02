import Mathlib

/-! Quantum isomorphisms of graphs, with the standard definition: projections in a C*-algebra,
rows and columns summing to one, intertwining the two adjacency matrices. -/

open Finset
open scoped IsMulCommutative

variable {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
variable {A : Type*} [CStarAlgebra A]

/-- A quantum isomorphism from `G` to `G'` with entries in the C*-algebra `A`. -/
structure QIso (G : SimpleGraph V) (G' : SimpleGraph V') [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (A : Type*) [CStarAlgebra A] where
  u : V → V' → A
  star_u : ∀ x x', star (u x x') = u x x'
  idem : ∀ x x', u x x' * u x x' = u x x'
  row : ∀ x, ∑ x', u x x' = 1
  col : ∀ x', ∑ x, u x x' = 1
  inter : ∀ x y', ∑ y with G.Adj x y, u y y' = ∑ x' with G'.Adj x' y', u x x'

/-- Projections that sum to one are orthogonal. -/
theorem orth_of_sum_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → A)
    (hs : ∀ i, star (p i) = p i) (hi : ∀ i, p i * p i = p i) (h1 : ∑ i, p i = 1)
    {i j : ι} (hij : i ≠ j) : p i * p j = 0 := by
  letI := CStarAlgebra.spectralOrder A
  haveI := CStarAlgebra.spectralOrderedRing A
  have h : ∑ k ∈ univ.erase j, star (p k * p j) * (p k * p j) = 0 := by
    have e : ∀ k, star (p k * p j) * (p k * p j) = p j * p k * p j := by
      intro k
      rw [star_mul, hs, hs, mul_assoc, ← mul_assoc (p k), hi, mul_assoc]
    have h2 : ∑ k, p j * p k * p j = p j := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one, hi]
    rw [← Finset.add_sum_erase _ _ (mem_univ j), hi, hi] at h2
    simp only [e]
    simpa using h2
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => star_mul_self_nonneg (p k * p j))).1 h i
    (by simp [hij])
  exact (CStarRing.star_mul_self_eq_zero_iff).1 h3

namespace QIso

variable {G : SimpleGraph V} {G' : SimpleGraph V'} [DecidableRel G.Adj] [DecidableRel G'.Adj]
variable (Q : QIso G G' A)

theorem row_orth (x : V) {x' y' : V'} (h : x' ≠ y') : Q.u x x' * Q.u x y' = 0 :=
  orth_of_sum_one (fun z => Q.u x z) (Q.star_u x) (Q.idem x) (Q.row x) h

theorem col_orth (x' : V') {x y : V} (h : x ≠ y) : Q.u x x' * Q.u y x' = 0 :=
  orth_of_sum_one (fun z => Q.u z x') (fun z => Q.star_u z x') (fun z => Q.idem z x') (Q.col x') h

theorem adj_left {x y : V} {x' y' : V'} (h : G.Adj x y) (h' : ¬ G'.Adj x' y') :
    Q.u x x' * Q.u y y' = 0 := by
  have e := congrArg (fun t => Q.u x x' * t * Q.u y y') (Q.inter x y')
  simp only [Finset.mul_sum, Finset.sum_mul] at e
  rw [Finset.sum_eq_single y, Finset.sum_eq_zero] at e
  · simpa [mul_assoc, Q.idem] using e
  · intro z hz
    have : x' ≠ z := by rintro rfl; exact h' (by simpa using hz)
    rw [Q.row_orth x this, zero_mul]
  · intro z _ hz
    rw [mul_assoc, Q.col_orth y' hz, mul_zero]
  · intro hy; exact absurd (by simpa using h) hy

theorem adj_right {x y : V} {x' y' : V'} (h : ¬ G.Adj x y) (h' : G'.Adj x' y') :
    Q.u x x' * Q.u y y' = 0 := by
  have e := congrArg (fun t => Q.u x x' * t * Q.u y y') (Q.inter x y')
  simp only [Finset.mul_sum, Finset.sum_mul] at e
  rw [Finset.sum_eq_zero, Finset.sum_eq_single x'] at e
  · simpa [Q.idem] using e.symm
  · intro z _ hz
    rw [Q.row_orth x hz.symm, zero_mul]
  · intro hy; exact absurd (by simpa using h') hy
  · intro z hz
    have : z ≠ y := by rintro rfl; exact h (by simpa using hz)
    rw [mul_assoc, Q.col_orth y' this, mul_zero]

theorem adj_zero {x y : V} {x' y' : V'} (h : ¬ (G.Adj x y ↔ G'.Adj x' y')) :
    Q.u x x' * Q.u y y' = 0 := by
  by_cases h1 : G.Adj x y
  · exact Q.adj_left h1 (fun h2 => h ⟨fun _ => h2, fun _ => h1⟩)
  · exact Q.adj_right h1 (by by_contra h2; exact h ⟨fun a => absurd a h1, fun a => absurd a h2⟩)

theorem eq_zero {x y : V} {x' y' : V'} (h : ¬ (x = y ↔ x' = y')) :
    Q.u x x' * Q.u y y' = 0 := by
  by_cases h1 : x = y
  · subst h1; exact Q.row_orth x (fun h2 => h ⟨fun _ => h2, fun _ => rfl⟩)
  · have h2 : x' = y' := by by_contra h2; exact h ⟨fun a => absurd a h1, fun a => absurd a h2⟩
    subst h2; exact Q.col_orth x' h1

/-- If all entries commute, the graphs are isomorphic. -/
theorem iso_of_comm [Nontrivial A] (hc : ∀ x x' y y', Q.u x x' * Q.u y y' = Q.u y y' * Q.u x x') :
    Nonempty (G ≃g G') := by
  classical
  let s : Set A := {a | ∃ x x', a = Q.u x x'}
  have hs : s.Pairwise Commute := by
    rintro _ ⟨x, x', rfl⟩ _ ⟨y, y', rfl⟩ _; exact hc x x' y y'
  haveI := Algebra.isMulCommutative_adjoin ℂ hs
  let w : V → V' → Algebra.adjoin ℂ s := fun x x' =>
    ⟨Q.u x x', Algebra.subset_adjoin ⟨x, x', rfl⟩⟩
  have hw : ∏ x, ∑ x', w x x' = 1 := by
    apply Finset.prod_eq_one
    intro x _
    apply Subtype.ext
    have := Q.row x
    simpa [w] using this
  rw [Finset.prod_univ_sum] at hw
  obtain ⟨f, hf⟩ : ∃ f : V → V', ∏ x, w x (f x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero (fun f _ => hcon f)] at hw
    have h01 := congrArg Subtype.val hw
    exact zero_ne_one (α := A) (by simpa using h01)
  have hpair : ∀ x y, x ≠ y → Q.u x (f x) * Q.u y (f y) ≠ 0 := by
    intro x y hxy h0
    apply hf
    rw [← Finset.mul_prod_erase _ _ (mem_univ x),
      ← Finset.mul_prod_erase _ _ (show y ∈ univ.erase x by simp [hxy.symm]), ← mul_assoc]
    have : w x (f x) * w y (f y) = 0 := Subtype.ext h0
    rw [this, zero_mul]
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    exact hpair x y hne (Q.eq_zero (by simp [hne, hxy]))
  have hcard : Fintype.card V = Fintype.card V' := by
    have h1 : ∑ x, ∑ x', Q.u x x' = ∑ x', ∑ x, Q.u x x' := Finset.sum_comm
    simp only [Q.row, Q.col, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    have : ((Fintype.card V : ℂ) - Fintype.card V') • (1 : A) = 0 := by
      rw [sub_smul]; simp [Nat.cast_smul_eq_nsmul, h1]
    rcases smul_eq_zero.1 this with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · exact absurd h one_ne_zero
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
  refine ⟨⟨Equiv.ofBijective f hbij, ?_⟩⟩
  intro x y
  by_cases hxy : x = y
  · subst hxy; simp
  · by_contra h
    exact hpair x y hxy (Q.adj_zero (fun h2 => h h2.symm))

end QIso
