import Mathlib

/-! Magic unitaries, quantum isomorphisms of incidence systems, and the step from commuting
entries to an honest isomorphism. -/

open Finset
open scoped IsMulCommutative

/-- A magic unitary: projections in a C*-algebra, all rows and columns with sum one. -/
structure Magic (X Y A : Type*) [Fintype X] [Fintype Y] [CStarAlgebra A] where
  u : X → Y → A
  star_u : ∀ x y, star (u x y) = u x y
  idem : ∀ x y, u x y * u x y = u x y
  row : ∀ x, ∑ y, u x y = 1
  col : ∀ y, ∑ x, u x y = 1

variable {A : Type*} [CStarAlgebra A]

/-- Projections that sum to one are orthogonal. -/
theorem orth_of_sum_one {ι : Type*} [Fintype ι] (p : ι → A)
    (hs : ∀ i, star (p i) = p i) (hi : ∀ i, p i * p i = p i) (h1 : ∑ i, p i = 1)
    {i j : ι} (hij : i ≠ j) : p i * p j = 0 := by
  classical
  let _ := CStarAlgebra.spectralOrder A
  have := CStarAlgebra.spectralOrderedRing A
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
  exact star_mul_self_eq_zero.1 h3

/-- A self-adjoint product of self-adjoint elements commutes. -/
theorem comm_of_triple {a b : A} (ha : star a = a) (hb : star b = b) (h : a * b = a * b * a) :
    a * b = b * a := by
  have h' := congrArg star h
  simp only [star_mul, ha, hb] at h'
  rw [h, h', mul_assoc]

namespace Magic

variable {X Y : Type*} [Fintype X] [Fintype Y] (M : Magic X Y A)

theorem row_orth (x : X) {y z : Y} (h : y ≠ z) : M.u x y * M.u x z = 0 :=
  orth_of_sum_one (fun z => M.u x z) (M.star_u x) (M.idem x) (M.row x) h

theorem col_orth (y : Y) {x z : X} (h : x ≠ z) : M.u x y * M.u z y = 0 :=
  orth_of_sum_one (fun z => M.u z y) (fun z => M.star_u z y) (fun z => M.idem z y) (M.col y) h

theorem eq_zero {x z : X} {y t : Y} (h : ¬ (x = z ↔ y = t)) : M.u x y * M.u z t = 0 := by
  by_cases h1 : x = z
  · subst h1; exact M.row_orth x (fun h2 => h ⟨fun _ => h2, fun _ => rfl⟩)
  · have h2 : y = t := by by_contra h2; exact h ⟨fun a => absurd a h1, fun a => absurd a h2⟩
    subst h2; exact M.col_orth y h1

/-- Commuting entries give a bijection all of whose entries are pairwise "possible". -/
theorem exists_bij [Nontrivial A] (hc : ∀ x y z t, M.u x y * M.u z t = M.u z t * M.u x y) :
    ∃ f : X ≃ Y, ∀ x z, M.u x (f x) * M.u z (f z) ≠ 0 := by
  classical
  let s : Set A := {a | ∃ x y, a = M.u x y}
  have hs : s.Pairwise Commute := by
    rintro _ ⟨x, x', rfl⟩ _ ⟨y, y', rfl⟩ _; exact hc x x' y y'
  have := Algebra.isMulCommutative_adjoin ℂ hs
  let w : X → Y → Algebra.adjoin ℂ s := fun x x' =>
    ⟨M.u x x', Algebra.subset_adjoin ⟨x, x', rfl⟩⟩
  have hw : ∏ x, ∑ x', w x x' = 1 := by
    apply Finset.prod_eq_one
    intro x _
    apply Subtype.ext
    have := M.row x
    simpa [w] using this
  rw [Finset.prod_univ_sum] at hw
  obtain ⟨f, hf⟩ : ∃ f : X → Y, ∏ x, w x (f x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero (fun f _ => hcon f)] at hw
    have h01 := congrArg Subtype.val hw
    exact zero_ne_one (α := A) (by simpa using h01)
  have hpair : ∀ x y, M.u x (f x) * M.u y (f y) ≠ 0 := by
    intro x y h0
    by_cases hxy : x = y
    · subst hxy
      rw [M.idem] at h0
      exact hf (Finset.prod_eq_zero (mem_univ x) (Subtype.ext h0))
    apply hf
    rw [← Finset.mul_prod_erase _ _ (mem_univ x),
      ← Finset.mul_prod_erase _ _ (show y ∈ univ.erase x by simp [Ne.symm hxy]), ← mul_assoc]
    have : w x (f x) * w y (f y) = 0 := Subtype.ext h0
    rw [this, zero_mul]
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    exact hpair x y (M.eq_zero (by simp [hne, hxy]))
  have hcard : Fintype.card X = Fintype.card Y := by
    have h1 : ∑ x, ∑ x', M.u x x' = ∑ x', ∑ x, M.u x x' := Finset.sum_comm
    simp only [M.row, M.col, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    have : ((Fintype.card X : ℂ) - Fintype.card Y) • (1 : A) = 0 := by
      rw [sub_smul]; simp [Nat.cast_smul_eq_nsmul, h1]
    rcases smul_eq_zero.1 this with h | h
    · exact_mod_cast sub_eq_zero.1 h
    · exact absurd h one_ne_zero
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩), hpair⟩

end Magic

/-- A quantum isomorphism of two incidence systems: a magic unitary on points and one on blocks,
where the entries for `(p, x)` and `(B, C)` have product zero unless
`p` lies on `B` exactly when `x` lies on `C`. -/
structure QSys {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
    (I : P → L → Prop) (I' : P' → L' → Prop) (A : Type*) [CStarAlgebra A] where
  pt : Magic P P' A
  bl : Magic L L' A
  compat : ∀ p x B C, ¬ (I p B ↔ I' x C) → pt.u p x * bl.u B C = 0

/-- Two different points lie on at most one common block. -/
def Linear {P L : Type*} (I : P → L → Prop) : Prop :=
  ∀ p q B C, p ≠ q → I p B → I q B → I p C → I q C → B = C

namespace QSys

variable {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
  {I : P → L → Prop} {I' : P' → L' → Prop} (Q : QSys I I' A)

theorem compat' {p x B C} (h : ¬ (I p B ↔ I' x C)) : Q.bl.u B C * Q.pt.u p x = 0 := by
  have := congrArg star (Q.compat p x B C h)
  simpa [star_mul, Q.pt.star_u, Q.bl.star_u] using this

/-- Entries at a flag commute (Schmidt). -/
theorem flag_comm (hI' : Linear I') {p x B C} (h : I p B) (h' : I' x C) :
    Q.pt.u p x * Q.bl.u B C = Q.bl.u B C * Q.pt.u p x := by
  classical
  apply comm_of_triple (Q.pt.star_u _ _) (Q.bl.star_u _ _)
  have key : ∀ y, y ≠ x → Q.pt.u p x * Q.bl.u B C * Q.pt.u p y = 0 := by
    intro y hy
    by_cases hyC : I' y C
    · have h1 : Q.pt.u p x * (∑ D, Q.bl.u B D) * Q.pt.u p y = 0 := by
        rw [Q.bl.row, mul_one, Q.pt.row_orth p hy.symm]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single C] at h1
      · exact h1
      · intro D _ hD
        by_cases hx : I' x D
        · have : ¬ I' y D := fun hyD => hD (hI' x y D C hy.symm hx hyD h' hyC)
          rw [mul_assoc, Q.compat' (by simp [h, this]), mul_zero]
        · rw [Q.compat _ _ _ _ (by simp [h, hx]), zero_mul]
      · simp
    · rw [mul_assoc, Q.compat' (by simp [h, hyC]), mul_zero]
  calc Q.pt.u p x * Q.bl.u B C = Q.pt.u p x * Q.bl.u B C * ∑ y, Q.pt.u p y := by
        rw [Q.pt.row, mul_one]
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_eq_single x]
        · intro y _ hy; exact key y hy
        · simp

/-- Insert the joining block between two points. -/
theorem insert_block (hI' : Linear I') {p q x y B C} (hxy : x ≠ y) (hp : I p B) (hq : I q B)
    (hx : I' x C) (hy : I' y C) :
    Q.pt.u p x * Q.pt.u q y = Q.pt.u p x * Q.bl.u B C * Q.pt.u q y := by
  classical
  calc _ = Q.pt.u p x * (∑ D, Q.bl.u B D) * Q.pt.u q y := by rw [Q.bl.row, mul_one]
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single C]
      · intro D _ hD
        by_cases hxD : I' x D
        · have : ¬ I' y D := fun hyD => hD (hI' x y D C hxy hxD hyD hx hy)
          rw [mul_assoc, Q.compat' (by simp [hq, this]), mul_zero]
        · rw [Q.compat _ _ _ _ (by simp [hp, hxD]), zero_mul]
      · simp

/-- Two points on a block cannot go to two points on no common block. -/
theorem no_block {p q x y B} (hp : I p B) (hq : I q B) (h : ∀ C, ¬ (I' x C ∧ I' y C)) :
    Q.pt.u p x * Q.pt.u q y = 0 := by
  calc _ = Q.pt.u p x * (∑ D, Q.bl.u B D) * Q.pt.u q y := by rw [Q.bl.row, mul_one]
    _ = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro D _
      by_cases hxD : I' x D
      · have : ¬ I' y D := fun hy => h D ⟨hxD, hy⟩
        rw [mul_assoc, Q.compat' (by simp [hq, this]), mul_zero]
      · rw [Q.compat _ _ _ _ (by simp [hp, hxD]), zero_mul]

/-- A point entry is a sum of block entries. -/
theorem pt_eq_sum {p x B} [DecidablePred (I' x)] (h : I p B) :
    Q.pt.u p x = ∑ C with I' x C, Q.pt.u p x * Q.bl.u B C := by
  calc Q.pt.u p x = Q.pt.u p x * ∑ C, Q.bl.u B C := by rw [Q.bl.row, mul_one]
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun C _ => ?_
      split_ifs with hx
      · rfl
      · exact Q.compat _ _ _ _ (by simp [h, hx])

/-- A block entry in terms of the entries of two points on the block. -/
theorem bl_eq (hI' : Linear I') {a b B C} [DecidableEq P'] [DecidablePred fun x => I' x C]
    (hab : a ≠ b) (ha : I a B) (hb : I b B) :
    Q.bl.u B C = ∑ y, ∑ z, if y ≠ z ∧ I' y C ∧ I' z C then Q.pt.u a y * Q.pt.u b z else 0 := by
  calc Q.bl.u B C = (∑ y, Q.pt.u a y) * Q.bl.u B C * ∑ z, Q.pt.u b z := by
        rw [Q.pt.row, Q.pt.row, one_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs with h
      · exact (Q.insert_block hI' h.1 ha hb h.2.1 h.2.2).symm
      · by_cases hy : I' y C
        · by_cases hz : I' z C
          · have : y = z := by by_contra hn; exact h ⟨hn, hy, hz⟩
            subst this
            rw [Q.flag_comm hI' ha hy, mul_assoc, Q.pt.col_orth y hab, mul_zero]
          · rw [mul_assoc, Q.compat' (by simp [hb, hz]), mul_zero]
        · rw [Q.compat _ _ _ _ (by simp [ha, hy]), zero_mul]

theorem bl_comm_of (hI' : Linear I') {a b B C} (hab : a ≠ b) (ha : I a B) (hb : I b B) (t : A)
    (h1 : ∀ y, Q.pt.u a y * t = t * Q.pt.u a y) (h2 : ∀ y, Q.pt.u b y * t = t * Q.pt.u b y) :
    Q.bl.u B C * t = t * Q.bl.u B C := by
  classical
  rw [Q.bl_eq hI' hab ha hb, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  · simp

/-- An isomorphism of incidence systems. -/
def SysIso {P L P' L' : Type*} (I : P → L → Prop) (I' : P' → L' → Prop) : Prop :=
  ∃ (f : P ≃ P') (g : L ≃ L'), ∀ p B, I p B ↔ I' (f p) (g B)

/-- If all point entries commute and every block has two points, the systems are isomorphic. -/
theorem iso_of_comm [Nontrivial A] (hI' : Linear I')
    (hc : ∀ p x q y, Q.pt.u p x * Q.pt.u q y = Q.pt.u q y * Q.pt.u p x)
    (h2 : ∀ B, ∃ a b, a ≠ b ∧ I a B ∧ I b B) : SysIso I I' := by
  have hblock : ∀ p x B C, Q.pt.u p x * Q.bl.u B C = Q.bl.u B C * Q.pt.u p x := by
    intro p x B C
    obtain ⟨a, b, hab, ha, hb⟩ := h2 B
    exact (Q.bl_comm_of hI' hab ha hb _ (fun y => hc _ _ _ _) (fun y => hc _ _ _ _)).symm
  have hbb : ∀ B C D E, Q.bl.u B C * Q.bl.u D E = Q.bl.u D E * Q.bl.u B C := by
    intro B C D E
    obtain ⟨a, b, hab, ha, hb⟩ := h2 B
    exact Q.bl_comm_of hI' hab ha hb _ (fun y => hblock _ _ _ _) (fun y => hblock _ _ _ _)
  classical
  -- one magic unitary on points and blocks together
  let M : Magic (P ⊕ L) (P' ⊕ L') A :=
    { u := fun a b => match a, b with
        | .inl p, .inl x => Q.pt.u p x
        | .inr B, .inr C => Q.bl.u B C
        | _, _ => 0
      star_u := by rintro (p | B) (x | C) <;> simp [Q.pt.star_u, Q.bl.star_u]
      idem := by rintro (p | B) (x | C) <;> simp [Q.pt.idem, Q.bl.idem]
      row := by rintro (p | B) <;> simp [Q.pt.row, Q.bl.row]
      col := by rintro (x | C) <;> simp [Q.pt.col, Q.bl.col] }
  obtain ⟨f, hf⟩ := M.exists_bij (by
    rintro (p | B) (x | C) (q | D) (y | E) <;> simp [M, hc, hblock, hbb])
  have hl : ∀ p, ∃ x, f (.inl p) = .inl x := by
    intro p
    rcases h : f (.inl p) with x | C
    · exact ⟨x, rfl⟩
    · exact absurd (by rw [h]; simp [M]) (hf (.inl p) (.inl p))
  have hr : ∀ B, ∃ C, f (.inr B) = .inr C := by
    intro B
    rcases h : f (.inr B) with x | C
    · exact absurd (by rw [h]; simp [M]) (hf (.inr B) (.inr B))
    · exact ⟨C, rfl⟩
  choose f1 h1 using hl
  choose g1 h2 using hr
  have bf : Function.Bijective f1 := by
    constructor
    · intro p q h
      exact Sum.inl_injective (f.injective (by rw [h1, h1, h]))
    · intro x
      obtain ⟨(p | B), h⟩ := f.surjective (.inl x)
      · exact ⟨p, Sum.inl_injective (by rw [← h1, h])⟩
      · rw [h2] at h; simp at h
  have bg : Function.Bijective g1 := by
    constructor
    · intro p q h
      exact Sum.inr_injective (f.injective (by rw [h2, h2, h]))
    · intro x
      obtain ⟨(p | B), h⟩ := f.surjective (.inr x)
      · rw [h1] at h; simp at h
      · exact ⟨B, Sum.inr_injective (by rw [← h2, h])⟩
  refine ⟨Equiv.ofBijective f1 bf, Equiv.ofBijective g1 bg, fun p B => ?_⟩
  by_contra h
  apply hf (.inl p) (.inr B)
  rw [h1, h2]
  exact Q.compat _ _ _ _ h

end QSys
