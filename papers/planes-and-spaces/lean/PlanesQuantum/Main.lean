import PlanesQuantum.Plane

/-! The theorems for Mathlib's projective planes. -/

open Finset Configuration Configuration.ProjectivePlane

/-- The incidence graph: points and lines, a point joined to the lines through it. -/
def incGraph (P L : Type*) [Membership P L] : SimpleGraph (P ⊕ L) where
  Adj x y := match x, y with
    | .inl p, .inr l => p ∈ l
    | .inr l, .inl p => p ∈ l
    | _, _ => False
  symm := ⟨by rintro (p | l) (q | m) h <;> exact h⟩
  loopless := ⟨by rintro (p | l) h <;> exact h⟩

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- The incidence graph of a projective plane has the property used in the proof. -/
def incPlane (P L : Type*) [Membership P L] [ProjectivePlane P L] : PlaneGraph (incGraph P L) where
  col := Sum.isLeft
  bip := by rintro (p | l) (q | m) h <;> simp_all [incGraph]
  ex := by
    rintro (p | l) (q | m) h hc
    · have hpq : p ≠ q := fun e => h (by rw [e])
      exact ⟨.inr (HasLines.mkLine hpq), (HasLines.mkLine_ax hpq).1, (HasLines.mkLine_ax hpq).2⟩
    · simp at hc
    · simp at hc
    · have hpq : l ≠ m := fun e => h (by rw [e])
      exact ⟨.inl (HasPoints.mkPoint hpq), (HasPoints.mkPoint_ax hpq).1, (HasPoints.mkPoint_ax hpq).2⟩
  uniq := by
    rintro (p | l) (q | m) (r | n) (s | t) h h1 h2 h3 h4 <;>
      first
      | exact h1.elim
      | exact h2.elim
      | exact h3.elim
      | exact h4.elim
      | skip
    · rcases Nondegenerate.eq_or_eq (P := P) (L := L) h1 h2 h3 h4 with e | e
      · exact absurd (by rw [e]) h
      · rw [e]
    · rcases Nondegenerate.eq_or_eq (P := P) (L := L) h1 h3 h2 h4 with e | e
      · rw [e]
      · exact absurd (by rw [e]) h

variable [Fintype P] [Fintype L]

theorem nbrs_ge [Finite P] [Finite L] (v : P ⊕ L) [Fintype {x // (incGraph P L).Adj x v}] :
    order P L + 1 ≤ Fintype.card {x // (incGraph P L).Adj x v} := by
  rw [← Nat.card_eq_fintype_card]
  rcases v with p | l
  · rw [← lineCount_eq L p]
    exact Nat.card_le_card_of_injective
      (fun l : {l : L // p ∈ l} => (⟨.inr l.1, l.2⟩ : {x // (incGraph P L).Adj x (.inl p)}))
      (fun a b h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)))
  · rw [← pointCount_eq P l]
    exact Nat.card_le_card_of_injective
      (fun l' : {p : P // p ∈ l} => (⟨.inl l'.1, l'.2⟩ : {x // (incGraph P L).Adj x (.inr l)}))
      (fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)))

theorem two_nbrs (v : P ⊕ L) : ∃ a b, a ≠ b ∧ (incGraph P L).Adj a v ∧ (incGraph P L).Adj b v := by
  classical
  have h := nbrs_ge v
  have h1 := one_lt_order P L
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 (show 1 < Fintype.card {x // (incGraph P L).Adj x v} by omega)
  exact ⟨a, b, fun e => hab (Subtype.ext e), a.2, b.2⟩

theorem thick : (incPlane P L).Thick := by
  classical
  intro v x y
  have h := nbrs_ge v
  have h1 := one_lt_order P L
  by_contra hc
  push Not at hc
  have h2 : Finset.univ.image (fun z : {z // (incGraph P L).Adj z v} => z.1) ⊆ {x, y} := by
    intro z hz
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hz
    by_cases hx : w.1 = x
    · simp [hx]
    · simp [hc w.1 w.2 hx]
  have h3 := Finset.card_le_card h2
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ] at h3
  have h4 := Finset.card_le_two (a := x) (b := y)
  omega

variable {P' L' : Type*} [Membership P' L'] [ProjectivePlane P' L'] [Fintype P'] [Fintype L']
variable [DecidableEq P] [DecidableEq L] [DecidableEq P'] [DecidableEq L']
variable [DecidableRel (incGraph P L).Adj] [DecidableRel (incGraph P' L').Adj]
variable {A : Type*} [CStarAlgebra A]

/-- Every quantum isomorphism between incidence graphs of finite projective planes has commuting
entries. -/
theorem entries_commute (Q : QIso (incGraph P L) (incGraph P' L') A) (x y x' y') :
    Q.u x x' * Q.u y y' = Q.u y y' * Q.u x x' := by
  have h1 := one_lt_order P' L'
  exact Q.all_comm (incPlane P L) (incPlane P' L') thick
    (fun v' => le_trans (by omega) (nbrs_ge v')) two_nbrs x y x' y'

/-- **Quantum isomorphic implies isomorphic**: finite projective planes whose incidence graphs are
quantum isomorphic have isomorphic incidence graphs. -/
theorem planes_isomorphic [Nontrivial A] (Q : QIso (incGraph P L) (incGraph P' L') A) :
    Nonempty (incGraph P L ≃g incGraph P' L') :=
  Q.iso_of_comm (fun x x' y y' => entries_commute Q x y x' y')

/-- **No finite projective plane has quantum symmetry.** -/
theorem no_quantum_symmetry (Q : QIso (incGraph P L) (incGraph P L) A) (x y x' y') :
    Q.u x x' * Q.u y y' = Q.u y y' * Q.u x x' :=
  entries_commute Q x y x' y'
