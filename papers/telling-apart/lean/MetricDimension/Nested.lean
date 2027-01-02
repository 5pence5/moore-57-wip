import MetricDimension.Board

/-! Nested sets in powers of the group with four elements, and partial transversals that leave out
nested sets. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

/-- The group with four elements `0, 1, 2, 3`, with addition `xor`. -/
def E4 : Type := Fin 4

namespace E4
instance : DecidableEq E4 := inferInstanceAs (DecidableEq (Fin 4))
instance : Fintype E4 := inferInstanceAs (Fintype (Fin 4))
instance : Zero E4 := ⟨(0 : Fin 4)⟩
instance : Add E4 := ⟨fun a b => (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) a b⟩
instance : Neg E4 := ⟨id⟩
instance : AddCommGroup E4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  add_comm := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
def turn (a : E4) : E4 := (![0, 2, 3, 1] : Fin 4 → Fin 4) a
def key (a : E4) : Fin 4 := (![3, 0, 1, 2] : Fin 4 → Fin 4) a
lemma turn_add : ∀ a b, turn (a + b) = turn a + turn b := by decide
lemma four_cyc : ∀ x, x + turn x + turn (turn x) = 0 := by decide
lemma four_two : ∀ x : E4, x + x = 0 := by decide
lemma key_zero : ∀ x, key x = 3 ↔ x = 0 := by decide
lemma key_turn : ∀ x, x ≠ 0 → key (turn x) = ![1, 2, 0, 3] (key x) := by decide
end E4

/-- A rotation of order three: `1 + w + w² = 0`, and a labelling of its orbits. The label of zero is `3`. -/
structure Rot (P : Type) [AddCommGroup P] where
  w : P →+ P
  two : ∀ x : P, x + x = 0
  cyc : ∀ x, x + w x + w (w x) = 0
  key : P → Fin 4
  key_zero : ∀ x, key x = 3 ↔ x = 0
  key_w : ∀ x, x ≠ 0 → key (w x) = ![1, 2, 0, 3] (key x)

namespace Rot
variable {P : Type} [AddCommGroup P] (ρ : Rot P)

include ρ in
lemma neg (x : P) : -x = x := neg_eq_of_add_eq_zero_left (ρ.two x)

lemma www (x : P) : ρ.w (ρ.w (ρ.w x)) = x := by
  have a := ρ.cyc (ρ.w x)
  have b := ρ.cyc x
  have : ρ.w (ρ.w (ρ.w x)) = -(ρ.w x + ρ.w (ρ.w x)) := eq_neg_of_add_eq_zero_right a
  rw [this]
  exact (eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact b)).symm

/-- The three rotations. -/
def r (d : Fin 3) (x : P) : P := ![x, ρ.w x, ρ.w (ρ.w x)] d

lemma r_sum (x : P) : ρ.r 0 x + ρ.r 1 x + ρ.r 2 x = 0 := ρ.cyc x

lemma w_inj : Function.Injective ρ.w := fun x y h => by rw [← ρ.www x, h, ρ.www]

lemma r_inj (d : Fin 3) : Function.Injective (ρ.r d) := fun x y h => by
  fin_cases d
  · exact h
  · exact ρ.w_inj h
  · exact ρ.w_inj (ρ.w_inj h)

lemma r_surj (d : Fin 3) (x : P) : ∃ y, ρ.r d y = x := by
  fin_cases d
  · exact ⟨x, rfl⟩
  · exact ⟨ρ.w (ρ.w x), ρ.www x⟩
  · exact ⟨ρ.w x, ρ.www x⟩

lemma r_zero (d : Fin 3) {x : P} : ρ.r d x = 0 ↔ x = 0 := by
  have : ρ.r d 0 = 0 := by fin_cases d <;> simp [r]
  exact ⟨fun h => ρ.r_inj d (h.trans this.symm), fun h => h ▸ this⟩

lemma w_ne {x : P} (h : x ≠ 0) : ρ.w x ≠ 0 := fun e => h (ρ.w_inj (e.trans (map_zero _).symm))

/-- If the label is not that of the direction, the line is `r d y` with a label different from `0`. -/
lemma key_r (d : Fin 3) {x : P} (h : x ≠ 0) (k : ρ.key (ρ.r d x) ≠ ⟨d.val, by omega⟩) : ρ.key x ≠ 0 := by
  intro z
  apply k
  have a := ρ.key_w x h
  have b := ρ.key_w _ (ρ.w_ne h)
  rw [z] at a; rw [a] at b
  fin_cases d
  · exact z
  · exact a
  · exact b

lemma card_keys [Fintype P] [DecidableEq P] :
    3 * (univ.filter fun x => ρ.key x ≠ 3 ∧ ρ.key x ≠ 0).card + 2 = 2 * Fintype.card P := by
  have e0 : (univ.filter fun x => ρ.key x = 3).card = 1 := by
    rw [card_eq_one]; exact ⟨0, by ext x; simp [ρ.key_zero]⟩
  have nz : ∀ x, ρ.key x ≠ 3 → x ≠ 0 := fun x h e => h ((ρ.key_zero x).mpr e)
  have e1 : (univ.filter fun x => ρ.key x = 0).card ≤ (univ.filter fun x => ρ.key x = 1).card :=
    card_le_card_of_injOn ρ.w (fun x hx => by
      have hx := (mem_filter.mp (mem_coe.mp hx)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [ρ.key_w x (nz x (by rw [hx]; decide)), hx]; rfl) ρ.w_inj.injOn
  have e2 : (univ.filter fun x => ρ.key x = 1).card ≤ (univ.filter fun x => ρ.key x = 2).card :=
    card_le_card_of_injOn ρ.w (fun x hx => by
      have hx := (mem_filter.mp (mem_coe.mp hx)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [ρ.key_w x (nz x (by rw [hx]; decide)), hx]; rfl) ρ.w_inj.injOn
  have e3 : (univ.filter fun x => ρ.key x = 2).card ≤ (univ.filter fun x => ρ.key x = 0).card :=
    card_le_card_of_injOn ρ.w (fun x hx => by
      have hx := (mem_filter.mp (mem_coe.mp hx)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [ρ.key_w x (nz x (by rw [hx]; decide)), hx]; rfl) ρ.w_inj.injOn
  have tot := card_eq_sum_card_fiberwise (s := (univ : Finset P)) (t := univ) (f := ρ.key) fun _ _ => mem_coe.mpr (mem_univ _)
  rw [Fin.sum_univ_four, card_univ] at tot
  have u : (univ.filter fun x => ρ.key x ≠ 3 ∧ ρ.key x ≠ 0) = (univ.filter fun x => ρ.key x = 1) ∪ univ.filter fun x => ρ.key x = 2 := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_union]
    generalize ρ.key x = k; revert k; decide
  rw [u, card_union_of_disjoint (disjoint_filter.mpr fun x _ a b => by rw [a] at b; exact absurd b (by decide))]
  omega

def unit : Rot PUnit where
  w := 0
  two _ := rfl
  cyc _ := rfl
  key _ := 3
  key_zero x := by simp
  key_w x h := absurd rfl h

def four : Rot E4 where
  w := { toFun := E4.turn, map_zero' := rfl, map_add' := E4.turn_add }
  two := E4.four_two
  cyc := E4.four_cyc
  key := E4.key
  key_zero := E4.key_zero
  key_w := E4.key_turn

def prod {R : Type} [AddCommGroup R] [DecidableEq P] (ρ : Rot P) (τ : Rot R) : Rot (P × R) where
  w := ρ.w.prodMap τ.w
  two x := Prod.ext (ρ.two _) (τ.two _)
  cyc x := Prod.ext (ρ.cyc _) (τ.cyc _)
  key x := if x.1 = 0 then τ.key x.2 else ρ.key x.1
  key_zero x := by
    obtain ⟨a, b⟩ := x
    by_cases h : a = 0
    · simp [h, τ.key_zero]
    · simp [h, ρ.key_zero]
  key_w x h := by
    obtain ⟨a, b⟩ := x
    by_cases k : a = 0
    · have : b ≠ 0 := fun q => h (by rw [k, q]; rfl)
      simpa [k] using τ.key_w b this
    · have := ρ.w_ne k
      simpa [k, this] using ρ.key_w a k

end Rot

/-- `B` is a set of triples with sum zero, no two equal in a direction, that misses `V` only. -/
structure Trans {R : Type} [AddCommGroup R] (B : Finset (Fin 3 → R)) (V : Fin 3 → Finset R) : Prop where
  sum : ∀ t ∈ B, t 0 + t 1 + t 2 = 0
  inj : ∀ d, ∀ t ∈ B, ∀ t' ∈ B, t d = t' d → t = t'
  cov : ∀ d, ∀ r ∉ V d, ∃ t ∈ B, t d = r

/-- A group with a family `small` of sets with about a third of the elements. -/
structure Rest where
  R : Type
  grp : AddCommGroup R
  fin : Fintype R
  dec : DecidableEq R
  rot : Rot R
  small : Finset R → Prop
  some : ∃ A, small A
  shift : ∀ A, small A → ∀ a, ∃ A', small A' ∧ ∀ r, r ∈ A' ↔ r + a ∈ A
  trans : ∀ A : Fin 3 → Finset R, (∀ d, small (A d)) → ∀ o : Fin 3, ∃ B V, Trans B V ∧ (∀ d, small (V d)) ∧
    (∀ d, d ≠ o → Disjoint (V d) (A d)) ∧ 3 * B.card ≤ 2 * Fintype.card R + 1

attribute [instance] Rest.grp Rest.fin Rest.dec

/-- Three types of cells in the group with four elements, different in each direction. -/
structure Move where
  t : Fin 3 → Fin 3 → E4
  sum : ∀ i, t i 0 + t i 1 + t i 2 = 0
  dif : ∀ d i j, t i d = t j d → i = j

/-- **A move.** The first two types in full, and the third outside small sets. -/
lemma Rest.move (T : Rest) (M : Move) (A : Fin 3 → Finset T.R) (hA : ∀ d, T.small (A d)) (o : Fin 3) :
    ∃ (B : Finset (Fin 3 → E4 × T.R)) (V : Fin 3 → Finset T.R),
      Trans B (fun d => univ.filter fun x => x.1 ≠ M.t 0 d ∧ x.1 ≠ M.t 1 d ∧ (x.1 = M.t 2 d → x.2 ∈ V d)) ∧
      (∀ t ∈ B, ∃ i, ∀ d, (t d).1 = M.t i d) ∧ (∀ d, T.small (V d)) ∧ (∀ d, d ≠ o → Disjoint (V d) (A d)) ∧
      3 * B.card ≤ 2 * Fintype.card (E4 × T.R) + 1 := by
  obtain ⟨B, V, tr, sV, dV, cB⟩ := T.trans A hA o
  let F : Fin 3 → (Fin 3 → T.R) → Fin 3 → E4 × T.R := fun i t d => (M.t i d, t d)
  let D : Finset (Fin 3 → T.R) := univ.image fun r d => T.rot.r d r
  have cD : D.card ≤ Fintype.card T.R := card_image_le.trans (by rw [card_univ])
  have D1 : ∀ t ∈ D, t 0 + t 1 + t 2 = 0 := fun t ht => by
    obtain ⟨r, _, rfl⟩ := mem_image.mp ht; exact T.rot.r_sum r
  have D2 : ∀ d, ∀ t ∈ D, ∀ t' ∈ D, t d = t' d → t = t' := fun d t ht t' ht' e => by
    obtain ⟨r, _, rfl⟩ := mem_image.mp ht
    obtain ⟨r', _, rfl⟩ := mem_image.mp ht'
    rw [T.rot.r_inj d e]
  let X : Fin 3 → Finset (Fin 3 → T.R) := ![D, D, B]
  have X1 : ∀ i, ∀ t ∈ X i, t 0 + t 1 + t 2 = 0 := fun i => by fin_cases i; exacts [D1, D1, tr.sum]
  have X2 : ∀ i d, ∀ t ∈ X i, ∀ t' ∈ X i, t d = t' d → t = t' := fun i => by fin_cases i; exacts [D2, D2, tr.inj]
  have mem : ∀ t, t ∈ univ.biUnion (fun i => (X i).image (F i)) ↔ ∃ i, ∃ s ∈ X i, F i s = t := fun t => by
    simp only [mem_biUnion, mem_univ, true_and, mem_image]
  refine ⟨univ.biUnion fun i => (X i).image (F i), V, ⟨fun t ht => ?_, fun d t ht t' ht' e => ?_, fun d x hx => ?_⟩,
    fun t ht => ?_, sV, dV, ?_⟩
  · obtain ⟨i, s, hs, rfl⟩ := (mem t).mp ht
    exact Prod.ext (M.sum i) (X1 i s hs)
  · obtain ⟨i, s, hs, rfl⟩ := (mem t).mp ht
    obtain ⟨j, s', hs', rfl⟩ := (mem t').mp ht'
    obtain rfl := M.dif d i j (congrArg Prod.fst e)
    rw [X2 i d s hs s' hs' (congrArg Prod.snd e)]
  · obtain ⟨e, r⟩ := x
    have full : ∀ i : Fin 3, D = X i → e = M.t i d → ∃ t ∈ univ.biUnion (fun i => (X i).image (F i)), t d = (e, r) := fun i hi he => by
      obtain ⟨y, hy⟩ := T.rot.r_surj d r
      exact ⟨F i fun d => T.rot.r d y, (mem _).mpr ⟨i, _, hi ▸ mem_image_of_mem _ (mem_univ y), rfl⟩, Prod.ext he.symm hy⟩
    by_cases h0 : e = M.t 0 d
    · exact full 0 rfl h0
    by_cases h1 : e = M.t 1 d
    · exact full 1 rfl h1
    have : e = M.t 2 d ∧ r ∉ V d := by
      by_contra q
      refine hx (mem_filter.mpr ⟨mem_univ _, h0, h1, fun a => ?_⟩)
      by_contra b
      exact q ⟨a, b⟩
    obtain ⟨t, ht, hr⟩ := tr.cov d r this.2
    exact ⟨F 2 t, (mem _).mpr ⟨2, t, ht, rfl⟩, Prod.ext this.1.symm hr⟩
  · obtain ⟨i, s, hs, rfl⟩ := (mem t).mp ht
    exact ⟨i, fun _ => rfl⟩
  · have a : (univ.biUnion fun i => (X i).image (F i)).card ≤ ∑ i, (X i).card :=
      card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le)
    rw [Fin.sum_univ_three] at a
    have a : _ ≤ D.card + D.card + B.card := a
    have : Fintype.card (E4 × T.R) = 4 * Fintype.card T.R := by rw [Fintype.card_prod]; rfl
    omega

/-- The code `c` of a move: nine digits to the base four. -/
def dig (c : ℕ) (i d : Fin 3) : E4 := (⟨c / 4 ^ (3 * i.val + d.val) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4)

def IsMove (c : ℕ) : Prop := (∀ i, dig c i 0 + dig c i 1 + dig c i 2 = 0) ∧ ∀ d i j, dig c i d = dig c j d → i = j

instance (c : ℕ) : Decidable (IsMove c) := by unfold IsMove; infer_instance

def IsMove.move {c : ℕ} (h : IsMove c) : Move := ⟨dig c, h.1, h.2⟩

end MetricDimension
