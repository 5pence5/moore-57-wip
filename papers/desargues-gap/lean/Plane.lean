import Gap

/-!
# Desargues' theorem in a finite projective plane

`C` is the centre, `l` the axis, `C ∉ l`, and `A`, `A'` are two points on a line through `C`.
For a point `X` off the axis and off that line, `img C l A A' X` is the point `X'` on `C X` for which
`A X` and `A' X'` meet on the axis. The configuration closes for `X`, `Y` if `X Y` and `X' Y'` meet
on the axis.
-/

open Finset Classical Configuration Configuration.ProjectivePlane

namespace DesarguesGap

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

variable (P L) in
include P in
lemma ne_L : Nonempty L := by
  obtain ⟨_, _, _, l, _⟩ := @exists_config P L _ _
  exact ⟨l⟩

variable (P L) in
include L in
lemma ne_P : Nonempty P := by
  obtain ⟨p, _⟩ := @exists_config P L _ _
  exact ⟨p⟩

variable (L) in
/-- the line through two different points -/
noncomputable def jn (p q : P) : L :=
  if h : p = q then Classical.choice (ne_L P L) else HasLines.mkLine h

variable (P) in
/-- the common point of two different lines -/
noncomputable def mt (l m : L) : P :=
  if h : l = m then Classical.choice (ne_P P L) else HasPoints.mkPoint h

lemma jl {p q : P} (h : p ≠ q) : p ∈ jn L p q := by
  rw [jn, dite_eq_right h]; exact (HasLines.mkLine_ax h).1
lemma jr {p q : P} (h : p ≠ q) : q ∈ jn L p q := by
  rw [jn, dite_eq_right h]; exact (HasLines.mkLine_ax h).2
lemma ml {l m : L} (h : l ≠ m) : mt P l m ∈ l := by
  rw [mt, dite_eq_right h]; exact (HasPoints.mkPoint_ax h).1
lemma mr {l m : L} (h : l ≠ m) : mt P l m ∈ m := by
  rw [mt, dite_eq_right h]; exact (HasPoints.mkPoint_ax h).2

/-- two different points lie on one line only -/
lemma leq {p q : P} {l m : L} (h : p ≠ q) (h1 : p ∈ l) (h2 : q ∈ l) (h3 : p ∈ m) (h4 : q ∈ m) :
    l = m := (Nondegenerate.eq_or_eq h1 h2 h3 h4).resolve_left h
/-- two different lines have one common point only -/
lemma peq {p q : P} {l m : L} (h : l ≠ m) (h1 : p ∈ l) (h2 : p ∈ m) (h3 : q ∈ l) (h4 : q ∈ m) :
    p = q := (Nondegenerate.eq_or_eq h1 h3 h2 h4).resolve_right h

lemma jeq {p q : P} {m : L} (h : p ≠ q) (h1 : p ∈ m) (h2 : q ∈ m) : jn L p q = m :=
  leq h (jl h) (jr h) h1 h2
lemma meq {p : P} {l m : L} (h : l ≠ m) (h1 : p ∈ l) (h2 : p ∈ m) : mt P l m = p :=
  peq h (ml h) (mr h) h1 h2
omit [ProjectivePlane P L] in
lemma nel {p : P} {l m : L} (h1 : p ∈ l) (h2 : p ∉ m) : l ≠ m := fun h => h2 (h ▸ h1)
omit [ProjectivePlane P L] in
lemma nep {p q : P} {l : L} (h1 : p ∈ l) (h2 : q ∉ l) : p ≠ q := fun h => h2 (h ▸ h1)

/-- centre, axis and two points on a line through the centre -/
structure Val (C : P) (l : L) (A A' : P) : Prop where
  nC : C ∉ l
  nA : A ∉ l
  nA' : A' ∉ l
  AC : C ≠ A
  AC' : C ≠ A'
  col : A' ∈ jn L C A

/-- `X` is off the axis and off the line `C A` -/
def Off (C : P) (l : L) (A X : P) : Prop := X ∉ l ∧ X ∉ jn L C A

/-- the point `X'` on `C X` for which `A X` and `A' X'` meet on the axis -/
noncomputable def img (C : P) (l : L) (A A' X : P) : P :=
  mt P (jn L C X) (jn L (mt P (jn L A X) l) A')

section
variable {C : P} {l : L} {A A' X Y : P}

lemma Val.eq (v : Val C l A A') : jn L C A' = jn L C A := jeq v.AC' (jl v.AC) v.col
lemma Val.symm (v : Val C l A A') : Val C l A' A :=
  ⟨v.nC, v.nA', v.nA, v.AC', v.AC, v.eq ▸ jr v.AC⟩
lemma Off.symm (v : Val C l A A') (h : Off C l A X) : Off C l A' X := ⟨h.1, v.eq.symm ▸ h.2⟩

lemma Off.cx (v : Val C l A A') (h : Off C l A X) : C ≠ X := nep (jl v.AC) h.2
lemma Off.ax (v : Val C l A A') (h : Off C l A X) : A ≠ X := nep (jr v.AC) h.2

/-- everything we need to know about `X'` -/
lemma img_spec (v : Val C l A A') (h : Off C l A X) :
    ∃ w m, w ∈ l ∧ w ∈ jn L A X ∧ w ∈ m ∧ A' ∈ m ∧ w ∉ jn L C X ∧ w ∉ jn L C A ∧
      jn L C X ≠ m ∧ img C l A A' X ∈ m ∧ img C l A A' X ∈ jn L C X ∧
      img C l A A' X ∉ l ∧ img C l A A' X ∉ jn L C A ∧ C ≠ img C l A A' X ∧
      img C l A A' X = mt P (jn L C X) m := by
  have hCX := h.cx v
  have hAX := h.ax v
  have n1 : jn L A X ≠ l := nel (jl hAX) v.nA
  have w1 := ml (P := P) n1
  have w2 := mr (P := P) n1
  have hw : mt P (jn L A X) l ≠ A' := nep w2 v.nA'
  have n2 : jn L A X ≠ jn L C X := by
    intro e
    have : jn L C A = jn L C X := jeq v.AC (jl hCX) (e ▸ jl hAX)
    exact h.2 (this ▸ jr hCX)
  have n3 : jn L A X ≠ jn L C A := nel (jr hAX) h.2
  have k1 : mt P (jn L A X) l ∉ jn L C X := fun hc =>
    h.1 (peq n2 w1 hc (jr hAX) (jr hCX) ▸ w2)
  have k2 : mt P (jn L A X) l ∉ jn L C A := fun hc =>
    v.nA (peq n3 w1 hc (jl hAX) (jr v.AC) ▸ w2)
  have n4 : jn L C X ≠ jn L (mt P (jn L A X) l) A' := (nel (jl hw) k1).symm
  have i1 : img C l A A' X ∈ jn L C X := ml n4
  have i2 : img C l A A' X ∈ jn L (mt P (jn L A X) l) A' := mr n4
  have n5 : jn L (mt P (jn L A X) l) A' ≠ jn L C A := nel (jl hw) k2
  have n6 : jn L C X ≠ jn L C A := nel (jr hCX) h.2
  have c1 : C ≠ img C l A A' X := by
    intro e
    rw [← e] at i2
    exact v.AC' (peq n5 i2 (jl v.AC) (jr hw) v.col)
  have c2 : img C l A A' X ∉ jn L C A := fun hc => c1 (peq n6 (jl hCX) (jl v.AC) i1 hc)
  have c3 : img C l A A' X ∉ l := by
    intro hc
    have n7 : jn L (mt P (jn L A X) l) A' ≠ l := nel (jr hw) v.nA'
    exact k1 (peq n7 (jl hw) w2 i2 hc ▸ i1)
  exact ⟨_, _, w2, w1, jl hw, jr hw, k1, k2, n4, i2, i1, c3, c2, c1, rfl⟩

lemma img_off (v : Val C l A A') (h : Off C l A X) : Off C l A (img C l A A' X) := by
  obtain ⟨w, m, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := img_spec v h
  exact ⟨h1, h2⟩

lemma img_line (v : Val C l A A') (h : Off C l A X) :
    jn L C (img C l A A' X) = jn L C X := by
  obtain ⟨w, m, -, -, -, -, -, -, -, -, h1, -, -, h2, -⟩ := img_spec v h
  exact jeq h2 (jl (h.cx v)) h1

/-- a point of `C X` on the right line is `X'` -/
lemma img_eq (v : Val C l A A') (h : Off C l A X) {w : P} {m : L} (hw : w ∈ l)
    (hw' : w ∈ jn L A X) (hm : w ∈ m) (hm' : A' ∈ m) (hY : Y ∈ jn L C X) (hY' : Y ∈ m) :
    img C l A A' X = Y := by
  obtain ⟨w1, m1, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := img_spec v h
  have e : w = w1 := peq (nel (jl (h.ax v)) v.nA) hw' hw a2 a1
  subst e
  have e : m = m1 := leq (nep hw v.nA') hm hm' a3 a4
  subst e
  exact peq a7 a9 a8 hY hY'

lemma img_inv (v : Val C l A A') (h : Off C l A X) :
    img C l A' A (img C l A A' X) = X := by
  obtain ⟨w, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, -⟩ := img_spec v h
  have h' := (img_off v h).symm v
  have e : jn L A' (img C l A A' X) = m := jeq (h'.ax v.symm) a4 a8
  refine img_eq v.symm h' (w := w) (m := jn L A X) a1 (e ▸ a3) a2 (jl (h.ax v)) ?_ (jr (h.ax v))
  rw [img_line v h]; exact jr (h.cx v)

lemma img_inj (v : Val C l A A') (h : Off C l A X) (h' : Off C l A Y)
    (e : img C l A A' X = img C l A A' Y) : X = Y := by
  rw [← img_inv v h, e, img_inv v h']

end

/-- the Desargues configuration with this centre, axis and points is defined and does not close -/
def Fail (C : P) (l : L) (A A' X Y : P) : Prop :=
  Val C l A A' ∧ Off C l A X ∧ Off C l A Y ∧ Y ∉ jn L C X ∧
    ¬ ∃ m : L, img C l A A' X ∈ m ∧ img C l A A' Y ∈ m ∧ mt P (jn L X Y) l ∈ m

/-! ### Counting -/

variable [Fintype P] [Fintype L]

lemma card_on (m : L) : #{p : P | p ∈ m} = order P L + 1 := by
  rw [← pointCount_eq (P := P) m, pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma card_off {m l : L} (h : m ≠ l) : #{p : P | p ∈ m ∧ p ∉ l} = order P L := by
  have h1 : ({p : P | p ∈ m ∧ p ∉ l} : Finset P) = ({p : P | p ∈ m} : Finset P).erase (mt P m l) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => h2 (e ▸ mr h), h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h3 => h1 (meq h h2 h3).symm⟩
  rw [h1, card_erase_of_mem (by simpa using ml h), card_on]; rfl

lemma card_off2 {m l c : L} {w : P} (h : m ≠ l) (h' : m ≠ c) (hw : w ∈ m) (hl : w ∈ l) :
    #{p : P | p ∈ m ∧ p ∉ l ∧ p ∉ c} = if w ∈ c then order P L else order P L - 1 := by
  split_ifs with hc
  · rw [← card_off (P := P) h]
    congr 1; ext p
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h1 => ⟨h1.1, h1.2, fun h2 => h1.2 ?_⟩⟩
    exact peq h' h1.1 h2 hw hc ▸ hl
  · have h1 : ({p : P | p ∈ m ∧ p ∉ l ∧ p ∉ c} : Finset P) =
        ({p : P | p ∈ m ∧ p ∉ l} : Finset P).erase (mt P m c) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨fun e => h3 (e ▸ mr h'), h1, h2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, h3, fun h4 => h1 (meq h' h2 h4).symm⟩
    rw [h1, card_erase_of_mem, card_off h]
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨ml h', fun h2 => hc (peq h (ml h') h2 hw hl ▸ mr h')⟩

/-- **The gap for one pair `A`, `A'`.** If one configuration fails, then at least `(n - 1)² / 4` do. -/
theorem gap_one {C : P} {l : L} {A A' : P} (h : ∃ X Y, Fail C l A A' X Y) :
    (order P L - 1) ^ 2 ≤ 4 * #{p : P × P | Fail C l A A' p.1 p.2} := by
  obtain ⟨X0, Y0, hF⟩ := h
  have v := hF.1
  let D := {X : P // Off C l A X}
  let W := {w : P // w ∈ l}
  let σ : D → D := fun X => ⟨img C l A A' X.1, img_off v X.2⟩
  let τ : D → D := fun X => ⟨img C l A' A X.1, (img_off v.symm (X.2.symm v)).symm v.symm⟩
  have hστ : Function.Bijective σ := by
    refine Finite.injective_iff_bijective.1 fun X Y h => ?_
    exact Subtype.ext (img_inj v X.2 Y.2 (congrArg Subtype.val h))
  let a : W → D → L := fun w X => jn L w.1 X.1
  have ne : ∀ (w : W) (X : D), w.1 ≠ X.1 := fun w X => nep w.2 X.2.1
  have hex : ∀ X Z : D, X ≠ Z → ∃ w, a w X = a w Z := by
    intro X Z h
    have h' : X.1 ≠ Z.1 := fun e => h (Subtype.ext e)
    have n1 : jn L X.1 Z.1 ≠ l := nel (jl h') X.2.1
    let w : W := ⟨mt P (jn L X.1 Z.1) l, mr n1⟩
    exact ⟨w, (jeq (ne w X) (ml n1) (jl h')).trans (jeq (ne w Z) (ml n1) (jr h')).symm⟩
  have hw : ∀ (X Z : D) (w : W), X ≠ Z → a w X = a w Z → w.1 = mt P (jn L X.1 Z.1) l := by
    intro X Z w h e
    have h' : X.1 ≠ Z.1 := fun e => h (Subtype.ext e)
    have e1 : jn L X.1 Z.1 = a w X := jeq h' (jr (ne w X)) (e ▸ jr (ne w Z))
    rw [e1]
    exact (meq (nel (jr (ne w X)) X.2.1) (jl (ne w X)) w.2).symm
  have hcount : ∀ (w : W) (X : D), #{Z : D | a w Z = a w X} =
      if w.1 ∈ jn L C A then order P L else order P L - 1 := by
    intro w X
    have n1 : a w X ≠ l := nel (jr (ne w X)) X.2.1
    have n2 : a w X ≠ jn L C A := nel (jr (ne w X)) X.2.2
    rw [← card_off2 (P := P) n1 n2 (jl (ne w X)) w.2]
    refine card_bij (fun Z _ => Z.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · intro Z hZ
      have hZ : a w Z = a w X := by simpa using hZ
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hZ ▸ jr (ne w Z), Z.2⟩
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨⟨p, hp.2⟩, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      exact jeq (nep w.2 hp.2.1) (jl (ne w X)) hp.1
  have hcount' : ∀ (w : W) (X : D), #{Z : D | a w (σ Z) = a w (σ X)} =
      #{Z : D | a w Z = a w (σ X)} := by
    intro w X
    refine card_bij (fun Z _ => σ Z) (fun Z hZ => by simpa using hZ) (fun _ _ _ _ h => hστ.1 h) ?_
    intro Z hZ
    obtain ⟨Y, rfl⟩ := hστ.2 Z
    exact ⟨Y, by simpa using hZ, rfl⟩
  -- pairs that change direction are failing configurations
  have hbad : ∀ X Z : D, (X ≠ Z ∧ ∀ w, ¬ (a w X = a w Z ∧ a w (σ X) = a w (σ Z))) ↔
      Fail C l A A' X.1 Z.1 := by
    intro X Z
    constructor
    · rintro ⟨h1, h2⟩
      have h' : X.1 ≠ Z.1 := fun e => h1 (Subtype.ext e)
      have n1 : jn L X.1 Z.1 ≠ l := nel (jl h') X.2.1
      refine ⟨v, X.2, Z.2, fun hc => ?_, ?_⟩
      · have n2 : jn L C X.1 ≠ l := nel (jl (X.2.cx v)) v.nC
        let w : W := ⟨mt P (jn L C X.1) l, mr n2⟩
        have hX : (σ X).1 ∈ jn L C X.1 := by
          rw [← img_line v X.2]; exact jr ((img_off v X.2).cx v)
        have hZ : (σ Z).1 ∈ jn L C X.1 := by
          have e : jn L C Z.1 = jn L C X.1 := jeq (Z.2.cx v) (jl (X.2.cx v)) hc
          rw [← e, ← img_line v Z.2]; exact jr ((img_off v Z.2).cx v)
        exact h2 w ⟨(jeq (ne w _) (ml n2) (jr (X.2.cx v))).trans (jeq (ne w _) (ml n2) hc).symm,
          (jeq (ne w _) (ml n2) hX).trans (jeq (ne w _) (ml n2) hZ).symm⟩
      · rintro ⟨m, m1, m2, m3⟩
        let w : W := ⟨mt P (jn L X.1 Z.1) l, mr n1⟩
        exact h2 w ⟨(jeq (ne w _) (ml n1) (jl h')).trans (jeq (ne w _) (ml n1) (jr h')).symm,
          (jeq (ne w (σ X)) m3 m1).trans (jeq (ne w (σ Z)) m3 m2).symm⟩
    · rintro ⟨-, -, -, h1, h2⟩
      have h' : X ≠ Z := fun e => h1 (e ▸ jr (X.2.cx v))
      refine ⟨h', fun w hw' => h2 ⟨a w (σ X), jr (ne w (σ X)), ?_, ?_⟩⟩
      · rw [hw'.2]; exact jr (ne w (σ Z))
      · rw [← hw X Z w h' hw'.1]; exact jl (ne w _)
  have key : (order P L - 1) ^ 2 ≤ 4 * #{p : D × D | p.1 ≠ p.2 ∧
      ∀ w, ¬ (a w p.1 = a w p.2 ∧ a w (σ p.1) = a w (σ p.2))} := by
   convert gap a (fun w X => a w (σ X)) (order P L - 1) hex
    (fun X Z w u h h1 h2 => Subtype.ext ((hw X Z w h h1).trans (hw X Z u h h2).symm))
    (fun X Z h => hex _ _ fun e => h (hστ.1 e))
    (fun w X => by rw [hcount', hcount, hcount])
    (fun w X => by rw [hcount]; split_ifs <;> omega)
    ⟨⟨X0, hF.2.1⟩, ⟨Y0, hF.2.2.1⟩, (hbad _ _).2 hF⟩
  refine key.trans (Nat.mul_le_mul_left _ ?_)
  refine card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) (fun p hp => ?_) ?_
  · have := (mem_filter.1 hp).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hbad _ _).1 this⟩)
  · rintro ⟨X, Z⟩ _ ⟨X', Z'⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

end DesarguesGap
