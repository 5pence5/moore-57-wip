import Group
import DesarguesGap
import Scale

/-!
# The plane gives an affine structure with scalings
-/

open Finset Classical Configuration Configuration.ProjectivePlane

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

universe u

variable {P L : Type*} [Membership P L] [ProjectivePlane P L]

/-- directions -/
abbrev Di (l : L) : Type _ := {x : P // x ∈ l}

/-- the line `x y` has direction `D` -/
def Sd (l : L) (D : Di (P := P) l) (x y : Af (P := P) l) : Prop := ∃ m : L, D.1 ∈ m ∧ x.1 ∈ m ∧ y.1 ∈ m

section
variable {l : L} {D D' : Di (P := P) l} {x y z : Af (P := P) l}

lemma Sd.refl (D : Di (P := P) l) (x : Af (P := P) l) : Sd l D x x :=
  ⟨jn L D.1 x.1, jl (nep D.2 x.2), jr (nep D.2 x.2), jr (nep D.2 x.2)⟩
lemma Sd.symm (h : Sd l D x y) : Sd l D y x := by obtain ⟨m, a, b, c⟩ := h; exact ⟨m, a, c, b⟩
lemma Sd.iff : Sd l D x y ↔ y.1 ∈ jn L D.1 x.1 := by
  constructor
  · rintro ⟨m, a, b, c⟩; rw [jeq (nep D.2 x.2) a b]; exact c
  · intro h; exact ⟨_, jl (nep D.2 x.2), jr (nep D.2 x.2), h⟩
lemma Sd.trans (h : Sd l D x y) (h' : Sd l D y z) : Sd l D x z := by
  obtain ⟨m, a, b, c⟩ := h
  obtain ⟨m', a', b', c'⟩ := h'
  obtain rfl : m = m' := leq (nep D.2 y.2) a c a' b'
  exact ⟨m, a, b, c'⟩
lemma Sd.dr (h : Sd l D x y) (hne : x ≠ y) : dr l x.1 y.1 = D.1 := by
  obtain ⟨m, a, b, c⟩ := h
  exact dr_eq x.2 (fun e => hne (Subtype.ext e)) b c D.2 a
lemma Sd.of_dr (hne : x ≠ y) (h : DesarguesGap.dr l x.1 y.1 = D.1) : Sd l D x y := by
  have hne : x.1 ≠ y.1 := fun e => hne (Subtype.ext e)
  exact ⟨jn L x.1 y.1, h ▸ dr_jn x.2 hne, jl hne, jr hne⟩
lemma Sd.ne (hD : D ≠ D') (h : Sd l D x y) (h' : Sd l D' x y) : x = y := by
  by_contra hne
  exact hD (Subtype.ext ((h.dr hne).symm.trans (h'.dr hne)))
end

/-- `x + y`, or `O` if this is not defined -/
def sm (l : L) (O : Af (P := P) l) (x y : Af (P := P) l) : Af (P := P) l :=
  if h : ∃ z : Af (P := P) l, RR l O.1 x.1 y.1 z.1 then h.choose else O

section
variable {l : L} {O x y z : Af (P := P) l}

lemma sm_eq (h : RR l O.1 x.1 y.1 z.1) : sm l O x y = z := by
  have hex : ∃ z : Af (P := P) l, RR l O.1 x.1 y.1 z.1 := ⟨z, h⟩
  have : sm l O x y = hex.choose := dite_eq_left hex
  rw [this]; exact (padd O.2).func hex.choose_spec h

lemma sm_O : sm l O O y = y := sm_eq (Or.inl ⟨rfl, rfl⟩)

/-- the sum exists unless both points are on one line through `O` -/
lemma sm_pg (hx : O ≠ x) (hy : O ≠ y) (h : dr l O.1 x.1 ≠ dr l O.1 y.1) : Pg l O.1 x.1 y.1 (sm l O x y).1 := by
  obtain ⟨z, hz, h1⟩ := Pg.exists O.2 x.2 y.2 (fun e => hx (Subtype.ext e)) (fun e => hy (Subtype.ext e)) h
  rw [sm_eq (z := ⟨z, hz⟩) (Or.inr (Or.inr h1))]; exact h1

lemma sm_pg' {D : Di (P := P) l} (hx : O ≠ x) (h : Sd l D O x) (hy : ¬ Sd l D O y) :
    Pg l O.1 x.1 y.1 (sm l O x y).1 := by
  have h1 : O ≠ y := by rintro rfl; exact hy (Sd.refl _ _)
  exact sm_pg hx h1 fun e => hy (Sd.of_dr h1 (e ▸ h.dr hx))
end

variable [Fintype P] [Fintype L]

lemma card_Sd {l : L} (D : Di (P := P) l) (x : Af (P := P) l) : #{y | Sd l D x y} = order P L := by
  rw [← card_off (P := P) (nel (jr (nep D.2 x.2)) x.2 : jn L D.1 x.1 ≠ l)]
  refine card_bij (fun y _ => y.1) (fun y hy => ?_) (fun _ _ _ _ e => Subtype.ext e) fun y hy => ?_
  · exact mem_filter.2 ⟨mem_univ _, Sd.iff.1 (mem_filter.1 hy).2, y.2⟩
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
    exact ⟨⟨y, h2⟩, mem_filter.2 ⟨mem_univ _, Sd.iff.2 h1⟩, rfl⟩

lemma card_Di (l : L) : Fintype.card (Di (P := P) l) = order P L + 1 := by
  rw [Fintype.card_subtype]; exact card_on l

/-- the pairs whose sum is not respected -/
def Bd {Q : Type u} [AddCommGroup Q] (l : L) (O : Af (P := P) l) (φ : Af (P := P) l → Q) (U : Finset (Af (P := P) l)) :
    Finset (Af (P := P) l × Af (P := P) l) :=
  {p | ¬ (p.1 ∈ U ∧ p.2 ∈ U ∧ sm l O p.1 p.2 ∈ U ∧ φ (sm l O p.1 p.2) = φ p.1 + φ p.2)}

variable {Q : Type u} [AddCommGroup Q] [Fintype Q]

theorem affine {l : L} {O : Af (P := P) l} {φ : Af (P := P) l → Q} {U : Finset (Af (P := P) l)} (hU : Set.InjOn φ U) :
    Affine (Sd l) O (sm l O) φ U (Bd l O φ U) (order P L) where
  card := card_Af l
  refl := Sd.refl
  symm := Sd.symm
  trans := Sd.trans
  ne := Sd.ne
  ln := fun D => card_Sd D O
  st := by
    intro D c Y hc hY
    by_cases h : O = c
    · rw [← h, sm_O]; exact Sd.refl _ _
    · have h1 := sm_pg' h hc hY
      exact Sd.of_dr (fun e => h1.yz (congrArg Subtype.val e)) (h1.e1.symm.trans (hc.dr h))
  ex := by
    intro D Y y hy hY
    have st : ∀ c, Sd l D O c → RR l O.1 c.1 Y.1 (sm l O c Y).1 := by
      intro c hc
      by_cases h : O = c
      · rw [← h, sm_O]; exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (sm_pg' h hc hY))
    have st' : ∀ c, Sd l D O c → Sd l D Y (sm l O c Y) := by
      intro c hc
      by_cases h : O = c
      · rw [← h, sm_O]; exact Sd.refl _ _
      · have h1 := sm_pg' h hc hY
        exact Sd.of_dr (fun e => h1.yz (congrArg Subtype.val e)) (h1.e1.symm.trans (hc.dr h))
    have h1 : ({c | Sd l D O c} : Finset (Af (P := P) l)).image (fun c => sm l O c Y) =
        ({y | Sd l D Y y} : Finset (Af (P := P) l)) := by
      refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 hz
        exact mem_filter.2 ⟨mem_univ _, st' c (mem_filter.1 hc).2⟩
      · rw [card_image_of_injOn, card_Sd, card_Sd]
        intro c hc c' hc' e
        have h1 := (padd O.2).comm (st c (mem_filter.1 hc).2)
        have h2 := (padd O.2).comm (st c' (mem_filter.1 hc').2)
        have e : sm l O c Y = sm l O c' Y := e
        rw [e] at h1
        exact (padd O.2).canc h1 h2
    have h2 : y ∈ ({y | Sd l D Y y} : Finset (Af (P := P) l)) := mem_filter.2 ⟨mem_univ _, hy⟩
    rw [← h1] at h2
    obtain ⟨c, hc, e⟩ := mem_image.1 h2
    exact ⟨c, (mem_filter.1 hc).2, e⟩
  inj := hU
  ok := by
    intro c Y h
    by_contra hh
    exact h (mem_filter.2 ⟨mem_univ _, hh⟩)

/-! ### Scalings -/

/-- the points `A'` on `O A₀` -/
abbrev Io (l : L) (O A₀ : Af (P := P) l) : Type _ := {A' : P // Val O.1 l A₀.1 A'}

/-- the scaling with centre `O` and axis `l` that sends `A₀` to `A'` -/
def sg (l : L) (O A₀ : Af (P := P) l) (a : Io l O A₀) (X : Af (P := P) l) : Af (P := P) l :=
  if h : Off O.1 l A₀.1 X.1 then ⟨img O.1 l A₀.1 a.1 X.1, (img_off a.2 h).1⟩ else O

section
variable {l : L} {O A₀ : Af (P := P) l}

lemma off_iff {D : Di (P := P) l} (hA : O ≠ A₀) (hD : Sd l D O A₀) {X : Af (P := P) l} :
    Off O.1 l A₀.1 X.1 ↔ ¬ Sd l D O X := by
  have hA' : O.1 ≠ A₀.1 := fun e => hA (Subtype.ext e)
  rw [Sd.iff, Off]
  have h1 : jn L D.1 O.1 = jn L O.1 A₀.1 := by
    obtain ⟨m, a, b, c⟩ := hD
    rw [jeq hA' b c]; exact jeq (nep D.2 O.2) a b
  rw [h1]
  exact ⟨fun h => h.2, fun h => ⟨X.2, h⟩⟩

lemma sg_val {a : Io l O A₀} {X : Af (P := P) l} (h : Off O.1 l A₀.1 X.1) : (sg l O A₀ a X).1 = img O.1 l A₀.1 a.1 X.1 := by
  rw [sg, dite_eq_left h]

/-- a configuration that closes keeps the direction -/
lemma img_dr {a : Io l O A₀} {X Y : Af (P := P) l} (hX : Off O.1 l A₀.1 X.1) (hY : Off O.1 l A₀.1 Y.1)
    (hXY : Y.1 ∉ jn L O.1 X.1) (h : ¬ Fail O.1 l A₀.1 a.1 X.1 Y.1) :
    dr l X.1 Y.1 = dr l (sg l O A₀ a X).1 (sg l O A₀ a Y).1 := by
  have v := a.2
  have hne : X.1 ≠ Y.1 := by intro e; exact hXY (e ▸ jr (hX.cx v))
  rw [sg_val hX, sg_val hY]
  have h2 : ∃ m : L, img O.1 l A₀.1 a.1 X.1 ∈ m ∧ img O.1 l A₀.1 a.1 Y.1 ∈ m ∧ mt P (jn L X.1 Y.1) l ∈ m := by
    by_contra hh; exact h ⟨v, hX, hY, hXY, hh⟩
  obtain ⟨m, h3, h4, h5⟩ := h2
  exact (dr_eq (img_off v hX).1 (fun e => hne (img_inj v hX hY e)) h3 h4 (dr_l X.2 hne) h5).symm

/-- scaling keeps the direction from `O` -/
lemma sg_dir {a : Io l O A₀} {X : Af (P := P) l} (hX : Off O.1 l A₀.1 X.1) :
    O ≠ sg l O A₀ a X ∧ dr l O.1 (sg l O A₀ a X).1 = dr l O.1 X.1 := by
  have v := a.2
  have h1 := (img_off v hX).cx v
  refine ⟨fun e => h1 (by rw [← sg_val hX]; exact congrArg Subtype.val e), ?_⟩
  rw [sg_val hX, dr, dr, img_line v hX]

/-- **Two closing configurations: the scaling respects the sum.** -/
lemma sg_add {a : Io l O A₀} {x y z : Af (P := P) l} (h : Pg l O.1 x.1 y.1 z.1) (hx : Off O.1 l A₀.1 x.1)
    (hy : Off O.1 l A₀.1 y.1) (hz : Off O.1 l A₀.1 z.1) (f1 : ¬ Fail O.1 l A₀.1 a.1 x.1 z.1)
    (f2 : ¬ Fail O.1 l A₀.1 a.1 y.1 z.1) : sm l O (sg l O A₀ a x) (sg l O A₀ a y) = sg l O A₀ a z := by
  have n1 : z.1 ∉ jn L O.1 x.1 := fun hc => h.ne (by
    rw [h.e2]
    exact (dr_eq x.2 h.xz (jr h.xO) hc (dr_l O.2 h.xO) (dr_jn O.2 h.xO)).symm)
  have n2 : z.1 ∉ jn L O.1 y.1 := fun hc => h.ne (by
    rw [h.e1]
    exact dr_eq y.2 h.yz (jr h.yO) hc (dr_l O.2 h.yO) (dr_jn O.2 h.yO))
  have d1 := img_dr hx hz n1 f1
  have d2 := img_dr hy hz n2 f2
  obtain ⟨a1, a2⟩ := sg_dir (a := a) hx
  obtain ⟨b1, b2⟩ := sg_dir (a := a) hy
  refine sm_eq (Or.inr (Or.inr ⟨fun e => a1 (Subtype.ext e), fun e => b1 (Subtype.ext e), fun e => ?_, fun e => ?_, ?_, ?_, ?_⟩))
  · rw [sg_val hx, sg_val hz] at e; exact h.xz (img_inj a.2 hx hz e)
  · rw [sg_val hy, sg_val hz] at e; exact h.yz (img_inj a.2 hy hz e)
  · rw [a2, b2]; exact h.ne
  · rw [a2, ← d2]; exact h.e1
  · rw [b2, ← d1]; exact h.e2
end

lemma card_Io {l : L} {O A₀ : Af (P := P) l} (hA : O ≠ A₀) : Fintype.card (Io l O A₀) = order P L - 1 := by
  rw [Fintype.card_subtype]; exact card_val O.2 A₀.2 fun e => hA (Subtype.ext e)

theorem scaling {l : L} {O A₀ : Af (P := P) l} {D : Di (P := P) l} (hA : O ≠ A₀) (hD : Sd l D O A₀) {w f : ℕ}
    (hf : #{t : P × P × P | Fail O.1 l A₀.1 t.1 t.2.1 t.2.2} ≤ f)
    (hw : 7 * order P L ^ 4 + 2 * f ≤ w * order P L ^ 3) :
    Scaling (Sd l) O (sm l O) (sg l O A₀) D (order P L) w where
  cι := by rw [card_Io hA]; have := one_lt_order P L; omega
  cW := card_Di l
  cov := by
    intro X
    by_cases h : O = X
    · exact ⟨D, h ▸ Sd.refl _ _⟩
    · have h' : O.1 ≠ X.1 := fun e => h (Subtype.ext e)
      exact ⟨⟨_, dr_l O.2 h'⟩, Sd.of_dr h rfl⟩
  line := by
    intro a E X h h1
    have hX := (off_iff hA hD).2 h
    obtain ⟨h2, h3⟩ := sg_dir (a := a) hX
    refine Sd.of_dr h2 (h3.trans (h1.dr fun e => h (e ▸ Sd.refl _ _)))
  inj1 := by
    intro a X Y h h' e
    have hX := (off_iff hA hD).2 h
    have hY := (off_iff hA hD).2 h'
    refine Subtype.ext (img_inj a.2 hX hY ?_)
    rw [← sg_val hX, ← sg_val hY, e]
  inj2 := by
    intro a b X h e
    have hX := (off_iff hA hD).2 h
    have e : img O.1 l A₀.1 a.1 X.1 = img O.1 l A₀.1 b.1 X.1 := by rw [← sg_val hX, ← sg_val hX, e]
    obtain ⟨w, m, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, -⟩ := img_spec a.2 hX
    obtain ⟨w', m', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, -⟩ := img_spec b.2 hX
    have hww : w = w' := peq (nel (jl (hX.ax a.2)) A₀.2) a2 a1 b2 b1
    subst hww
    rw [e] at a8
    have hm : m = m' := leq (nep a1 b10) a3 a8 b3 b8
    subst hm
    have h1 : m ≠ jn L O.1 A₀.1 := nel a3 a6
    exact Subtype.ext (peq h1 a4 a.2.col b4 b.2.col)
  neO := by
    intro a X h e
    exact (sg_dir (a := a) ((off_iff hA hD).2 h)).1 e.symm
  fail := by
    set n := order P L with hn
    have cA : Fintype.card (Af (P := P) l) = n ^ 2 := card_Af l
    have n2 : 2 ≤ n := one_lt_order P L
    have oi := fun X => off_iff hA hD (X := X)
    let F₁ : Io l O A₀ → Finset (Af (P := P) l × Af (P := P) l) := fun a => {p | Fail O.1 l A₀.1 a.1 p.1.1 (sm l O p.1 p.2).1 ∧
      Pg l O.1 p.1.1 p.2.1 (sm l O p.1 p.2).1}
    let F₂ : Io l O A₀ → Finset (Af (P := P) l × Af (P := P) l) := fun a => {p | Fail O.1 l A₀.1 a.1 p.2.1 (sm l O p.1 p.2).1 ∧
      Pg l O.1 p.1.1 p.2.1 (sm l O p.1 p.2).1}
    have c1 : ∑ a, #(F₁ a) ≤ f := by
      refine le_trans ?_ hf
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun t => (t.1.1, t.2.1.1, (sm l O t.2.1 t.2.2).1)) (fun t ht => ?_) ?_
      · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2.1⟩)
      · rintro ⟨a, x, y⟩ ht ⟨a', x', y'⟩ ht' e
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, e3⟩ := e
        obtain rfl := Subtype.ext e1
        obtain rfl := Subtype.ext e2
        have h1 := (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2.2
        have h2 := (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht')).2).2.2
        simp only at h1 h2 e3
        rw [← e3] at h2
        have : y = y' := (padd O.2).canc (Or.inr (Or.inr h1)) (Or.inr (Or.inr h2))
        rw [this]
    have c2 : ∑ a, #(F₂ a) ≤ f := by
      refine le_trans ?_ hf
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun t => (t.1.1, t.2.2.1, (sm l O t.2.1 t.2.2).1)) (fun t ht => ?_) ?_
      · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2.1⟩)
      · rintro ⟨a, x, y⟩ ht ⟨a', x', y'⟩ ht' e
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, e3⟩ := e
        obtain rfl := Subtype.ext e1
        obtain rfl := Subtype.ext e2
        have h1 := (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2.2
        have h2 := (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht')).2).2.2
        simp only at h1 h2 e3
        rw [← e3] at h2
        have : x = x' := (padd O.2).canc (Or.inr (Or.inr h1.comm)) (Or.inr (Or.inr h2.comm))
        rw [this]
    -- degenerate pairs
    let Z₁ : Finset (Af (P := P) l × Af (P := P) l) := {p | Sd l D O p.1}
    let Z₂ : Finset (Af (P := P) l × Af (P := P) l) := {p | Sd l D O p.2}
    let Z₃ : Finset (Af (P := P) l × Af (P := P) l) := {p | O = p.1 ∨ dr l O.1 p.1.1 = dr l O.1 p.2.1}
    let Z₄ : Finset (Af (P := P) l × Af (P := P) l) := {p | Sd l D O (sm l O p.1 p.2) ∧ Pg l O.1 p.1.1 p.2.1 (sm l O p.1 p.2).1}
    have z1 : #Z₁ = n * n ^ 2 := by
      have : Z₁ = ({c | Sd l D O c} : Finset (Af (P := P) l)) ×ˢ univ := by ext p; simp [Z₁]
      rw [this, card_product, card_Sd, card_univ, cA]
    have z2 : #Z₂ = n * n ^ 2 := by
      have : Z₂ = univ ×ˢ ({c | Sd l D O c} : Finset (Af (P := P) l)) := by ext p; simp [Z₂]
      rw [this, card_product, card_Sd, card_univ, cA, mul_comm]
    have z3 : #Z₃ ≤ (n + 1) * n ^ 2 := by
      refine (card_le_mul_card_image_of_maps_to (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _) (n + 1) fun p _ => ?_).trans ?_
      · refine (card_le_card_of_injOn Prod.fst (fun t ht => ?_) ?_).trans (card_dir O.2 (dr l O.1 p.1))
        · obtain ⟨h1, h2⟩ := mem_filter.1 ht
          refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
          rcases (mem_filter.1 h1).2 with h | h
          · exact Or.inl (congrArg Subtype.val h)
          · exact Or.inr (h2 ▸ h)
        · intro a ha b hb e
          exact Prod.ext e ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
      · rw [card_univ, cA]
    have z4 : #Z₄ ≤ n * n ^ 2 := by
      rw [← z2]
      refine card_le_card_of_injOn (fun p => (p.1, sm l O p.1 p.2)) (fun p hp => ?_) ?_
      · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩)
      · rintro ⟨x, y⟩ h ⟨x', y'⟩ h' e
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have h1 := (mem_filter.1 h).2.2
        have h2 := (mem_filter.1 h').2.2
        simp only at e1 e2 h1 h2
        subst e1
        rw [← e2] at h2
        have : y = y' := (padd O.2).canc (Or.inr (Or.inr h1)) (Or.inr (Or.inr h2))
        rw [this]
    have cover : ∀ a, ({p | ¬ Ad (Sd l) O (sm l O) (sg l O A₀) D a p} : Finset _) ⊆
        ((Z₁ ∪ Z₂) ∪ (Z₃ ∪ Z₄)) ∪ (F₁ a ∪ F₂ a) := by
      rintro a ⟨x, y⟩ hp
      by_contra hh
      simp only [mem_union, not_or] at hh
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hh
      have h1 : ¬ Sd l D O x := fun h => h1 (mem_filter.2 ⟨mem_univ _, h⟩)
      have h2 : ¬ Sd l D O y := fun h => h2 (mem_filter.2 ⟨mem_univ _, h⟩)
      have h3 : ¬ (O = x ∨ dr l O.1 x.1 = dr l O.1 y.1) := fun h => h3 (mem_filter.2 ⟨mem_univ _, h⟩)
      have hy : O ≠ y := by rintro rfl; exact h2 (Sd.refl _ _)
      push Not at h3
      have hp' := sm_pg h3.1 hy h3.2
      have h4 : ¬ Sd l D O (sm l O x y) := fun h => h4 (mem_filter.2 ⟨mem_univ _, h, hp'⟩)
      refine (mem_filter.1 hp).2 ⟨h1, h2, h4, sg_add hp' ((oi _).2 h1) ((oi _).2 h2) ((oi _).2 h4)
        (fun h => h5 (mem_filter.2 ⟨mem_univ _, h, hp'⟩)) fun h => h6 (mem_filter.2 ⟨mem_univ _, h, hp'⟩)⟩
    have each : ∀ a, #{p | ¬ Ad (Sd l) O (sm l O) (sg l O A₀) D a p} ≤ 5 * n ^ 3 + (#(F₁ a) + #(F₂ a)) := by
      intro a
      refine (card_le_card (cover a)).trans ?_
      have u1 := card_union_le ((Z₁ ∪ Z₂) ∪ (Z₃ ∪ Z₄)) (F₁ a ∪ F₂ a)
      have u2 := card_union_le (Z₁ ∪ Z₂) (Z₃ ∪ Z₄)
      have u3 := card_union_le Z₁ Z₂
      have u4 := card_union_le Z₃ Z₄
      have u5 := card_union_le (F₁ a) (F₂ a)
      have e1 : n * n ^ 2 = n ^ 3 := by ring
      have e2 : (n + 1) * n ^ 2 = n ^ 3 + n ^ 2 := by ring
      have e3 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    refine (sum_le_sum fun a _ => each a).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, card_univ, card_Io hA, ← hn]
    refine le_trans ?_ hw
    have h1 : (n - 1) * (5 * n ^ 3) ≤ n * (5 * n ^ 3) := Nat.mul_le_mul_right _ (by omega)
    have h2 : n * (5 * n ^ 3) = 5 * n ^ 4 := by ring
    omega

end

end DesarguesGap
