import Planes.Maps
import Planes.Recognise

/-!
# A finite plane in which Desargues' theorem holds is the plane over a finite field
-/

open Configuration Function
open scoped Classical LinearAlgebra.Projectivization Matrix

namespace Planes
universe u

section
variable {P L : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

/-- Three points on a line. -/
def Col (L : Type u) [Membership P L] (a b c : P) : Prop := ∃ l : L, a ∈ l ∧ b ∈ l ∧ c ∈ l

theorem exists_point (l k : L) : ∃ p : P, p ∈ l ∧ p ∈ k := exists_line (P := Dual L) (L := Dual P) l k

theorem col_self (a b : P) : Col L a b b := by
  obtain ⟨l, h1, h2⟩ := exists_line (L := L) a b
  exact ⟨l, h1, h2, h2⟩

omit [Fintype P] [Fintype L] in
theorem mem_of_col {a b c : P} {l : L} (hab : a ≠ b) (h : Col L a b c) (h1 : a ∈ l) (h2 : b ∈ l) : c ∈ l := by
  obtain ⟨k, h3, h4, h5⟩ := h
  rwa [← ln_eq hab h3 h4 h1 h2]

theorem card_on (l : L) : (Finset.univ.filter fun p : P => p ∈ l).card = ProjectivePlane.order P L + 1 := by
  rw [← ProjectivePlane.pointCount_eq P l, pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem card_through (p : P) : (Finset.univ.filter fun l : L => p ∈ l).card = ProjectivePlane.order P L + 1 := by
  rw [← ProjectivePlane.lineCount_eq L p, lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem new_point (l : L) (s : Finset P) (hs : s.card < ProjectivePlane.order P L + 1) : ∃ p ∈ l, p ∉ s := by
  rw [← card_on l] at hs
  obtain ⟨p, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  exact ⟨p, by simpa using h1, h2⟩

theorem new_line (p : P) (s : Finset L) (hs : s.card < ProjectivePlane.order P L + 1) : ∃ l : L, p ∈ l ∧ l ∉ s := by
  rw [← card_through (L := L) p] at hs
  obtain ⟨l, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  exact ⟨l, by simpa using h1, h2⟩

theorem third_point (l : L) (a b : P) : ∃ p ∈ l, p ≠ a ∧ p ≠ b := by
  obtain ⟨p, h1, h2⟩ := new_point l {a, b} (Finset.card_le_two.trans_lt (by
    have := ProjectivePlane.one_lt_order P L; omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2
  exact ⟨p, h1, h2⟩

/-- The points off a line. -/
abbrev Off (P : Type u) {L : Type u} [Membership P L] (ℓ : L) := {p : P // p ∉ ℓ}
/-- The points on a line, which are the directions. -/
abbrev On (P : Type u) {L : Type u} [Membership P L] (ℓ : L) := {p : P // p ∈ ℓ}

variable (ℓ : L)

/-- Two points off the line are in direction `c`. -/
def Par (c : On P ℓ) (x y : Off P ℓ) : Prop := Col L c.1 x.1 y.1

variable {ℓ}

omit [ProjectivePlane P L] [Fintype P] [Fintype L] in
theorem on_ne_off (c : On P ℓ) (x : Off P ℓ) : c.1 ≠ x.1 := fun h => x.2 (h ▸ c.2)

theorem aff : Aff (Par (P := P) ℓ) where
  refl c x := col_self _ _
  symm := by rintro c x y ⟨l, h1, h2, h3⟩; exact ⟨l, h1, h3, h2⟩
  trans := by
    rintro c x y z ⟨l, h1, h2, h3⟩ h4
    exact ⟨l, h1, h2, mem_of_col (on_ne_off c y) h4 h1 h3⟩
  line x y := by
    obtain ⟨l, h1, h2⟩ := exists_line (L := L) x.1 y.1
    obtain ⟨c, h3, h4⟩ := exists_point (P := P) l ℓ
    exact ⟨⟨c, h4⟩, l, h3, h1, h2⟩
  uniq := by
    rintro c d x y hcd ⟨l, h1, h2, h3⟩ ⟨k, h4, h5, h6⟩
    by_contra hxy
    have := ln_eq (fun h => hxy (Subtype.ext h)) h2 h3 h5 h6
    subst this
    exact x.2 (ln_eq (fun h => hcd (Subtype.ext h)) h1 h4 c.2 d.2 ▸ h2)
  meet := by
    intro c d hcd x y
    obtain ⟨l, h1, h2⟩ := exists_line (L := L) c.1 x.1
    obtain ⟨k, h3, h4⟩ := exists_line (L := L) d.1 y.1
    obtain ⟨z, h5, h6⟩ := exists_point (P := P) l k
    have hz : z ∉ ℓ := by
      intro hz
      have e1 : z = c.1 := pt_eq (l := l) (k := ℓ) (fun e => x.2 (e ▸ h2)) h5 hz h1 c.2
      have e2 : z = d.1 := pt_eq (l := k) (k := ℓ) (fun e => y.2 (e ▸ h4)) h6 hz h3 d.2
      exact hcd (Subtype.ext (e1.symm.trans e2))
    exact ⟨⟨z, hz⟩, ⟨l, h1, h2, h5⟩, ⟨k, h3, h4, h6⟩⟩
  other c x := by
    obtain ⟨l, h1, h2⟩ := exists_line (L := L) c.1 x.1
    obtain ⟨y, h3, h4, h5⟩ := third_point l c.1 x.1
    exact ⟨⟨y, fun hy => h4 (pt_eq (l := l) (k := ℓ) (fun e => x.2 (e ▸ h2)) h3 hy h1 c.2)⟩,
      fun e => h5 (congrArg Subtype.val e), l, h1, h2, h3⟩
  dirs := by
    obtain ⟨p, h1, -⟩ := exists_point (P := P) ℓ ℓ
    exact ⟨⟨p, h1⟩⟩
  three c d := by
    obtain ⟨p, h1, h2, h3⟩ := third_point ℓ c.1 d.1
    exact ⟨⟨p, h1⟩, fun e => h2 (congrArg Subtype.val e), fun e => h3 (congrArg Subtype.val e)⟩

omit [Fintype P] [Fintype L] in
theorem col_symm {a b c : P} (h : Col L a b c) : Col L a c b := by
  obtain ⟨l, h1, h2, h3⟩ := h; exact ⟨l, h1, h3, h2⟩

theorem same_pt {o : P} {a : On P ℓ} {x y y' : Off P ℓ} (h1 : Col L o y.1 y'.1) (h2 : Par ℓ a x y) (h3 : Par ℓ a x y')
    (hn : ¬ Col L o x.1 y.1) : y = y' := by
  by_contra hne
  obtain ⟨l, h4, h5, h6⟩ := h1
  obtain ⟨k, h7, h8, h9⟩ := h2
  have h10 := mem_of_col (on_ne_off a x) h3 h7 h8
  have := ln_eq (fun e => hne (Subtype.ext e)) h5 h6 h9 h10
  subst this
  exact hn ⟨l, h4, h8, h5⟩

/-- Desargues' theorem for a centre anywhere and the axis `ℓ`. -/
theorem core (hD : Desarguesian P L) {o : P} {x x' y y' z z' : Off P ℓ} {a b d : On P ℓ}
    (ox : x.1 ≠ o) (ox' : x'.1 ≠ o) (oy : y.1 ≠ o) (oy' : y'.1 ≠ o) (oz : z.1 ≠ o) (oz' : z'.1 ≠ o)
    (hx : Col L o x.1 x'.1) (hy : Col L o y.1 y'.1) (hz : Col L o z.1 z'.1)
    (hxy : ¬ Col L o x.1 y.1) (hxz : ¬ Col L o x.1 z.1) (hyz : ¬ Col L o y.1 z.1)
    (h1 : Par ℓ a x y) (h2 : Par ℓ a x' y') (h3 : Par ℓ b x z) (h4 : Par ℓ b x' z') (h5 : Par ℓ d y z) :
    Par ℓ d y' z' := by
  have h := aff (P := P) (ℓ := ℓ)
  have e0 : x = x' → Par ℓ d y' z' := by
    intro e; subst e
    rwa [← same_pt hy h1 h2 hxy, ← same_pt hz h3 h4 hxz]
  by_cases hxx : x = x'
  · exact e0 hxx
  by_cases hyy : y = y'
  · subst hyy; exact e0 (same_pt hx (h.symm h1) (h.symm h2) fun e => hxy (col_symm e))
  by_cases hzz : z = z'
  · subst hzz; exact e0 (same_pt hx (h.symm h3) (h.symm h4) fun e => hxz (col_symm e))
  have nyz : y ≠ z := by rintro rfl; exact hyz (col_self _ _)
  by_cases hab : a = b
  · subst hab
    have h6 : d = a := by_contra fun hda => nyz (h.uniq hda h5 (h.trans (h.symm h1) h3))
    subst h6
    exact h.trans (h.symm h2) h4
  obtain ⟨mx, x1, x2, x3⟩ := hx
  obtain ⟨my, y1, y2, y3⟩ := hy
  obtain ⟨mz, z1, z2, z3⟩ := hz
  have mxy : mx ≠ my := by rintro rfl; exact hxy ⟨_, x1, x2, y2⟩
  have mxz : mx ≠ mz := by rintro rfl; exact hxz ⟨_, x1, x2, z2⟩
  have myz : my ≠ mz := by rintro rfl; exact hyz ⟨_, y1, y2, z2⟩
  obtain ⟨a2, p1, p2, p3⟩ := h1
  obtain ⟨b2, q1, q2, q3⟩ := h2
  obtain ⟨a1, r1, r2, r3⟩ := h3
  obtain ⟨b1, s1, s2, s3⟩ := h4
  obtain ⟨a0, t1, t2, t3⟩ := h5
  obtain ⟨b0, u2, u3⟩ := exists_line (L := L) y'.1 z'.1
  obtain ⟨q, v1, v2⟩ := exists_point (P := P) a0 b0
  have ab : a.1 ≠ b.1 := fun e => hab (Subtype.ext e)
  have tri : ∀ {x y z : Off P ℓ}, x ≠ y → x ≠ z → Par ℓ a x y → Par ℓ b x z → ∀ l : L, x.1 ∈ l → y.1 ∈ l → z.1 ∈ l → False := by
    intro x y z nxy nxz e1 e2 l l1 l2 l3
    have f1 : a.1 ∈ l := by
      obtain ⟨k, k1, k2, k3⟩ := e1
      rwa [← ln_eq (fun e => nxy (Subtype.ext e)) k2 k3 l1 l2]
    have f2 : b.1 ∈ l := by
      obtain ⟨k, k1, k2, k3⟩ := e2
      rwa [← ln_eq (fun e => nxz (Subtype.ext e)) k2 k3 l1 l3]
    exact x.2 (ln_eq ab f1 f2 a.2 b.2 ▸ l1)
  have nxy : x ≠ y := by rintro rfl; exact hxy (col_self _ _)
  have nxz : x ≠ z := by rintro rfl; exact hxz (col_self _ _)
  have nxy' : x' ≠ y' := by rintro rfl; exact ox' (pt_eq mxy x3 y3 x1 y1)
  have nxz' : x' ≠ z' := by rintro rfl; exact ox' (pt_eq mxz x3 z3 x1 z1)
  let T : Perspective P L :=
    { O := o, m := ![mx, my, mz], A := ![x.1, y.1, z.1], B := ![x'.1, y'.1, z'.1], a := ![a0, a1, a2], b := ![b0, b1, b2]
      C := ![q, b.1, a.1]
      O_mem := by intro i; fin_cases i <;> assumption
      A_mem := by intro i; fin_cases i <;> assumption
      B_mem := by intro i; fin_cases i <;> assumption
      A_side := by intro i k hik; fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | assumption
      B_side := by intro i k hik; fin_cases i <;> fin_cases k <;> first | exact absurd rfl hik | assumption
      C_a := by intro i; fin_cases i <;> assumption
      C_b := by intro i; fin_cases i <;> assumption
      m_inj := by
        intro i k hik
        fin_cases i <;> fin_cases k <;> first | rfl | exact absurd hik (by assumption) | exact absurd hik.symm (by assumption)
      A_ne := by intro i; fin_cases i <;> assumption
      B_ne := by intro i; fin_cases i <;> assumption
      AB_ne := by
        intro i hi
        fin_cases i
        exacts [hxx (Subtype.ext hi), hyy (Subtype.ext hi), hzz (Subtype.ext hi)]
      A_tri := by
        rintro ⟨l, hl⟩
        exact tri nxy nxz ⟨a2, p1, p2, p3⟩ ⟨a1, r1, r2, r3⟩ l (hl 0) (hl 1) (hl 2)
      B_tri := by
        rintro ⟨l, hl⟩
        exact tri nxy' nxz' ⟨b2, q1, q2, q3⟩ ⟨b1, s1, s2, s3⟩ l (hl 0) (hl 1) (hl 2) }
  obtain ⟨l, hl⟩ := hD T
  have hq : q ∈ ℓ := by rw [← ln_eq ab (hl 2) (hl 1) a.2 b.2]; exact hl 0
  have h6 : d = ⟨q, hq⟩ := by_contra fun hda => nyz (h.uniq hda ⟨a0, t1, t2, t3⟩ ⟨a0, v1, t2, t3⟩)
  subst h6
  exact ⟨b0, v2, u2, u3⟩

theorem pencil (hD : Desarguesian P L) (o : P) (ho : o ∈ ℓ → 2 < ProjectivePlane.order P L) :
    Pencil (Par (P := P) ℓ) (fun x => x.1 ≠ o) (fun x y => Col L o x.1 y.1) where
  refl x _ := col_self _ _
  symm := col_symm
  trans := by
    rintro x y z hy ⟨l, h1, h2, h3⟩ h4
    exact ⟨l, h1, h2, mem_of_col (Ne.symm hy) h4 h1 h3⟩
  line := by
    rintro x y z a hx hy hz hxy ⟨m, h1, h2, h3⟩ ⟨k, h4, h5, h6⟩
    have := ln_eq (fun e => hxy (Subtype.ext e)) h2 h3 h5 h6
    subst this
    exact ⟨fun h => ⟨m, h4, h2, mem_of_col (Ne.symm hx) h h1 h2⟩, fun h => ⟨m, h1, h2, mem_of_col (on_ne_off a x) h h4 h2⟩⟩
  ex := by
    rintro x x' z hx hx' hz hF hn
    have h := aff (P := P) (ℓ := ℓ)
    obtain ⟨a, ha⟩ := h.line x z
    obtain ⟨l, h1, h2⟩ := exists_line (L := L) o z.1
    obtain ⟨k, h3, h4⟩ := exists_line (L := L) a.1 x'.1
    obtain ⟨w, h5, h6⟩ := exists_point (P := P) l k
    have hw : w ∉ ℓ := by
      intro hw
      have e1 : w = a.1 := pt_eq (l := k) (k := ℓ) (fun e => x'.2 (e ▸ h4)) h6 hw h3 a.2
      subst e1
      exact hn ⟨l, h1, mem_of_col (on_ne_off a z) (h.symm ha) h5 h2, h2⟩
    have hwo : w ≠ o := by
      rintro rfl
      have e1 := mem_of_col (Ne.symm hx') (col_symm hF) h6 h4
      exact hn ⟨k, h6, e1, mem_of_col (on_ne_off a x) ha h3 e1⟩
    refine ⟨⟨w, hw⟩, hwo, hF, ⟨l, h1, h2, h5⟩, fun b hb => ?_⟩
    have hab : b = a := by_contra fun hab => hn (by rw [h.uniq hab hb ha]; exact col_self _ _)
    subst hab
    exact ⟨k, h3, h4, h6⟩
  des := by
    rintro x x' y y' z z' hx hx' hy hy' hz hz' hxy hxz hyz ⟨f1, f2, f3⟩ ⟨-, f4, f5⟩
    have h := aff (P := P) (ℓ := ℓ)
    obtain ⟨a, ha⟩ := h.line x y
    obtain ⟨b, hb⟩ := h.line x z
    exact ⟨f2, f4, fun d hd => core hD hx hx' hy hy' hz hz' f1 f2 f4 hxy hxz hyz ha (f3 _ ha) hb (f5 _ hb) hd⟩
  third := by
    intro x y hx hy
    obtain ⟨mx, h1, h2⟩ := exists_line (L := L) o x.1
    obtain ⟨my, h3, h4⟩ := exists_line (L := L) o y.1
    have h5 : ∃ m : L, o ∈ m ∧ m ≠ mx ∧ m ≠ my ∧ m ≠ ℓ := by
      by_cases hoℓ : o ∈ ℓ
      · obtain ⟨m, h5, h6⟩ := new_line o {mx, my, ℓ} (Finset.card_le_three.trans_lt (by have := ho hoℓ; omega))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h6
        exact ⟨m, h5, h6⟩
      · obtain ⟨m, h5, h6⟩ := new_line o {mx, my} (Finset.card_le_two.trans_lt (by
          have := ProjectivePlane.one_lt_order P L; omega))
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h6
        exact ⟨m, h5, h6.1, h6.2, fun e => hoℓ (e ▸ h5)⟩
    obtain ⟨m, h6, h7, h8, h9⟩ := h5
    obtain ⟨c, h10, h11⟩ := exists_point (P := P) m ℓ
    obtain ⟨z, h12, h13, h14⟩ := third_point m o c
    refine ⟨⟨z, fun hz => h14 (pt_eq h9 h12 hz h10 h11)⟩, h13, fun e => h7 ?_, fun e => h8 ?_⟩
    · exact ln_eq (Ne.symm h13) h6 h12 h1 (mem_of_col (Ne.symm hx) e h1 h2)
    · exact ln_eq (Ne.symm h13) h6 h12 h3 (mem_of_col (Ne.symm hy) e h3 h4)

theorem of_three {l : L} (hn : ProjectivePlane.order P L = 2) {a b c : P} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {d : P} (hd : d ∈ l) : d = a ∨ d = b ∨ d = c := by
  have h1 := card_on (P := P) l
  rw [hn] at h1
  have h2 : ({a, b, c} : Finset P) = Finset.univ.filter fun p => p ∈ l := by
    refine Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> simpa
    · rw [h1, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
  have h3 : d ∈ ({a, b, c} : Finset P) := by rw [h2]; simpa
  simpa using h3

/-- All translations and stretchings exist. -/
theorem full (hD : Desarguesian P L) : Full (Par (P := P) ℓ) where
  toAff := aff
  move := by
    intro c x y hxy
    have h := aff (P := P) (ℓ := ℓ)
    by_cases hn : 2 < ProjectivePlane.order P L
    · have hS : ∀ z : Off P ℓ, z.1 ≠ c.1 := fun z => (on_ne_off c z).symm
      obtain ⟨f, h1, h2, h3⟩ := (pencil hD c.1 fun _ => hn).exists_map h (hS x) (hS y) hxy
      exact ⟨f, fun a z w => h3 a z w (hS z) (hS w), fun z => (h1 z (hS z)).2, h2⟩
    · have hn : ProjectivePlane.order P L = 2 := by have := ProjectivePlane.one_lt_order P L; omega
      refine move_two h (fun x => ?_) (fun a b ha hb hab d => ?_) hxy
      · obtain ⟨y, hy, hE⟩ := h.other c x
        refine ⟨y, hy, hE, fun z hz => ?_⟩
        obtain ⟨l, h1, h2, h3⟩ := hE
        rcases of_three hn h1 h2 h3 (on_ne_off c x) (on_ne_off c y) (fun e => hy (Subtype.ext e.symm))
          (mem_of_col (on_ne_off c x) hz h1 h2) with e | e | e
        exacts [absurd e.symm (on_ne_off c z), Or.inl (Subtype.ext e), Or.inr (Subtype.ext e)]
      · rcases of_three hn a.2 b.2 c.2 (fun e => hab (Subtype.ext e)) (fun e => ha (Subtype.ext e))
          (fun e => hb (Subtype.ext e)) d.2 with e | e | e
        exacts [Or.inl (Subtype.ext e), Or.inr (Or.inl (Subtype.ext e)), Or.inr (Or.inr (Subtype.ext e))]
  stretch := by
    intro c o x y hx hy hxo hyo
    have h := aff (P := P) (ℓ := ℓ)
    have hS : ∀ {z : Off P ℓ}, z ≠ o → z.1 ≠ o.1 := fun hz e => hz (Subtype.ext e)
    have hF : Col L o.1 x.1 y.1 := by
      obtain ⟨l, h1, h2, h3⟩ := hx
      exact ⟨l, h2, h3, mem_of_col (on_ne_off c o) hy h1 h2⟩
    obtain ⟨f, h1, h2, h3⟩ := (pencil hD o.1 fun ho => absurd ho o.2).exists_map h (hS hxo) (hS hyo) hF
    have h4 : ∀ a z, z ≠ o → Par ℓ a o z → Par ℓ a o (f z) := by
      rintro a z hz ⟨l, l1, l2, l3⟩
      exact ⟨l, l1, l2, mem_of_col (hS hz).symm (h1 z (hS hz)).2 l2 l3⟩
    refine ⟨fun z => if z = o then o else f z, fun a z w hE => ?_, ite_eq_left rfl, (ite_eq_right hxo).trans h2⟩
    dsimp only
    split_ifs with hz hw hw
    · exact h.refl _ _
    · subst hz; exact h4 a w hw hE
    · subst hw; exact h.symm (h4 a z hz (h.symm hE))
    · exact h3 a z w (hS hz) (hS hw) hE

theorem card_off : Fintype.card (Off P ℓ) = ProjectivePlane.order P L ^ 2 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype, card_on, ProjectivePlane.card_points P L]; omega
end

/-! ### The plane over a field -/

section
variable {K : Type u} [Field K] [Finite K]

theorem order_field [Fintype (ℙ K (Fin 3 → K))] [DecidableEq K] :
    ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) = Nat.card K := by
  have h1 := ProjectivePlane.card_points (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))
  rw [← Nat.card_eq_fintype_card, Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)] at h1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h1
  nlinarith [sq_nonneg ((ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)) : ℤ) - Nat.card K)]

/-- Coordinates in a given field of the right size. -/
theorem exists_coordinates' {A C : Type u} [Finite A] {E : C → A → A → Prop} (h : Full E) (hK : Nat.card A = Nat.card K ^ 2) :
    ∃ pt : K × K → A, Bijective pt ∧
      ∀ c, ∃ v : K × K, v ≠ 0 ∧ ∀ x y, E c (pt x) (pt y) ↔ ∃ s : K, y - x = s • v := by
  have hA : Nonempty A := by
    by_contra hA
    have := not_nonempty_iff.1 hA
    rw [Nat.card_of_isEmpty] at hK
    exact (pow_pos (Nat.card_pos (α := K)) 2).ne hK
  obtain ⟨F, i1, i2, pt, hb, hc⟩ := exists_coordinates h hA.some
  have e1 : Nat.card F = Nat.card K := by
    have := Nat.card_congr (Equiv.ofBijective pt hb)
    rw [Nat.card_prod, hK, ← sq] at this
    exact Nat.pow_left_injective two_ne_zero this
  have := Fintype.ofFinite F
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at e1
  let e : K ≃+* F := FiniteField.ringEquivOfCardEq e1.symm
  refine ⟨fun x => pt (e x.1, e x.2), hb.comp (Equiv.prodCongr e.toEquiv e.toEquiv).bijective, fun c => ?_⟩
  obtain ⟨v, hv, h1⟩ := hc c
  refine ⟨(e.symm v.1, e.symm v.2), fun h0 => hv ?_, fun x y => ?_⟩
  · rw [Prod.ext_iff] at h0
    exact Prod.ext (by simpa using h0.1) (by simpa using h0.2)
  · rw [h1]
    constructor
    · rintro ⟨s, hs⟩
      rw [Prod.ext_iff] at hs
      refine ⟨e.symm s, Prod.ext (e.injective ?_) (e.injective ?_)⟩
      · simpa using hs.1
      · simpa using hs.2
    · rintro ⟨s, hs⟩
      rw [Prod.ext_iff] at hs
      refine ⟨e s, Prod.ext ?_ ?_⟩
      · simpa using congrArg e hs.1
      · simpa using congrArg e hs.2

variable {P L : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

/-- **A finite plane in which Desargues' theorem holds is the plane over a finite field.** Here `K` is any field whose
size is the order of the plane. -/
theorem exists_iso [DecidableEq K] (hD : Desarguesian P L) (hK : Nat.card K = ProjectivePlane.order P L) :
    ∃ (e : P ≃ ℙ K (Fin 3 → K)) (f : L ≃ ℙ K (Fin 3 → K)), ∀ p l, p ∈ l ↔ e p ∈ f l := by
  have : Fintype (ℙ K (Fin 3 → K)) := Fintype.ofFinite _
  obtain ⟨-, -, -, ℓ, -⟩ := @ProjectivePlane.exists_config P L _ _
  obtain ⟨pt, ⟨pinj, psurj⟩, hc⟩ := exists_coordinates' (K := K) (full (ℓ := ℓ) hD) (by
    rw [Nat.card_eq_fintype_card, card_off, hK])
  choose v hv0 hv using hc
  choose co hco using psurj
  let vec : P → Fin 3 → K := fun p => if h : p ∈ ℓ then ![(v ⟨p, h⟩).1, (v ⟨p, h⟩).2, 0] else ![(co ⟨p, h⟩).1, (co ⟨p, h⟩).2, 1]
  have vec_on : ∀ c : On P ℓ, vec c.1 = ![(v c).1, (v c).2, 0] := fun c => dite_eq_left c.2
  have vec_off : ∀ p : Off P ℓ, vec p.1 = ![(co p).1, (co p).2, 1] := fun p => dite_eq_right p.2
  have hvec : ∀ p, vec p ≠ 0 := by
    intro p
    by_cases hp : p ∈ ℓ
    · rw [vec_on ⟨p, hp⟩]; intro h
      exact hv0 _ (Prod.ext (congrFun h 0) (congrFun h 1))
    · rw [vec_off ⟨p, hp⟩]; intro h
      exact one_ne_zero (congrFun h 2)
  let g : P → ℙ K (Fin 3 → K) := fun p => Projectivization.mk K (vec p) (hvec p)
  have dirc : ∀ (c d : On P ℓ) (s : K), v c = s • v d → c = d := by
    intro c d s hs
    have hs0 : s ≠ 0 := by rintro rfl; exact hv0 c (by rw [hs, zero_smul])
    by_contra hcd
    have h1 := (hv c 0 (v c)).2 ⟨1, by simp⟩
    have h2 := (hv d 0 (v c)).2 ⟨s, by rw [hs, sub_zero]⟩
    exact hv0 c (pinj (aff.uniq hcd h1 h2)).symm
  have ginj : Injective g := by
    intro p q hpq
    obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff' K _ _ (hvec p) (hvec q)).1 hpq
    by_cases hp : p ∈ ℓ <;> by_cases hq : q ∈ ℓ
    · rw [vec_on ⟨p, hp⟩, vec_on ⟨q, hq⟩] at hs
      exact congrArg Subtype.val (dirc ⟨p, hp⟩ ⟨q, hq⟩ s (Prod.ext (congrFun hs 0).symm (congrFun hs 1).symm))
    · rw [vec_on ⟨p, hp⟩, vec_off ⟨q, hq⟩] at hs
      have h2 : s * 1 = 0 := congrFun hs 2
      rw [mul_one] at h2
      subst h2
      exact absurd (by rw [vec_on ⟨p, hp⟩, ← hs, zero_smul]) (hvec p)
    · rw [vec_off ⟨p, hp⟩, vec_on ⟨q, hq⟩] at hs
      have h2 : s * 0 = 1 := congrFun hs 2
      rw [mul_zero] at h2
      exact absurd h2 zero_ne_one
    · rw [vec_off ⟨p, hp⟩, vec_off ⟨q, hq⟩] at hs
      have h2 : s * 1 = 1 := congrFun hs 2
      rw [mul_one] at h2
      subst h2
      rw [one_smul] at hs
      have h3 : co ⟨p, hp⟩ = co ⟨q, hq⟩ := Prod.ext (congrFun hs 0).symm (congrFun hs 1).symm
      have h4 := congrArg pt h3
      rw [hco, hco] at h4
      exact congrArg Subtype.val h4
  have hcard : Fintype.card P = Fintype.card (ℙ K (Fin 3 → K)) := by
    rw [ProjectivePlane.card_points P L, ProjectivePlane.card_points (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)), order_field, hK]
  have gbij : Bijective g := (Fintype.bijective_iff_injective_and_card g).2 ⟨ginj, hcard⟩
  have mem_g : ∀ p (w : Fin 3 → K) (hw : w ≠ 0), g p ∈ Projectivization.mk K w hw ↔ vec p ⬝ᵥ w = 0 := fun p w hw =>
    Projectivization.orthogonal_mk (hvec p) hw
  have hline : ∀ m : L, ∃ m' : ℙ K (Fin 3 → K), ∀ p ∈ m, g p ∈ m' := by
    intro m
    by_cases hm : m = ℓ
    · subst hm
      refine ⟨Projectivization.mk K ![0, 0, 1] (fun h => one_ne_zero (congrFun h 2)), fun p hp => (mem_g _ _ _).2 ?_⟩
      rw [vec_on ⟨p, hp⟩]; simp [dotProduct, Fin.sum_univ_three]
    · obtain ⟨c, h1, h2⟩ := exists_point (P := P) m ℓ
      obtain ⟨p, h3, h4, -⟩ := third_point m c c
      have hoff : ∀ q ∈ m, q ≠ c → q ∉ ℓ := fun q hq hqc h => hqc (pt_eq hm hq h h1 h2)
      obtain ⟨m', h5, h6⟩ := exists_line (L := ℙ K (Fin 3 → K)) (g c) (g p)
      refine ⟨m', fun q hq => ?_⟩
      by_cases hqc : q = c
      · rwa [hqc]
      have hE : Par ℓ ⟨c, h2⟩ ⟨p, hoff p h3 h4⟩ ⟨q, hoff q hq hqc⟩ := ⟨m, h1, h3, hq⟩
      rw [← hco ⟨p, _⟩, ← hco ⟨q, _⟩, hv] at hE
      obtain ⟨s, hs⟩ := hE
      have h7 : vec q = vec p + s • vec c := by
        rw [vec_off ⟨q, hoff q hq hqc⟩, vec_off ⟨p, hoff p h3 h4⟩, vec_on ⟨c, h2⟩]
        rw [sub_eq_iff_eq_add'] at hs
        funext i
        fin_cases i
        · exact congrArg Prod.fst hs
        · exact congrArg Prod.snd hs
        · change (1 : K) = 1 + s * 0; ring
      rw [← m'.mk_rep] at h5 h6 ⊢
      rw [mem_g] at h5 h6 ⊢
      rw [h7, add_dotProduct, smul_dotProduct, h5, h6]; simp
  choose f hf using hline
  have hiff : ∀ p l, p ∈ l ↔ g p ∈ f l := by
    intro p l
    refine ⟨hf l p, fun hp => by_contra fun hpl => ?_⟩
    obtain ⟨z, hz⟩ : ∃ z : ℙ K (Fin 3 → K), z ∉ f l := Nondegenerate.exists_point (f l)
    obtain ⟨r, rfl⟩ := gbij.2 z
    obtain ⟨k, h1, h2⟩ := exists_line (L := L) p r
    obtain ⟨t, h3, h4⟩ := exists_point (P := P) k l
    have hpt : g p ≠ g t := fun h => hpl (ginj h ▸ h4)
    exact hz (ln_eq hpt hp (hf l t h4) (hf k p h1) (hf k t h3) ▸ hf k r h2)
  have finj : Injective f := by
    intro l k hlk
    obtain ⟨a, h1, -⟩ := exists_point (P := P) l l
    obtain ⟨b, h2, h3, -⟩ := third_point l a a
    exact ln_eq h3 h2 h1 ((hiff _ _).2 (hlk ▸ hf l b h2)) ((hiff _ _).2 (hlk ▸ hf l a h1))
  have fbij : Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨finj, (ProjectivePlane.card_points_eq_card_lines P L).symm.trans hcard⟩
  exact ⟨Equiv.ofBijective g gbij, Equiv.ofBijective f fbij, hiff⟩

/-- **Seven planar graphs recognise the plane over a finite field.** A finite graph with the same seven counts as the
incidence graph of this plane is isomorphic to it. Nothing is assumed. -/
theorem seven_counts [DecidableEq K] [Fintype (ℙ K (Fin 3 → K))] {V : Type u} [Fintype V] {X : SimpleGraph V}
    (h : SameCounts X (inc (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)))) :
    Nonempty (X ≃g inc (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))) := by
  obtain ⟨P', L', i1, i2, i3, i4, ⟨i⟩, ho, hD⟩ := recognise_field h
  obtain ⟨e, f, hef⟩ := exists_iso (K := K) hD (by rw [ho, order_field])
  exact ⟨i.symm.trans ⟨Equiv.sumCongr e f, by
    rintro (p | l) (q | k)
    exacts [Iff.rfl, (hef p k).symm, (hef q l).symm, Iff.rfl]⟩⟩

/-- Every finite plane in which Desargues' theorem holds is the plane over some finite field. -/
theorem exists_field (hD : Desarguesian P L) : ∃ (F : Type u) (_ : Field F) (_ : Finite F),
    ∃ (e : P ≃ ℙ F (Fin 3 → F)) (f : L ≃ ℙ F (Fin 3 → F)), ∀ p l, p ∈ l ↔ e p ∈ f l := by
  obtain ⟨p, -, -, ℓ, -, -, hp, -⟩ := @ProjectivePlane.exists_config P L _ _
  have hp' : Nonempty (Off P ℓ) := by
    obtain ⟨q, hq⟩ := Nondegenerate.exists_point (P := P) ℓ
    exact ⟨⟨q, hq⟩⟩
  obtain ⟨F, i1, i2, pt, hb, -⟩ := exists_coordinates (full (ℓ := ℓ) hD) hp'.some
  have e1 : Nat.card F = ProjectivePlane.order P L := by
    have := Nat.card_congr (Equiv.ofBijective pt hb)
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Off P ℓ), card_off, ← sq] at this
    exact Nat.pow_left_injective two_ne_zero this
  exact ⟨F, i1, i2, exists_iso hD e1⟩
end

end Planes
