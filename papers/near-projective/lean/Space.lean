import Mathlib

/-!
# Linear spaces with lines of `q + 1` points, and the addition that Veblen tests give
-/

open Finset

namespace NearProjective

/-- Points and lines: each line has `q + 1` points, and two points lie in exactly one line. -/
structure LS (X : Type*) [DecidableEq X] (q : ℕ) where
  lines : Finset (Finset X)
  card_line : ∀ l ∈ lines, #l = q + 1
  unique : ∀ x y, x ≠ y → ∃! l, l ∈ lines ∧ x ∈ l ∧ y ∈ l

namespace LS

variable {X : Type*} [DecidableEq X] {q : ℕ} (S : LS X q)

/-- the line through two points; for equal points, the point alone -/
noncomputable def ln (x y : X) : Finset X :=
  if h : x = y then {x} else (S.unique x y h).exists.choose

lemma ln_spec {x y : X} (h : x ≠ y) : S.ln x y ∈ S.lines ∧ x ∈ S.ln x y ∧ y ∈ S.ln x y := by
  rw [ln, dif_neg h]; exact (S.unique x y h).exists.choose_spec

lemma left (x y : X) : x ∈ S.ln x y := by
  by_cases h : x = y
  · simp [ln, h]
  · exact (S.ln_spec h).2.1

lemma right (x y : X) : y ∈ S.ln x y := by
  by_cases h : x = y
  · simp [ln, h]
  · exact (S.ln_spec h).2.2

lemma card_ln_le (x y : X) : #(S.ln x y) ≤ q + 1 := by
  by_cases h : x = y
  · simp [ln, h]
  · exact (S.card_line _ (S.ln_spec h).1).le

lemma card_ln {x y : X} (h : x ≠ y) : #(S.ln x y) = q + 1 := S.card_line _ (S.ln_spec h).1

lemma ln_eq {x y u w : X} (h : u ≠ w) (hu : u ∈ S.ln x y) (hw : w ∈ S.ln x y) :
    S.ln x y = S.ln u w := by
  by_cases hxy : x = y
  · simp only [ln, hxy, dif_pos, mem_singleton] at hu hw
    exact absurd (hu.trans hw.symm) h
  · exact (S.unique u w h).unique ⟨(S.ln_spec hxy).1, hu, hw⟩ (S.ln_spec h)

lemma two {x y z t u w : X} (h : u ≠ w) (h1 : u ∈ S.ln x y) (h2 : w ∈ S.ln x y)
    (h3 : u ∈ S.ln z t) (h4 : w ∈ S.ln z t) : S.ln x y = S.ln z t :=
  (S.ln_eq h h1 h2).trans (S.ln_eq h h3 h4).symm

lemma c3 {x y u w v : X} (h : u ≠ w) (h1 : u ∈ S.ln x y) (h2 : w ∈ S.ln x y)
    (h3 : v ∈ S.ln x y) : v ∈ S.ln u w := S.ln_eq h h1 h2 ▸ h3

lemma comm (x y : X) : S.ln x y = S.ln y x := by
  by_cases h : x = y
  · rw [h]
  · exact S.ln_eq (Ne.symm h) (S.right x y) (S.left x y)

/-- exchange -/
lemma sw {x y z : X} (h : y ∈ S.ln x z) (hne : y ≠ x) : z ∈ S.ln x y :=
  S.c3 hne.symm (S.left x z) h (S.right x z)

/-- exchange, other form -/
lemma sw' {x y z : X} (h : y ∈ S.ln x z) (hne : y ≠ z) : x ∈ S.ln z y :=
  S.c3 hne.symm (S.right x z) h (S.left x z)

/-- The Veblen test at `p` with `a, b` on one line and `c, d` on another **fails**: the lines
`ac` and `bd` do not meet. -/
def Tst (p a b c d : X) : Prop :=
  p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ d ∧ b ∈ S.ln p a ∧ d ∈ S.ln p c ∧ c ∉ S.ln p a ∧
    ¬ ∃ x, x ∈ S.ln a c ∧ x ∈ S.ln b d

variable {S}

lemma meets {p a b c d : X} (h : ¬ S.Tst p a b c d) (h1 : p ≠ a) (h2 : p ≠ b) (h3 : p ≠ c)
    (h4 : p ≠ d) (h5 : b ∈ S.ln p a) (h6 : d ∈ S.ln p c) (h7 : c ∉ S.ln p a) :
    ∃ x, x ∈ S.ln a c ∧ x ∈ S.ln b d := by
  by_contra hc; exact h ⟨h1, h2, h3, h4, h5, h6, h7, hc⟩

variable (S)

/-- the elements over the points: `a.2` is a third point of the line of `o` and `a.1` -/
def El (o : X) (a : X × X) : Prop := a.1 ≠ o ∧ a.2 ≠ o ∧ a.1 ≠ a.2 ∧ a.2 ∈ S.ln o a.1

/-- `a + b = c` -/
def Rg (o : X) (a b c : X × X) : Prop :=
  b.1 ∉ S.ln o a.1 ∧ c.2 ∈ S.ln a.1 b.2 ∧ c.2 ∈ S.ln b.1 a.2 ∧ c.1 ∈ S.ln o c.2 ∧
    c.1 ∈ S.ln a.1 b.1

variable {S} {o : X} {a b c : X × X}

lemma nc_symm {x y : X} (hx : x ≠ o) (h : y ∉ S.ln o x) : x ∉ S.ln o y := fun h' =>
  h (S.sw h' hx)

lemma Rg.comm (ha : S.El o a) (h : S.Rg o a b c) : S.Rg o b a c :=
  ⟨nc_symm ha.1 h.1, h.2.2.1, h.2.1, h.2.2.2.1, by rw [S.comm]; exact h.2.2.2.2⟩

/-- a line through the first point of `b` or through its second point is the line of `b` -/
lemma El.mem1 (hb : S.El o b) : b.1 ∈ S.ln o b.2 := S.sw hb.2.2.2 hb.2.1

lemma nc2 (hb : S.El o b) {x : X} (h : b.1 ∉ S.ln o x) : b.2 ∉ S.ln o x := fun h' =>
  h (S.ln_eq hb.2.1.symm (S.left o x) h' ▸ hb.mem1)

lemma nc2' (ha : S.El o a) {y : X} (h : y ∉ S.ln o a.1) : y ∉ S.ln o a.2 := by
  rwa [← S.ln_eq ha.2.1.symm (S.left o a.1) ha.2.2.2]

/-- points of a noncollinear triple -/
lemma nc_o {x y : X} (hx : x ≠ o) (h : y ∉ S.ln o x) : o ∉ S.ln x y := fun h' =>
  h (by rw [S.comm]; exact S.sw h' hx.symm)

lemma Rg.ne (ha : S.El o a) (hb : S.El o b) (hc : S.El o c) (h : S.Rg o a b c) :
    c.1 ≠ a.1 ∧ c.2 ≠ a.1 ∧ c.2 ≠ a.2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e2 : c.2 ≠ a.1 := fun e => by
    rw [e] at h3
    have := S.sw' (x := b.1) (y := a.1) (z := a.2) h3 ha.2.2.1
    exact h1 (S.ln_eq ha.2.2.1.symm ha.2.2.2 (S.right _ _) ▸ this)
  refine ⟨fun e => ?_, e2, fun e => ?_⟩
  · -- c lies over the line of a
    have h6 : c.2 ∈ S.ln o a.1 := e ▸ hc.2.2.2
    have h7 : S.ln o a.1 = S.ln a.1 b.2 := S.two e2 h6 (S.right _ _) h2 (S.left _ _)
    exact nc2 hb h1 (h7 ▸ S.right _ _)
  · rw [e] at h2
    exact nc2 hb h1 (S.ln_eq ha.2.2.1 (S.right _ _) ha.2.2.2 ▸ S.sw h2 ha.2.2.1.symm)

lemma Rg.func (ha : S.El o a) (hb : S.El o b) {c' : X × X} (h : S.Rg o a b c)
    (h' : S.Rg o a b c') : c = c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨-, k2, k3, k4, k5⟩ := h'
  have e2 : c.2 = c'.2 := by
    by_contra hne
    have := S.two hne h2 k2 h3 k3
    have h6 : b.1 ∈ S.ln a.1 a.2 := S.c3 ha.2.2.1 (this ▸ S.left _ _) (S.right _ _) (S.left _ _)
    exact h1 (S.ln_eq ha.2.2.1 (S.right _ _) ha.2.2.2 ▸ h6)
  refine Prod.ext ?_ e2
  by_contra hne
  rw [← e2] at k4
  have := S.two hne h4 k4 h5 k5
  exact nc_o ha.1 h1 (this ▸ S.left _ _)

lemma Rg.canc (ha : S.El o a) (hb : S.El o b) (hc : S.El o c) {b' : X × X} (hb' : S.El o b')
    (h : S.Rg o a b c) (h' : S.Rg o a b' c) : b = b' := by
  obtain ⟨n1, n2, n3⟩ := h.ne ha hb hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨k1, k2, k3, k4, k5⟩ := h'
  have e1 : b.1 = b'.1 := by
    by_contra hne
    have := S.two hne (S.sw h5 n1) (S.sw k5 n1) (S.sw' h3 n3) (S.sw' k3 n3)
    have h6 : b.1 ∈ S.ln a.1 a.2 :=
      S.c3 ha.2.2.1 (S.left _ _) (this ▸ S.left _ _) (S.sw h5 n1)
    exact h1 (S.ln_eq ha.2.2.1 (S.right _ _) ha.2.2.2 ▸ h6)
  refine Prod.ext e1 ?_
  by_contra hne
  have h6 := hb'.2.2.2
  rw [← e1] at h6
  have := S.two hne hb.2.2.2 h6 (S.sw h2 n2) (S.sw k2 n2)
  exact nc_symm ha.1 h1 (this ▸ S.left _ _)

lemma sum_ex (ha : S.El o a) (hb : S.El o b) (h : b.1 ∉ S.ln o a.1)
    (t1 : ¬ S.Tst o a.1 a.2 b.2 b.1)
    (t2 : ∀ t, t ∈ S.ln a.1 b.2 → t ∈ S.ln b.1 a.2 → ¬ S.Tst b.2 t a.1 o b.1) :
    ∃ c, S.El o c ∧ S.Rg o a b c := by
  have k2 := nc2 hb h
  obtain ⟨t, ht1, ht2⟩ := meets t1 ha.1.symm ha.2.1.symm hb.2.1.symm hb.1.symm ha.2.2.2 hb.mem1 k2
  rw [S.comm a.2] at ht2
  have hab : a.1 ≠ b.2 := fun e => k2 (e ▸ S.right _ _)
  have tb : t ≠ b.2 := by
    rintro rfl
    have h3 := S.sw ht2 hb.2.2.1.symm
    have h4 : a.2 ∈ S.ln o b.1 := by
      rwa [S.ln_eq hb.2.2.1 (S.right o b.1) hb.2.2.2]
    exact nc_symm ha.1 h (S.ln_eq ha.2.1.symm (S.left _ _) h4 ▸ ha.mem1)
  have l1 : S.ln b.2 t = S.ln a.1 b.2 := (S.ln_eq tb.symm (S.right _ _) ht1).symm
  have no : o ∉ S.ln a.1 b.2 := nc_o ha.1 k2
  obtain ⟨s, hs1, hs2⟩ := meets (t2 t ht1 ht2) tb.symm hab.symm hb.2.1 hb.2.2.1.symm
    (l1 ▸ S.left _ _) (by rw [S.comm]; exact hb.mem1) (l1 ▸ no)
  have tz : t ≠ o := by rintro rfl; exact no ht1
  have so : s ≠ o := by rintro rfl; exact nc_o ha.1 h hs2
  have st : s ≠ t := by
    rintro rfl
    have hne : s ≠ a.1 := by
      rintro e
      rw [e] at ht2
      have := S.sw' ht2 ha.2.2.1
      exact h (S.ln_eq ha.2.2.1.symm ha.2.2.2 (S.right _ _) ▸ this)
    have := S.two hne hs2 (S.left _ _) ht1 (S.left _ _)
    have h5 : o ∈ S.ln b.1 b.2 := by
      rw [← S.ln_eq hb.2.2.1 (S.right o b.1) hb.2.2.2]; exact S.left _ _
    have h6 : S.ln a.1 b.1 = S.ln b.1 b.2 := S.ln_eq hb.2.2.1 (S.right _ _) (this ▸ S.right _ _)
    exact nc_o ha.1 h (h6 ▸ h5)
  rw [S.comm t o] at hs1
  exact ⟨(s, t), ⟨so, tz, st, S.sw hs1 so⟩, h, ht1, ht2, hs1, hs2⟩

/-- every element over the line of `x` and `y` is a sum -/
lemma sum_surj {x y : X} (hx : x ≠ o) (h : y ∉ S.ln o x) (hc : S.El o c) (h1 : c.1 ∈ S.ln x y)
    (cx : c.1 ≠ x) (cy : c.1 ≠ y) (t1 : ¬ S.Tst c.1 c.2 o y x) (t2 : ¬ S.Tst c.1 c.2 o x y) :
    ∃ a b, a.1 = x ∧ b.1 = y ∧ S.El o a ∧ S.El o b ∧ S.Rg o a b c := by
  have hy : y ≠ o := by rintro rfl; exact h (S.left _ _)
  have oc : o ∈ S.ln c.1 c.2 := S.c3 hc.2.2.1 (S.right o c.1) hc.2.2.2 (S.left _ _)
  have no := nc_o hx h
  have n1 : x ∉ S.ln c.1 c.2 := fun h' => no (S.two cx h1 (S.left _ _) (S.left _ _) h' ▸ oc)
  have n2 : y ∉ S.ln c.1 c.2 := fun h' => no (S.two cy h1 (S.right _ _) (S.left _ _) h' ▸ oc)
  have x2 : x ≠ c.2 := fun e => n1 (e ▸ S.right _ _)
  have y2 : y ≠ c.2 := fun e => n2 (e ▸ S.right _ _)
  have n3 : c.2 ∉ S.ln x y := fun h' => no (S.ln_eq hc.2.2.1 h1 h' ▸ oc)
  have lo : S.ln c.2 o = S.ln c.1 c.2 := (S.ln_eq hc.2.1 (S.right _ _) oc).symm
  obtain ⟨A, hA1, hA2⟩ := meets t1 hc.2.2.1 hc.1 cy cx oc (by rw [S.comm]; exact S.sw' h1 cy) n2
  obtain ⟨B, hB1, hB2⟩ := meets t2 hc.2.2.1 hc.1 cx cy oc (S.sw h1 cx |> fun h' => by
    rwa [S.comm]) n1
  have Ao : A ≠ o := by rintro rfl; exact n2 (lo ▸ S.sw hA1 hc.2.1.symm)
  have Bo : B ≠ o := by rintro rfl; exact n1 (lo ▸ S.sw hB1 hc.2.1.symm)
  have Ax : x ≠ A := by
    rintro rfl
    have hxy : x ≠ y := by rintro rfl; exact h (S.right _ _)
    exact n3 (by rw [S.comm]; exact S.sw' hA1 hxy)
  have By : y ≠ B := by
    rintro rfl
    have hxy : y ≠ x := by rintro rfl; exact h (S.right _ _)
    exact n3 (S.sw' hB1 hxy)
  have Ay : A ≠ y := by rintro rfl; exact h hA2
  have Bx : B ≠ x := by rintro rfl; exact nc_symm hx h hB2
  refine ⟨(x, A), (y, B), rfl, rfl, ⟨hx, Ao, Ax, hA2⟩, ⟨hy, Bo, By, hB2⟩, h, ?_, ?_, ?_, h1⟩
  · exact S.sw' hB1 Bx
  · exact S.sw' hA1 Ay
  · exact hc.mem1

end LS
end NearProjective
