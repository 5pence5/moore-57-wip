import Mathlib

/-!
# Coordinates for an affine plane with enough symmetry

An affine plane is a set `A` of points with a relation `E c x y` for every direction `c`, which says that `x` and `y`
are on a line of direction `c`. If all translations and all stretchings exist and `A` is finite, the plane has
coordinates in a finite field. The field consists of the maps from the group of translations to itself that keep
directions. Following Artin, no formula for addition or multiplication is needed.
-/

open Function
open scoped Classical

namespace Planes
universe u v

/-- An affine plane. -/
structure Aff {A C : Type*} (E : C → A → A → Prop) : Prop where
  refl : ∀ c x, E c x x
  symm : ∀ {c x y}, E c x y → E c y x
  trans : ∀ {c x y z}, E c x y → E c y z → E c x z
  line : ∀ x y, ∃ c, E c x y
  uniq : ∀ {c d x y}, c ≠ d → E c x y → E d x y → x = y
  meet : ∀ {c d}, c ≠ d → ∀ x y, ∃ z, E c x z ∧ E d y z
  other : ∀ c x, ∃ y, y ≠ x ∧ E c x y
  dirs : Nonempty C
  three : ∀ c d : C, ∃ e, e ≠ c ∧ e ≠ d

variable {A : Type u} {C : Type v} {E : C → A → A → Prop}

/-- A map that keeps directions. -/
def Dil (E : C → A → A → Prop) (f : A → A) : Prop := ∀ a x y, E a x y → E a (f x) (f y)

/-- A map that moves every point in direction `c`. -/
def Dir (E : C → A → A → Prop) (c : C) (f : A → A) : Prop := ∀ x, E c x (f x)

section
variable (h : Aff E)
include h

theorem Aff.off (c : C) (x : A) : ∃ y, ¬ E c x y := by
  obtain ⟨d, hd, -⟩ := h.three c c
  obtain ⟨y, hy, hxy⟩ := h.other d x
  exact ⟨y, fun h1 => hy (h.uniq hd hxy h1).symm⟩

theorem Dil.injective {f : A → A} (hf : Dil E f) {x y : A} (hxy : f x ≠ f y) : Injective f := by
  intro u v huv
  by_contra hne
  obtain ⟨c, hc⟩ := h.line u v
  have off : ∀ z, ¬ E c u z → f z = f u := by
    intro z hz
    obtain ⟨a, ha⟩ := h.line u z
    obtain ⟨b, hb⟩ := h.line v z
    have hab : a ≠ b := by
      rintro rfl
      have : a = c := by_contra fun hac => hne (h.uniq hac (h.trans ha (h.symm hb)) hc)
      exact hz (this ▸ ha)
    have h1 := hf _ _ _ ha
    have h2 := hf _ _ _ hb
    rw [← huv] at h2
    exact (h.uniq hab h1 h2).symm
  obtain ⟨w, hw⟩ := h.off c u
  have all : ∀ z, f z = f u := by
    intro z
    by_cases hz : E c u z
    · by_cases hzu : z = u
      · rw [hzu]
      obtain ⟨a, ha⟩ := h.line u w
      obtain ⟨b, hb⟩ := h.line w z
      have hab : a ≠ b := by
        rintro rfl
        have : a = c := by_contra fun hac => hzu (h.uniq hac (h.trans ha hb) hz).symm
        exact hw (this ▸ ha)
      have h1 := hf _ _ _ ha
      have h2 := hf _ _ _ hb
      rw [off w hw] at h2
      obtain ⟨d, hd⟩ := h.line u z
      have hdb : d ≠ b := by
        rintro rfl
        by_cases hdc : d = c
        · subst hdc; exact hw (h.trans hd (h.symm hb))
        · exact hzu (h.uniq hdc hd hz).symm
      exact (h.uniq hdb (hf _ _ _ hd) h2).symm
    · exact off z hz
  exact hxy ((all x).trans (all y).symm)

theorem Dil.symm {σ : Equiv.Perm A} (hσ : Dil E σ) : Dil E σ.symm := by
  intro a x y hxy
  obtain ⟨b, hb⟩ := h.line (σ.symm x) (σ.symm y)
  have h1 := hσ _ _ _ hb
  rw [σ.apply_symm_apply, σ.apply_symm_apply] at h1
  by_cases hab : a = b
  · rwa [hab]
  · rw [h.uniq hab hxy h1]; exact h.refl _ _

omit h in
theorem Dil.comp {f g : A → A} (hf : Dil E f) (hg : Dil E g) : Dil E (f ∘ g) := fun a x y hxy => hf _ _ _ (hg a x y hxy)

/-- A translation with a fixed point is the identity. -/
theorem fixed {f : A → A} {c : C} (hf : Dil E f) (hc : Dir E c f) {x : A} (hx : f x = x) : ∀ y, f y = y := by
  have off : ∀ x, f x = x → ∀ y, ¬ E c x y → f y = y := by
    intro x hx y hy
    obtain ⟨d, hd⟩ := h.line x y
    have h1 := hf _ _ _ hd
    rw [hx] at h1
    exact (h.uniq (fun hdc : d = c => hy (hdc ▸ hd)) (h.trans (h.symm hd) h1) (hc y)).symm
  intro y
  by_cases hy : E c x y
  · obtain ⟨w, hw⟩ := h.off c x
    exact off w (off x hx w hw) y fun h1 => hw (h.trans hy (h.symm h1))
  · exact off x hx y hy

/-- A map that keeps directions and has no fixed point moves all points in one direction. -/
theorem centre {f : A → A} (hf : Dil E f) (hx : ∀ x, f x ≠ x) (x : A) : ∃ c, Dir E c f := by
  obtain ⟨c, hc⟩ := h.line x (f x)
  refine ⟨c, fun y => ?_⟩
  obtain ⟨d, hd⟩ := h.line y (f y)
  by_cases hcd : c = d
  · rwa [hcd]
  obtain ⟨z, h1, h2⟩ := h.meet hcd x y
  exact absurd (h.uniq hcd (h.trans (h.symm h1) (h.trans hc (hf _ _ _ h1)))
    (h.trans (h.symm h2) (h.trans hd (hf _ _ _ h2)))).symm (hx z)

end

/-- The group of translations. -/
def Tr (h : Aff E) : Subgroup (Equiv.Perm A) where
  carrier := {σ | Dil E σ ∧ ∃ c, Dir E c σ}
  one_mem' := by
    refine ⟨fun _ _ _ hxy => hxy, ?_⟩
    exact ⟨h.dirs.some, fun y => h.refl _ _⟩
  inv_mem' := by
    rintro σ ⟨h1, c, h2⟩
    refine ⟨h1.symm h, c, fun x => ?_⟩
    have := h2 (σ.symm x)
    rw [σ.apply_symm_apply] at this
    exact h.symm this
  mul_mem' := by
    rintro σ τ ⟨h1, b, h2⟩ ⟨h3, a, h4⟩
    refine ⟨h1.comp h3, ?_⟩
    by_cases hab : a = b
    · subst hab; exact ⟨a, fun x => h.trans (h4 x) (h2 _)⟩
    by_cases hf : ∃ x, σ (τ x) = x
    · obtain ⟨x, hx⟩ := hf
      have h5 : E b (τ x) x := by have := h2 (τ x); rwa [hx] at this
      have h6 := h.uniq hab (h.symm (h4 x)) h5
      have h7 := fixed h h3 h4 h6
      have h8 := fixed h h1 h2 (x := x) (by rw [h6] at hx; exact hx)
      exact ⟨a, fun y => by change E a y (σ (τ y)); rw [h7, h8]; exact h.refl _ _⟩
    · push Not at hf
      by_cases hA : Nonempty A
      · exact centre h (h1.comp h3) hf hA.some
      · exact ⟨a, fun x => (hA ⟨x⟩).elim⟩

/-- All translations and all stretchings exist. -/
structure Full (E : C → A → A → Prop) : Prop extends Aff E where
  move : ∀ {c x y}, E c x y → ∃ f, Dil E f ∧ Dir E c f ∧ f x = y
  stretch : ∀ {c o x y}, E c o x → E c o y → x ≠ o → y ≠ o → ∃ f, Dil E f ∧ f o = o ∧ f x = y

section
variable [Finite A] (h : Full E)

abbrev T := Tr h.toAff

omit [Finite A] in
theorem eq_of_apply {σ τ : T h} {x : A} (hx : σ.1 x = τ.1 x) : σ = τ := by
  obtain ⟨h1, c, h2⟩ := (τ⁻¹ * σ).2
  have h3 : (τ⁻¹ * σ).1 x = x := by
    change τ.1.symm (σ.1 x) = x; rw [hx, Equiv.symm_apply_apply]
  have h4 := fixed h.toAff h1 h2 h3
  have h5 : τ⁻¹ * σ = 1 := Subtype.ext (Equiv.ext h4)
  exact (inv_mul_eq_one.1 h5).symm

theorem eq_one {τ : T h} {a b : C} (hab : a ≠ b) (h1 : Dir E a τ.1) (h2 : Dir E b τ.1) (x : A) : τ = 1 :=
  eq_of_apply h (x := x) (h.uniq hab (h1 x) (h2 x)).symm

theorem exists_move {c : C} {x y : A} (hxy : E c x y) : ∃ τ : T h, Dir E c τ.1 ∧ τ.1 x = y := by
  obtain ⟨f, h1, h2, h3⟩ := h.move hxy
  obtain ⟨w, hw⟩ := h.toAff.off c x
  have hi := h1.injective h.toAff (x := x) (y := w) fun he => hw (h.trans (h2 x) (he ▸ h.symm (h2 w)))
  exact ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hi), h1, c, h2⟩, h2, h3⟩

omit [Finite A] in
theorem dir_of {τ : T h} {c : C} {x : A} (hx : E c x (τ.1 x)) : Dir E c τ.1 := by
  obtain ⟨h1, d, h2⟩ := τ.2
  by_cases hcd : c = d
  · subst hcd; exact h2
  · have := fixed h.toAff h1 h2 (h.uniq hcd hx (h2 x)).symm
    intro y; rw [this]; exact h.refl _ _

omit [Finite A] in
theorem dir_mul {σ τ : T h} {c : C} (h1 : Dir E c σ.1) (h2 : Dir E c τ.1) : Dir E c (σ * τ).1 :=
  fun x => h.trans (h2 x) (h1 _)

omit [Finite A] in
theorem dir_inv {σ : T h} {c : C} (h1 : Dir E c σ.1) : Dir E c (σ⁻¹).1 := fun x => by
  have := h1 (σ.1.symm x)
  rw [Equiv.apply_symm_apply] at this
  exact h.symm this

omit [Finite A] in
theorem dir_one (c : C) : Dir E c (1 : T h).1 := fun _ => h.refl _ _

theorem exists_ne_one (c : C) (x : A) : ∃ τ : T h, Dir E c τ.1 ∧ τ ≠ 1 := by
  obtain ⟨y, hy, hxy⟩ := h.other c x
  obtain ⟨τ, h1, h2⟩ := exists_move h hxy
  exact ⟨τ, h1, by rintro rfl; exact hy h2.symm⟩

omit [Finite A] in
theorem comm_of_ne {σ τ : T h} {a b : C} (hab : a ≠ b) (h1 : Dir E a σ.1) (h2 : Dir E b τ.1) : σ * τ = τ * σ := by
  refine Subtype.ext (Equiv.ext fun x => h.uniq hab ?_ ?_)
  · exact h.trans (h.symm (h1 (τ.1 x))) (τ.2.1 _ _ _ (h1 x))
  · exact h.trans (h.symm (σ.2.1 _ _ _ (h2 x))) (h2 (σ.1 x))

theorem comm (σ τ : T h) : σ * τ = τ * σ := by
  by_cases hA : Nonempty A
  swap
  · exact Subtype.ext (Equiv.ext fun x => (hA ⟨x⟩).elim)
  obtain ⟨x⟩ := hA
  obtain ⟨-, a, h1⟩ := σ.2
  obtain ⟨-, b, h2⟩ := τ.2
  by_cases hab : a = b
  swap
  · exact comm_of_ne h hab h1 h2
  subst hab
  obtain ⟨d, hd, -⟩ := h.three a a
  obtain ⟨ρ, h3, h4⟩ := exists_ne_one h d x
  obtain ⟨-, e, h5⟩ := (σ * ρ).2
  have hea : e ≠ a := by
    rintro rfl
    refine h4 (eq_one h hd h3 ?_ x)
    have := dir_mul h (dir_inv h h1) h5
    rwa [inv_mul_cancel_left] at this
  have h6 : (σ * ρ) * τ = τ * (σ * ρ) := comm_of_ne h hea h5 h2
  rw [mul_assoc, comm_of_ne h hd h3 h2, ← mul_assoc, ← mul_assoc] at h6
  exact mul_right_cancel h6

/-- The translations, written additively. -/
abbrev V := Additive (T h)

noncomputable instance : AddCommGroup (V h) := { (inferInstance : AddGroup (V h)) with add_comm := comm h }

def D (c : C) (v : V h) : Prop := Dir E c (Additive.toMul v).1

/-- The maps from the group of translations to itself that keep directions. -/
def K : Subring (AddMonoid.End (V h)) where
  carrier := {f | ∀ c v, D h c v → D h c (f v)}
  mul_mem' h1 h2 _ _ hv := h1 _ _ (h2 _ _ hv)
  one_mem' _ _ hv := hv
  add_mem' h1 h2 _ _ hv := dir_mul h (h1 _ _ hv) (h2 _ _ hv)
  zero_mem' c _ _ := dir_one h c
  neg_mem' h1 _ _ hv := dir_inv h (h1 _ _ hv)

theorem smul_D {k : K h} {c : C} {v : V h} (hv : D h c v) : D h c (k • v) := k.2 c v hv

theorem D_sub {c : C} {v w : V h} (hv : D h c v) (hw : D h c w) : D h c (v - w) := by
  rw [sub_eq_add_neg]; exact dir_mul h hv (dir_inv h hw)

theorem exists_smul (o : A) {c : C} {v w : V h} (hv : D h c v) (hw : D h c w) (h0 : v ≠ 0) : ∃ k : K h, k • v = w := by
  by_cases hw0 : w = 0
  · exact ⟨0, by rw [hw0, zero_smul]⟩
  have ne : ∀ u : V h, u ≠ 0 → (Additive.toMul u).1 o ≠ o := fun u hu he => hu (eq_of_apply h (τ := 1) he)
  obtain ⟨f, h1, h2, h3⟩ := h.stretch (hv o) (hw o) (ne v h0) (ne w hw0)
  have hi := h1.injective h.toAff (x := o) (y := (Additive.toMul v).1 o) (by rw [h2, h3]; exact (ne w hw0).symm)
  let g : Equiv.Perm A := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hi)
  have hg : Dil E g := h1
  have hd : ∀ (c : C) (τ : Equiv.Perm A), Dir E c τ → Dir E c (g * τ * g⁻¹) := fun c τ hτ x => by
    have := hg _ _ _ (hτ (g.symm x))
    rwa [Equiv.apply_symm_apply] at this
  have hm : ∀ τ ∈ T h, g * τ * g⁻¹ ∈ T h := fun τ hτ =>
    ⟨(hg.comp hτ.1).comp (hg.symm h.toAff), hτ.2.choose, hd _ _ hτ.2.choose_spec⟩
  let φ : V h →+ V h :=
    { toFun := fun u => Additive.ofMul ⟨_, hm _ (Additive.toMul u).2⟩
      map_zero' := by apply Additive.toMul.injective; apply Subtype.ext; change g * 1 * g⁻¹ = 1; group
      map_add' := fun u u' => by
        apply Additive.toMul.injective; apply Subtype.ext
        change g * ((Additive.toMul u).1 * (Additive.toMul u').1) * g⁻¹ =
          (g * (Additive.toMul u).1 * g⁻¹) * (g * (Additive.toMul u').1 * g⁻¹)
        group }
  refine ⟨⟨φ, fun c u hu => hd c _ hu⟩, eq_of_apply h (x := o) ?_⟩
  change g ((Additive.toMul v).1 (g.symm o)) = _
  rw [show g.symm o = o from g.symm_apply_eq.2 h2.symm]
  exact h3

theorem eq_zero_of_D (o : A) {a b : C} (hab : a ≠ b) {v : V h} (h1 : D h a v) (h2 : D h b v) : v = 0 := eq_one h hab h1 h2 o

omit [Finite A] in
theorem exists_D (v : V h) : ∃ c, D h c v := (Additive.toMul v).2.2

theorem smul_eq_zero' (o : A) {k : K h} {v : V h} (h0 : v ≠ 0) (hk : k • v = 0) : k = 0 := by
  have off : ∀ (v : V h) (a b : C) (w : V h), v ≠ 0 → k • v = 0 → D h a v → a ≠ b → D h b w → k • w = 0 := by
    intro v a b w h0 hk hv hab hw
    obtain ⟨e, he⟩ := exists_D h (v + w)
    have heb : e ≠ b := by
      rintro rfl
      refine h0 (eq_zero_of_D h o hab hv ?_)
      have := D_sub h he hw
      rwa [add_sub_cancel_right] at this
    have h1 := smul_D h (k := k) he
    rw [smul_add, hk, zero_add] at h1
    exact eq_zero_of_D h o heb h1 (smul_D h hw)
  obtain ⟨a, ha⟩ := exists_D h v
  have all : ∀ w : V h, k • w = 0 := by
    intro w
    obtain ⟨b, hb⟩ := exists_D h w
    by_cases hab : a = b
    · subst hab
      obtain ⟨d, hd, -⟩ := h.three a a
      obtain ⟨ρ, h3, h4⟩ := exists_ne_one h d o
      have h5 := off v a d (Additive.ofMul ρ) h0 hk ha hd.symm h3
      exact off (Additive.ofMul ρ) d a w (fun he => h4 he) h5 h3 hd hb
    · exact off v a b w h0 hk ha hab hb
  exact Subtype.ext (AddMonoidHom.ext all)

include h in
/-- **Coordinates.** -/
theorem exists_coordinates (o : A) : ∃ (F : Type u) (_ : Field F) (_ : Finite F) (pt : F × F → A), Bijective pt ∧
    ∀ c, ∃ v : F × F, v ≠ 0 ∧ ∀ x y, E c (pt x) (pt y) ↔ ∃ s : F, y - x = s • v := by
  obtain ⟨c0, -⟩ := h.line o o
  obtain ⟨a, -, -⟩ := h.three c0 c0
  obtain ⟨b, hba, -⟩ := h.three a a
  obtain ⟨t, ht, ht1⟩ := exists_ne_one h a o
  obtain ⟨u, hu, hu1⟩ := exists_ne_one h b o
  have t0 : (Additive.ofMul t : V h) ≠ 0 := fun he => ht1 he
  have u0 : (Additive.ofMul u : V h) ≠ 0 := fun he => hu1 he
  have : Finite (T h) := Subtype.finite
  have : Finite (V h) := this
  have : Finite (K h) := Finite.of_injective (fun k : K h => fun v : V h => k • v) fun k l hkl =>
    Subtype.ext (AddMonoidHom.ext fun v => congrFun hkl v)
  have : Nontrivial (K h) := ⟨⟨0, 1, fun he => t0 (by
    have := congrArg (· • (Additive.ofMul t : V h)) he
    simpa using this.symm)⟩⟩
  have : NoZeroDivisors (K h) := ⟨fun {k l} hkl => by
    by_cases hl : l = 0
    · exact Or.inr hl
    · have : ∃ v : V h, l • v ≠ 0 := by
        by_contra hn
        push Not at hn
        exact hl (Subtype.ext (AddMonoidHom.ext hn))
      obtain ⟨v, hv⟩ := this
      exact Or.inl (smul_eq_zero' h o hv (by rw [← mul_smul, hkl, zero_smul]))⟩
  have : IsDomain (K h) := NoZeroDivisors.to_isDomain _
  let fld : Field (K h) := (Finite.isDomain_to_isField (K h)).toField
  let vec : K h × K h → V h := fun x => x.1 • Additive.ofMul t + x.2 • Additive.ofMul u
  let pt : K h × K h → A := fun x => (Additive.toMul (vec x)).1 o
  have vec_sub : ∀ x y, vec (x - y) = vec x - vec y := fun x y => by
    change (x.1 - y.1) • _ + (x.2 - y.2) • _ = _
    rw [sub_smul, sub_smul]; change _ = (_ + _) - (_ + _); abel
  have vec_smul : ∀ (s : K h) x, vec (s • x) = s • vec x := fun s x => by
    change (s * x.1) • _ + (s * x.2) • _ = s • (_ + _)
    rw [smul_add, mul_smul, mul_smul]
  have vec0 : ∀ x, vec x = 0 → x = 0 := fun x hx => by
    have h1 : x.1 • (Additive.ofMul t : V h) = 0 := by
      refine eq_zero_of_D h o hba.symm (smul_D h ht) ?_
      rw [eq_neg_of_add_eq_zero_left hx]
      exact dir_inv h (smul_D h hu)
    have h2 : x.2 • (Additive.ofMul u : V h) = 0 := by
      have : x.1 • (Additive.ofMul t : V h) + x.2 • Additive.ofMul u = 0 := hx
      rwa [h1, zero_add] at this
    exact Prod.ext (smul_eq_zero' h o t0 h1) (smul_eq_zero' h o u0 h2)
  have vinj : Injective vec := fun x y hxy => sub_eq_zero.1 (vec0 _ (by rw [vec_sub, hxy, sub_self]))
  have pinj : Injective pt := fun x y hxy => vinj (eq_of_apply h hxy)
  have psurj : Surjective pt := by
    intro p
    obtain ⟨z, h1, h2⟩ := h.meet hba.symm o p
    obtain ⟨σ, h3, h4⟩ := exists_move h h1
    obtain ⟨τ, h5, h6⟩ := exists_move h (h.symm h2)
    obtain ⟨k, hk⟩ := exists_smul h o (v := Additive.ofMul t) (w := Additive.ofMul σ) ht h3 t0
    obtain ⟨l, hl⟩ := exists_smul h o (v := Additive.ofMul u) (w := Additive.ofMul τ) hu h5 u0
    refine ⟨(k, l), ?_⟩
    change (Additive.toMul (k • (Additive.ofMul t : V h) + l • (Additive.ofMul u : V h))).1 o = p
    rw [hk, hl, add_comm]
    change τ.1 (σ.1 o) = p
    rw [h4, h6]
  refine ⟨K h, fld, inferInstance, pt, ⟨pinj, psurj⟩, fun c => ?_⟩
  obtain ⟨w, hw, hw1⟩ := exists_ne_one h c o
  obtain ⟨v, hv⟩ := psurj (w.1 o)
  have hv' : vec v = Additive.ofMul w := eq_of_apply h hv
  refine ⟨v, ?_, fun x y => ?_⟩
  · rintro rfl
    refine hw1 ?_
    have : vec 0 = 0 := by change (0 : K h) • _ + (0 : K h) • _ = _; rw [zero_smul, zero_smul, zero_add]
    exact (this.symm.trans hv').symm
  have key : E c (pt x) (pt y) ↔ D h c (vec y - vec x) := by
    have e : (Additive.toMul (vec y - vec x)).1 (pt x) = pt y := by
      change ((Additive.toMul (vec y - vec x)) * (Additive.toMul (vec x))).1 o = _
      have : vec y - vec x + vec x = vec y := sub_add_cancel _ _
      exact congrArg (fun z : V h => (Additive.toMul z).1 o) this
    constructor
    · intro hE; exact dir_of h (x := pt x) (by rw [e]; exact hE)
    · intro hD; have := hD (pt x); rwa [e] at this
  rw [key]
  constructor
  · intro hD
    obtain ⟨s, hs⟩ := exists_smul h o (v := Additive.ofMul w) (w := vec y - vec x) hw hD fun he => hw1 he
    exact ⟨s, vinj (by rw [vec_sub, vec_smul, hv', hs])⟩
  · rintro ⟨s, hs⟩
    rw [← vec_sub, hs, vec_smul, hv']
    exact smul_D h hw
end

end Planes
