import Planes.Affine

/-!
# Maps from Desargues' theorem

`S` is a set of points, divided by `F` into the lines through a centre. If Desargues' theorem holds for triangles in
perspective from this centre, then a pair of points on one of these lines extends to a map that keeps directions.
-/

namespace Planes
variable {A C : Type*} {E : C → A → A → Prop}

/-- The pairs `x, x'` and `y, y'` fit: corresponding lines have the same direction. -/
def Fit (E : C → A → A → Prop) (F : A → A → Prop) (x x' y y' : A) : Prop :=
  F x x' ∧ F y y' ∧ ∀ a, E a x y → E a x' y'

structure Pencil (E : C → A → A → Prop) (S : A → Prop) (F : A → A → Prop) : Prop where
  refl : ∀ x, S x → F x x
  symm : ∀ {x y}, F x y → F y x
  trans : ∀ {x y z}, S y → F x y → F y z → F x z
  /-- The classes are lines. -/
  line : ∀ {x y z a}, S x → S y → S z → x ≠ y → F x y → E a x y → (F x z ↔ E a x z)
  /-- A new point can be found on any line of the pencil. -/
  ex : ∀ {x x' z}, S x → S x' → S z → F x x' → ¬ F x z → ∃ z', S z' ∧ Fit E F x x' z z'
  des : ∀ {x x' y y' z z'}, S x → S x' → S y → S y' → S z → S z' → ¬ F x y → ¬ F x z → ¬ F y z →
    Fit E F x x' y y' → Fit E F x x' z z' → Fit E F y y' z z'
  third : ∀ {x y}, S x → S y → ∃ z, S z ∧ ¬ F x z ∧ ¬ F y z

variable {S : A → Prop} {F : A → A → Prop}

theorem Fit.symm (h : Aff E) {x x' y y' : A} (f : Fit E F x x' y y') : Fit E F y y' x x' :=
  ⟨f.2.1, f.1, fun a ha => h.symm (f.2.2 a (h.symm ha))⟩

theorem Pencil.unique (h : Aff E) (p : Pencil E S F) {x x' z z' z'' : A} (hx : S x) (hz : S z) (h1 : S z') (h2 : S z'')
    (hn : ¬ F x z) (f1 : Fit E F x x' z z') (f2 : Fit E F x x' z z'') : z' = z'' := by
  by_contra hne
  obtain ⟨a, ha⟩ := h.line x z
  obtain ⟨b, hb⟩ := h.line z' z''
  have h3 : F z' z'' := p.trans hz (p.symm f1.2.1) f2.2.1
  have h4 : a = b := by
    by_contra hab
    exact hne (h.uniq hab (h.trans (h.symm (f1.2.2 a ha)) (f2.2.2 a ha)) hb)
  subst h4
  have h5 := (p.line h1 h2 hz hne h3 hb).1 (p.symm f1.2.1)
  exact hn ((p.symm ((p.line h1 h2 hx hne h3 hb).2 (h.trans h5 (h.symm ha)))) |> fun h6 =>
    p.trans h1 h6 (p.symm f1.2.1))

theorem Pencil.exists_map (h : Aff E) (p : Pencil E S F) {x x' : A} (hx : S x) (hx' : S x') (hxx : F x x') :
    ∃ f : A → A, (∀ z, S z → S (f z) ∧ F z (f z)) ∧ f x = x' ∧ ∀ a z w, S z → S w → E a z w → E a (f z) (f w) := by
  obtain ⟨y, hy, hxy, -⟩ := p.third hx hx
  obtain ⟨y', hy', f0⟩ := p.ex hx hx' hy hxx hxy
  have hyx : ¬ F y x := fun h1 => hxy (p.symm h1)
  have f0' := f0.symm h
  have key : ∀ z, S z → ∃ z', S z' ∧ F z z' ∧ (¬ F x z → Fit E F x x' z z') ∧ (¬ F y z → Fit E F y y' z z') := by
    intro z hz
    by_cases h1 : F x z
    · have h2 : ¬ F y z := fun h3 => hyx (p.trans hz h3 (p.symm h1))
      obtain ⟨z', h4, h5⟩ := p.ex hy hy' hz f0.2.1 h2
      exact ⟨z', h4, h5.2.1, fun h6 => absurd h1 h6, fun _ => h5⟩
    · obtain ⟨z', h4, h5⟩ := p.ex hx hx' hz hxx h1
      exact ⟨z', h4, h5.2.1, fun _ => h5, fun h2 => p.des hx hx' hy hy' hz h4 hxy h1 h2 f0 h5⟩
  choose! f h1 h2 h3 h4 using key
  have fit : ∀ z w, S z → S w → ¬ F z w → Fit E F z (f z) w (f w) := by
    have half : ∀ z w, S z → S w → ¬ F z w → F x z → F y w → Fit E F z (f z) w (f w) := by
      intro z w hz hw hzw hxz hyw
      obtain ⟨t, ht, hxt, hyt⟩ := p.third hx hy
      have hyz : ¬ F y z := fun h5 => hzw (p.trans hy (p.symm h5) hyw)
      have hxw : ¬ F x w := fun h5 => hzw (p.trans hx (p.symm hxz) h5)
      have hzt : ¬ F z t := fun h5 => hxt (p.trans hz hxz h5)
      have htw : ¬ F t w := fun h5 => hyt (p.trans hw hyw (p.symm h5))
      have g1 := p.des hy hy' hz (h1 z hz) ht (h1 t ht) hyz hyt hzt (h4 z hz hyz) (h4 t ht hyt)
      have g2 := p.des hx hx' ht (h1 t ht) hw (h1 w hw) hxt hxw htw (h3 t ht hxt) (h3 w hw hxw)
      exact p.des ht (h1 t ht) hz (h1 z hz) hw (h1 w hw) (fun h5 => hzt (p.symm h5)) htw hzw (g1.symm h) g2
    intro z w hz hw hzw
    by_cases hxz : F x z
    · by_cases hyw : F y w
      · exact half z w hz hw hzw hxz hyw
      · have hyz : ¬ F y z := fun h5 => hyx (p.trans hz h5 (p.symm hxz))
        exact p.des hy hy' hz (h1 z hz) hw (h1 w hw) hyz hyw hzw (h4 z hz hyz) (h4 w hw hyw)
    · by_cases hxw : F x w
      · by_cases hyz : F y z
        · exact (half w z hw hz (fun h5 => hzw (p.symm h5)) hxw hyz).symm h
        · have hyw : ¬ F y w := fun h5 => hyx (p.trans hw h5 (p.symm hxw))
          exact p.des hy hy' hz (h1 z hz) hw (h1 w hw) hyz hyw hzw (h4 z hz hyz) (h4 w hw hyw)
      · exact p.des hx hx' hz (h1 z hz) hw (h1 w hw) hxz hxw hzw (h3 z hz hxz) (h3 w hw hxw)
  refine ⟨f, fun z hz => ⟨h1 z hz, h2 z hz⟩, ?_, fun a z w hz hw hE => ?_⟩
  · exact p.unique h hy hx (h1 x hx) hx' hyx (h4 x hx hyx) f0'
  · by_cases hzw : F z w
    · by_cases he : z = w
      · subst he; exact h.refl _ _
      · have l := fun t (ht : S t) => p.line (z := t) hz hw ht he hzw hE
        exact h.trans (h.symm ((l _ (h1 z hz)).1 (h2 z hz))) ((l _ (h1 w hw)).1 (p.trans hw hzw (h2 w hw)))
    · exact (fit z w hz hw hzw).2.2 a hE

/-- In the affine plane of order two the translations exist without any condition. -/
theorem move_two (h : Aff E) {c : C} (h2 : ∀ x, ∃ y, y ≠ x ∧ E c x y ∧ ∀ z, E c x z → z = x ∨ z = y)
    (h3 : ∀ a b : C, a ≠ c → b ≠ c → a ≠ b → ∀ d, d = a ∨ d = b ∨ d = c) {x y : A} (hxy : E c x y) :
    ∃ f, Dil E f ∧ Dir E c f ∧ f x = y := by
  by_cases he : x = y
  · exact ⟨id, fun _ _ _ hE => hE, fun _ => h.refl _ _, he⟩
  choose f h4 h5 h6 using h2
  refine ⟨f, fun b z w hE => ?_, h5, ((h6 x y hxy).resolve_left (Ne.symm he)).symm⟩
  by_cases hbc : b = c
  · subst hbc; exact h.trans (h.symm (h5 z)) (h.trans hE (h5 w))
  by_cases hzw : z = w
  · subst hzw; exact h.refl _ _
  obtain ⟨a, ha⟩ := h.line (f z) (f w)
  by_cases hab : a = b
  · rwa [← hab]
  have hzwc : ¬ E c z w := fun h7 => hzw (h.uniq hbc hE h7)
  have hac : a ≠ c := by
    rintro rfl; exact hzwc (h.trans (h5 z) (h.trans ha (h.symm (h5 w))))
  obtain ⟨d, hd⟩ := h.line z (f w)
  rcases h3 a b hac hbc hab d with rfl | rfl | rfl
  · exact absurd (h.uniq hac (h.trans hd (h.symm ha)) (h5 z)).symm (h4 z)
  · exact absurd (h.uniq hbc (h.trans (h.symm hE) hd) (h5 w)).symm (h4 w)
  · exact absurd (h.trans hd (h.symm (h5 w))) hzwc

end Planes
