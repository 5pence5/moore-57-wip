import Space

/-!
# The addition is associative unless a Veblen test fails or all points come from three points
-/

open Finset

namespace NearProjective
namespace LS

variable {X : Type*} [DecidableEq X] {q : ℕ} (S : LS X q)

/-- points reached from `B` in `i` steps, each adding the lines through two points -/
noncomputable def Gen (B : Finset X) : ℕ → Finset X
  | 0 => B
  | i + 1 => (Gen B i ×ˢ Gen B i).biUnion fun p => S.ln p.1 p.2

variable {S} {B : Finset X}

lemma g {i j : ℕ} {u w y : X} (h : y ∈ S.ln u w) (hu : u ∈ S.Gen B i) (hw : w ∈ S.Gen B j) :
    y ∈ S.Gen B (max i j + 1) := by
  have mono1 : ∀ k, S.Gen B k ⊆ S.Gen B (k + 1) := fun k x hx =>
    mem_biUnion.2 ⟨(x, x), mem_product.2 ⟨hx, hx⟩, S.left _ _⟩
  have mono : Monotone (S.Gen B) := monotone_nat_of_le_succ mono1
  exact mem_biUnion.2 ⟨(u, w), mem_product.2 ⟨mono (le_max_left _ _) hu,
    mono (le_max_right _ _) hw⟩, h⟩

lemma gm {i j : ℕ} (h : i ≤ j) {u : X} (hu : u ∈ S.Gen B i) : u ∈ S.Gen B j := by
  have mono1 : ∀ k, S.Gen B k ⊆ S.Gen B (k + 1) := fun k x hx =>
    mem_biUnion.2 ⟨(x, x), mem_product.2 ⟨hx, hx⟩, S.left _ _⟩
  exact (monotone_nat_of_le_succ mono1 : Monotone (S.Gen B)) h hu

variable (S)

/-- seven points reached from `B` -/
def C7 (B : Finset X) (o x₁ a x₂ b x₃ c : X) : Prop :=
  o ∈ S.Gen B 5 ∧ x₁ ∈ S.Gen B 5 ∧ a ∈ S.Gen B 5 ∧ x₂ ∈ S.Gen B 5 ∧ b ∈ S.Gen B 5 ∧
    x₃ ∈ S.Gen B 5 ∧ c ∈ S.Gen B 5

variable {S}

lemma mk7 {o x₁ a x₂ b x₃ c : X} {i₁ i₂ i₃ i₄ i₅ i₆ i₇ : ℕ} (h1 : o ∈ S.Gen B i₁)
    (h2 : x₁ ∈ S.Gen B i₂) (h3 : a ∈ S.Gen B i₃) (h4 : x₂ ∈ S.Gen B i₄) (h5 : b ∈ S.Gen B i₅)
    (h6 : x₃ ∈ S.Gen B i₆) (h7 : c ∈ S.Gen B i₇)
    (l : i₁ ≤ 5 ∧ i₂ ≤ 5 ∧ i₃ ≤ 5 ∧ i₄ ≤ 5 ∧ i₅ ≤ 5 ∧ i₆ ≤ 5 ∧ i₇ ≤ 5 := by decide) :
    S.C7 B o x₁ a x₂ b x₃ c :=
  ⟨gm l.1 h1, gm l.2.1 h2, gm l.2.2.1 h3, gm l.2.2.2.1 h4, gm l.2.2.2.2.1 h5,
    gm l.2.2.2.2.2.1 h6, gm l.2.2.2.2.2.2 h7⟩

lemma i3 (u w t : X) : u ∈ S.Gen {u, w, t} 0 ∧ w ∈ S.Gen {u, w, t} 0 ∧ t ∈ S.Gen {u, w, t} 0 := by
  simp [Gen]

lemma i6 (p a b c d y : X) : p ∈ S.Gen {p, a, b, c, d, y} 0 ∧ a ∈ S.Gen {p, a, b, c, d, y} 0 ∧
    b ∈ S.Gen {p, a, b, c, d, y} 0 ∧ c ∈ S.Gen {p, a, b, c, d, y} 0 ∧
    d ∈ S.Gen {p, a, b, c, d, y} 0 ∧ y ∈ S.Gen {p, a, b, c, d, y} 0 := by simp [Gen]

/-- three lines that meet in pairs -/
lemma tri {a b c d e f u w t : X} (u1 : u ∈ S.ln a b) (u3 : u ∈ S.ln e f) (w1 : w ∈ S.ln a b)
    (w2 : w ∈ S.ln c d) (t2 : t ∈ S.ln c d) (t3 : t ∈ S.ln e f) :
    t ∈ S.ln a b ∨ S.ln c d = S.ln e f ∨
      (S.ln a b = S.ln u w ∧ S.ln c d = S.ln w t ∧ S.ln e f = S.ln u t) := by
  by_cases h1 : t = u
  · left; rwa [h1]
  by_cases h2 : t = w
  · left; rwa [h2]
  right
  by_cases h3 : u = w
  · left; subst h3; exact S.two h1 t2 w2 t3 u3
  · right
    exact ⟨S.ln_eq h3 u1 w1, S.ln_eq (Ne.symm h2) w2 t2, S.ln_eq (Ne.symm h1) u3 t3⟩

/-- **Associativity.** -/
theorem assoc {o x₁ A x₂ B x₃ C : X} (ha : S.El o (x₁, A)) (hb : S.El o (x₂, B))
    (hc : S.El o (x₃, C))
    (hP : ∀ u w t, ¬ S.C7 {u, w, t} o x₁ A x₂ B x₃ C)
    (hT : ∀ p a b c d y, S.Tst p a b c d → ¬ S.C7 {p, a, b, c, d, y} o x₁ A x₂ B x₃ C) :
    ∃ s t r, (S.El o s ∧ S.El o t ∧ S.El o r) ∧ S.Rg o (x₁, A) (x₂, B) s ∧
      S.Rg o s (x₃, C) r ∧ S.Rg o (x₂, B) (x₃, C) t ∧ S.Rg o (x₁, A) t r := by
  have A1 : A ∈ S.ln o x₁ := ha.2.2.2
  have B1 : B ∈ S.ln o x₂ := hb.2.2.2
  have C1 : C ∈ S.ln o x₃ := hc.2.2.2
  have A2 : x₁ ∈ S.ln o A := ha.mem1
  have B2 : x₂ ∈ S.ln o B := hb.mem1
  have C2 : x₃ ∈ S.ln o C := hc.mem1
  have x1o : x₁ ≠ o := ha.1
  have x2o : x₂ ≠ o := hb.1
  have x3o : x₃ ≠ o := hc.1
  have Ao : A ≠ o := ha.2.1
  have Bo : B ≠ o := hb.2.1
  have Co : C ≠ o := hc.2.1
  have xA : x₁ ≠ A := ha.2.2.1
  have xB : x₂ ≠ B := hb.2.2.1
  have xC : x₃ ≠ C := hc.2.2.1
  have oA : o ∈ S.ln x₁ A := S.sw' A1 xA.symm |> fun h => h
  have oB : o ∈ S.ln x₂ B := S.sw' B1 xB.symm
  have oC : o ∈ S.ln x₃ C := S.sw' C1 xC.symm
  -- the points are in general position
  have n12 : x₂ ∉ S.ln o x₁ := fun h => by
    obtain ⟨O, X1, X3⟩ := i3 (S := S) o x₁ x₃
    have X2 := g h O X1
    exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
  have n13 : x₃ ∉ S.ln o x₁ := fun h => by
    obtain ⟨O, X1, X2⟩ := i3 (S := S) o x₁ x₂
    have X3 := g h O X1
    exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
  have n23 : x₃ ∉ S.ln o x₂ := fun h => by
    obtain ⟨O, X1, X2⟩ := i3 (S := S) o x₁ x₂
    have X3 := g h O X2
    exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
  have n123 : x₃ ∉ S.ln x₁ x₂ := fun h => by
    obtain ⟨O, X1, X2⟩ := i3 (S := S) o x₁ x₂
    have X3 := g h X1 X2
    exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
  have x12 : x₁ ≠ x₂ := by rintro rfl; exact n12 (S.right _ _)
  have x13 : x₁ ≠ x₃ := by rintro rfl; exact n13 (S.right _ _)
  have x23 : x₂ ≠ x₃ := by rintro rfl; exact n23 (S.right _ _)
  -- a + b
  obtain ⟨⟨s, t⟩, hs, hab⟩ := sum_ex ha hb n12
    (fun h => by
      obtain ⟨O, X1, -, -, X2, X3⟩ := i6 (S := S) o x₁ A B x₂ x₃
      exact hT _ _ _ _ _ x₃ h (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3)))
    (fun t _ _ h => by
      obtain ⟨-, -, X1, O, X2, X3⟩ := i6 (S := S) B t x₁ o x₂ x₃
      exact hT _ _ _ _ _ x₃ h (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3)))
  -- b + c
  obtain ⟨⟨s', t'⟩, hs', hbc⟩ := sum_ex hb hc n23
    (fun h => by
      obtain ⟨O, X2, -, -, X3, X1⟩ := i6 (S := S) o x₂ B C x₃ x₁
      exact hT _ _ _ _ _ x₁ h (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3)))
    (fun t _ _ h => by
      obtain ⟨-, -, X2, O, X3, X1⟩ := i6 (S := S) C t x₂ o x₃ x₁
      exact hT _ _ _ _ _ x₁ h (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3)))
  obtain ⟨s1, t1, tA⟩ := hab.ne ha hb hs
  obtain ⟨s2, t2, tB⟩ := (hab.comm ha).ne hb ha hs
  obtain ⟨s2', t2', tB'⟩ := hbc.ne hb hc hs'
  obtain ⟨s3', t3', tC'⟩ := (hbc.comm hb).ne hc hb hs'
  have hab' := hab
  have hbc' := hbc
  obtain ⟨-, k1, k2, k3, k4⟩ := hab'
  obtain ⟨-, m1, m2, m3, m4⟩ := hbc'
  dsimp only at s1 t1 tA s2 t2 tB s2' t2' tB' s3' t3' tC' k1 k2 k3 k4 m1 m2 m3 m4
  have so : s ≠ o := hs.1
  have to' : t ≠ o := hs.2.1
  have so' : s' ≠ o := hs'.1
  have ts : t ∈ S.ln o s := hs.2.2.2
  have ts' : t' ∈ S.ln o s' := hs'.2.2.2
  have X2s : x₂ ∈ S.ln x₁ s := S.sw k4 s1
  have X1s : x₁ ∈ S.ln x₂ s := S.sw' k4 s2
  have X3s : x₃ ∈ S.ln x₂ s' := S.sw m4 s2'
  have X2s' : x₂ ∈ S.ln x₃ s' := S.sw' m4 s3'
  have Bt : B ∈ S.ln x₁ t := S.sw k1 t1
  have X1t : x₁ ∈ S.ln B t := S.sw' k1 tB
  have At : A ∈ S.ln x₂ t := S.sw k2 t2
  have Ct : C ∈ S.ln x₂ t' := S.sw m1 t2'
  have Bt' : B ∈ S.ln x₃ t' := S.sw m2 t3'
  have X3t : x₃ ∈ S.ln B t' := S.sw' m2 tB'
  -- (a + b) + c
  have n1 : x₃ ∉ S.ln o s := fun h => by
    obtain ⟨O, X1, X2⟩ := i3 (S := S) o x₁ x₂
    have X3 := g h O (g k4 X1 X2)
    exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
  obtain ⟨⟨s₂, t₂⟩, hr, habc⟩ := sum_ex hs hc n1
    (fun h => by
      obtain ⟨O, S', -, -, X3, X1⟩ := i6 (S := S) o s t C x₃ x₁
      have X2 := g X2s X1 S'
      exact hT _ _ _ _ _ x₁ h (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3)))
    (fun t _ _ h => by
      obtain ⟨-, -, S', O, X3, X1⟩ := i6 (S := S) C t s o x₃ x₁
      have X2 := g X2s X1 S'
      exact hT _ _ _ _ _ x₁ h (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3)))
  -- a + (b + c)
  have n2 : s' ∉ S.ln o x₁ := fun h => by
    obtain ⟨O, X2, X3⟩ := i3 (S := S) o x₂ x₃
    have X1 := g (S.sw h so') O (g m4 X2 X3)
    exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
  obtain ⟨⟨s₃, t₃⟩, hr', habc'⟩ := sum_ex ha hs' n2
    (fun h => by
      obtain ⟨O, X1, -, -, S', X3⟩ := i6 (S := S) o x₁ A t' s' x₃
      have X2 := g X2s' X3 S'
      exact hT _ _ _ _ _ x₃ h (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3)))
    (fun t _ _ h => by
      obtain ⟨-, -, X1, O, S', X3⟩ := i6 (S := S) t' t x₁ o s' x₃
      have X2 := g X2s' X3 S'
      exact hT _ _ _ _ _ x₃ h (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3)))
  have habc2 := habc
  have habc3 := habc'
  obtain ⟨-, p1, p2, p3, p4⟩ := habc2
  obtain ⟨-, r1, r2, r3, r4⟩ := habc3
  dsimp only at p1 p2 p3 p4 r1 r2 r3 r4
  have B1' : x₁ ≠ B := by rintro rfl; exact nc_symm x1o n12 B1
  have B3' : x₃ ≠ B := by rintro rfl; exact n23 B1
  have C2' : x₂ ≠ C := by rintro rfl; exact nc_symm x2o n23 C1
  have A2' : x₂ ≠ A := by rintro rfl; exact n12 A1
  have C1' : x₁ ≠ C := by rintro rfl; exact nc_symm x1o n13 C1
  -- the meet of x₁t' and x₃t
  have u0 : t' ∉ S.ln B x₁ := fun h => by
    have e : S.ln B x₁ = S.ln B t' := S.ln_eq tB'.symm (S.left _ _) h
    have h3 : B ∈ S.ln x₁ x₃ := by
      have := S.two x13 (S.right B x₁) (e ▸ X3t) (S.left x₁ x₃) (S.right x₁ x₃)
      rw [← this]; exact S.left _ _
    obtain ⟨O, X1, X3⟩ := i3 (S := S) o x₁ x₃
    have X2 := g B2 O (g h3 X1 X3)
    exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
  obtain ⟨u, u1, u3⟩ := meets (S := S) (p := B) (a := x₁) (b := t) (c := t') (d := x₃)
    (fun h => by
      obtain ⟨B0, X1, -, -, X3, X2⟩ := i6 (S := S) B x₁ t t' x₃ x₂
      have O := g oB X2 B0
      exact hT _ _ _ _ _ x₂ h (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3)))
    B1'.symm tB.symm tB'.symm B3'.symm (by rw [S.comm]; exact k1) X3t u0
  rw [S.comm t x₃] at u3
  -- the meet of x₁t' and sC
  have w0 : t' ∉ S.ln x₂ x₁ := fun h => by
    have e : S.ln x₂ x₁ = S.ln x₂ t' := S.ln_eq t2'.symm (S.left _ _) h
    obtain ⟨O, X1, X2⟩ := i3 (S := S) o x₁ x₂
    have X3 := g C2 O (g (show C ∈ S.ln x₂ x₁ from e ▸ Ct) X2 X1)
    exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
  obtain ⟨w, w1, w2⟩ := meets (S := S) (p := x₂) (a := x₁) (b := s) (c := t') (d := C)
    (fun h => by
      obtain ⟨X2, X1, -, -, C0, O⟩ := i6 (S := S) x₂ x₁ s t' C o
      have X3 := g C2 O C0
      exact hT _ _ _ _ _ o h (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3)))
    x12.symm s2.symm t2'.symm C2' (by rw [S.comm]; exact k4) Ct w0
  -- the meet of s'A and x₃t
  have v0 : A ∉ S.ln x₂ s' := fun h => by
    obtain ⟨O, X2, X3⟩ := i3 (S := S) o x₂ x₃
    have X1 := g A2 O (g h X2 (g m4 X2 X3))
    exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
  obtain ⟨v, v1, v2⟩ := meets (S := S) (p := x₂) (a := s') (b := x₃) (c := A) (d := t)
    (fun h => by
      obtain ⟨X2, -, X3, A0, -, O⟩ := i6 (S := S) x₂ s' x₃ A t o
      have X1 := g A2 O A0
      exact hT _ _ _ _ _ o h (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3)))
    s2'.symm x23 A2' t2.symm X3s k2 v0
  -- the meet of s x₃ and x₁ s'
  have y0 : x₃ ∉ S.ln x₂ s := fun h => by
    rw [← S.ln_eq s2.symm (S.right x₁ x₂) k4] at h
    exact n123 h
  obtain ⟨r, y1, y2⟩ := meets (S := S) (p := x₂) (a := s) (b := x₁) (c := x₃) (d := s')
    (fun h => by
      obtain ⟨X2, -, X1, X3, -, O⟩ := i6 (S := S) x₂ s x₁ x₃ s' o
      exact hT _ _ _ _ _ o h (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3)))
    s2.symm x12.symm x23 s2'.symm X1s m4 y0
  have s3 : x₃ ≠ s := by rintro rfl; exact n1 (S.right _ _)
  have s1' : x₁ ≠ s' := by rintro rfl; exact n2 (S.right _ _)
  -- t₂ lies on x₁t'
  have f1 : t₂ ∈ S.ln x₁ t' := by
    rcases tri u1 u3 w1 w2 p1 p2 with h | h | ⟨h1, h2, h3⟩
    · exact h
    · exfalso
      have h4 : C ∈ S.ln s x₃ :=
        S.c3 s3.symm (S.left s C) (h ▸ S.left _ _) (S.right s C)
      obtain ⟨X1, X2, X3⟩ := i3 (S := S) x₁ x₂ x₃
      have O := g oC X3 (g h4 (g k4 X1 X2) X3)
      exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
    · exfalso
      obtain ⟨U, W, T⟩ := i3 (S := S) u w t₂
      have X1 := g (show x₁ ∈ S.ln u w from h1 ▸ S.left _ _) U W
      have S0 := g (show s ∈ S.ln w t₂ from h2 ▸ S.left _ _) W T
      have C0 := g (show C ∈ S.ln w t₂ from h2 ▸ S.right _ _) W T
      have X3 := g (show x₃ ∈ S.ln u t₂ from h3 ▸ S.left _ _) U T
      have X2 := g X2s X1 S0
      have O := g oC X3 C0
      exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 C0)
  -- t₃ lies on x₃t
  have f2 : t₃ ∈ S.ln x₃ t := by
    rcases tri v2 v1 u3 u1 r1 r2 with h | h | ⟨h1, h2, h3⟩
    · exact h
    · exfalso
      have h4 : A ∈ S.ln x₁ s' :=
        S.c3 s1' (h ▸ S.left x₁ t') (S.left s' A) (S.right s' A)
      obtain ⟨X1, X2, X3⟩ := i3 (S := S) x₁ x₂ x₃
      have O := g oA X1 (g h4 X1 (g m4 X2 X3))
      exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
    · exfalso
      obtain ⟨V, U, T⟩ := i3 (S := S) v u t₃
      have X3 := g (show x₃ ∈ S.ln v u from h1 ▸ S.left _ _) V U
      have X1 := g (show x₁ ∈ S.ln u t₃ from h2 ▸ S.left _ _) U T
      have S0 := g (show s' ∈ S.ln v t₃ from h3 ▸ S.left _ _) V T
      have A0 := g (show A ∈ S.ln v t₃ from h3 ▸ S.right _ _) V T
      have X2 := g X2s' X3 S0
      have O := g oA X1 A0
      exact hP _ _ _ (mk7 O X1 A0 X2 (g B1 O X2) X3 (g C1 O X3))
  have e1 : t₂ = t₃ := by
    by_contra hne
    have h := S.two hne f1 r1 p2 f2
    have h4 : t ∈ S.ln x₁ x₃ :=
      S.c3 x13 (h ▸ S.left x₁ t') (S.left x₃ t) (S.right x₃ t)
    obtain ⟨O, X1, X3⟩ := i3 (S := S) o x₁ x₃
    have X2 := g B2 O (g Bt X1 (g h4 X1 X3))
    exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
  subst e1
  have e2 : s₂ = s₃ := by
    by_contra hne
    by_cases q1 : r = s₂
    · subst q1
      have h := S.two hne p3 r3 y2 r4
      have h4 : x₁ ∈ S.ln o s' :=
        S.c3 so'.symm (h ▸ S.left o t₂) (S.right x₁ s') (S.left x₁ s')
      obtain ⟨O, X2, X3⟩ := i3 (S := S) o x₂ x₃
      have X1 := g h4 O (g m4 X2 X3)
      exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
    by_cases q2 : r = s₃
    · subst q2
      have h := S.two hne p3 r3 p4 y1
      exact n1 (S.c3 so.symm (h ▸ S.left o t₂) (S.left s x₃) (S.right s x₃))
    obtain ⟨S2, S3, R0⟩ := i3 (S := S) s₂ s₃ r
    have O := g (S.c3 hne p3 r3 (S.left o t₂)) S2 S3
    have S0 := g (S.c3 (Ne.symm q1) p4 y1 (S.left s x₃)) S2 R0
    have X3 := g (S.c3 (Ne.symm q1) p4 y1 (S.right s x₃)) S2 R0
    have X1 := g (S.c3 (Ne.symm q2) r4 y2 (S.left x₁ s')) S3 R0
    have X2 := g X2s X1 S0
    exact hP _ _ _ (mk7 O X1 (g A1 O X1) X2 (g B1 O X2) X3 (g C1 O X3))
  subst e2
  exact ⟨(s, t), (s', t'), (s₂, t₂), ⟨hs, hs', hr⟩, hab, habc, hbc, habc'⟩

end LS
end NearProjective
