/-
The switch: three shears that replace the covered pairs `A₀B₀, A₁B₁` by `A₀B₁, A₁B₀`.
-/
import Power.Shear

open Finset
set_option linter.unusedSectionVars false

namespace Power

variable {K B T I : Type} [Field K] [CharP K 2] [AddCommGroup B] [Module K B] [AddCommGroup T]
  [Module K T]

/-- Leaves of fibre `i` are `B × T`. -/
structure Sw (B T I : Type) where
  i : I
  j : I
  A0 : B × T
  B0 : B × T
  A1 : B × T
  B1 : B × T
  a : B × T

/-- The row through leaf `A` of fibre `i` and leaf `C` of fibre `j`. -/
def rowOf (s : I → K) (i j : I) (A C : B × T) : (B × T) × (B × T) :=
  (A + s i • (s i + s j)⁻¹ • (A + C), (s i + s j)⁻¹ • (A + C))

/-- The `K`-span of `(w, 0), (0, w)`, moved to `p` and closed under `T`. -/
def Rg (K : Type) [Field K] [Module K B] [Module K T] (p : (B × T) × (B × T)) (w : B × T)
    (x : (B × T) × (B × T)) : Prop :=
  ∃ c d : K, ∃ g : T, x = (p.1 + c • w + (0, g), p.2 + d • w)

theorem Rg.closed {p : (B × T) × (B × T)} {w : B × T} {x} (h : Rg K p w x) (c d : K) :
    Rg K p w (x.1 + c • w, x.2 + d • w) := by
  obtain ⟨c', d', g, rfl⟩ := h
  refine ⟨c' + c, d' + d, g, ?_⟩
  simp only [add_smul, Prod.mk.injEq]; constructor <;> abel

theorem X_rowOf (s : I → K) (hs : Function.Injective s) {i j : I} (hij : i ≠ j) (A C : B × T) :
    X s i (rowOf s i j A C) = A ∧ X s j (rowOf s i j A C) = C := by
  have h0 : s i + s j ≠ 0 := fun h => hij (hs (CharTwo.add_eq_zero.1 h))
  constructor
  · simp only [X, rowOf]; exact add_add_self (K := K) _ _
  · simp only [X, rowOf]
    have : A + s i • (s i + s j)⁻¹ • (A + C) + s j • (s i + s j)⁻¹ • (A + C)
        = A + ((s i + s j) * (s i + s j)⁻¹) • (A + C) := by
      rw [smul_smul, smul_smul, add_assoc, ← add_smul, ← add_mul]
    rw [this, mul_inv_cancel₀ h0, one_smul, ← add_assoc, dbl (K := K), zero_add]

/-- Centre, direction and fibre of the three shears. -/
def Sw.ctr (s : I → K) (σ : Sw B T I) : Fin 3 → (B × T) × (B × T) :=
  ![rowOf s σ.i σ.j σ.a σ.B0, rowOf s σ.i σ.j σ.a σ.B1, rowOf s σ.i σ.j σ.a σ.B0]
def Sw.w (σ : Sw B T I) : Fin 3 → B × T := ![σ.a + σ.A0, σ.a + σ.A1, σ.B0 + σ.B1]
def Sw.fb (σ : Sw B T I) : Fin 3 → I := ![σ.i, σ.i, σ.j]

/-- What makes a switch work. -/
structure Sw.Good (s : I → K) (σ : Sw B T I) : Prop where
  c0 : ∀ y y' : K, (σ.ctr s 0).2 + y • σ.w 0 = (σ.ctr s 2).2 + y' • σ.w 2 → y = 0
  c1 : ∀ y y' : K, (σ.ctr s 1).2 + y • σ.w 1 = (σ.ctr s 2).2 + y' • σ.w 2 → y = 0
  b0 : ∀ c d : K, c • (σ.w 0).1 = d • (σ.w 2).1 → c = 0
  b1 : ∀ c d : K, c • (σ.w 1).1 = d • (σ.w 2).1 → c = 0

theorem eq_add_iff (K : Type) [Field K] [CharP K 2] {V : Type} [AddCommGroup V] [Module K V]
    {x y z : V} : x + y = z ↔ x = z + y := by
  constructor
  · rintro rfl; rw [add_add_self (K := K)]
  · rintro rfl; rw [add_add_self (K := K)]

theorem ctr_one (s : I → K) (σ : Sw B T I) :
    (σ.ctr s 1) = ((σ.ctr s 2).1 + (s σ.i * (s σ.i + s σ.j)⁻¹) • σ.w 2,
      (σ.ctr s 2).2 + (s σ.i + s σ.j)⁻¹ • σ.w 2) := by
  have e : (s σ.i + s σ.j)⁻¹ • (σ.a + σ.B0) + (s σ.i + s σ.j)⁻¹ • (σ.B0 + σ.B1) =
      (s σ.i + s σ.j)⁻¹ • (σ.a + σ.B1) := by
    rw [← smul_add, ← add_assoc, add_add_self (K := K)]
  simp only [Sw.ctr, Sw.w, rowOf, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
  rw [e, mul_smul, add_assoc, ← smul_add, e]

theorem Sw.Good.meet0 {s : I → K} {σ : Sw B T I} (h : σ.Good s) (x) :
    (Rg K (σ.ctr s 0) (σ.w 0) x ∧ Rg K (σ.ctr s 2) (σ.w 2) x) ↔
      ∃ g : T, x = ((σ.ctr s 0).1 + (0, g), (σ.ctr s 0).2) := by
  constructor
  · rintro ⟨⟨c, d, g, rfl⟩, c', d', g', e⟩
    have e2 := congrArg Prod.snd e
    have e1 := congrArg (fun z => (Prod.fst z).1) e
    have hd := h.c0 d d' e2
    have hc : c = 0 := h.b0 c c' (by
      have : (σ.ctr s 0).1 = (σ.ctr s 2).1 := rfl
      simp only [this, Prod.fst_add, Prod.smul_fst, add_zero] at e1
      exact add_left_cancel e1)
    exact ⟨g, by simp [hc, hd]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨0, 0, g, by simp⟩, 0, 0, g, by simp; exact ⟨rfl, rfl⟩⟩

theorem Sw.Good.meet1 {s : I → K} {σ : Sw B T I} (h : σ.Good s) (x) :
    (Rg K (σ.ctr s 1) (σ.w 1) x ∧ Rg K (σ.ctr s 2) (σ.w 2) x) ↔
      ∃ g : T, x = ((σ.ctr s 1).1 + (0, g), (σ.ctr s 1).2) := by
  constructor
  · rintro ⟨⟨c, d, g, rfl⟩, c', d', g', e⟩
    have e2 := congrArg Prod.snd e
    have e1 := congrArg (fun z => (Prod.fst z).1) e
    have hd := h.c1 d d' e2
    have hc : c = 0 := h.b1 c (c' + s σ.i * (s σ.i + s σ.j)⁻¹) (by
      simp only [ctr_one s σ, Prod.fst_add, Prod.smul_fst, add_zero] at e1
      rw [add_assoc] at e1
      have := add_left_cancel e1
      rw [add_smul, ← this, add_comm, ← add_assoc, dbl (K := K), zero_add])
    exact ⟨g, by simp [hc, hd]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨0, 0, g, by simp⟩, s σ.i * (s σ.i + s σ.j)⁻¹, (s σ.i + s σ.j)⁻¹, g, by
      rw [ctr_one s σ]⟩

/-- Sum of `f` over the translates by `T` of a pair of leaves. -/
def orb [Fintype T] (f : B × T → B × T → ℤ) (A C : B × T) : ℤ := ∑ g : T, f (A + (0, g)) (C + (0, g))

variable [Fintype B] [Fintype T]

theorem sum_orbit (s : I → K) (i j : I) (p : (B × T) × (B × T)) (f : B × T → B × T → ℤ)
    (P : (B × T) × (B × T) → Prop) [DecidablePred P] (hP : ∀ x, P x ↔ ∃ g : T, x = (p.1 + (0, g), p.2)) (w w' : B × T) :
    ∑ x, (if P x then cr f (X s i x) (X s j x) w w' else 0) =
      ∑ g : T, cr f (X s i p + (0, g)) (X s j p + (0, g)) w w' := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun g _ => (p.1 + (0, g), p.2)) (by simp [hP]) ?_ ?_ ?_
  · intro g _ g' _ h
    simpa using h
  · intro x hx
    obtain ⟨g, hg⟩ := (hP x).1 (by simpa using hx)
    exact ⟨g, mem_univ _, hg.symm⟩
  · intro g _
    have : ∀ i, X s i (p.1 + (0, g), p.2) = X s i p + (0, g) := fun i => by simp only [X]; abel
    rw [this, this]

open Classical in
theorem Sw.Good.sum {s : I → K} (hs : Function.Injective s) {σ : Sw B T I} (hij : σ.i ≠ σ.j)
    (h : σ.Good s) (f : B × T → B × T → ℤ) :
    ∑ x, (if Rg K (σ.ctr s 0) (σ.w 0) x ∧ Rg K (σ.ctr s 2) (σ.w 2) x then
        cr f (X s σ.i x) (X s σ.j x) (σ.w 0) (σ.w 2) else 0) +
    ∑ x, (if Rg K (σ.ctr s 1) (σ.w 1) x ∧ Rg K (σ.ctr s 2) (σ.w 2) x then
        cr f (X s σ.i x) (X s σ.j x) (σ.w 1) (σ.w 2) else 0) =
      orb f σ.A0 σ.B1 + orb f σ.A1 σ.B0 - orb f σ.A0 σ.B0 - orb f σ.A1 σ.B1 := by
  rw [sum_orbit s σ.i σ.j (σ.ctr s 0) f _ h.meet0, sum_orbit s σ.i σ.j (σ.ctr s 1) f _ h.meet1]
  have e0 := X_rowOf s hs hij σ.a σ.B0
  have e1 := X_rowOf s hs hij σ.a σ.B1
  rw [show σ.ctr s 0 = rowOf s σ.i σ.j σ.a σ.B0 from rfl,
    show σ.ctr s 1 = rowOf s σ.i σ.j σ.a σ.B1 from rfl, e0.1, e0.2, e1.1, e1.2]
  have w0 : ∀ g : T, σ.a + (0, g) + σ.w 0 = σ.A0 + (0, g) := fun g => by
    rw [show σ.w 0 = σ.a + σ.A0 from rfl, add_add_add_comm, dbl (K := K), zero_add, add_comm]
  have w1 : ∀ g : T, σ.a + (0, g) + σ.w 1 = σ.A1 + (0, g) := fun g => by
    rw [show σ.w 1 = σ.a + σ.A1 from rfl, add_add_add_comm, dbl (K := K), zero_add, add_comm]
  have w2 : ∀ g : T, σ.B0 + (0, g) + σ.w 2 = σ.B1 + (0, g) := fun g => by
    rw [show σ.w 2 = σ.B0 + σ.B1 from rfl, add_add_add_comm, dbl (K := K), zero_add, add_comm]
  have w3 : ∀ g : T, σ.B1 + (0, g) + σ.w 2 = σ.B0 + (0, g) := fun g => by
    rw [show σ.w 2 = σ.B0 + σ.B1 from rfl, add_comm σ.B0, add_add_add_comm, dbl (K := K), zero_add, add_comm]
  simp only [cr, w0, w1, w2, w3, orb, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun g _ => by ring

end Power
