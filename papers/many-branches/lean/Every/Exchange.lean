/-
The exchange: two families of shears that move pairs of leaves along a line.
`effect` computes the change of the covered pairs for many exchanges at once.
-/
import Every.Shear

open Finset
set_option linter.unusedSectionVars false

namespace Every

variable {K V P I ι Ξ : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup P]

/-- The row through the leaves `x` of branch `i` and `y` of branch `j`. -/
def rowOf (s : I → K) (i j : I) (x y : V) : V × V :=
  (x - s i • ((s i - s j)⁻¹ • (x - y)), (s i - s j)⁻¹ • (x - y))

theorem X_rowOf (s : I → K) (hs : Function.Injective s) {i j : I} (hij : i ≠ j) (x y : V) :
    X s i (rowOf s i j x y) = x ∧ X s j (rowOf s i j x y) = y := by
  have h0 : s i - s j ≠ 0 := fun h => hij (hs (sub_eq_zero.1 h))
  constructor
  · simp [X, rowOf]
  · have : (s i - s j) • ((s i - s j)⁻¹ • (x - y)) = x - y := by
      rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
    rw [sub_smul] at this
    simp only [X, rowOf]
    calc _ = x - (s i • ((s i - s j)⁻¹ • (x - y)) - s j • ((s i - s j)⁻¹ • (x - y))) := by abel
      _ = y := by rw [this]; abel

/-- The rows on which a shear with centre `p` and vector `w` acts. -/
def Rg (K : Type) [Field K] [Module K V] (π : V →+ P) (p : V × V) (w : V) (x : V × V) : Prop :=
  ∃ c d : K, π (x.1 - p.1 - c • w) = 0 ∧ x.2 = p.2 + d • w

theorem Rg.closed {π : V →+ P} {p : V × V} {w : V} {x} (h : Rg K π p w x) (c d : K) :
    Rg K π p w (x.1 + c • w, x.2 + d • w) := by
  obtain ⟨a, b, h1, h2⟩ := h
  refine ⟨a + c, b + d, ?_, ?_⟩
  · rw [← h1]; congr 1; simp only [add_smul]; abel
  · simp only [h2, add_smul]; abel

/-- An exchange in the branches `i`, `j`: the pairs `(A c, B c)` become `(A c, B c + w)`. -/
structure Ex (V I ι : Type) where
  i : I
  j : I
  a : V
  A : ι → V
  B : ι → V
  w : V
  nx : ι ≃ ι
  o : ι

namespace Ex
variable (E : Ex V I ι)

/-- The branch, the centre and the vector of each shear. -/
def fb : Option ι → I
  | none => E.j
  | some _ => E.i

def ctr (s : I → K) : Option ι → V × V
  | none => rowOf s E.i E.j E.a (E.B E.o)
  | some c => rowOf s E.i E.j E.a (E.B c)

def vc : Option ι → V
  | none => E.w
  | some c => E.A c - E.a

/-- The classes met by a shear. -/
def cl (s : I → K) (o : Option ι) (y : K) : V := (E.ctr s o).2 + y • E.vc o

structure Ok (s : I → K) (π : V →+ P) : Prop where
  step : ∀ c, E.B (E.nx c) = E.B c + E.w
  line : ∀ c, ∃ k : K, E.B c = E.B E.o + k • E.w
  cross : ∀ c (k k' : K), π (k • (E.A c - E.a)) = π (k' • E.w) → π (k' • E.w) = 0
  meet : ∀ c (y y' : K), E.cl s (some c) y = E.cl s none y' → y • (E.A c - E.a) = 0
  apart : ∀ c c' (y y' : K), E.cl s (some c) y = E.cl s (some c') y' → c = c'

end Ex

section Orb
variable [Fintype V]

open Classical in
/-- Sum over the translates of a pair of leaves by the kernel of `π`. -/
noncomputable def orb (π : V →+ P) (f : V → V → ℤ) (x y : V) : ℤ :=
  ∑ g : V, if π g = 0 then f (x + g) (y + g) else 0

theorem orb_shift (π : V →+ P) (f : V → V → ℤ) (x y g : V) (h : π g = 0) :
    orb π f (x + g) (y + g) = orb π f x y := by
  classical
  unfold orb
  refine Fintype.sum_equiv (Equiv.addLeft g) _ _ fun k => ?_
  simp [h, add_assoc]

end Orb

variable [Fintype V] [Fintype ι]

open Classical in
/-- The crossing of the two shears in the class of the row `(a, B c)`. -/
theorem crossing (s : I → K) (hs : Function.Injective s) (π : V →+ P) (E : Ex V I ι)
    (hij : E.i ≠ E.j) (h : E.Ok s π) (c : ι) (f : V → V → ℤ) :
    ∑ p : V × V, (if Rg K π (E.ctr s (some c)) (E.vc (some c)) p ∧ Rg K π (E.ctr s none) (E.vc none) p
      then cr f (X s E.i p) (X s E.j p) (E.vc (some c)) (E.vc none) else 0) =
    ∑ g : V, if π g = 0 then cr f (E.a + g) (E.B c + g) (E.A c - E.a) E.w else 0 := by
  have hX := X_rowOf s hs hij E.a (E.B c)
  have key : ∀ p : V × V, (Rg K π (E.ctr s (some c)) (E.vc (some c)) p ∧
      Rg K π (E.ctr s none) (E.vc none) p) ↔ ∃ g, π g = 0 ∧ ((E.ctr s (some c)).1 + g, (E.ctr s (some c)).2) = p := by
    intro p
    obtain ⟨k, hk⟩ := h.line c
    have e2 : (E.ctr s (some c)).2 = (E.ctr s none).2 - ((s E.i - s E.j)⁻¹ * k) • E.w := by
      simp only [Ex.ctr, rowOf, hk, mul_smul, smul_sub, smul_add]; abel
    have e1 : (E.ctr s (some c)).1 = (E.ctr s none).1 + (s E.i * ((s E.i - s E.j)⁻¹ * k)) • E.w := by
      simp only [Ex.ctr, rowOf, hk, mul_smul, smul_sub, smul_add]; abel
    constructor
    · rintro ⟨⟨a, b, h1, h2⟩, ⟨a', b', h3, h4⟩⟩
      have h5 : b • (E.A c - E.a) = 0 := h.meet c b b' (by rw [Ex.cl, Ex.cl, ← h2, ← h4])
      have h6 := h.cross c a (a' - s E.i * ((s E.i - s E.j)⁻¹ * k)) (by
        rw [← sub_eq_zero, ← map_sub]
        rw [← sub_eq_zero.2 (h3.trans h1.symm), ← map_sub]
        congr 1
        rw [e1]; simp only [Ex.vc, sub_smul]; abel)
      refine ⟨p.1 - (E.ctr s (some c)).1, ?_, Prod.ext (by simp) ?_⟩
      · have : p.1 - (E.ctr s (some c)).1 = (p.1 - (E.ctr s none).1 - a' • E.w) +
            (a' - s E.i * ((s E.i - s E.j)⁻¹ * k)) • E.w := by rw [e1, sub_smul]; abel
        rw [this, map_add, h6, add_zero]; exact h3
      · simp only [h2, Ex.vc, h5, add_zero]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨⟨0, 0, by simpa using hg, by simp⟩, ⟨s E.i * ((s E.i - s E.j)⁻¹ * k),
        -((s E.i - s E.j)⁻¹ * k), ?_, ?_⟩⟩
      · rw [← hg]; congr 1; simp only [e1, Ex.vc]; abel
      · simp only [e2, Ex.vc, neg_smul]; abel
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun g _ => ((E.ctr s (some c)).1 + g, (E.ctr s (some c)).2)) ?_ ?_ ?_ ?_
  · intro g hg; simp only [mem_filter, mem_univ, true_and] at hg ⊢; exact (key _).2 ⟨g, hg, rfl⟩
  · intro g _ g' _ e; exact add_left_cancel (Prod.mk.inj e).1
  · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨g, hg, e⟩ := (key p).1 hp
    exact ⟨g, by simpa using hg, e⟩
  · intro g _
    have x1 : X s E.i ((E.ctr s (some c)).1 + g, (E.ctr s (some c)).2) = E.a + g := by
      rw [← hX.1]; simp only [X, Ex.ctr]; abel
    have x2 : X s E.j ((E.ctr s (some c)).1 + g, (E.ctr s (some c)).2) = E.B c + g := by
      conv_rhs => rw [← hX.2]
      simp only [X, Ex.ctr]; abel
    rw [x1, x2]; rfl

open Classical in
/-- All crossings of an exchange together. -/
theorem telescope (π : V →+ P) (s : I → K) (E : Ex V I ι) (h : E.Ok s π) (f : V → V → ℤ) :
    ∑ c, ∑ g : V, (if π g = 0 then cr f (E.a + g) (E.B c + g) (E.A c - E.a) E.w else 0) =
      ∑ c, (orb π f (E.A c) (E.B c + E.w) - orb π f (E.A c) (E.B c)) := by
  have h1 : ∑ c, orb π f E.a (E.B c + E.w) = ∑ c, orb π f E.a (E.B c) := by
    rw [← Equiv.sum_comp E.nx (fun c => orb π f E.a (E.B c))]
    exact Finset.sum_congr rfl fun c _ => by rw [h.step]
  have h2 : ∀ c, ∑ g : V, (if π g = 0 then cr f (E.a + g) (E.B c + g) (E.A c - E.a) E.w else 0) =
      (orb π f (E.A c) (E.B c + E.w) - orb π f (E.A c) (E.B c)) -
      (orb π f E.a (E.B c + E.w) - orb π f E.a (E.B c)) := by
    intro c
    unfold orb
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    split
    · simp only [cr]
      rw [show E.a + g + (E.A c - E.a) = E.A c + g by abel,
        show E.B c + g + E.w = E.B c + E.w + g by abel]
      ring
    · ring
  rw [Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_sub_distrib, Finset.sum_sub_distrib (f := fun c => orb π f E.a (E.B c + E.w)), h1]
  ring

/-! ### Many exchanges -/

variable [Fintype Ξ] [LinearOrder I]

structure Good (s : I → K) (π : V →+ P) (E : Ξ → Ex V I ι) : Prop where
  ok : ∀ ξ, (E ξ).Ok s π
  lt : ∀ ξ, (E ξ).i < (E ξ).j
  far : ∀ ξ ξ' o o' (y y' : K), (E ξ).cl s o y = (E ξ').cl s o' y' → ξ = ξ'

variable {s : I → K} {π : V →+ P} {E : Ξ → Ex V I ι}

theorem Good.same (G : Good s π E) {ξ ξ' o o' x}
    (h : Rg K π ((E ξ).ctr s o) ((E ξ).vc o) x) (h' : Rg K π ((E ξ').ctr s o') ((E ξ').vc o') x) :
    ξ = ξ' := by
  obtain ⟨_, b, _, h1⟩ := h
  obtain ⟨_, b', _, h2⟩ := h'
  exact G.far ξ ξ' o o' b b' (h1.symm.trans h2)

theorem Good.same' (G : Good s π E) {ξ c c' x}
    (h : Rg K π ((E ξ).ctr s (some c)) ((E ξ).vc (some c)) x)
    (h' : Rg K π ((E ξ).ctr s (some c')) ((E ξ).vc (some c')) x) : c = c' := by
  obtain ⟨_, b, _, h1⟩ := h
  obtain ⟨_, b', _, h2⟩ := h'
  exact (G.ok ξ).apart c c' b b' (h1.symm.trans h2)

def shears (G : Good s π E) : Shears K V I (Ξ × Option ι) where
  fib l := (E l.1).fb l.2
  R l := Rg K π ((E l.1).ctr s l.2) ((E l.1).vc l.2)
  w l := (E l.1).vc l.2
  closed _ _ h c d := h.closed c d
  disj := by
    rintro ⟨ξ, o⟩ ⟨ξ', o'⟩ p hf h h'
    obtain rfl := G.same h h'
    rcases o with _ | c <;> rcases o' with _ | c'
    · rfl
    · exact absurd hf (G.lt ξ).ne'
    · exact absurd hf (G.lt ξ).ne
    · rw [G.same' h h']

theorem effect (hs : Function.Injective s) (G : Good s π E) (i j : I) (hij : i < j) (f : V → V → ℤ) :
    ∑ p : V × V, f (X s i p + (shears G).phi i p) (X s j p + (shears G).phi j p) =
      ∑ p : V × V, f (X s i p) (X s j p) +
      ∑ ξ, if (E ξ).i = i ∧ (E ξ).j = j then
        ∑ c, (orb π f ((E ξ).A c) ((E ξ).B c + (E ξ).w) - orb π f ((E ξ).A c) ((E ξ).B c)) else 0 := by
  classical
  rw [(shears G).total s hs i j hij.ne f]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  have inner : ∀ o, (∑ m, if (shears G).fib (ξ, o) = i ∧ (shears G).fib m = j then
      ∑ p : V × V, (if (shears G).R (ξ, o) p ∧ (shears G).R m p then
        cr f (X s i p) (X s j p) ((shears G).w (ξ, o)) ((shears G).w m) else 0) else 0) =
      match o with
      | none => 0
      | some c => if (E ξ).i = i ∧ (E ξ).j = j then ∑ g : V, (if π g = 0 then
          cr f ((E ξ).a + g) ((E ξ).B c + g) ((E ξ).A c - (E ξ).a) (E ξ).w else 0) else 0 := by
    intro o
    have z : ∀ m, m ≠ (ξ, none) ∨ o = none → (if (shears G).fib (ξ, o) = i ∧ (shears G).fib m = j then
      ∑ p : V × V, (if (shears G).R (ξ, o) p ∧ (shears G).R m p then
        cr f (X s i p) (X s j p) ((shears G).w (ξ, o)) ((shears G).w m) else 0) else 0) = 0 := by
      rintro ⟨ξ', o'⟩ hm
      refine ite_eq_right_iff.2 fun hf => Finset.sum_eq_zero fun p _ => ite_eq_right fun hp => ?_
      obtain rfl := G.same hp.1 hp.2
      have l := G.lt ξ
      obtain ⟨f1, f2⟩ := hf
      rcases o with _ | c <;> rcases o' with _ | c' <;> simp only [shears, Ex.fb] at f1 f2
      · exact hij.ne (f1.symm.trans f2)
      · rw [f1, f2] at l; exact absurd l hij.asymm
      · simp at hm
      · exact hij.ne (f1.symm.trans f2)
    rcases o with _ | c
    · exact Finset.sum_eq_zero fun m _ => z m (.inr rfl)
    · rw [Finset.sum_eq_single (ξ, none) (fun m _ hm => z m (.inl hm)) (by simp)]
      by_cases hf : (E ξ).i = i ∧ (E ξ).j = j
      · obtain ⟨rfl, rfl⟩ := hf
        have := crossing s hs π (E ξ) hij.ne (G.ok ξ) c f
        simp only [shears, Ex.fb, and_self, ite_true]
        exact this
      · simp only [shears, Ex.fb, hf, ite_false]
  refine (Finset.sum_congr rfl fun o _ => (show _ = _ by convert inner o)).trans ?_
  rw [Fintype.sum_option, zero_add]
  by_cases hf : (E ξ).i = i ∧ (E ξ).j = j
  · simp only [hf, and_self, ite_true]
    exact telescope π s (E ξ) (G.ok ξ) f
  · simp [hf]

end Every
