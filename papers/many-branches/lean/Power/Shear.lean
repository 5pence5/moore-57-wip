/-
Shears of the linear array `x_i = u + s_i v` over a field of characteristic two.
`Shears.total` is formula (1) of the note, for any number of shears.
-/
import Mathlib

open Finset
set_option linter.unusedSectionVars false

namespace Power

variable {K V I : Type} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]

include K in
theorem dbl (x : V) : x + x = 0 := by
  have : ((1 : K) + 1) • x = 0 := by rw [CharTwo.add_self_eq_zero, zero_smul]
  simpa [add_smul] using this

include K in
theorem add_add_self (x y : V) : x + y + y = x := by rw [add_assoc, dbl (K := K), add_zero]

/-- The leaf of row `(u, v)` in fibre `i`. -/
def X (s : I → K) (i : I) (p : V × V) : V := p.1 + s i • p.2

/-- A family of shears: `R l` is a set of rows, fibre `fib l` is shifted by `w l` there. -/
structure Shears (K V I L : Type) [Field K] [AddCommGroup V] [Module K V] where
  fib : L → I
  R : L → V × V → Prop
  w : L → V
  closed : ∀ l p, R l p → ∀ c d : K, R l (p.1 + c • w l, p.2 + d • w l)
  disj : ∀ l m p, fib l = fib m → R l p → R m p → l = m

variable {L : Type} [Fintype L] (H : Shears K V I L)

open Classical in
/-- The total shift of fibre `i` in row `p`. -/
noncomputable def Shears.phi (i : I) (p : V × V) : V :=
  ∑ l, if H.fib l = i ∧ H.R l p then H.w l else 0

open Classical in
theorem Shears.phi_apply (i : I) (p : V × V) (G : V → ℤ) :
    G (H.phi i p) = G 0 + ∑ l, if H.fib l = i ∧ H.R l p then G (H.w l) - G 0 else 0 := by
  by_cases h : ∃ l, H.fib l = i ∧ H.R l p
  · obtain ⟨l, hl, hp⟩ := h
    have u : ∀ m, m ≠ l → ¬(H.fib m = i ∧ H.R m p) := fun m hm h =>
      hm (H.disj m l p (h.1.trans hl.symm) h.2 hp)
    have e1 : H.phi i p = H.w l := by
      unfold phi
      rw [Finset.sum_eq_single l (fun m _ hm => ite_eq_right (u m hm)) (by simp), ite_eq_left ⟨hl, hp⟩]
    rw [e1, Finset.sum_eq_single l (fun m _ hm => ite_eq_right (u m hm)) (by simp), ite_eq_left ⟨hl, hp⟩]
    ring
  · have u : ∀ m, ¬(H.fib m = i ∧ H.R m p) := fun m hm => h ⟨m, hm⟩
    simp [phi, u]

/-- The four corners of a crossing. -/
def cr (f : V → V → ℤ) (a b w w' : V) : ℤ := f (a + w) (b + w') - f (a + w) b - f a (b + w') + f a b

variable [Fintype V] (s : I → K) (hs : Function.Injective s)

include hs in
omit [Fintype V] in
theorem move (i j : I) (hij : i ≠ j) (p : V × V) (w : V) :
    X s i (p.1 + (s j * (s i + s j)⁻¹) • w, p.2 + (s i + s j)⁻¹ • w) = X s i p + w ∧
    X s j (p.1 + (s j * (s i + s j)⁻¹) • w, p.2 + (s i + s j)⁻¹ • w) = X s j p := by
  have h0 : s i + s j ≠ 0 := fun h => hij (hs (CharTwo.add_eq_zero.1 h))
  constructor
  · have : (s j * (s i + s j)⁻¹) + s i * (s i + s j)⁻¹ = 1 := by field_simp; ring
    simp only [X, smul_add, smul_smul]
    calc _ = p.1 + s i • p.2 + ((s j * (s i + s j)⁻¹) + s i * (s i + s j)⁻¹) • w := by
          rw [add_smul]; abel
      _ = _ := by rw [this, one_smul]
  · simp only [X, smul_add, smul_smul]
    calc _ = p.1 + s j • p.2 + ((s j * (s i + s j)⁻¹) • w + (s j * (s i + s j)⁻¹) • w) := by abel
      _ = _ := by rw [dbl (K := K), add_zero]

open Classical in
include hs in
/-- A single shear does not change the pairs covered in fibres `i`, `j`. -/
theorem shear_one (i j : I) (hij : i ≠ j) (R : V × V → Prop) (w : V)
    (hR : ∀ p, R p → ∀ c d : K, R (p.1 + c • w, p.2 + d • w)) (f : V → V → ℤ) :
    ∑ p : V × V, (if R p then f (X s i p + w) (X s j p) - f (X s i p) (X s j p) else 0) = 0 := by
  let c := s j * (s i + s j)⁻¹
  let d := (s i + s j)⁻¹
  let e : V × V → V × V := fun p => (p.1 + c • w, p.2 + d • w)
  have ee : ∀ p, e (e p) = p := fun p =>
    Prod.ext (add_add_self (K := K) _ _) (add_add_self (K := K) _ _)
  have h : ∑ p : V × V, (if R p then f (X s i p + w) (X s j p) else 0) =
      ∑ p : V × V, (if R p then f (X s i p) (X s j p) else 0) := by
    refine Fintype.sum_bijective e (Function.Involutive.bijective ee) _ _ fun p => ?_
    have m := move s hs i j hij p w
    have r : R (e p) ↔ R p := ⟨fun h => by have := hR _ h c d; rwa [show (((e p).1 + c • w, (e p).2 + d • w) : V × V) = e (e p) from rfl, ee] at this, fun h => hR p h c d⟩
    simp only [r]
    rw [show X s i (e p) = _ from m.1, show X s j (e p) = _ from m.2]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h
  split <;> simp

open Classical in
include hs in
theorem Shears.total (i j : I) (hij : i ≠ j) (f : V → V → ℤ) :
    ∑ p : V × V, f (X s i p + H.phi i p) (X s j p + H.phi j p) =
      ∑ p : V × V, f (X s i p) (X s j p) +
      ∑ l, ∑ m, if H.fib l = i ∧ H.fib m = j then
        ∑ p : V × V, (if H.R l p ∧ H.R m p then cr f (X s i p) (X s j p) (H.w l) (H.w m) else 0)
        else 0 := by
  have pt : ∀ p : V × V, f (X s i p + H.phi i p) (X s j p + H.phi j p) = f (X s i p) (X s j p)
      + (∑ l, if H.fib l = i then (if H.R l p then f (X s i p + H.w l) (X s j p) - f (X s i p) (X s j p) else 0) else 0)
      + (∑ m, if H.fib m = j then (if H.R m p then f (X s i p) (X s j p + H.w m) - f (X s i p) (X s j p) else 0) else 0)
      + ∑ l, ∑ m, if H.fib l = i ∧ H.fib m = j then
        (if H.R l p ∧ H.R m p then cr f (X s i p) (X s j p) (H.w l) (H.w m) else 0) else 0 := by
    intro p
    have h1 := H.phi_apply i p fun z => f (X s i p + z) (X s j p + H.phi j p)
    have h2 := fun z => H.phi_apply j p fun y => f (X s i p + z) (X s j p + y)
    have h3 := h2 0
    simp only [add_zero] at h1 h2 h3
    have h4 : ∀ l, (if H.fib l = i ∧ H.R l p then f (X s i p + H.w l) (X s j p + H.phi j p) -
        f (X s i p) (X s j p + H.phi j p) else 0) =
        (if H.fib l = i then (if H.R l p then f (X s i p + H.w l) (X s j p) - f (X s i p) (X s j p) else 0) else 0)
        + ∑ m, if H.fib l = i ∧ H.fib m = j then
        (if H.R l p ∧ H.R m p then cr f (X s i p) (X s j p) (H.w l) (H.w m) else 0) else 0 := by
      intro l
      by_cases a : H.fib l = i <;> by_cases b : H.R l p
      · simp only [a, b, true_and, ite_true, and_self]
        rw [h2, h3, add_sub_add_comm, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases a : H.fib m = j <;> by_cases b : H.R m p <;> simp [a, b, cr]
        ring
      all_goals simp [a, b]
    rw [h1, Finset.sum_congr rfl fun l _ => h4 l, Finset.sum_add_distrib, h3]
    have h5 : (∑ l, if H.fib l = j ∧ H.R l p then f (X s i p) (X s j p + H.w l) - f (X s i p) (X s j p) else 0) =
      ∑ m, if H.fib m = j then (if H.R m p then f (X s i p) (X s j p + H.w m) - f (X s i p) (X s j p) else 0) else 0 :=
      Finset.sum_congr rfl fun m _ => by by_cases a : H.fib m = j <;> by_cases b : H.R m p <;> simp [a, b]
    rw [h5]; ring
  rw [Finset.sum_congr rfl fun p _ => pt p]
  simp only [Finset.sum_add_distrib]
  have z1 : ∑ p : V × V, (∑ l, if H.fib l = i then (if H.R l p then f (X s i p + H.w l) (X s j p) - f (X s i p) (X s j p) else 0) else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases a : H.fib l = i
    · simp only [a, ite_true]; exact shear_one s hs i j hij _ _ (H.closed l) f
    · simp [a]
  have z2 : ∑ p : V × V, (∑ m, if H.fib m = j then (if H.R m p then f (X s i p) (X s j p + H.w m) - f (X s i p) (X s j p) else 0) else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases a : H.fib l = j
    · simp only [a, ite_true]; exact shear_one s hs j i hij.symm _ _ (H.closed l) fun x y => f y x
    · simp [a]
  rw [z1, z2, add_zero, add_zero]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases a : H.fib l = i ∧ H.fib m = j <;> simp [a]

omit [Fintype V] in
/-- Every class still contains every leaf once. -/
theorem Shears.bij (i : I) (v : V) :
    Function.Bijective fun u => X s i (u, v) + H.phi i (u, v) := by
  classical
  have inv : Function.Involutive fun u => u + H.phi i (u, v) := by
    intro u
    by_cases h : ∃ l, H.fib l = i ∧ H.R l (u, v)
    · obtain ⟨l, hl, hp⟩ := h
      have e : ∀ p, H.R l p → H.phi i p = H.w l := fun p hp => by
        unfold phi
        rw [Finset.sum_eq_single l (fun m _ hm => ite_eq_right fun h =>
          hm (H.disj m l p (h.1.trans hl.symm) h.2 hp)) (by simp), ite_eq_left ⟨hl, hp⟩]
      have h2 := H.closed l _ hp 1 0
      simp only [one_smul, zero_smul, add_zero] at h2
      simp only [e _ hp]
      rw [e _ h2, add_add_self (K := K)]
    · have e : H.phi i (u, v) = 0 := by
        unfold phi
        exact Finset.sum_eq_zero fun l _ => ite_eq_right fun hl => h ⟨l, hl⟩
      simp [e]
  have := (Equiv.addRight (s i • v)).bijective.comp inv.bijective
  convert this using 2 with u
  simp only [X, Function.comp, Equiv.coe_addRight]; abel

end Power
