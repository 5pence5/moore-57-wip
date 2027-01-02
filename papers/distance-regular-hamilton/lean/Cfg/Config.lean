import Mathlib

/-!
# Homogeneous coherent configurations as colourings of ordered pairs

`Coherent c`: the colouring `c` of ordered pairs is a homogeneous coherent configuration.
`Inv c M`: the matrix `M` is constant on colours. Such matrices form an algebra.
-/

open Finset Matrix
open scoped Classical

namespace Cfg

set_option linter.unusedSectionVars false

variable {V ι : Type} [Fintype V]

/-- The colour classes of `c` form a homogeneous coherent configuration. -/
structure Coherent (c : V → V → ι) : Prop where
  diag : ∀ x y, c x x = c y y
  off_diag : ∀ x y z, c x y = c z z → x = y
  swap : ∀ x y x' y', c x y = c x' y' → c y x = c y' x'
  count : ∀ x y x' y', c x y = c x' y' → ∀ i j,
    (univ.filter fun z => c x z = i ∧ c z y = j).card =
      (univ.filter fun z => c x' z = i ∧ c z y' = j).card

/-- The matrix `M` depends only on the colour of the pair. -/
def Inv (c : V → V → ι) (M : Matrix V V ℝ) : Prop :=
  ∀ x y x' y', c x y = c x' y' → M x y = M x' y'

variable {c : V → V → ι}

theorem Inv.exists_fun {M : Matrix V V ℝ} (h : Inv c M) : ∃ m : ι → ℝ, ∀ x y, M x y = m (c x y) := by
  have hf : Function.FactorsThrough (fun p : V × V => M p.1 p.2) (fun p => c p.1 p.2) :=
    fun p q hpq => h _ _ _ _ hpq
  exact ⟨Function.extend (fun p : V × V => c p.1 p.2) (fun p => M p.1 p.2) 0,
    fun x y => (hf.extend_apply 0 (x, y)).symm⟩

theorem Coherent.sum_eq (hc : Coherent c) {x y x' y' : V} (h : c x y = c x' y')
    (F : ι → ι → ℝ) : ∑ z, F (c x z) (c z y) = ∑ z, F (c x' z) (c z y') := by
  have key : (univ : Finset V).val.map (fun z => (c x z, c z y)) =
      (univ : Finset V).val.map (fun z => (c x' z, c z y')) := by
    ext p
    have := hc.count x y x' y' h p.1 p.2
    rw [Multiset.count_map, Multiset.count_map]
    simp only [Finset.card_def, Finset.filter_val] at this
    have e : ∀ u v, (fun z => p = (c u z, c z v)) = fun z => c u z = p.1 ∧ c z v = p.2 := by
      intro u v; funext z; rw [Prod.ext_iff]; exact propext ⟨fun h => ⟨h.1.symm, h.2.symm⟩,
        fun h => ⟨h.1.symm, h.2.symm⟩⟩
    rw [Multiset.filter_congr (q := fun z => c x z = p.1 ∧ c z y = p.2)
        fun z _ => iff_of_eq (congrFun (e x y) z),
      Multiset.filter_congr (q := fun z => c x' z = p.1 ∧ c z y' = p.2)
        fun z _ => iff_of_eq (congrFun (e x' y') z)]
    exact this
  have := congrArg (fun s => (s.map fun p : ι × ι => F p.1 p.2).sum) key
  simp only [Multiset.map_map] at this
  exact this

theorem Inv.add {M N : Matrix V V ℝ} (hM : Inv c M) (hN : Inv c N) : Inv c (M + N) :=
  fun x y x' y' h => by simp [hM x y x' y' h, hN x y x' y' h]

theorem Inv.sub {M N : Matrix V V ℝ} (hM : Inv c M) (hN : Inv c N) : Inv c (M - N) :=
  fun x y x' y' h => by simp [hM x y x' y' h, hN x y x' y' h]

theorem Inv.smul {M : Matrix V V ℝ} (a : ℝ) (hM : Inv c M) : Inv c (a • M) :=
  fun x y x' y' h => by simp [hM x y x' y' h]

theorem Coherent.inv_one (hc : Coherent c) : Inv c (1 : Matrix V V ℝ) := by
  intro x y x' y' h
  by_cases hxy : x = y
  · subst hxy
    have : x' = y' := hc.off_diag x' y' x h.symm
    subst this; simp
  · have : x' ≠ y' := by
      rintro rfl; exact hxy (hc.off_diag x y x' h)
    simp [hxy, this]

theorem Coherent.inv_mul (hc : Coherent c) {M N : Matrix V V ℝ} (hM : Inv c M) (hN : Inv c N) :
    Inv c (M * N) := by
  obtain ⟨m, hm⟩ := hM.exists_fun
  obtain ⟨n, hn⟩ := hN.exists_fun
  intro x y x' y' h
  simp only [Matrix.mul_apply, hm, hn]
  exact hc.sum_eq h fun i j => m i * n j

theorem Coherent.inv_pow (hc : Coherent c) {M : Matrix V V ℝ} (hM : Inv c M) (k : ℕ) :
    Inv c (M ^ k) := by
  induction k with
  | zero => simpa using hc.inv_one
  | succ k ih => rw [pow_succ]; exact hc.inv_mul ih hM

theorem Coherent.row_sum (hc : Coherent c) {M : Matrix V V ℝ} (hM : Inv c M) (x x' : V) :
    ∑ z, M x z = ∑ z, M x' z := by
  obtain ⟨m, hm⟩ := hM.exists_fun
  simp only [hm]
  exact hc.sum_eq (hc.diag x x') fun i _ => m i

/-- Matrices constant on colours, as a subspace. -/
def invSub (c : V → V → ι) : Submodule ℝ (Matrix V V ℝ) where
  carrier := {M | Inv c M}
  add_mem' := Inv.add
  zero_mem' := fun _ _ _ _ _ => rfl
  smul_mem' := fun a _ h => h.smul a

/-- The inverse of an invertible matrix constant on colours is constant on colours. -/
theorem Coherent.inv_inv (hc : Coherent c) {S : Matrix V V ℝ} (hS : Inv c S) (hu : IsUnit S.det) :
    Inv c S⁻¹ := by
  let L : invSub c →ₗ[ℝ] invSub c :=
    { toFun := fun X => ⟨S * X.1, hc.inv_mul hS X.2⟩
      map_add' := fun X Y => Subtype.ext (by simp [Matrix.mul_add])
      map_smul' := fun a X => Subtype.ext (by simp) }
  have hinj : Function.Injective L := by
    intro X Y h
    have h' : S * X.1 = S * Y.1 := congrArg Subtype.val h
    apply Subtype.ext
    have := congrArg (S⁻¹ * ·) h'
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu] using this
  obtain ⟨T, hT⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨1, hc.inv_one⟩
  have hT' : S * T.1 = 1 := congrArg Subtype.val hT
  rw [Matrix.inv_eq_right_inv hT']
  exact T.2

end Cfg
