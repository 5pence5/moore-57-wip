import Mathlib

/-!
# Theorem 4.1: lattices on which an operator has two eigenvalues
-/

open Module

namespace RulingOut
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

theorem free_sub {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (N : Submodule R M) : Module.Free R N :=
  Module.Free.of_basis (N.basisOfPid (Module.Free.chooseBasis R M)).2

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- Split a surjection onto a free module. -/
theorem exists_split {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Free R N] (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    ∃ (σ : N →ₗ[R] M) (e : (LinearMap.ker f × N) ≃ₗ[R] M), (∀ y, f (σ y) = y) ∧
      ∀ x, e x = (x.1 : M) + σ x.2 := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hσ' : ∀ y, f (σ y) = y := fun y => LinearMap.congr_fun hσ y
  let g : (LinearMap.ker f × N) →ₗ[R] M := (LinearMap.ker f).subtype.coprod σ
  have hg : Function.Bijective g := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ h
      have h' : (x : M) + σ y = 0 := h
      have hy : y = 0 := by
        have := congrArg f h'
        rwa [map_add, LinearMap.mem_ker.1 x.2, hσ', zero_add, map_zero] at this
      subst hy
      rw [map_zero, add_zero] at h'
      exact Prod.ext (Subtype.ext h') rfl
    · intro m
      exact ⟨(⟨m - σ (f m), by rw [LinearMap.mem_ker, map_sub, hσ', sub_self]⟩, f m), sub_add_cancel _ _⟩
  exact ⟨σ, LinearEquiv.ofBijective g hg, hσ', fun _ => rfl⟩

variable {Y : Type*} [AddCommGroup Y] [Module R Y] [Module.Free R Y] [Module.Finite R Y]

/-- **Normal form.** If `(B - r)(B - s) = 0` on a lattice, then the lattice is a direct sum of lines on
which `B` is `r`, lines on which `B` is `s`, and planes on which `B` is `[r, d; 0, s]`. -/
theorem normal_form {B : Y →ₗ[R] Y} {r s : R} (hB : ∀ y, B (B y) = (r + s) • B y - (r * s) • y) :
    ∃ (f n g : ℕ) (b : Basis (Fin f ⊕ Fin g ⊕ Fin n) R Y) (φ : Fin n ↪ Fin f) (d : Fin n → R),
      (∀ i, B (b (.inl i)) = r • b (.inl i)) ∧ (∀ i, B (b (.inr (.inl i))) = s • b (.inr (.inl i))) ∧
      ∀ i, B (b (.inr (.inr i))) = s • b (.inr (.inr i)) + d i • b (.inl (φ i)) := by
  let T : Y →ₗ[R] Y := B - r • LinearMap.id
  let E := LinearMap.ker T
  let W := LinearMap.range T
  have hE : Module.Free R E := free_sub _
  have hW : Module.Free R W := free_sub _
  have Ee : ∀ e : E, B e = r • (e : Y) := fun e => sub_eq_zero.1 (LinearMap.mem_ker.1 e.2)
  obtain ⟨σ, e₁, -, h₁⟩ := exists_split T.rangeRestrict T.surjective_rangeRestrict
  have hk : LinearMap.ker T.rangeRestrict = E := LinearMap.ker_rangeRestrict T
  -- `B - s` maps into `E`
  let δ : W →ₗ[R] E := ((B - s • LinearMap.id) ∘ₗ σ).codRestrict E fun w => by
    rw [LinearMap.mem_ker]
    change B (B (σ w) - s • σ w) - r • (B (σ w) - s • σ w) = 0
    rw [map_sub, hB, map_smul]; module
  have hδ : ∀ w, B (σ w) = s • σ w + (δ w : Y) := fun w => by
    change _ = s • σ w + (B (σ w) - s • σ w); abel
  have hN : Module.Free R (LinearMap.range δ) := free_sub _
  have hK : Module.Free R (LinearMap.ker δ) := free_sub _
  have hK' : Module.Free R (LinearMap.ker δ.rangeRestrict) := free_sub _
  obtain ⟨τ, e₂, hτ, h₂⟩ := exists_split δ.rangeRestrict δ.surjective_rangeRestrict
  obtain ⟨n, S⟩ := Submodule.smithNormalForm (finBasis R E) (LinearMap.range δ)
  let bK := finBasis R (LinearMap.ker δ.rangeRestrict)
  let bE : Basis _ R (LinearMap.ker T.rangeRestrict) := S.bM.map (LinearEquiv.ofEq _ _ hk.symm)
  let b := (bE.prod ((bK.prod S.bN).map e₂)).map e₁
  have b1 : ∀ i, b (.inl i) = (S.bM i : Y) := fun i => by simp [b, h₁, bE]
  have b2 : ∀ i, b (.inr (.inl i)) = σ (bK i : W) := fun i => by simp [b, h₁, h₂]
  have b3 : ∀ i, b (.inr (.inr i)) = σ (τ (S.bN i)) := fun i => by simp [b, h₁, h₂]
  refine ⟨_, n, _, b, S.f, S.a, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [b1, Ee]
  · rw [b2, hδ]
    have : δ (bK i : W) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 (bK i).2)
    rw [this, Submodule.coe_zero, add_zero]
  · rw [b3, b1, hδ]
    have h1 : δ (τ (S.bN i)) = (S.bN i : E) := congrArg Subtype.val (hτ (S.bN i))
    rw [h1, S.snf i]; rfl

/-- **Theorem 4.1.** Suppose also that every element of `R` is a unit or a multiple of `r - s` (so for
`R = Z_p`, that `r - s` is `p` times a unit, or a unit). Then the numbers `d` can be taken to be 0 or 1.
So the lattice is determined by three numbers, the ranks of the eigenspaces and the number of ones. -/
theorem normal_form_local {B : Y →ₗ[R] Y} {r s : R}
    (hB : ∀ y, B (B y) = (r + s) • B y - (r * s) • y) (hp : ∀ d : R, IsUnit d ∨ r - s ∣ d) :
    ∃ (f n g : ℕ) (b : Basis (Fin f ⊕ Fin g ⊕ Fin n) R Y) (φ : Fin n ↪ Fin f) (ε : Fin n → R),
      (∀ i, ε i = 0 ∨ ε i = 1) ∧
      (∀ i, B (b (.inl i)) = r • b (.inl i)) ∧ (∀ i, B (b (.inr (.inl i))) = s • b (.inr (.inl i))) ∧
      ∀ i, B (b (.inr (.inr i))) = s • b (.inr (.inr i)) + ε i • b (.inl (φ i)) := by
  classical
  obtain ⟨f, n, g, b, φ, d, h1, h2, h3⟩ := normal_form hB
  have hα : ∀ i, ∃ (u : Rˣ) (α ε : R), (ε = 0 ∨ ε = 1) ∧ d i + (r - s) * α = ε * u := by
    intro i
    rcases hp (d i) with ⟨u, hu⟩ | ⟨c, hc⟩
    · exact ⟨u, 0, 1, Or.inr rfl, by rw [hu]; ring⟩
    · exact ⟨1, -c, 0, Or.inl rfl, by rw [hc]; ring⟩
  choose u α ε hε hd using hα
  -- scale the eigenvectors of `r`, then add multiples of them to the other vectors
  let v : Fin f ⊕ Fin g ⊕ Fin n → Rˣ := Sum.elim (Function.extend φ u 1) fun _ => 1
  let b' := b.unitsSMul v
  have hv : ∀ i, b' (.inl (φ i)) = (u i : R) • b (.inl (φ i)) := fun i => by
    rw [Basis.unitsSMul_apply]
    change Function.extend φ u 1 (φ i) • _ = _
    rw [φ.injective.extend_apply]; rfl
  have hw : ∀ j, b' (.inr j) = b (.inr j) := fun j => by
    rw [Basis.unitsSMul_apply]; exact one_smul _ _
  let D : Y →ₗ[R] Y := b.constr R (Sum.elim 0 (Sum.elim 0 fun i => α i • b (.inl (φ i))))
  have D1 : ∀ i, D (b (.inl i)) = 0 := fun i => by simp [D]
  have D2 : ∀ i, D (b (.inr (.inl i))) = 0 := fun i => by simp [D]
  have D3 : ∀ i, D (b (.inr (.inr i))) = α i • b (.inl (φ i)) := fun i => by simp [D]
  have DD : D ∘ₗ D = 0 := b.ext fun i => by
    rcases i with i | i | i <;> simp [D1, D2, D3]
  have DS : ∀ (f : Y →ₗ[R] Y) (c : Rˣ) (y : Y), f (c • y) = c • f y := fun f c y => map_smul f (c : R) y
  let S : Y ≃ₗ[R] Y := LinearEquiv.ofLinearMap (LinearMap.id + D) (LinearMap.id - D)
    (by rw [LinearMap.add_comp, LinearMap.comp_sub, LinearMap.comp_sub, DD]; simp)
    (by rw [LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_add, DD]; simp)
  have hS : ∀ y, S y = y + D y := fun _ => rfl
  have e1 : ∀ i, (b'.map S) (.inl i) = b' (.inl i) := fun i => by
    rw [Basis.map_apply, hS, Basis.unitsSMul_apply, DS, D1, smul_zero, add_zero]
  have e2 : ∀ i, (b'.map S) (.inr (.inl i)) = b (.inr (.inl i)) := fun i => by
    rw [Basis.map_apply, hS, hw, D2, add_zero]
  have e3 : ∀ i, (b'.map S) (.inr (.inr i)) = b (.inr (.inr i)) + α i • b (.inl (φ i)) := fun i => by
    rw [Basis.map_apply, hS, hw, D3]
  refine ⟨f, n, g, b'.map S, φ, ε, hε, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [e1, Basis.unitsSMul_apply, DS, h1, smul_comm]
  · rw [e2, h2]
  · rw [e3, e1, hv, map_add, map_smul, h3, h1, smul_smul (ε i), ← hd]; module

end RulingOut
