import CriticalGroup.Extension

/-!
# The critical group of a matrix with two eigenvalues

`L` is any linear map of `R^n` with column sums zero and `(L - r)(L - s) = μ J`, where `μ` is a unit
of the principal ideal domain `R`. It need not be symmetric.
-/

open Module

namespace CriticalGroup
variable {R : Type*} [CommRing R] {n : Type*} [Fintype n]

/-- The sum of the coordinates. -/
def total (R n : Type*) [CommRing R] [Fintype n] : (n → R) →ₗ[R] R := ∑ i, LinearMap.proj i

theorem total_apply (x : n → R) : total R n x = ∑ i, x i := by simp [total]

/-- The vectors with coordinate sum zero. -/
abbrev Aug (R n : Type*) [CommRing R] [Fintype n] : Submodule R (n → R) := LinearMap.ker (total R n)

/-- The critical group of `L`: sum-zero vectors modulo the image of `L`. -/
abbrev Crit (L : (n → R) →ₗ[R] (n → R)) := Aug R n ⧸ (LinearMap.range L).comap (Aug R n).subtype

/-- The hypotheses: column sums zero, and `L² - (r+s) L + r s = μ J`. -/
structure Quad (L : (n → R) →ₗ[R] (n → R)) (r s μ : R) : Prop where
  sum : ∀ x, total R n (L x) = 0
  quad : ∀ x, L (L x) = (r + s) • L x - (r * s) • x + (μ * total R n x) • 1

theorem total_single [DecidableEq n] (j : n) : total R n (Pi.single j 1) = 1 := by simp [total_apply]

theorem total_surjective [Nonempty n] : Function.Surjective (total R n) := fun c => by
  classical
  obtain ⟨j⟩ := ‹Nonempty n›
  exact ⟨c • Pi.single j 1, by rw [map_smul, total_single, smul_eq_mul, mul_one]⟩

namespace Quad
variable {L : (n → R) →ₗ[R] (n → R)} {r s μ : R} (H : Quad L r s μ)
include H

/-- `L` on the sum-zero vectors. -/
def onAug : Aug R n →ₗ[R] Aug R n :=
  (L ∘ₗ (Aug R n).subtype).codRestrict _ fun _ => LinearMap.mem_ker.2 (H.sum _)

theorem onAug_coe (y : Aug R n) : (H.onAug y : n → R) = L y := rfl

theorem onAug_quad (y : Aug R n) : H.onAug (H.onAug y) = (r + s) • H.onAug y - (r * s) • y := by
  apply Subtype.ext
  rw [onAug_coe, onAug_coe, H.quad, LinearMap.mem_ker.1 y.2, mul_zero, zero_smul, add_zero]; rfl

/-- The image of a coordinate vector. -/
def z [DecidableEq n] (j : n) : Aug R n := ⟨L (Pi.single j 1), LinearMap.mem_ker.2 (H.sum _)⟩

/-- The image of `L` is the image of the sum-zero vectors together with `z`. -/
theorem range_eq [DecidableEq n] (j : n) :
    (LinearMap.range L).comap (Aug R n).subtype = LinearMap.range H.onAug ⊔ R ∙ H.z j := by
  apply le_antisymm
  · rintro y ⟨x, hx⟩
    have hy : y = H.onAug ⟨x - total R n x • Pi.single j 1, LinearMap.mem_ker.2 (by
        rw [map_sub, map_smul, total_single, smul_eq_mul, mul_one, sub_self])⟩
        + total R n x • H.z j := by
      apply Subtype.ext
      change (y : n → R) = L (x - _) + _ • L _
      rw [map_sub, map_smul, sub_add_cancel]; exact hx.symm
    rw [hy]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · refine sup_le ?_ ?_
    · rintro _ ⟨y, rfl⟩; exact ⟨_, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]; exact ⟨_, rfl⟩

/-- Coordinate `j` of `(L - r) z` is `μ` modulo `s`. -/
theorem shift_z [DecidableEq n] (j : n) : (shift H.onAug r (H.z j) : n → R) j =
    μ + s * ((H.z j : n → R) j - r) := by
  have h1 : (H.onAug (H.z j) : n → R) =
      (r + s) • (H.z j : n → R) - (r * s) • Pi.single j 1 + μ • 1 := by
    rw [onAug_coe]
    change L (L _) = _
    rw [H.quad, total_single, mul_one]; rfl
  change (H.onAug (H.z j) : n → R) j - r * (H.z j : n → R) j = _
  rw [h1]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.one_apply, smul_eq_mul]
  ring

theorem symm : Quad L s r μ := ⟨H.sum, fun x => by rw [H.quad, add_comm r s, mul_comm r s]⟩

omit [Fintype n] H in
theorem coprime_aux (hμ : IsUnit μ) (a b : R) : IsCoprime (μ + a * b) a := by
  obtain ⟨m, rfl⟩ := hμ
  exact ⟨↑m⁻¹, -(↑m⁻¹ * b), by linear_combination m.inv_mul⟩

variable [IsDomain R] [IsPrincipalIdealRing R] [Nonempty n]

/-- **Main theorem.** If `f + g + 1 = |n|` and the trace of `L` is `r f + s g` (so `f`, `g` are the
multiplicities of `r`, `s`), then there is an exact sequence `0 → (R/r)^(f-1) → K → (R/s)^(g-1) → 0`. -/
theorem crit_extension [CharZero R] (hμ : IsUnit μ) (hs : s ≠ 0) (hrs : r ≠ s) {f g : ℕ}
    (hfg : f + g + 1 = Fintype.card n) (htr : LinearMap.trace R (n → R) L = r * f + s * g) :
    ∃ (i : (Fin (f - 1) → R ⧸ Ideal.span {r}) →ₗ[R] Crit L)
      (q : Crit L →ₗ[R] (Fin (g - 1) → R ⧸ Ideal.span {s})),
      Function.Injective i ∧ Function.Surjective q ∧ Function.Exact i q := by
  classical
  obtain ⟨j⟩ := ‹Nonempty n›
  have : Nonempty n := ⟨j⟩
  have : Module.Free R (Aug R n) := free_sub _
  let e₁ := (total R n).quotKerEquivOfSurjective total_surjective
  have : Module.Free R ((n → R) ⧸ Aug R n) := Module.Free.of_equiv e₁.symm
  -- the ranks
  have r1 := (LinearMap.ker (shift H.onAug r)).finrank_quotient_add_finrank
  rw [(shift H.onAug r).quotKerEquivRange.finrank_eq] at r1
  have r2 := (Aug R n).finrank_quotient_add_finrank
  rw [e₁.finrank_eq, finrank_self, finrank_fintype_fun_eq_card] at r2
  have hL : ∀ x ∈ Aug R n, L x ∈ Aug R n := fun x _ => LinearMap.mem_ker.2 (H.sum x)
  have h0 : (Aug R n).mapQ (Aug R n) L hL = 0 := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨x, rfl⟩ := (Aug R n).mkQ_surjective a
    exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_ker.2 (H.sum x))
  have h1 : L.restrict hL = H.onAug := rfl
  rw [trace_eq_add (N := Aug R n) L hL, h0, map_zero, add_zero, h1, trace_two H.onAug_quad] at htr
  have h2 : ((finrank R (LinearMap.ker (shift H.onAug r)) : ℕ) : R)
      + (finrank R (LinearMap.range (shift H.onAug r)) : ℕ) = f + g := by
    exact_mod_cast (by omega : finrank R (LinearMap.ker (shift H.onAug r))
      + finrank R (LinearMap.range (shift H.onAug r)) = f + g)
  have h3 : finrank R (LinearMap.ker (shift H.onAug r)) = f := by
    have : (r - s) * ((finrank R (LinearMap.ker (shift H.onAug r)) : ℕ) - f : R) = 0 := by
      linear_combination htr - s * h2
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hrs))
  have h4 : finrank R (LinearMap.range (shift H.onAug r)) = g := by omega
  let ψ : Aug R n →ₗ[R] R := LinearMap.proj j ∘ₗ (Aug R n).subtype
  have key := extension H.onAug_quad hs (H.z j) ψ ψ
    (by change IsCoprime ((shift H.onAug r (H.z j) : n → R) j) s
        rw [H.shift_z]; exact coprime_aux hμ _ _)
    (by change IsCoprime ((shift H.symm.onAug s (H.symm.z j) : n → R) j) r
        rw [H.symm.shift_z]; exact coprime_aux hμ _ _)
  rw [h3, h4, ← H.range_eq j] at key
  exact key

end Quad
end CriticalGroup
