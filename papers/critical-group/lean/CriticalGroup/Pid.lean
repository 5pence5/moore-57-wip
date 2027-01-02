import Mathlib

/-! # Two facts about free modules over a principal ideal domain -/

open Module

namespace CriticalGroup
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

/-- Submodules are free. -/
theorem free_sub (N : Submodule R M) : Module.Free R N :=
  Module.Free.of_basis (N.basisOfPid (Module.Free.chooseBasis R M)).2

/-- If some functional takes a value prime to `s` at `w`, then `w` is part of a basis modulo `s`,
so `M / (s M + R w)` is free over `R / s` of rank one less. -/
theorem quotient_equiv {s : R} (w : M) (φ : M →ₗ[R] R) (h : IsCoprime (φ w) s) :
    Nonempty ((M ⧸ (LinearMap.range (s • (LinearMap.id : M →ₗ[R] M)) ⊔ R ∙ w)) ≃ₗ[R]
      (Fin (finrank R M - 1) → R ⧸ Ideal.span {s})) := by
  classical
  by_cases hs : IsUnit s
  · have h1 : LinearMap.range (s • (LinearMap.id : M →ₗ[R] M)) ⊔ R ∙ w = ⊤ := by
      refine eq_top_iff.2 (le_sup_of_le_left fun x _ => ?_)
      obtain ⟨t, rfl⟩ := hs
      exact ⟨(↑t⁻¹ : R) • x, by simp [smul_smul]⟩
    have h2 : Ideal.span {s} = ⊤ := Ideal.span_singleton_eq_top.2 hs
    have : Subsingleton (M ⧸ (LinearMap.range (s • (LinearMap.id : M →ₗ[R] M)) ⊔ R ∙ w)) := by
      rw [h1]; infer_instance
    have : Subsingleton (R ⧸ Ideal.span {s}) := by rw [h2]; infer_instance
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  have hw : w ≠ 0 := by
    rintro rfl
    rw [map_zero, isCoprime_zero_left] at h
    exact hs h
  obtain ⟨n, S⟩ := (R ∙ w).smithNormalForm (finBasis R M)
  have hn : n = 1 := by
    have := finrank_eq_card_basis S.bN
    rw [← (LinearEquiv.toSpanNonzeroSingleton R M w hw).finrank_eq, finrank_self,
      Fintype.card_fin] at this
    exact this.symm
  subst hn
  let b := S.bM
  let i₀ := S.f 0
  obtain ⟨d, hd⟩ : ∃ d, w = d • b i₀ := by
    have := S.bN.sum_repr ⟨w, Submodule.mem_span_singleton_self w⟩
    have h2 := congrArg (Subtype.val) this
    simp only [Finset.univ_unique, Finset.sum_singleton, Submodule.coe_smul, S.snf, smul_smul] at h2
    exact ⟨_, h2.symm⟩
  have hds : IsCoprime d s := by
    rw [hd, map_smul, smul_eq_mul] at h
    exact h.of_mul_left_left
  obtain ⟨α, β, hαβ⟩ := hds
  let ι := {j // j ≠ i₀}
  let F : M →ₗ[R] (ι → R ⧸ Ideal.span {s}) :=
    LinearMap.pi fun j => (Ideal.span {s}).mkQ ∘ₗ (b.coord j.1)
  have hF : ∀ x j, F x j = (Ideal.span {s}).mkQ (b.repr x j.1) := fun x j => rfl
  have hsurj : Function.Surjective F := by
    intro y
    choose c hc using fun j => (Ideal.span {s}).mkQ_surjective (y j)
    refine ⟨∑ j : ι, c j • b j.1, funext fun j => ?_⟩
    rw [hF, ← hc]
    congr 1
    rw [← Basis.coord_apply, map_sum, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      have : k.1 ≠ j.1 := fun h => hk (Subtype.ext h)
      simp [this]
    · simp
  have hker : LinearMap.ker F = LinearMap.range (s • (LinearMap.id : M →ₗ[R] M)) ⊔ R ∙ w := by
    apply le_antisymm
    · intro x hx
      have hx' : ∀ j, j ≠ i₀ → ∃ c, b.repr x j = s * c := by
        intro j hj
        have := congrFun (LinearMap.mem_ker.1 hx) ⟨j, hj⟩
        rw [hF, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Ideal.mem_span_singleton] at this
        exact this
      have h0 : b i₀ ∈ LinearMap.range (s • (LinearMap.id : M →ₗ[R] M)) ⊔ R ∙ w := by
        have : b i₀ = s • (β • b i₀) + α • w := by
          rw [hd, smul_smul, smul_smul, ← add_smul, mul_comm s β, add_comm, hαβ, one_smul]
        rw [this]
        exact Submodule.add_mem_sup ⟨β • b i₀, rfl⟩
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
      rw [← b.sum_repr x]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j = i₀
      · rw [hj]; exact Submodule.smul_mem _ _ h0
      · obtain ⟨c, hc⟩ := hx' j hj
        rw [hc, ← smul_smul]
        exact Submodule.mem_sup_left ⟨c • b j, rfl⟩
    · refine sup_le ?_ ?_
      · rintro _ ⟨x, rfl⟩
        refine LinearMap.mem_ker.2 (funext fun j => ?_)
        rw [hF, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Ideal.mem_span_singleton]
        exact ⟨b.repr x j.1, by simp⟩
      · rw [Submodule.span_singleton_le_iff_mem]
        refine LinearMap.mem_ker.2 (funext fun j => ?_)
        have h1 : b.repr w j.1 = 0 := by
          rw [hd]; simp [j.2.symm]
        rw [hF, h1, map_zero, Pi.zero_apply]
  have hcard : Fintype.card ι = finrank R M - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  let e : Fin (finrank R M - 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((F.quotKerEquivOfSurjective hsurj).trans (LinearEquiv.funCongrLeft R _ e))⟩

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R M] [Module.Finite R M] in
/-- The trace is additive over an invariant submodule. -/
theorem trace_eq_add {N : Submodule R M} [Module.Free R N] [Module.Finite R N]
    [Module.Free R (M ⧸ N)] [Module.Finite R (M ⧸ N)] (f : M →ₗ[R] M) (h : ∀ x ∈ N, f x ∈ N) :
    LinearMap.trace R M f = LinearMap.trace R N (f.restrict h) +
      LinearMap.trace R (M ⧸ N) (N.mapQ N f h) := by
  classical
  nontriviality R
  let bN := Module.Free.chooseBasis R N
  let bQ := Module.Free.chooseBasis R (M ⧸ N)
  rw [LinearMap.trace_eq_matrix_trace R (Basis.sumQuot bN bQ), LinearMap.trace_eq_matrix_trace R bN,
    LinearMap.trace_eq_matrix_trace R bQ]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.sumQuot_inl, Basis.sumQuot_repr_inl_of_mem _ _ _ (h _ (bN i).2)]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.sumQuot_repr_inr, ← Basis.sumQuot_inr bN bQ i]
    rfl

end CriticalGroup
