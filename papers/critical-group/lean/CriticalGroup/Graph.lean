import CriticalGroup.Vertex
import CriticalGroup.FivePart

/-!
# Strongly regular graphs and the degree-57 case
-/

open Module Matrix

namespace CriticalGroup

section srg
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The critical group of a graph, over any ring. -/
abbrev GraphCrit (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :=
  Crit (G.lapMatrix R).mulVecLin

theorem total_lap (R : Type*) [CommRing R] (x : V → R) : total R V ((G.lapMatrix R).mulVecLin x) = 0 := by
  have h : total R V ((G.lapMatrix R).mulVecLin x) = (1 : V → R) ⬝ᵥ (G.lapMatrix R *ᵥ x) := by
    simp [total_apply, dotProduct]
  rw [h, dotProduct_mulVec, ← mulVec_transpose, (G.isSymm_lapMatrix (R := R)).eq,
    G.lapMatrix_mulVec_one_eq_zero R, zero_dotProduct]

/-- The Laplacian of a strongly regular graph satisfies the hypotheses, over any ring. -/
theorem quad_of_srg (R : Type*) [CommRing R] {v k l m : ℕ} (h : G.IsSRGWith v k l m) {r s : R}
    (h1 : r + s = 2 * k + m - l) (h2 : r * s = k ^ 2 - k + m + (m - l) * k) :
    Quad (G.lapMatrix R).mulVecLin r s (m : R) := by
  refine ⟨total_lap R, fun x => ?_⟩
  have hL : G.lapMatrix R = (k : R) • 1 - G.adjMatrix R := by
    rw [SimpleGraph.lapMatrix, h.regular.degMatrix_eq R]
    congr 1
    ext i j; simp [Matrix.natCast_apply, Matrix.one_apply]
  have hA := h.matrix_eq (α := R)
  have hC : Gᶜ.adjMatrix R = of (fun _ _ => 1) - 1 - G.adjMatrix R := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · by_cases ha : G.Adj i j <;> simp [hij, ha]
  have hAx : ∀ y, G.adjMatrix R *ᵥ y = (k : R) • y - (G.lapMatrix R).mulVecLin y := fun y => by
    rw [mulVecLin_apply, hL, sub_mulVec, smul_mulVec, one_mulVec]; abel
  have hJ : (of (fun _ _ => 1) : Matrix V V R) *ᵥ x = total R V x • 1 := by
    ext i; simp [mulVec, dotProduct, total_apply]
  have hq := congrArg (· *ᵥ x) hA
  simp only [hC, pow_two, ← mulVec_mulVec, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hJ] at hq
  rw [hAx, hAx, map_sub, map_smul] at hq
  simp only [← Nat.cast_smul_eq_nsmul R] at hq
  have : (G.lapMatrix R).mulVecLin ((G.lapMatrix R).mulVecLin x) =
      (2 * k + m - l : R) • (G.lapMatrix R).mulVecLin x - (k ^ 2 - k + m + (m - l) * k : R) • x
        + (m * total R V x) • 1 := by
    rw [← sub_eq_zero] at hq ⊢
    rw [← hq]; module
  rw [this, h1, h2]

theorem trace_lap (R : Type*) [CommRing R] {k : ℕ} (h : G.IsRegularOfDegree k) :
    LinearMap.trace R (V → R) (G.lapMatrix R).mulVecLin = Fintype.card V * k := by
  rw [Matrix.trace_mulVecLin_eq, SimpleGraph.lapMatrix, h.degMatrix_eq R,
    Matrix.trace_sub, SimpleGraph.trace_adjMatrix, sub_zero]
  simp [Matrix.trace, Matrix.natCast_apply]

/-- **All strongly regular graphs at once.** Let `R` be a principal ideal domain of characteristic
zero containing the two nonzero Laplacian eigenvalues `r ≠ s` (multiplicities `f`, `g`), in which
`μ` is a unit. Then `0 → (R/r)^(f-1) → K → (R/s)^(g-1) → 0` is exact. -/
theorem srg_extension (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R]
    [Nonempty V] {v k l m : ℕ} (h : G.IsSRGWith v k l m) (hm : IsUnit (m : R)) {r s : R}
    (h1 : r + s = 2 * k + m - l) (h2 : r * s = k ^ 2 - k + m + (m - l) * k) (hs : s ≠ 0)
    (hrs : r ≠ s) {f g : ℕ} (hfg : f + g + 1 = v) (htr : (v * k : R) = r * f + s * g) :
    ∃ (i : (Fin (f - 1) → R ⧸ Ideal.span {r}) →ₗ[R] GraphCrit G R)
      (q : GraphCrit G R →ₗ[R] (Fin (g - 1) → R ⧸ Ideal.span {s})),
      Function.Injective i ∧ Function.Surjective q ∧ Function.Exact i q :=
  (quad_of_srg R h h1 h2).crit_extension hm hs hrs (hfg.trans h.card.symm)
    (by rw [trace_lap R h.regular, h.card, htr])

omit [DecidableEq V] in
/-- The dimension of the critical group over a field. -/
theorem finrank_crit {F : Type*} [Field F] [Nonempty V] (L : (V → F) →ₗ[F] (V → F))
    (hL : ∀ x, total F V (L x) = 0) :
    finrank F (Crit L) + finrank F (LinearMap.range L) + 1 = Fintype.card V := by
  have h1 := ((LinearMap.range L).comap (Aug F V).subtype).finrank_quotient_add_finrank
  have h2 : LinearMap.range L ≤ Aug F V := by
    rintro _ ⟨x, rfl⟩; exact LinearMap.mem_ker.2 (hL x)
  rw [(Submodule.comapSubtypeEquivOfLe h2).finrank_eq] at h1
  change finrank F (Crit L) + finrank F (LinearMap.range L) = finrank F (Aug F V) at h1
  have h3 := (total F V).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 total_surjective, finrank_top, finrank_self,
    finrank_fintype_fun_eq_card] at h3
  change 1 + finrank F (Aug F V) = _ at h3
  omega

/-- Reduction modulo `p`: the critical group modulo `p` is the critical group over `Z/p`. -/
theorem crit_mod (p : ℕ) [Nonempty V] :
    ∃ π : GraphCrit G ℤ →+ GraphCrit G (ZMod p), Function.Surjective π ∧
      ∀ g, π g = 0 ↔ ∃ h, g = p • h := by
  obtain ⟨j⟩ := ‹Nonempty V›
  let ρ : (V → ℤ) →+ (V → ZMod p) := (Int.castAddHom (ZMod p)).compLeft V
  have ρL : ∀ x, ρ ((G.lapMatrix ℤ).mulVecLin x) = (G.lapMatrix (ZMod p)).mulVecLin (ρ x) := by
    intro x; funext i
    simp [ρ, SimpleGraph.lapMatrix_mulVec_apply]
  have ρt : ∀ x, total (ZMod p) V (ρ x) = ((total ℤ V x : ℤ) : ZMod p) := by
    intro x; simp [total_apply, ρ]
  have ρs : Function.Surjective ρ := fun y =>
    ⟨fun i => (ZMod.intCast_surjective (y i)).choose,
      funext fun i => (ZMod.intCast_surjective (y i)).choose_spec⟩
  have ρk : ∀ x, ρ x = 0 → ∃ w, x = (p : ℤ) • w := fun x hx => by
    choose w hw using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun hx i)
    exact ⟨w, funext hw⟩
  let ρ' : Aug ℤ V →+ Aug (ZMod p) V :=
    { toFun := fun y => ⟨ρ y, LinearMap.mem_ker.2 (by rw [ρt, LinearMap.mem_ker.1 y.2, Int.cast_zero])⟩
      map_zero' := Subtype.ext (map_zero ρ)
      map_add' := fun _ _ => Subtype.ext (map_add ρ _ _) }
  let N := (LinearMap.range (G.lapMatrix ℤ).mulVecLin).comap (Aug ℤ V).subtype
  let N' := (LinearMap.range (G.lapMatrix (ZMod p)).mulVecLin).comap (Aug (ZMod p) V).subtype
  let φ : Aug ℤ V →+ GraphCrit G (ZMod p) := N'.mkQ.toAddMonoidHom.comp ρ'
  have hφ : N.toAddSubgroup ≤ φ.ker := by
    rintro y ⟨x, hx⟩
    refine (Submodule.Quotient.mk_eq_zero N').2 ⟨ρ x, ?_⟩
    rw [← ρL, hx]; rfl
  refine ⟨QuotientAddGroup.lift N.toAddSubgroup φ hφ, ?_, ?_⟩
  · intro a
    obtain ⟨y, rfl⟩ := N'.mkQ_surjective a
    obtain ⟨x, hx⟩ := ρs y
    refine ⟨N.mkQ ⟨x - total ℤ V x • Pi.single j 1, LinearMap.mem_ker.2 (by
      rw [map_sub, map_smul, total_single, smul_eq_mul, mul_one, sub_self])⟩, ?_⟩
    refine congrArg N'.mkQ (Subtype.ext ?_)
    change ρ (x - total ℤ V x • Pi.single j 1) = y
    have h0 : ((total ℤ V x : ℤ) : ZMod p) = 0 := by rw [← ρt, hx]; exact LinearMap.mem_ker.1 y.2
    have h1 : ρ (total ℤ V x • Pi.single j 1) = 0 := by
      funext i; change ((total ℤ V x * (Pi.single j 1 : V → ℤ) i : ℤ) : ZMod p) = 0
      rw [Int.cast_mul, h0, zero_mul]
    rw [map_sub, h1, sub_zero, hx]
  · intro g
    obtain ⟨y, rfl⟩ := N.mkQ_surjective g
    constructor
    · intro h
      obtain ⟨x', hx'⟩ := (Submodule.Quotient.mk_eq_zero N').1 h
      obtain ⟨x, rfl⟩ := ρs x'
      have h1 : ρ ((y : V → ℤ) - (G.lapMatrix ℤ).mulVecLin x) = 0 := by
        rw [map_sub, ρL, hx', sub_eq_zero]; rfl
      obtain ⟨w, hw⟩ := ρk _ h1
      by_cases hp : p = 0
      · subst hp
        refine ⟨0, (Submodule.Quotient.mk_eq_zero N).2 ⟨x, ?_⟩⟩
        rw [Nat.cast_zero, zero_smul, sub_eq_zero] at hw
        exact hw.symm
      have h2 : total ℤ V w = 0 := by
        have h3 := congrArg (total ℤ V) hw
        rw [map_sub, total_lap, LinearMap.mem_ker.1 y.2, map_smul, sub_zero] at h3
        exact (smul_eq_zero.1 h3.symm).resolve_left (by exact_mod_cast hp)
      refine ⟨N.mkQ ⟨w, LinearMap.mem_ker.2 h2⟩, ?_⟩
      rw [← map_nsmul]
      refine (Submodule.Quotient.eq N).2 ⟨x, ?_⟩
      change _ = (y : V → ℤ) - p • w
      rw [← natCast_zsmul, ← hw]; abel
    · rintro ⟨h, hh⟩
      rw [hh]
      refine ((QuotientAddGroup.lift N.toAddSubgroup φ hφ).map_nsmul p h).trans ?_
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

end srg

section moore
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The critical group of a degree-57 Moore graph** is determined by the rank `e` of its Laplacian
modulo 5. -/
theorem moore57_critical_group (h : G.IsSRGWith 3250 57 0 1) :
    let e := (G.lapMatrix (ZMod 5)).rank
    2 ≤ e ∧ e ≤ 1521 ∧ Nonempty (GraphCrit G ℤ ≃+ (Fin 1728 → ZMod 2) × (Fin 1519 → ZMod 13) ×
      (Fin (1521 - e) → ZMod 5) × (Fin (1730 - e) → ZMod 25) × (Fin (e - 2) → ZMod 125)) := by
  intro e
  have : Nonempty V := Fintype.card_pos_iff.1 (by rw [h.card]; norm_num)
  obtain ⟨i, q, hi, hq, hex⟩ := srg_extension ℤ h (by simp) (r := 65) (s := 50) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (f := 1520) (g := 1729) (by norm_num) (by norm_num)
  obtain ⟨π, hπ, hker⟩ := crit_mod (G := G) 5
  let a : (ℤ ⧸ Ideal.span {(65 : ℤ)}) ≃+ ZMod 65 := (Int.quotientSpanNatEquivZMod 65).toAddEquiv
  let b : (ℤ ⧸ Ideal.span {(50 : ℤ)}) ≃+ ZMod 50 := (Int.quotientSpanNatEquivZMod 50).toAddEquiv
  let a' : (Fin 1519 → ZMod 65) ≃+ (Fin 1519 → ℤ ⧸ Ideal.span {(65 : ℤ)}) :=
    AddEquiv.piCongrRight fun _ => a.symm
  let b' : (Fin 1728 → ℤ ⧸ Ideal.span {(50 : ℤ)}) ≃+ (Fin 1728 → ZMod 50) :=
    AddEquiv.piCongrRight fun _ => b
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine Five.structure_of_extension (i.toAddMonoidHom.comp a'.toAddMonoidHom)
    (b'.toAddMonoidHom.comp q.toAddMonoidHom) (hi.comp a'.injective) (b'.surjective.comp hq) ?_ π hπ
    hker ?_
  · intro g
    change b' (q g) = 0 ↔ ∃ x, i (a' x) = g
    rw [b'.map_eq_zero_iff, hex g]
    exact ⟨fun ⟨x, hx⟩ => ⟨a'.symm x, by rw [a'.apply_symm_apply, hx]⟩, fun ⟨x, hx⟩ => ⟨_, hx⟩⟩
  · have h1 := finrank_crit (G.lapMatrix (ZMod 5)).mulVecLin (total_lap (ZMod 5))
    rw [h.card] at h1
    rw [Module.natCard_eq_pow_finrank (K := ZMod 5), Nat.card_zmod, ← pow_add]
    have h2 : finrank (ZMod 5) (GraphCrit G (ZMod 5)) + e + 1 = 3250 := by
      rw [← h1, Matrix.finrank_range_mulVecLin]
    rw [show finrank (ZMod 5) (GraphCrit G (ZMod 5)) + e = 3249 by omega]

end moore
end CriticalGroup
