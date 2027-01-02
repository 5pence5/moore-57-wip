import GenMoore.Same
import GenMoore.Symmetry

/-! # Symmetries without fixed vertices: multiplicities modulo a prime

If an integer matrix commutes with a permutation all of whose cycles have the same length, a multiple of
a prime `q`, then a part of its spectrum that stays separate modulo `q` has multiplicity divisible by `q`. -/

set_option autoImplicit false

namespace GenMoore

open Matrix Finset Module Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Ranks modulo a prime -/

/-- Integer vectors that are independent modulo `p` are independent over the integers. -/
theorem indep_of_mod {ι m : Type*} [Finite ι] {p : ℕ} (hp : p.Prime) (v : ι → m → ℤ)
    (h : LinearIndependent (ZMod p) fun i j => ((v i j : ℤ) : ZMod p)) : LinearIndependent ℤ v := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at h ⊢
  have key : ∀ N : ℕ, ∀ g : ι → ℤ, ∑ i, g i • v i = 0 → ∀ i, (p : ℤ) ^ N ∣ g i := by
    intro N
    induction N with
    | zero => intro g _ i; simp
    | succ N ih =>
      intro g hg
      have h1 : ∀ i, (p : ℤ) ∣ g i := fun i => by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        refine h (fun i => ((g i : ℤ) : ZMod p)) ?_ i
        funext j
        have h2 := congrArg (Int.cast : ℤ → ZMod p) (congrFun hg j)
        simpa [Finset.sum_apply] using h2
      choose c hc using h1
      have h2 : ∑ i, c i • v i = 0 := by
        have h3 : (p : ℤ) • ∑ i, c i • v i = 0 := by
          rw [smul_sum, ← hg]; exact sum_congr rfl fun i _ => by rw [hc i, mul_smul]
        exact (smul_eq_zero.1 h3).resolve_left (by exact_mod_cast hp.ne_zero)
      intro i
      rw [hc i, pow_succ']
      exact mul_dvd_mul_left _ (ih c h2 i)
  intro g hg i
  by_contra h0
  obtain ⟨N, hN⟩ := (Int.finiteMultiplicity_iff (a := (p : ℤ)) (b := g i)).2
    ⟨by rw [Int.natAbs_natCast]; exact hp.ne_one, h0⟩
  exact hN (key _ g hg i)

theorem rank_mod_le {l m : Type*} [Fintype l] [Fintype m] {p : ℕ} [hp : Fact p.Prime] (M : Matrix l m ℤ) :
    (M.map (Int.castRingHom (ZMod p))).rank ≤ (M.map (Int.castRingHom ℚ)).rank := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' (ZMod p) (M.map (Int.castRingHom (ZMod p))).row
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have h1 : LinearIndependent ℤ fun i => M (a i) := indep_of_mod hp.out _ hli
  have h2 : LinearIndependent ℚ fun i => (M.map (Int.castRingHom ℚ)).row (a i) := by
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
    have h3 := h1.map' ((Int.castAddHom ℚ).toIntLinearMap.compLeft m) (by
      rw [LinearMap.ker_eq_bot]
      intro v w hvw
      funext j
      have := congrFun hvw j
      simpa using this)
    exact h3
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli,
    ← finrank_span_eq_card h2]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range a _))

/-! ### Invariant functions in a kernel -/

variable (K : Type*) [Field K]

/-- functions that are killed by `M` and constant on the cycles of `τ` -/
def sol (M : Matrix V V ℤ) (τ : Equiv.Perm V) : Submodule K (V → K) :=
  LinearMap.ker (act M) ⊓ twist K τ 1

variable {K}

theorem mem_sol {M : Matrix V V ℤ} {τ : Equiv.Perm V} {v : V → K} :
    v ∈ sol K M τ ↔ act M v = 0 ∧ ∀ x, v (τ x) = v x := by
  simp [sol, mem_twist]

theorem sol_mod_le {p : ℕ} [Fact p.Prime] (M : Matrix V V ℤ) (τ : Equiv.Perm V) :
    finrank ℚ (sol ℚ M τ) ≤ finrank (ZMod p) (sol (ZMod p) M τ) := by
  let L : Matrix (V ⊕ V) V ℤ := Matrix.of fun i y =>
    Sum.elim (fun x => M x y) (fun x => (if τ x = y then 1 else 0) - if x = y then 1 else 0) i
  have key : ∀ (F : Type) [Field F], finrank F (sol F M τ) + (L.map (Int.castRingHom F)).rank =
      Fintype.card V := fun F _ => by
    have h1 : sol F M τ = LinearMap.ker (L.map (Int.castRingHom F)).mulVecLin := by
      ext v
      rw [mem_sol, LinearMap.mem_ker, funext_iff, funext_iff, Sum.forall]
      refine and_congr (forall_congr' fun x => ?_) (forall_congr' fun x => ?_)
      · rw [act_apply]; simp [L, Matrix.mulVec, dotProduct]
      · simp [L, Matrix.mulVec, dotProduct, sub_mul, sum_sub_distrib, sub_eq_zero]
    have h2 := LinearMap.finrank_range_add_finrank_ker (L.map (Int.castRingHom F)).mulVecLin
    rw [finrank_range_mulVecLin, finrank_fintype_fun_eq_card] at h2
    rw [h1, add_comm, h2]
  have h1 := key ℚ
  have h2 := key (ZMod p)
  have h3 := rank_mod_le (p := p) L
  omega

theorem act_mul (M N : Matrix V V ℤ) (v : V → K) : act (M * N) v = act M (act N v) := by
  change ((M * N).map (Int.castRingHom K)) *ᵥ v = _
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec]; rfl

/-- The invariant functions split into two parts that stay separate. -/
theorem sol_add {M₀ M₁ X Y : Matrix V V ℤ} {τ : Equiv.Perm V} {c : ℤ} (hc : (c : K) ≠ 0)
    (h01 : M₀ * M₁ = 0) (h10 : M₁ * M₀ = 0) (hX : X * M₀ + Y * M₁ = c • 1) (cX : M₁ * X = X * M₁)
    (cY : M₀ * Y = Y * M₀) (iX : ∀ x y, (X * M₀) (τ x) (τ y) = (X * M₀) x y)
    (iY : ∀ x y, (Y * M₁) (τ x) (τ y) = (Y * M₁) x y) :
    finrank K (sol K M₀ τ) + finrank K (sol K M₁ τ) = finrank K (twist K τ 1) := by
  have hv : ∀ v : V → K, act (X * M₀) v + act (Y * M₁) v = (c : K) • v := fun v => by
    have : act (X * M₀) v + act (Y * M₁) v = act (X * M₀ + Y * M₁) v := by
      funext x; simp only [Pi.add_apply, act_apply, Matrix.add_apply, ← sum_add_distrib]
      push_cast; exact sum_congr rfl fun y _ => by ring
    rw [this, hX]
    funext x; rw [act_apply]; simp [Matrix.smul_apply, Matrix.one_apply]
  have hinf : sol K M₀ τ ⊓ sol K M₁ τ = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨h1, h2⟩
    have h3 := hv v
    rw [act_mul, act_mul, (mem_sol.1 h1).1, (mem_sol.1 h2).1, map_zero, map_zero, zero_add] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left hc
  have hsup : sol K M₀ τ ⊔ sol K M₁ τ = twist K τ 1 := by
    refine le_antisymm (sup_le inf_le_right inf_le_right) fun v hv' => ?_
    have e : v = (c : K)⁻¹ • act (Y * M₁) v + (c : K)⁻¹ • act (X * M₀) v := by
      rw [← smul_add, add_comm, hv v, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [e]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ ⟨?_, act_mem iY hv'⟩)
      (Submodule.smul_mem _ _ ⟨?_, act_mem iX hv'⟩)
    · change act M₀ (act (Y * M₁) v) = 0
      rw [← act_mul, ← mul_assoc, cY, mul_assoc, h01]; simp [act]
    · change act M₁ (act (X * M₀) v) = 0
      rw [← act_mul, ← mul_assoc, cX, mul_assoc, h10]; simp [act]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (sol K M₀ τ) (sol K M₁ τ)
  rw [hinf, hsup, finrank_bot] at h
  omega

/-! ### Nilpotent maps -/

theorem finrank_le_mul_ker {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (f : U →ₗ[K] U) (j : ℕ) : finrank K (LinearMap.ker (f ^ j)) ≤ j * finrank K (LinearMap.ker f) := by
  induction j with
  | zero => simp [Module.End.one_eq_id]
  | succ j ih =>
    let g : LinearMap.ker (f ^ (j + 1)) →ₗ[K] LinearMap.ker (f ^ j) :=
      (f.comp (Submodule.subtype _)).codRestrict _ fun v => by
        have := LinearMap.mem_ker.1 v.2
        simpa [pow_succ] using this
    have h1 := LinearMap.finrank_range_add_finrank_ker g
    have h2 : finrank K (LinearMap.range g) ≤ finrank K (LinearMap.ker (f ^ j)) := Submodule.finrank_le _
    have h3 : finrank K (LinearMap.ker g) ≤ finrank K (LinearMap.ker f) := by
      refine LinearMap.finrank_le_finrank_of_injective
        (f := ((Submodule.subtype _).comp (Submodule.subtype _)).codRestrict (LinearMap.ker f) fun v => ?_) ?_
      · have := v.2
        rw [LinearMap.mem_ker, Subtype.ext_iff] at this
        exact this
      · intro v w h
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h')
    rw [add_mul, one_mul]; omega

/-- In characteristic `q`, the `τ`-invariants are at least a `q`-th part of the `τ^q`-invariants. -/
theorem sol_pow_le {q : ℕ} [hq : Fact q.Prime] [CharP K q] {M : Matrix V V ℤ} {τ : Equiv.Perm V}
    (hM : ∀ x y, M (τ x) (τ y) = M x y) :
    finrank K (sol K M (τ ^ q)) ≤ q * finrank K (sol K M τ) := by
  let T : (V → K) →ₗ[K] (V → K) := LinearMap.funLeft K K τ
  have hT : ∀ v x, T v x = v (τ x) := fun v x => rfl
  have hTj : ∀ j v x, (T ^ j) v x = v ((τ ^ j) x) := fun j => by
    induction j with
    | zero => intro v x; rfl
    | succ j ih => intro v x; rw [pow_succ, Module.End.mul_apply, ih, hT, pow_succ', Equiv.Perm.mul_apply]
  have hcomm : ∀ v, act M (T v) = T (act M v) := fun v => by
    funext x
    rw [hT, act_apply, act_apply, ← Equiv.sum_comp τ (fun y => (M (τ x) y : K) * v y)]
    exact sum_congr rfl fun y _ => by rw [hM, hT]
  have hinv : ∀ v ∈ sol K M (τ ^ q), (T - 1) v ∈ sol K M (τ ^ q) := fun v hv => by
    rw [mem_sol] at hv ⊢
    refine ⟨?_, fun x => ?_⟩
    · rw [LinearMap.sub_apply, map_sub, hcomm, Module.End.one_apply, hv.1, map_zero, sub_zero]
    · simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, hT, hv.2 x]
      rw [← hv.2 (τ x), ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ, ← pow_succ']
  let f := (T - 1).restrict hinv
  have hf : f ^ q = 0 := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have hfj : ∀ j (v : sol K M (τ ^ q)), ((f ^ j) v).1 = ((T - 1) ^ j) v.1 := fun j => by
      induction j with
      | zero => intro v; rfl
      | succ j ih => intro v; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
    rw [hfj]
    rcases isEmpty_or_nonempty V with hV | hV
    · funext x; exact hV.elim x
    have : CharP (Module.End K (V → K)) q :=
      charP_of_injective_algebraMap (algebraMap K (Module.End K (V → K))).injective q
    rw [sub_pow_char_of_commute _ (Commute.one_right T), one_pow]
    funext x
    simp only [LinearMap.sub_apply, Pi.sub_apply, hTj, Module.End.one_apply, (mem_sol.1 v.2).2 x, sub_self]
    rfl
  have h1 := finrank_le_mul_ker f q
  rw [hf, LinearMap.ker_zero, finrank_top] at h1
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  refine LinearMap.finrank_le_finrank_of_injective
    (f := ((Submodule.subtype _).comp (Submodule.subtype _)).codRestrict (sol K M τ) fun v => ?_) ?_
  · have h2 := congrArg Subtype.val (LinearMap.mem_ker.1 v.2)
    refine mem_sol.2 ⟨(mem_sol.1 v.1.2).1, fun x => ?_⟩
    have h3 := congrFun h2 x
    exact sub_eq_zero.1 h3
  · intro v w h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')

/-! ### Counting cycles -/

/-- No power of `τ` other than the identity fixes a point. -/
def Semiregular (τ : Equiv.Perm V) : Prop := ∀ (j : ℕ) x, (τ ^ j) x = x → τ ^ j = 1

theorem finrank_inv {τ : Equiv.Perm V} (h : Semiregular τ) :
    finrank K (twist K τ 1) * orderOf τ = Fintype.card V := by
  classical
  let G := Subgroup.zpowers τ
  let Q := Quotient (MulAction.orbitRel G V)
  have hfree : ∀ x : V, MulAction.stabilizer G x = ⊥ := fun x => by
    rw [eq_bot_iff]
    rintro ⟨g, hg⟩ hx
    obtain ⟨j, rfl⟩ := (mem_powers_iff_mem_zpowers (x := τ)).2 hg
    exact Subtype.ext (h j x hx)
  have h1 := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hfree)
  rw [Nat.card_prod, Nat.card_zpowers, Nat.card_eq_fintype_card] at h1
  rw [h1]
  congr 1
  have hinv : ∀ v ∈ twist K τ 1, ∀ x y : V, MulAction.orbitRel G V x y → v x = v y := by
    rintro v hv x y ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨j, rfl⟩ := (mem_powers_iff_mem_zpowers (x := τ)).2 hg
    change v ((τ ^ j) y) = v y
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hv, one_mul]
      exact ih (Subgroup.npow_mem_zpowers τ j)
  let e : twist K τ 1 ≃ₗ[K] (Q → K) :=
    { toFun := fun v => Quotient.lift v.1 (hinv v.1 v.2)
      map_add' := fun v w => by funext o; induction o using Quotient.inductionOn; rfl
      map_smul' := fun c v => by funext o; induction o using Quotient.inductionOn; rfl
      invFun := fun f => ⟨fun x => f (Quotient.mk _ x), fun x => by
        rw [one_mul]
        exact congrArg f (Quotient.sound ⟨⟨τ, Subgroup.mem_zpowers τ⟩, rfl⟩)⟩
      left_inv := fun v => rfl
      right_inv := fun f => by funext o; induction o using Quotient.inductionOn; rfl }
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

theorem Semiregular.pow {τ : Equiv.Perm V} (h : Semiregular τ) (i : ℕ) : Semiregular (τ ^ i) :=
  fun j x hx => by rw [← pow_mul] at hx ⊢; exact h _ x hx

/-- **The multiplicity rule.** Let all cycles of `τ` have the same length, a multiple of the prime `q`.
Let `P₀` and `P₁` be polynomials with `P₀(A) P₁(A) = 0` that generate the unit ideal modulo `q`.
Then the `τ^q`-invariant part of `ker P₀(A)` has dimension `q` times that of the `τ`-invariant part. -/
theorem free_mult {A : Matrix V V ℤ} {τ : Equiv.Perm V} (hτ : Semiregular τ)
    (hA : ∀ x y, A (τ x) (τ y) = A x y) {q : ℕ} (hq : q.Prime) (hqτ : q ∣ orderOf τ)
    {P₀ P₁ X Y : ℤ[X]} {c : ℤ} (hc : ¬ (q : ℤ) ∣ c) (hP : aeval A (P₀ * P₁) = 0)
    (hX : X * P₀ + Y * P₁ = C c) :
    finrank ℚ (sol ℚ (aeval A P₀) (τ ^ q)) = q * finrank ℚ (sol ℚ (aeval A P₀) τ) := by
  have : Fact q.Prime := ⟨hq⟩
  have inv : ∀ P : ℤ[X], ∀ x y, aeval A P (τ x) (τ y) = aeval A P x y := fun P x y => by
    have h1 : Matrix.reindexAlgEquiv ℤ ℤ τ.symm A = A := by ext x y; simp [hA]
    have h2 := Polynomial.aeval_algHom_apply (Matrix.reindexAlgEquiv ℤ ℤ τ.symm).toAlgHom A P
    have h3 : (Matrix.reindexAlgEquiv ℤ ℤ τ.symm).toAlgHom A = A := h1
    rw [h3] at h2
    conv_rhs => rw [h2]
    simp
  have invj : ∀ (P : ℤ[X]) (j : ℕ), ∀ x y, aeval A P ((τ ^ j) x) ((τ ^ j) y) = aeval A P x y :=
    fun P j => by
      induction j with
      | zero => intro x y; rfl
      | succ j ih => intro x y; rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, inv, ih]
  have split : ∀ (F : Type) [Field F], (c : F) ≠ 0 → ∀ j, finrank F (sol F (aeval A P₀) (τ ^ j)) +
      finrank F (sol F (aeval A P₁) (τ ^ j)) = finrank F (twist F (τ ^ j) 1) := fun F _ hF j => by
    refine sol_add (X := aeval A X) (Y := aeval A Y) hF ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [← map_mul, hP]
    · rw [← map_mul, mul_comm, hP]
    · rw [← map_mul, ← map_mul, ← map_add, hX, aeval_C, Algebra.algebraMap_eq_smul_one]
    · rw [← map_mul, ← map_mul, mul_comm]
    · rw [← map_mul, ← map_mul, mul_comm]
    · rw [← map_mul]; exact invj _ j
    · rw [← map_mul]; exact invj _ j
  have hcQ : (c : ℚ) ≠ 0 := by rintro h; exact hc (by rw [Int.cast_eq_zero.1 h]; exact dvd_zero _)
  have hcF : (c : ZMod q) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have q1 := split ℚ hcQ q
  have q2 := split ℚ hcQ 1
  have f1 := split (ZMod q) hcF q
  have f2 := split (ZMod q) hcF 1
  rw [pow_one] at q2 f2
  have a1 := sol_mod_le (p := q) (aeval A P₀) (τ ^ q)
  have a2 := sol_mod_le (p := q) (aeval A P₁) (τ ^ q)
  have a3 := sol_mod_le (p := q) (aeval A P₀) τ
  have a4 := sol_mod_le (p := q) (aeval A P₁) τ
  have b1 := sol_pow_le (K := ZMod q) (q := q) (M := aeval A P₀) (inv P₀)
  have b2 := sol_pow_le (K := ZMod q) (q := q) (M := aeval A P₁) (inv P₁)
  have ho : orderOf (τ ^ q) * q = orderOf τ := by
    rw [orderOf_pow_of_dvd hq.ne_zero hqτ]; exact Nat.div_mul_cancel hqτ
  have hpos : 0 < orderOf τ := orderOf_pos τ
  have dims : ∀ (F : Type) [Field F], finrank F (twist F (τ ^ q) 1) = q * finrank F (twist F τ 1) :=
    fun F _ => by
      have h1 := finrank_inv (K := F) hτ
      have h2 := finrank_inv (K := F) (hτ.pow q)
      rw [← h2, ← ho] at h1
      have h3 : 0 < orderOf (τ ^ q) := orderOf_pos _
      refine Nat.eq_of_mul_eq_mul_right h3 ?_
      rw [← h1]; ring
  have d1 : finrank ℚ (twist ℚ τ 1) = finrank (ZMod q) (twist (ZMod q) τ 1) :=
    Nat.eq_of_mul_eq_mul_right hpos ((finrank_inv hτ).trans (finrank_inv hτ).symm)
  have dQ := dims ℚ
  have dF := dims (ZMod q)
  have e3 : finrank ℚ (sol ℚ (aeval A P₀) τ) = finrank (ZMod q) (sol (ZMod q) (aeval A P₀) τ) := by omega
  have e1 : finrank ℚ (sol ℚ (aeval A P₀) (τ ^ q)) =
      finrank (ZMod q) (sol (ZMod q) (aeval A P₀) (τ ^ q)) := by rw [d1, ← dF] at dQ; omega
  rw [e1, e3]
  have s1 : q * finrank (ZMod q) (sol (ZMod q) (aeval A P₀) τ) +
      q * finrank (ZMod q) (sol (ZMod q) (aeval A P₁) τ) = q * finrank (ZMod q) (twist (ZMod q) τ 1) := by
    rw [← mul_add, f2]
  omega

end GenMoore

