import GenMoore.Free

/-! # Degree 993: no symmetry with all cycles of length `37 · 41` -/

set_option autoImplicit false

namespace GenMoore

open Matrix Finset Module Polynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The dimension of a separate part is a trace, so it is the same over every field of characteristic 0. -/
theorem finrank_trace {K : Type*} [Field K] [CharZero K] {A : Matrix V V ℤ} {P₀ P₁ X Y : ℤ[X]} {c : ℤ}
    (hc : c ≠ 0) (hP : aeval A (P₀ * P₁) = 0) (hX : X * P₀ + Y * P₁ = C c) :
    (c : K) * finrank K (LinearMap.ker (act (K := K) (aeval A P₀))) = ((trace (aeval A (Y * P₁)) : ℤ) : K) := by
  have hcK : (c : K) ≠ 0 := by exact_mod_cast hc
  have hv : ∀ v : V → K, act (aeval A (X * P₀)) v + act (aeval A (Y * P₁)) v = (c : K) • v := fun v => by
    have : act (aeval A (X * P₀)) v + act (aeval A (Y * P₁)) v = act (aeval A (X * P₀ + Y * P₁)) v := by
      rw [map_add]
      funext x; simp only [Pi.add_apply, act_apply, Matrix.add_apply, ← sum_add_distrib]
      push_cast; exact sum_congr rfl fun y _ => by ring
    rw [this, hX, aeval_C, Algebra.algebraMap_eq_smul_one]
    funext x; rw [act_apply]; simp [Matrix.smul_apply, Matrix.one_apply]
  have proj : LinearMap.IsProj (LinearMap.ker (act (K := K) (aeval A P₀)))
      ((c : K)⁻¹ • act (K := K) (aeval A (Y * P₁))) := by
    refine ⟨fun v => ?_, fun v hv0 => ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.smul_apply, map_smul, ← act_mul, ← map_mul,
        show P₀ * (Y * P₁) = Y * (P₀ * P₁) by ring, map_mul, hP, mul_zero]
      simp [act]
    · have h1 := hv v
      rw [map_mul, act_mul, LinearMap.mem_ker.1 hv0, map_zero, zero_add] at h1
      rw [LinearMap.smul_apply, h1, smul_smul, inv_mul_cancel₀ hcK, one_smul]
  have h := proj.trace
  rw [map_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hcK] at h
  rw [← h, act, Matrix.trace_mulVecLin_eq]
  simp [Matrix.trace]

variable {k : ℤ} {A B : Matrix V V ℤ}

/-- The equation satisfied by `A`. -/
theorem annihilator (h : Pair k A B) :
    aeval A ((Polynomial.X - C k) * ((Polynomial.X ^ 2 - Polynomial.X - C (k - 2)) *
      (Polynomial.X ^ 2 + Polynomial.X - C (k - 1)))) = 0 := by
  have ha := h.alg
  have inj : ∀ M N : Matrix V V ℤ, re M = re N → M = N := fun M N hMN => by
    ext x y; have := congrFun (congrFun hMN x) y; simpa [re] using this
  apply inj
  have rs : ∀ M N : Matrix V V ℤ, re (M - N) = re M - re N := fun M N => by ext x y; simp [re]
  have ra : ∀ M N : Matrix V V ℤ, re (M + N) = re M + re N := fun M N => by ext x y; simp [re]
  have rc : ∀ c : ℤ, re (algebraMap ℤ (Matrix V V ℤ) c) = (c : ℝ) • (1 : Matrix V V ℝ) := fun c => by
    ext x y; rw [Algebra.algebraMap_eq_smul_one]
    simp only [re, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have r0 : re (0 : Matrix V V ℤ) = 0 := by ext x y; simp [re]
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = k - 1 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = k - 2 := ⟨_, rfl⟩
  have hc₁' : (c₁ : ℝ) = k - 1 := by rw [hc₁]; push_cast; ring
  have hc₂' : (c₂ : ℝ) = k - 2 := by rw [hc₂]; push_cast; ring
  rw [← hc₁, ← hc₂]
  simp only [map_mul, map_sub, map_add, aeval_X, aeval_C, pow_two, re_mul, rs, ra, rc, r0]
  generalize re A = a at *
  generalize re B = b at *
  generalize (allOne : Matrix V V ℝ) = J at *
  have e1 : a * a + a - (c₁ : ℝ) • (1 : Matrix V V ℝ) = J + (a - b) := by
    rw [ha.aa, hc₁']; module
  have e2 : (a * a - a - (c₂ : ℝ) • (1 : Matrix V V ℝ)) * (a - b) = 0 := by
    have := Alg.aaD ha
    rw [sub_mul, sub_mul, mul_assoc, this, smul_mul_assoc, one_mul, hc₂']; module
  have e3 : (a * a - a - (c₂ : ℝ) • (1 : Matrix V V ℝ)) * J = ((k : ℝ) ^ 2 - k - (k - 2)) • J := by
    rw [sub_mul, sub_mul, mul_assoc, ha.aJ, mul_smul_comm, ha.aJ, smul_mul_assoc, one_mul, hc₂']; module
  rw [e1, mul_add, e2, e3, add_zero, mul_smul_comm, sub_mul, ha.aJ, smul_mul_assoc, one_mul, sub_self,
    smul_zero]

theorem rational_const (h : Pair k A B) (hk : 2 ≤ k) {v : V → ℚ}
    (hv : act (aeval A (Polynomial.X - C k : ℤ[X])) v = 0) (x y : V) : v x = v y := by
  have h1 := eigen_k h hk
  have hA : ∀ x, ∑ y, (A x y : ℚ) * v y = k * v x := fun x => by
    have h2 := congrFun hv x
    rw [act_apply] at h2
    simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Int.cast_sub, sub_mul, sum_sub_distrib] at h2
    simpa [sub_eq_zero] using h2
  have m1 : (fun _ => (1 : ℝ)) ∈ Module.End.eigenspace (toLin' (re A)) (k : ℝ) := by
    rw [Module.End.mem_eigenspace_iff]; funext x
    have := congrArg (Int.cast : ℤ → ℝ) (h.rowA x)
    push_cast at this
    simp [re, Matrix.mulVec, dotProduct, this]
  have m2 : (fun x => (v x : ℝ)) ∈ Module.End.eigenspace (toLin' (re A)) (k : ℝ) := by
    rw [Module.End.mem_eigenspace_iff]; funext x
    have := congrArg (Rat.cast : ℚ → ℝ) (hA x)
    push_cast at this
    simp [re, Matrix.mulVec, dotProduct, this]
  have ne : (⟨_, m1⟩ : Module.End.eigenspace (toLin' (re A)) (k : ℝ)) ≠ 0 := fun h0 => by
    have := congrFun (congrArg Subtype.val h0) x
    exact one_ne_zero this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ ne).1 h1 ⟨_, m2⟩
  have e := fun z => congrFun (congrArg Subtype.val hc) z
  have e1 := e x
  have e2 := e y
  have : (v x : ℝ) = v y := e1.symm.trans e2
  exact_mod_cast this

theorem smul_one_entry (c : ℤ) (x y : V) : (c • (1 : Matrix V V ℤ)) x y = if x = y then c else 0 := by
  rw [Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp

theorem act_linear (A : Matrix V V ℤ) (c : ℤ) {K : Type*} [Field K] (v : V → K) :
    act (aeval A (Polynomial.X - C c : ℤ[X])) v = act A v - (c : K) • v := by
  funext x
  rw [Pi.sub_apply, act_apply, act_apply, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  simp only [Matrix.sub_apply, smul_one_entry, Int.cast_sub, sub_mul, sum_sub_distrib]
  simp

/-- The eigenvalue `k` adds one dimension. -/
theorem sol_plus (h : Pair k A B) (hk : 2 ≤ k) {c : ℤ} (hck : c ≠ k) {τ : Equiv.Perm V}
    (hτ : ∀ x y, A (τ x) (τ y) = A x y) :
    finrank ℚ (sol ℚ (aeval A ((Polynomial.X - C k) * (Polynomial.X - C c) : ℤ[X])) τ) =
      1 + finrank ℚ (sol ℚ (aeval A (Polynomial.X - C c : ℤ[X])) τ) := by
  have hck' : ((k : ℚ) - c) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hck.symm
  have hm : ∀ v : V → ℚ, act (aeval A ((Polynomial.X - C k) * (Polynomial.X - C c) : ℤ[X])) v =
      act (aeval A (Polynomial.X - C k : ℤ[X])) (act (aeval A (Polynomial.X - C c : ℤ[X])) v) := fun v => by
    rw [map_mul, act_mul]
  have hm' : ∀ v : V → ℚ, act (aeval A ((Polynomial.X - C k) * (Polynomial.X - C c) : ℤ[X])) v =
      act (aeval A (Polynomial.X - C c : ℤ[X])) (act (aeval A (Polynomial.X - C k : ℤ[X])) v) := fun v => by
    rw [mul_comm, map_mul, act_mul]
  have hinv : ∀ c : ℤ, ∀ v ∈ twist ℚ τ 1, act (aeval A (Polynomial.X - C c : ℤ[X])) v ∈ twist ℚ τ 1 :=
    fun c v hv => by
      rw [act_linear]; exact Submodule.sub_mem _ (act_mem hτ hv) (Submodule.smul_mem _ _ hv)
  have hinf : sol ℚ (aeval A (Polynomial.X - C k : ℤ[X])) τ ⊓ sol ℚ (aeval A (Polynomial.X - C c : ℤ[X])) τ = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨h1, h2⟩
    have h1' := (mem_sol.1 h1).1
    have h2' := (mem_sol.1 h2).1
    rw [act_linear, sub_eq_zero] at h1' h2'
    have h3 : ((k : ℚ) - c) • v = 0 := by rw [sub_smul, ← h1', ← h2', sub_self]
    exact (smul_eq_zero.1 h3).resolve_left hck'
  have hsup : sol ℚ (aeval A (Polynomial.X - C k : ℤ[X])) τ ⊔ sol ℚ (aeval A (Polynomial.X - C c : ℤ[X])) τ =
      sol ℚ (aeval A ((Polynomial.X - C k) * (Polynomial.X - C c) : ℤ[X])) τ := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro v ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      change act _ v = 0
      rw [hm', show act (aeval A (Polynomial.X - C k : ℤ[X])) v = 0 from h1, map_zero]
    · rintro v ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      change act _ v = 0
      rw [hm, show act (aeval A (Polynomial.X - C c : ℤ[X])) v = 0 from h1, map_zero]
    · rintro v ⟨h1, h2⟩
      have h1' : act _ v = 0 := h1
      have e : v = ((k : ℚ) - c)⁻¹ • act (aeval A (Polynomial.X - C c : ℤ[X])) v +
          (-((k : ℚ) - c)⁻¹) • act (aeval A (Polynomial.X - C k : ℤ[X])) v := by
        rw [act_linear, act_linear, neg_smul, ← sub_eq_add_neg, ← smul_sub, sub_sub_sub_cancel_left,
          ← sub_smul, smul_smul, inv_mul_cancel₀ hck', one_smul]
      rw [e]
      refine Submodule.add_mem_sup (Submodule.smul_mem _ _ ⟨?_, hinv _ _ h2⟩)
        (Submodule.smul_mem _ _ ⟨?_, hinv _ _ h2⟩)
      · change act _ (act _ v) = 0; rw [← hm, h1']
      · change act _ (act _ v) = 0; rw [← hm', h1']
  have hone : finrank ℚ (sol ℚ (aeval A (Polynomial.X - C k : ℤ[X])) τ) = 1 := by
    have hV : Nonempty V := by
      rw [← Fintype.card_pos_iff]
      have h1 : (0 : ℤ) < Fintype.card V := by rw [h.card]; positivity
      exact_mod_cast h1
    obtain ⟨x₀⟩ := hV
    have m1 : (fun _ => (1 : ℚ)) ∈ sol ℚ (aeval A (Polynomial.X - C k : ℤ[X])) τ := by
      refine mem_sol.2 ⟨?_, fun _ => rfl⟩
      rw [act_linear, sub_eq_zero]; funext x
      have := congrArg (Int.cast : ℤ → ℚ) (h.rowA x)
      push_cast at this
      rw [act_apply]; simp [this]
    have ne : (⟨_, m1⟩ : sol ℚ (aeval A (Polynomial.X - C k : ℤ[X])) τ) ≠ 0 := fun h0 =>
      one_ne_zero (congrFun (congrArg Subtype.val h0) x₀)
    refine (finrank_eq_one_iff_of_ne_zero' _ ne).2 fun w => ⟨w.1 x₀, Subtype.ext (funext fun x => ?_)⟩
    have := rational_const h hk (mem_sol.1 w.2).1 x₀ x
    simpa using this
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (sol ℚ (aeval A (Polynomial.X - C k : ℤ[X])) τ)
    (sol ℚ (aeval A (Polynomial.X - C c : ℤ[X])) τ)
  rw [hinf, hsup, finrank_bot, hone, add_zero] at h4
  exact h4

/-- At degree 993 the eigenvalue 31 has multiplicity 406925. -/
theorem mult_31 (h : Pair 993 A B) (hc : ∑ x, tri (graph A) x = Fintype.card V * 183) :
    finrank ℚ (LinearMap.ker (act (K := ℚ) (aeval A (Polynomial.X - C 31 : ℤ[X])))) = 406925 := by
  have hX : (-((Polynomial.X : ℤ[X]) ^ 3 - C 931 * Polynomial.X ^ 2 - C 60667 * Polynomial.X - C 896550)) *
      (Polynomial.X - C 31) + 1 * ((Polynomial.X - C 993) * ((Polynomial.X + C 32) *
        (Polynomial.X ^ 2 - Polynomial.X - C 991))) = (C 3696966 : ℤ[X]) := by
    simp only [map_ofNat]; ring
  have hP : aeval A (((Polynomial.X : ℤ[X]) - C 31) * ((Polynomial.X - C 993) * ((Polynomial.X + C 32) *
        (Polynomial.X ^ 2 - Polynomial.X - C 991)))) = 0 := by
    rw [← annihilator h]; congr 1; simp only [map_ofNat]; norm_num; ring
  have t1 := finrank_trace (K := ℚ) (by norm_num) hP hX
  have t2 := finrank_trace (K := ℝ) (by norm_num) hP hX
  have e : LinearMap.ker (act (K := ℝ) (aeval A (Polynomial.X - C 31 : ℤ[X]))) =
      Module.End.eigenspace (toLin' (re A)) 31 := by
    ext v
    rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, act_linear, sub_eq_zero]
    simp [act, re]
  have h1 := first_kind h (by norm_num) (θ := 31) (by norm_num)
  rw [(trace_aQ h (by norm_num)).2, trace_Q h, (trace_DD_const h hc).1, ← e] at h1
  have h2 : (finrank ℝ (LinearMap.ker (act (K := ℝ) (aeval A (Polynomial.X - C 31 : ℤ[X])))) : ℝ) = 406925 := by
    push_cast at h1; norm_num at h1 ⊢; linarith
  rw [h2] at t2
  have h3 : trace (aeval A (1 * (((Polynomial.X : ℤ[X]) - C 993) * ((Polynomial.X + C 32) *
        (Polynomial.X ^ 2 - Polynomial.X - C 991))))) = 3696966 * 406925 := by exact_mod_cast t2.symm
  rw [h3] at t1
  have h4 : ((3696966 * finrank ℚ (LinearMap.ker (act (K := ℚ) (aeval A (Polynomial.X - C 31 : ℤ[X])))) : ℕ) : ℚ) =
      ((3696966 * 406925 : ℕ) : ℚ) := by push_cast at t1 ⊢; exact t1
  have h5 : 3696966 * finrank ℚ (LinearMap.ker (act (K := ℚ) (aeval A (Polynomial.X - C 31 : ℤ[X])))) =
      3696966 * 406925 := by exact_mod_cast h4
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h5

/-- **At degree 993 no symmetry has all its cycles of length `p r` with `p ∈ {2, 13, 37}` and
`r ∈ {5, 41}`.** -/
theorem no_free (h : Pair 993 A B) (hc : ∑ x, tri (graph A) x = Fintype.card V * 183)
    {σ : Equiv.Perm V} (hσ : Semiregular σ) (hA : ∀ x y, A (σ x) (σ y) = A x y) {p r : ℕ}
    (hp : p = 2 ∨ p = 13 ∨ p = 37) (hr : r = 5 ∨ r = 41) (ho : orderOf σ = p * r) : False := by
  have hpp : p.Prime := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hrp : r.Prime := by rcases hr with rfl | rfl <;> norm_num
  have hAj : ∀ j x y, A ((σ ^ j) x) ((σ ^ j) y) = A x y := fun j => by
    induction j with
    | zero => intro x y; rfl
    | succ j ih => intro x y; rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hA, ih]
  have oσr : orderOf (σ ^ r) = p := by
    rw [orderOf_pow_of_dvd hrp.ne_zero (ho ▸ dvd_mul_left r p), ho, Nat.mul_div_cancel _ hrp.pos]
  -- the eigenvalues 31 and 993 together, modulo `p`
  have s1 := free_mult (P₀ := (Polynomial.X - C 993) * (Polynomial.X - C 31 : ℤ[X]))
    (P₁ := (Polynomial.X + C 32) * (Polynomial.X ^ 2 - Polynomial.X - C 991))
    (X := -(C 1048514 * Polynomial.X ^ 2) - C 65011711 * Polynomial.X - C 946668451)
    (Y := C 1048514 * Polynomial.X - C 1041170559) (c := 3876305839875)
    (hσ.pow r) (hAj r) hpp (by rw [oσr]) (by rcases hp with rfl | rfl | rfl <;> norm_num)
    (by rw [← annihilator h]; congr 1; simp only [map_ofNat]; norm_num; ring)
    (by simp only [map_ofNat]; ring)
  -- the eigenvalue 31, modulo `r`
  have s2 := free_mult (P₀ := Polynomial.X - C 31) (P₁ := (Polynomial.X - C 993) * ((Polynomial.X + C 32) *
        (Polynomial.X ^ 2 - Polynomial.X - C 991)))
    (X := -(Polynomial.X ^ 3 - C 931 * Polynomial.X ^ 2 - C 60667 * Polynomial.X - C 896550)) (Y := 1)
    (c := 3696966) hσ hA hrp (by rw [ho]; exact dvd_mul_left r p)
    (by rcases hr with rfl | rfl <;> norm_num)
    (by rw [← annihilator h]; congr 1; simp only [map_ofNat]; norm_num; ring)
    (by simp only [map_ofNat]; ring)
  have plus := fun (τ : Equiv.Perm V) hτ => sol_plus (c := 31) (τ := τ) h (by norm_num) (by norm_num) hτ
  have pp : (σ ^ r) ^ p = 1 := by rw [← oσr]; exact pow_orderOf_eq_one _
  have all : ∀ M : Matrix V V ℤ, sol ℚ M 1 = LinearMap.ker (act M) := fun M => by
    ext v; rw [mem_sol, LinearMap.mem_ker]; simp
  rw [pp, plus 1 (fun _ _ => rfl), plus _ (hAj r), all, mult_31 h hc, s2] at s1
  generalize finrank ℚ (sol ℚ (aeval A (Polynomial.X - C 31 : ℤ[X])) σ) = z at s1
  rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> omega

end GenMoore

