import GenMoore.Even

/-!
# Symmetries of prime order of a solution with period 2

Let `σ` be a symmetry of prime order `p` that fixes `f` of the `n = k² + 1` vertices. If `(n - f) / p`
is odd, then `4k - 3` or `4k - 7` is a square in every field that contains a primitive `p`-th root of
unity. In the integers this means that one of them is a square, or `p ≡ 1 (mod 4)` and one of them
is `p` times a square.
-/

set_option linter.unusedSectionVars false

namespace GenMoore

open Matrix Finset Module

/-! ### The parity argument over any field -/

section Parity

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- If `T² = c` on a space of odd dimension over `K`, then `c` is a square in `K`. -/
theorem isSquare_of_odd' (T : W →ₗ[K] W) (c : K) (hT : ∀ w, T (T w) = c • w)
    (hodd : Odd (finrank K W)) : IsSquare c := by
  have h1 : T * T = c • (1 : W →ₗ[K] W) := LinearMap.ext fun w => by simpa using hT w
  have h2 := congrArg LinearMap.det h1
  rw [map_mul, LinearMap.det_smul, map_one, mul_one] at h2
  obtain ⟨t, ht⟩ := hodd
  rw [ht] at h2
  by_cases hc : c = 0
  · rw [hc]; exact ⟨0, by simp⟩
  · refine ⟨LinearMap.det T / c ^ t, ?_⟩
    field_simp
    linear_combination -h2

/-- Two maps that take turns, `g² = c - h` and `h² = c - g`, on a space of odd dimension: then
`4c + 1` or `4c - 3` is a square. -/
theorem taking_turns (g h : W →ₗ[K] W) (c : K) (h1 : ∀ w, g (g w) = c • w - h w)
    (h2 : ∀ w, h (h w) = c • w - g w) (hodd : Odd (finrank K W)) :
    IsSquare (4 * c + 1) ∨ IsSquare (4 * c - 3) := by
  have hh : ∀ w, h w = c • w - g (g w) := fun w => by rw [h1]; abel
  have com : ∀ w, g (h w) = h (g w) := fun w => by rw [hh, hh, map_sub, map_smul]
  let P := g - h
  have hP : ∀ w, P w = g w - h w := fun w => rfl
  -- on the range of `P` the two maps add up to the identity
  have hs : ∀ w, h (P w) = P w - g (P w) := fun w => by
    rw [hP, map_sub, map_sub, h1, h2, com]; abel
  rw [← P.finrank_range_add_finrank_ker, Nat.odd_add] at hodd
  rcases Nat.even_or_odd (finrank K (LinearMap.ker P)) with he | ho
  · right
    let T := (2 : K) • g - 1
    have hT : ∀ w, T w = (2 : K) • g w - w := fun w => rfl
    refine isSquare_of_odd' (T.restrict (p := LinearMap.range P) (q := LinearMap.range P) ?_) _ ?_
      (hodd.2 he)
    · rintro _ ⟨w, rfl⟩
      exact ⟨T w, by rw [hT, hT, hP, hP, map_sub, map_sub, map_smul, map_smul, map_sub, com]; module⟩
    · rintro ⟨_, w, rfl⟩
      refine Subtype.ext ?_
      change T (T (P w)) = (4 * c - 3) • P w
      have e := h1 (P w)
      rw [hs] at e
      rw [hT, hT, map_sub, map_smul, e]; module
  · left
    let T := (2 : K) • g + 1
    have hT : ∀ w, T w = (2 : K) • g w + w := fun w => rfl
    refine isSquare_of_odd' (T.restrict (p := LinearMap.ker P) (q := LinearMap.ker P) ?_) _ ?_ ho
    · intro w hw
      rw [LinearMap.mem_ker, hP, sub_eq_zero] at hw ⊢
      rw [hT, map_add, map_add, map_smul, map_smul, ← hw, ← com, ← hw]
    · rintro ⟨w, hw⟩
      refine Subtype.ext ?_
      change T (T w) = (4 * c + 1) • w
      rw [LinearMap.mem_ker, hP, sub_eq_zero] at hw
      have e := h1 w
      rw [← hw] at e
      rw [hT, hT, map_add, map_smul, e]; module

end Parity

/-! ### The functions that a symmetry multiplies by `ζ` -/

section Space

variable {V : Type*} [Fintype V] [DecidableEq V] (K : Type*) [Field K]

/-- the functions `v` with `v (σ x) = ζ v x` -/
def twist (σ : Equiv.Perm V) (ζ : K) : Submodule K (V → K) where
  carrier := {v | ∀ x, v (σ x) = ζ * v x}
  add_mem' {v w} hv hw x := by simp only [Pi.add_apply, hv x, hw x]; ring
  zero_mem' x := by simp
  smul_mem' c v hv x := by simp only [Pi.smul_apply, hv x, smul_eq_mul]; ring

variable {K}

theorem mem_twist {σ : Equiv.Perm V} {ζ : K} {v : V → K} :
    v ∈ twist K σ ζ ↔ ∀ x, v (σ x) = ζ * v x := Iff.rfl

omit [Fintype V] [DecidableEq V] in
theorem pow_fix {τ : Equiv.Perm V} {x : V} (h : τ x = x) (j : ℕ) : (τ ^ j) x = x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, Equiv.Perm.mul_apply, h, ih]

/-- its dimension is the number of orbits of length `p` -/
theorem finrank_twist [CharZero K] {p : ℕ} (hp : p.Prime) {σ : Equiv.Perm V} (hσ : σ ^ p = 1)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    finrank K (twist K σ ζ) * p + Fintype.card {x // σ x = x} = Fintype.card V := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hz0 : ζ ≠ 0 := hζ.ne_zero hp.ne_zero
  let T : ℕ → (V → K) →ₗ[K] (V → K) := fun i => LinearMap.funLeft K K ⇑(σ ^ i)
  let e : (V → K) →ₗ[K] (V → K) := (p : K)⁻¹ • ∑ i ∈ range p, (ζ⁻¹ ^ i) • T i
  have he : ∀ v x, e v x = (p : K)⁻¹ * ∑ i ∈ range p, ζ⁻¹ ^ i * v ((σ ^ i) x) := fun v x => by
    simp [e, T, LinearMap.sum_apply, Finset.sum_apply, LinearMap.funLeft_apply]
  have proj : LinearMap.IsProj (twist K σ ζ) e := by
    refine ⟨fun v x => ?_, fun v hv => ?_⟩
    · rw [he, he, ← mul_assoc, mul_comm ζ, mul_assoc]
      congr 1
      have h1 : ∀ i, ζ⁻¹ ^ i * v ((σ ^ i) (σ x)) = ζ * (ζ⁻¹ ^ (i + 1) * v ((σ ^ (i + 1)) x)) :=
        fun i => by rw [pow_succ σ, Equiv.Perm.mul_apply, pow_succ ζ⁻¹]; field_simp
      rw [sum_congr rfl fun i _ => h1 i, ← mul_sum]
      congr 1
      have h2 := sum_range_succ (fun i => ζ⁻¹ ^ i * v ((σ ^ i) x)) p
      rw [sum_range_succ' (fun i => ζ⁻¹ ^ i * v ((σ ^ i) x)) p, hσ, hζ.inv.pow_eq_one] at h2
      simpa using h2
    · funext x
      have h1 : ∀ i, v ((σ ^ i) x) = ζ ^ i * v x := fun i => by
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ' σ, Equiv.Perm.mul_apply, hv, ih, pow_succ]; ring
      rw [he, sum_congr rfl fun i _ => by rw [h1 i, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0,
        one_pow, one_mul]]
      simp [hp0]
  have tr : ∀ i, LinearMap.trace K (V → K) (T i) = Fintype.card {x // (σ ^ i) x = x} := fun i => by
    have : T i = (Matrix.of fun x y => if (σ ^ i) x = y then (1 : K) else 0).mulVecLin := by
      refine LinearMap.ext fun v => funext fun x => ?_
      simp [T, LinearMap.funLeft_apply, Matrix.mulVec, dotProduct]
    rw [this, Matrix.trace_mulVecLin_eq, Matrix.trace, Fintype.card_subtype, card_filter]
    push_cast
    exact sum_congr rfl fun x _ => by simp
  have fix : ∀ i ∈ range p, i ≠ 0 → Fintype.card {x // (σ ^ i) x = x} = Fintype.card {x // σ x = x} :=
    fun i hi h0 => by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun h => ?_, fun h => ?_⟩)
      · have cop : Nat.Coprime i p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hd =>
          h0 (Nat.eq_zero_of_dvd_of_lt hd (mem_range.1 hi)))
        obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hp.one_lt
        have h2 : σ ^ (i * m) = σ := by
          conv_lhs => rw [← Nat.div_add_mod (i * m) p, hm.2, pow_add, pow_mul, hσ, one_pow, one_mul,
            pow_one]
        have h1 := pow_fix h m
        rwa [← pow_mul, h2] at h1
      · exact pow_fix h i
  have geo : ∑ i ∈ range p, ζ⁻¹ ^ i = 0 := hζ.inv.geom_sum_eq_zero hp.one_lt
  have h1 : (finrank K (twist K σ ζ) : K) = LinearMap.trace K (V → K) e := proj.trace.symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [sum_range_succ'] at geo
  have h2 : LinearMap.trace K (V → K) e = ((m + 1 : ℕ) : K)⁻¹ *
      ((Fintype.card V : K) - Fintype.card {x // σ x = x}) := by
    simp only [e, map_smul, map_sum, tr, smul_eq_mul]
    congr 1
    rw [sum_range_succ', sum_congr rfl fun i hi => by
      rw [fix (i + 1) (mem_range.2 (by have := mem_range.1 hi; omega)) (by omega)], ← sum_mul]
    simp only [pow_zero] at geo ⊢
    simp only [Equiv.Perm.coe_one, id, one_mul]
    have e0 : (Fintype.card {_x : V // True} : K) = Fintype.card V := by
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)]
    rw [e0]
    linear_combination (Fintype.card {x // σ x = x} : K) * geo
  have h3 : ((finrank K (twist K σ ζ) * (m + 1) + Fintype.card {x // σ x = x} : ℕ) : K) =
      (Fintype.card V : K) := by
    push_cast at hp0 h2 ⊢
    rw [h1, h2]; field_simp; ring
  exact_mod_cast h3

variable {k : ℤ} {A B : Matrix V V ℤ}

/-- the matrix acting on functions with values in `K` -/
def act (A : Matrix V V ℤ) : (V → K) →ₗ[K] (V → K) := (A.map (Int.castRingHom K)).mulVecLin

theorem act_apply (A : Matrix V V ℤ) (v : V → K) (x : V) : act A v x = ∑ y, (A x y : K) * v y := by
  simp [act, Matrix.mulVec, dotProduct]

theorem act_mem {σ : Equiv.Perm V} (hA : ∀ x y, A (σ x) (σ y) = A x y) {ζ : K} {v : V → K}
    (hv : v ∈ twist K σ ζ) : act A v ∈ twist K σ ζ := fun x => by
  rw [act_apply, act_apply, ← Equiv.sum_comp σ, mul_sum]
  exact sum_congr rfl fun y _ => by rw [hA, hv y]; ring

theorem act_act (h : Half k A B) {v : V → K} (hv : ∑ y, v y = 0) :
    act A (act A v) = ((k : K) - 1) • v - act B v := by
  funext x
  have h1 : act A (act A v) x = ∑ y, ((∑ z, A x z * A z y : ℤ) : K) * v y := by
    simp only [act_apply, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun z _ => by ring
  rw [h1]
  simp only [h.sqA, Pi.sub_apply, Pi.smul_apply, act_apply, smul_eq_mul]
  push_cast
  simp only [sub_mul, add_mul, one_mul, sum_sub_distrib, sum_add_distrib, hv]
  simp
  ring

/-- **Odd multiplicity forces a square.** `σ` is a symmetry of prime order `p` of `A`, and
`(n - f) / p` is odd, where `f` is the number of fixed vertices. -/
theorem symmetry_square [CharZero K] (h : Pair k A B) {p : ℕ} (hp : p.Prime) {σ : Equiv.Perm V}
    (hσ : σ ^ p = 1) (hA : ∀ x y, A (σ x) (σ y) = A x y) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {d : ℕ} (hd : d * p + Fintype.card {x // σ x = x} = Fintype.card V) (hodd : Odd d) :
    IsSquare ((4 * k - 3 : ℤ) : K) ∨ IsSquare ((4 * k - 7 : ℤ) : K) := by
  have hdim : finrank K (twist K σ ζ) = d := by
    have := finrank_twist hp hσ hζ
    exact Nat.eq_of_mul_eq_mul_right hp.pos (by omega)
  have hB : ∀ x y, B (σ x) (σ y) = B x y := fun x y => by
    have h1 := h.sqA (σ x) (σ y)
    rw [← Equiv.sum_comp σ] at h1
    simp only [hA, h.sqA x y, σ.injective.eq_iff] at h1
    linarith
  have hsum : ∀ v ∈ twist K σ ζ, ∑ y, v y = 0 := fun v hv => by
    have h1 : ∑ y, v y = ζ * ∑ y, v y := by
      conv_lhs => rw [← Equiv.sum_comp σ]
      rw [mul_sum]; exact sum_congr rfl fun y _ => hv y
    have h2 : (1 - ζ) * ∑ y, v y = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h2).resolve_left fun h3 => hζ.ne_one hp.one_lt (by linear_combination -h3)
  have key := taking_turns ((act A).restrict (p := twist K σ ζ) (q := twist K σ ζ) fun v hv => act_mem hA hv)
    ((act B).restrict (p := twist K σ ζ) (q := twist K σ ζ) fun v hv => act_mem hB hv) ((k : K) - 1)
    (fun w => Subtype.ext (act_act h.toHalf (hsum w w.2)))
    (fun w => Subtype.ext (act_act h.swap.toHalf (hsum w w.2))) (by rw [hdim]; exact hodd)
  push_cast
  rcases key with h1 | h1
  · left; convert h1 using 1; ring
  · right; convert h1 using 1; ring

end Space

end GenMoore
