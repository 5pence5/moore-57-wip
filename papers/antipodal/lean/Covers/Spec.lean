import Covers.Cut

/-!
# Eigenvalues of a cover

`second_le`: the second eigenvalue `θ`, without diagonalising anything.
`multiplicity`: the trace of an idempotent gives the divisibility condition.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {rel : V → V → Prop} [DecidableRel rel] {k a μ : ℕ}

/-- The fibre matrix. -/
def fibM (rel : V → V → Prop) [DecidableRel rel] : Matrix V V ℝ := of fun x y => if rel x y then 1 else 0

/-- The all-ones matrix. -/
def oneM (V : Type*) : Matrix V V ℝ := of fun _ _ => 1

namespace Cover

variable (h : Cover G rel k a μ)
include h

lemma adj_sq : G.adjMatrix ℝ * G.adjMatrix ℝ =
    (k : ℝ) • 1 + (a : ℝ) • G.adjMatrix ℝ + (μ : ℝ) • (oneM V - fibM rel - G.adjMatrix ℝ) := by
  ext x y
  have e : (G.adjMatrix ℝ * G.adjMatrix ℝ) x y = (nb G x ∩ nb G y).card := by
    rw [Matrix.mul_apply]
    simp only [SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, ← ite_and, sum_boole]
    congr 2; ext z; simp [G.adj_comm]
  rw [e]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply, oneM, fibM, Matrix.of_apply]
  by_cases h1 : x = y
  · subst h1; simp [h.reg, h.refl]
  · by_cases h2 : rel x y
    · have h3 : nb G x ∩ nb G y = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro z hz
        simp only [mem_inter, mem_nb] at hz
        exact h1 (h.uniq hz.1.symm hz.2.symm h2)
      simp [h1, h2, h3, h.na h2]
    · by_cases h3 : G.Adj x y
      · simp [h1, h2, h3, h.adj x y h3]
      · simp [h1, h2, h3, h.two x y h2 h3]

lemma adj_fib : G.adjMatrix ℝ * fibM rel = oneM V - fibM rel := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [SimpleGraph.adjMatrix_apply, fibM, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← ite_and,
    sum_boole, Matrix.sub_apply, oneM]
  by_cases q : rel x y
  · have : univ.filter (fun z => G.Adj x z ∧ rel z y) = ∅ := by
      rw [filter_eq_empty_iff]; rintro z - ⟨h1, h2⟩
      exact h.na (h.trans q (h.symm h2)) h1
    simp [this, q]
  · obtain ⟨w, h1, h2⟩ := h.ex x y q
    have : univ.filter (fun z => G.Adj x z ∧ rel z y) = {w} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h3, h4⟩; exact h.uniq h3 h2 (h.trans h4 h1)
      · rintro rfl; exact ⟨h2, h.symm h1⟩
    simp [this, q]

omit h in
lemma oneM_tr : (oneM V)ᵀ = oneM V := rfl

lemma fib_tr : (fibM rel)ᵀ = fibM rel := by
  ext x y; simp only [transpose_apply, fibM, Matrix.of_apply]
  congr 1; exact propext ⟨h.symm, h.symm⟩

lemma fib_adj : fibM rel * G.adjMatrix ℝ = oneM V - fibM rel := by
  have := congrArg transpose h.adj_fib
  rwa [transpose_mul, transpose_sub, h.fib_tr, SimpleGraph.transpose_adjMatrix, oneM_tr] at this

lemma fib_sq (x₀ : V) : fibM rel * fibM rel = ((fib rel x₀).card : ℝ) • fibM rel := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [fibM, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← ite_and, sum_boole, Matrix.smul_apply, smul_eq_mul]
  by_cases q : rel x y
  · have : univ.filter (fun z => rel x z ∧ rel z y) = fib rel x := by
      ext z; simp only [mem_filter, mem_univ, true_and, mem_fib]
      exact ⟨fun t => t.1, fun t => ⟨t, h.trans (h.symm t) q⟩⟩
    rw [this, h.fib_card_eq x x₀]; simp [q]
  · have : univ.filter (fun z => rel x z ∧ rel z y) = ∅ := by
      rw [filter_eq_empty_iff]; rintro z - ⟨h1, h2⟩; exact q (h.trans h1 h2)
    simp [this, q]

lemma adj_one : G.adjMatrix ℝ * oneM V = (k : ℝ) • oneM V := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [SimpleGraph.adjMatrix_apply, oneM, Matrix.of_apply, mul_one, sum_boole, Matrix.smul_apply, smul_eq_mul]
  rw [← h.reg x, nb]

lemma one_adj : oneM V * G.adjMatrix ℝ = (k : ℝ) • oneM V := by
  have := congrArg transpose h.adj_one
  rwa [transpose_mul, transpose_smul, SimpleGraph.transpose_adjMatrix, oneM_tr] at this

lemma fib_one (x₀ : V) : fibM rel * oneM V = ((fib rel x₀).card : ℝ) • oneM V := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [fibM, oneM, Matrix.of_apply, mul_one, sum_boole, Matrix.smul_apply, smul_eq_mul]
  rw [← h.fib_card_eq x x₀, fib]

lemma one_fib (x₀ : V) : oneM V * fibM rel = ((fib rel x₀).card : ℝ) • oneM V := by
  have := congrArg transpose (h.fib_one x₀)
  rwa [transpose_mul, transpose_smul, h.fib_tr, oneM_tr] at this

/-- The second eigenvalue is at most `θ`. -/
theorem second_le {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (h1 : θ * τ = k) (h2 : θ - τ = a - μ) :
    SecondLE G θ := by
  intro f hf
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · simp
  set r : ℝ := ((fib rel x₀).card : ℝ) with hr
  have hr0 : 0 < r := by
    rw [hr]; exact_mod_cast card_pos.mpr ⟨x₀, by simpa using h.refl x₀⟩
  set A := G.adjMatrix ℝ
  set R := fibM rel
  have e0 : ∑ x, ∑ y, (if G.Adj x y then f x * f y else 0) = f ⬝ᵥ (A *ᵥ f) := by
    simp only [dotProduct, mulVec, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp [A, SimpleGraph.adjMatrix_apply]
  have e1 : ∑ x, f x ^ 2 = f ⬝ᵥ f := by simp [dotProduct, pow_two]
  have hone : oneM V *ᵥ f = 0 := by
    ext x; simp [mulVec, dotProduct, oneM, hf]
  have tA : Aᵀ = A := SimpleGraph.transpose_adjMatrix ..
  have mv : ∀ (M N : Matrix V V ℝ), (M *ᵥ f) ⬝ᵥ (N *ᵥ f) = f ⬝ᵥ ((Mᵀ * N) *ᵥ f) := by
    intro M N
    rw [← mulVec_mulVec, dotProduct_mulVec f, vecMul_transpose]
  -- the vector `(A - θ) g`, with `g` the part of `f` with sum zero on each fibre
  have AA : (A *ᵥ f) ⬝ᵥ (A *ᵥ f) = k * (f ⬝ᵥ f) + (a - μ) * (f ⬝ᵥ (A *ᵥ f)) - μ * (f ⬝ᵥ (R *ᵥ f)) := by
    rw [mv, tA, h.adj_sq]
    simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hone, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_zero]
    ring
  have AR : (A *ᵥ f) ⬝ᵥ (R *ᵥ f) = - (f ⬝ᵥ (R *ᵥ f)) := by
    rw [mv, tA, h.adj_fib, sub_mulVec, hone, zero_sub, dotProduct_neg]
  have RR : (R *ᵥ f) ⬝ᵥ (R *ᵥ f) = r * (f ⬝ᵥ (R *ᵥ f)) := by
    rw [mv, h.fib_tr, h.fib_sq x₀, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have pos1 : 0 ≤ (R *ᵥ f) ⬝ᵥ (R *ᵥ f) := by
    simp only [dotProduct, ← pow_two]; positivity
  have hH : 0 ≤ f ⬝ᵥ (R *ᵥ f) := by
    rw [RR] at pos1; exact nonneg_of_mul_nonneg_right pos1 hr0
  let w : V → ℝ := A *ᵥ f - θ • f + ((1 + θ) / r) • (R *ᵥ f)
  have pos2 : 0 ≤ w ⬝ᵥ w := by simp only [dotProduct, ← pow_two]; positivity
  have ew : w ⬝ᵥ w = (θ + τ) * (θ * (f ⬝ᵥ f) - f ⬝ᵥ (A *ᵥ f))
      - (μ + (1 + θ) ^ 2 / r) * (f ⬝ᵥ (R *ᵥ f)) := by
    have c1 : (A *ᵥ f) ⬝ᵥ f = f ⬝ᵥ (A *ᵥ f) := dotProduct_comm _ _
    have c2 : (R *ᵥ f) ⬝ᵥ f = f ⬝ᵥ (R *ᵥ f) := dotProduct_comm _ _
    have c3 : (R *ᵥ f) ⬝ᵥ (A *ᵥ f) = - (f ⬝ᵥ (R *ᵥ f)) := by rw [dotProduct_comm, AR]
    simp only [w, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, AA, AR, RR, c1, c2, c3, ← h1, ← h2]
    field_simp
    ring
  rw [e0, e1]
  have h3 : 0 ≤ (μ + (1 + θ) ^ 2 / r) * (f ⬝ᵥ (R *ᵥ f)) := by positivity
  have h4 : 0 ≤ (θ + τ) * (θ * (f ⬝ᵥ f) - f ⬝ᵥ (A *ᵥ f)) := by linarith
  have := nonneg_of_mul_nonneg_right h4 (by linarith : 0 < θ + τ)
  linarith

/-- On vectors with sum zero on every fibre, the quadratic form is at least `-τ |f|²`. -/
theorem lower {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (h1 : θ * τ = k) (h2 : θ - τ = a - μ)
    (f : V → ℝ) (hf : ∑ x, f x = 0) (hR : fibM rel *ᵥ f = 0) :
    -τ * ∑ x, f x ^ 2 ≤ ∑ x, ∑ y, (if G.Adj x y then f x * f y else 0) := by
  set A := G.adjMatrix ℝ
  have e0 : ∑ x, ∑ y, (if G.Adj x y then f x * f y else 0) = f ⬝ᵥ (A *ᵥ f) := by
    simp only [dotProduct, mulVec, mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp [A, SimpleGraph.adjMatrix_apply]
  have e1 : ∑ x, f x ^ 2 = f ⬝ᵥ f := by simp [dotProduct, pow_two]
  have hone : oneM V *ᵥ f = 0 := by
    ext x; simp [mulVec, dotProduct, oneM, hf]
  have tA : Aᵀ = A := SimpleGraph.transpose_adjMatrix ..
  have AA : (A *ᵥ f) ⬝ᵥ (A *ᵥ f) = k * (f ⬝ᵥ f) + (a - μ) * (f ⬝ᵥ (A *ᵥ f)) := by
    have : (A *ᵥ f) ⬝ᵥ (A *ᵥ f) = f ⬝ᵥ ((A * A) *ᵥ f) := by
      rw [← mulVec_mulVec, dotProduct_mulVec f, ← tA, vecMul_transpose, tA]
    rw [this, h.adj_sq]
    simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hone, hR, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_zero]
    ring
  let w : V → ℝ := A *ᵥ f + τ • f
  have pos2 : 0 ≤ w ⬝ᵥ w := by simp only [dotProduct, ← pow_two]; positivity
  have ew : w ⬝ᵥ w = (θ + τ) * (f ⬝ᵥ (A *ᵥ f) + τ * (f ⬝ᵥ f)) := by
    have c1 : (A *ᵥ f) ⬝ᵥ f = f ⬝ᵥ (A *ᵥ f) := dotProduct_comm _ _
    simp only [w, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, AA, c1, ← h1, ← h2]
    ring
  rw [e0, e1]
  rw [ew] at pos2
  have := nonneg_of_mul_nonneg_right pos2 (by linarith : 0 < θ + τ)
  linarith

/-- The multiplicity of `θ` is a whole number `N`. -/
theorem multiplicity {θ τ : ℝ} (hθ : 0 < θ) (hτ : 0 < τ) (h1 : θ * τ = k) (h2 : θ - τ = a - μ)
    (x₀ : V) : ∃ N : ℕ, (N : ℝ) * (θ + τ) = τ * ((k + 1) * ((fib rel x₀).card - 1)) := by
  set r : ℝ := ((fib rel x₀).card : ℝ) with hr
  have hr0 : 0 < r := by
    rw [hr]; exact_mod_cast card_pos.mpr ⟨x₀, by simpa using h.refl x₀⟩
  set A := G.adjMatrix ℝ
  set R := fibM rel
  have hs : θ + τ ≠ 0 := by positivity
  have hv : (Fintype.card V : ℝ) = (k + 1) * r := by rw [h.card_eq x₀]; push_cast; rw [hr]
  let M : Matrix V V ℝ := r • A - oneM V + R + (τ * r) • 1 - τ • R
  have hJJ : oneM V * oneM V = ((k + 1) * r) • oneM V := by
    ext x y; rw [Matrix.mul_apply]; simp [oneM, hv]
  have hM : M * M = (r * (θ + τ)) • M := by
    have hcount : ∀ y : V, G.Adj x₀ y → (k : ℝ) = 1 + a + (r - 1) * μ := by
      intro y hy
      have := h.count hy
      rw [h.fib_card_eq y x₀] at this
      have h3 : 1 ≤ (fib rel x₀).card := by
        exact card_pos.mpr ⟨x₀, by simpa using h.refl x₀⟩
      have h4 : (k : ℝ) = ((1 + a + ((fib rel x₀).card - 1) * μ : ℕ) : ℝ) := by exact_mod_cast this
      rw [h4]; push_cast [Nat.cast_sub h3]; rw [hr]
    have hkpos : 0 < k := by
      have : (0 : ℝ) < k := by rw [← h1]; positivity
      exact_mod_cast this
    obtain ⟨y, hy⟩ : (nb G x₀).Nonempty := by rw [← card_pos, h.reg]; exact hkpos
    have hc := hcount y (by simpa using hy)
    have a1 := h.adj_sq; have a2 := h.adj_fib; have a3 := h.fib_adj; have a4 := h.fib_sq x₀
    have a5 := h.adj_one; have a6 := h.one_adj; have a7 := h.fib_one x₀; have a8 := h.one_fib x₀
    rw [← hr] at a4 a7 a8
    change A * A = _ at a1
    simp only [M, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    rw [show A * A = _ from a1, show A * R = _ from a2, show R * A = _ from a3, show R * R = _ from a4,
      show A * oneM V = _ from a5, show oneM V * A = _ from a6, show R * oneM V = _ from a7,
      show oneM V * R = _ from a8, hJJ]
    simp only [show G.adjMatrix ℝ = A from rfl, show fibM rel = R from rfl]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    generalize A x y = p
    generalize R x y = q
    generalize (1 : Matrix V V ℝ) x y = i
    have hJ : oneM V x y = 1 := rfl
    rw [hJ]
    have hμ : (μ : ℝ) * r = (θ + 1) * (τ - 1) := by linear_combination h2 - hc - h1
    have ha : (a : ℝ) = μ + θ - τ := by linarith
    rw [← h1, ha]
    linear_combination (r * (1 - q)) * hμ
  let E : Matrix V V ℝ := (r * (θ + τ))⁻¹ • M
  have hc0 : r * (θ + τ) ≠ 0 := by positivity
  have hE : E * E = E := by
    simp only [E, smul_mul_assoc, mul_smul_comm, hM, smul_smul]
    congr 1; field_simp
  have h3 : IsIdempotentElem (toLin' E) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← toLin'_mul, hE]
  have h4 := (LinearMap.isProj_range_iff_isIdempotentElem (toLin' E)).2 h3
  have h5 := h4.trace
  rw [trace_toLin'_eq] at h5
  refine ⟨Module.finrank ℝ (LinearMap.range (toLin' E)), ?_⟩
  have t1 : trace A = 0 := SimpleGraph.trace_adjMatrix ..
  have t2 : trace (oneM V) = Fintype.card V := by simp [trace, oneM]
  have t3 : trace R = Fintype.card V := by simp [trace, R, fibM, h.refl]
  have t4 : trace E = (r * (θ + τ))⁻¹ * (τ * r * Fintype.card V - τ * Fintype.card V) := by
    simp only [E, M, trace_smul, trace_sub, trace_add, t1, t2, t3, trace_one, smul_eq_mul]; ring
  rw [← h5, t4, hv]; field_simp

/-- Either `a = μ`, or the eigenvalues are whole numbers with a divisibility condition. -/
theorem eigenvalues (x₀ : V) (hk : 0 < k) (hr : 2 ≤ (fib rel x₀).card) :
    ∃ θ τ : ℝ, 0 < θ ∧ 0 < τ ∧ θ * τ = k ∧ θ - τ = a - μ ∧ SecondLE G θ ∧
      (a = μ ∨ ∃ H T : ℕ, θ = H ∧ τ = T ∧ H + T ∣ T * ((k + 1) * ((fib rel x₀).card - 1))) := by
  set r := (fib rel x₀).card with hrd
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set d : ℝ := (a : ℝ) - μ with hd
  set σ : ℝ := √(d ^ 2 + 4 * k) with hσ
  have s1 : σ ^ 2 = d ^ 2 + 4 * k := Real.sq_sqrt (by positivity)
  have s0 : |d| < σ := by
    rw [hσ]; apply Real.lt_sqrt_of_sq_lt; rw [sq_abs]; linarith
  obtain ⟨s2, s3⟩ := abs_lt.mp s0
  have p1 : 0 < (σ + d) / 2 := by linarith
  have p2 : 0 < (σ - d) / 2 := by linarith
  have p3 : (σ + d) / 2 * ((σ - d) / 2) = k := by linear_combination s1 / 4
  have p4 : (σ + d) / 2 - (σ - d) / 2 = a - μ := by rw [← hd]; ring
  refine ⟨_, _, p1, p2, p3, p4, h.second_le p1 p2 p3 p4, ?_⟩
  by_cases hq : a = μ
  · exact Or.inl hq
  right
  obtain ⟨N, hN⟩ := h.multiplicity p1 p2 p3 p4 x₀
  have d0 : d ≠ 0 := by rw [hd, sub_ne_zero]; exact_mod_cast hq
  set m : ℝ := (k + 1) * ((r : ℝ) - 1) with hm
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have m0 : 0 < m := by rw [hm]; apply mul_pos <;> linarith
  have e1 : σ * (2 * N - m) = - (d * m) := by linear_combination 2 * hN
  have e2 : 2 * (N : ℝ) - m ≠ 0 := by
    intro q; rw [q, mul_zero] at e1
    exact mul_ne_zero d0 m0.ne' (by linarith)
  -- `σ` is rational, so it is a whole number
  let D : ℕ := ((a : ℤ) - μ).natAbs ^ 2 + 4 * k
  have hD : σ = √(D : ℝ) := by
    rw [hσ, hd]; congr 1
    simp only [D]; push_cast
    rw [Nat.cast_natAbs]; push_cast; rw [sq_abs]
  have hrat : ¬ Irrational σ := by
    intro q
    apply q
    refine ⟨-(((a : ℚ) - μ) * ((k + 1) * (r - 1))) / (2 * N - (k + 1) * (r - 1)), ?_⟩
    push_cast
    rw [div_eq_iff (by rw [hm] at e2; exact e2), ← hm, e1, hd]
  rw [hD, irrational_sqrt_natCast_iff, not_not] at hrat
  obtain ⟨q, hq2⟩ := hrat
  have hσq : σ = q := by rw [hD, hq2]; push_cast; exact Real.sqrt_mul_self (Nat.cast_nonneg _)
  have hz : (q : ℤ) ^ 2 = ((a : ℤ) - μ) ^ 2 + 4 * k := by
    have : (q : ℝ) ^ 2 = ((a : ℝ) - μ) ^ 2 + 4 * k := by rw [← hσq, s1, hd]
    exact_mod_cast this
  have hpar : ((q : ℤ) - ((a : ℤ) - μ)) % 2 = 0 := by
    have h5 : (((q : ℤ) - ((a : ℤ) - μ)) * ((q : ℤ) + ((a : ℤ) - μ))) % 2 = 0 := by
      have : ((q : ℤ) - ((a : ℤ) - μ)) * ((q : ℤ) + ((a : ℤ) - μ)) = 2 * (2 * k) := by linear_combination hz
      omega
    rcases Int.emod_two_eq_zero_or_one ((q : ℤ) - ((a : ℤ) - μ)) with h6 | h6
    · exact h6
    · have h7 : ((q : ℤ) + ((a : ℤ) - μ)) % 2 = 1 := by omega
      rw [Int.mul_emod, h6, h7] at h5; norm_num at h5
  rw [hσq] at s2 s3
  have z1 : -((a : ℤ) - μ) < q := by rw [hd] at s2; have : -((a : ℝ) - μ) < q := by linarith
                                     exact_mod_cast this
  have z2 : ((a : ℤ) - μ) < q := by rw [hd] at s3; exact_mod_cast s3
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (q : ℤ) - ((a : ℤ) - μ) = 2 * T := ⟨(((q : ℤ) - ((a : ℤ) - μ)) / 2).toNat, by omega⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, (q : ℤ) + ((a : ℤ) - μ) = 2 * H := ⟨(((q : ℤ) + ((a : ℤ) - μ)) / 2).toNat, by omega⟩
  have hT' : (q : ℝ) - ((a : ℝ) - μ) = 2 * T := by exact_mod_cast hT
  have hH' : (q : ℝ) + ((a : ℝ) - μ) = 2 * H := by exact_mod_cast hH
  refine ⟨H, T, by rw [hσq, hd, hH']; ring, by rw [hσq, hd, hT']; ring, ⟨N, ?_⟩⟩
  have e3 : ((H : ℝ) + T) = q := by linarith
  have e4 : (T : ℝ) * ((k + 1) * (r - 1)) = (H + T) * N := by
    have e5 : (σ - d) / 2 = T := by rw [hσq, hd, hT']; ring
    have e6 : (N : ℝ) * q = T * m := by rw [← hσq, ← e5]; linear_combination hN
    rw [e3, ← hm]; linear_combination -e6
  have : ((T * ((k + 1) * (r - 1)) : ℕ) : ℝ) = (((H + T) * N : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; exact e4
  exact_mod_cast this

end Cover
end Covers
