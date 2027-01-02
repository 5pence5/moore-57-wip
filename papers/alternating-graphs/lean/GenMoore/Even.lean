import GenMoore.Degree

/-!
# Period 2: triangles, shared edges, spectrum and far vertices

`A` is a solution of `Θ²(A) = A` and `B = Θ(A)`.
-/

namespace GenMoore

open Matrix Finset

/-! ### A pair of matrices -/

/-- Two symmetric 0-1 matrices of order `n = k² + 1` with zero diagonal, row sums `k`, and
`A² = (k - 1) I + J - B`. -/
structure Half {V : Type*} [Fintype V] [DecidableEq V] (k : ℤ) (A B : Matrix V V ℤ) : Prop where
  card : (Fintype.card V : ℤ) = k ^ 2 + 1
  zoA : ∀ x y, A x y = 0 ∨ A x y = 1
  zoB : ∀ x y, B x y = 0 ∨ B x y = 1
  symA : ∀ x y, A x y = A y x
  symB : ∀ x y, B x y = B y x
  rowA : ∀ x, ∑ y, A x y = k
  rowB : ∀ x, ∑ y, B x y = k
  diagA : ∀ x, A x x = 0
  diagB : ∀ x, B x x = 0
  sqA : ∀ x y, ∑ z, A x z * A z y = (if x = y then k - 1 else 0) + 1 - B x y

/-- Such a pair with also `B² = (k - 1) I + J - A`. -/
structure Pair {V : Type*} [Fintype V] [DecidableEq V] (k : ℤ) (A B : Matrix V V ℤ) : Prop
    extends Half k A B where
  sqB : ∀ x y, ∑ z, B x z * B z y = (if x = y then k - 1 else 0) + 1 - A x y

theorem Pair.swap {V : Type*} [Fintype V] [DecidableEq V] {k : ℤ} {A B : Matrix V V ℤ}
    (h : Pair k A B) : Pair k B A :=
  ⟨⟨h.card, h.zoB, h.zoA, h.symB, h.symA, h.rowB, h.rowA, h.diagB, h.diagA, h.sqB⟩, h.sqA⟩

theorem theta_apply {n : ℕ} (κ : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (hA : Aᵀ = A) (x y : Fin n) :
    Theta κ A x y = (if x = y then κ - 1 else 0) + 1 - ∑ z, A x z * A z y := by
  rw [Theta, hA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.mul_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- A solution with period 2 and its image are such a pair. In particular `Θ(A)` is a 0-1 matrix, and
both have zero diagonal. -/
theorem IsSolution.pair {κ : ℕ} {A} (h : IsSolution κ 2 A) : Pair (κ : ℤ) A (Theta κ A) := by
  have hs : Aᵀ = A := symm_of_periodic two_pos h.periodic
  have hsB : (Theta κ A)ᵀ = Theta κ A := theta_symm _ _
  have hsy : ∀ x y, A x y = A y x := fun x y => congrFun (congrFun hs y) x
  have hsyB : ∀ x y, Theta κ A x y = Theta κ A y x := fun x y => congrFun (congrFun hsB y) x
  have hsqA : ∀ x y, ∑ z, A x z * A z y = (if x = y then (κ : ℤ) - 1 else 0) + 1 - Theta κ A x y :=
    fun x y => by rw [theta_apply _ _ hs]; ring
  have hper : Theta κ (Theta κ A) = A := h.periodic
  have hsqB : ∀ x y, ∑ z, Theta κ A x z * Theta κ A z y =
      (if x = y then (κ : ℤ) - 1 else 0) + 1 - A x y := fun x y => by
    have := theta_apply (κ : ℤ) _ hsB x y
    rw [hper] at this; rw [this]; ring
  have hrowB : ∀ x, ∑ y, Theta κ A x y = κ := fun x => by
    have h1 : ∑ y, ∑ z, A x z * A z y = (κ : ℤ) * κ := by
      rw [sum_comm]
      simp only [← mul_sum, h.row]
      rw [← sum_mul, h.row]
    have h2 := sum_congr rfl fun y (_ : y ∈ univ) => hsqA x y
    rw [h1, sum_sub_distrib, sum_add_distrib] at h2
    simp at h2
    linarith
  have hsqrow : ∀ x, ∑ z, A x z * A x z = κ := fun x => by
    rw [← h.row x]
    exact sum_congr rfl fun z _ => by rcases h.zero_one x z with h | h <;> rw [h] <;> rfl
  have hle : ∀ x y, Theta κ A x y ≤ 1 := fun x y => by
    have h1 := hsqA x y
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, sum_congr rfl fun z _ => by rw [hsy z x], hsqrow] at h1
      linarith
    · rw [ite_eq_right hxy] at h1
      have : 0 ≤ ∑ z, A x z * A z y := sum_nonneg fun z _ => by
        rcases h.zero_one x z with h1 | h1 <;> rcases h.zero_one z y with h' | h' <;> simp [h1, h']
      linarith
  have hnn : ∀ x y, 0 ≤ Theta κ A x y * Theta κ A x y - Theta κ A x y := fun x y => by
    have := hle x y
    nlinarith
  have hsumB : ∀ x, ∑ y, (Theta κ A x y * Theta κ A x y - Theta κ A x y) = -A x x := fun x => by
    have h1 := hsqB x x
    rw [ite_eq_left rfl, sum_congr rfl fun z _ => by rw [hsyB z x]] at h1
    rw [sum_sub_distrib, h1, hrowB]; ring
  have hdA : ∀ x, A x x = 0 := fun x => by
    have h1 := hsumB x
    have h2 := sum_nonneg fun y (_ : y ∈ univ) => hnn x y
    rcases h.zero_one x x with h3 | h3
    · exact h3
    · rw [h1, h3] at h2; omega
  refine ⟨⟨by simp, h.zero_one, fun x y => ?_, hsy, hsyB, h.row, hrowB, hdA, fun x => ?_, hsqA⟩, hsqB⟩
  · have h1 := hsumB x
    rw [hdA, neg_zero, sum_eq_zero_iff_of_nonneg fun y _ => hnn x y] at h1
    have h2 := h1 y (mem_univ y)
    have h3 : Theta κ A x y * (Theta κ A x y - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Or.inl h4
    · exact Or.inr (by linarith)
  · have h1 := hsqA x x
    rw [ite_eq_left rfl, sum_congr rfl fun z _ => by rw [hsy z x], hsqrow] at h1
    linarith

/-! ### Far vertices -/

section Far

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℤ} {A B : Matrix V V ℤ}

/-- `1` if `y` is far from `x` in `A`: joined to `x` in `B` and not in `A`. -/
def far (A B : Matrix V V ℤ) (x y : V) : ℤ := B x y * (1 - A x y)

/-- The number of far vertices is the diagonal entry of `A³`, twice the number of triangles on `x`. -/
theorem sum_far (h : Half k A B) (x : V) :
    ∑ y, far A B x y = ∑ y, ∑ z, A x y * A y z * A z x := by
  have h1 : ∀ y, ∑ z, A x y * A y z * A z x = A x y * (k - 1) * (if y = x then 1 else 0) + A x y -
      A x y * B x y := fun y => by
    simp only [mul_assoc, ← mul_sum, h.sqA y x, h.symB x y]
    split_ifs <;> ring
  rw [sum_congr rfl fun y _ => h1 y, sum_sub_distrib, sum_add_distrib, h.rowA]
  simp only [far, mul_sub, mul_one, sum_sub_distrib, h.rowB]
  simp [h.diagA, mul_comm]

/-- No vertex of `A` has both a far vertex of `x` and `x` itself as neighbours in `B`. -/
theorem no_common (h : Pair k A B) {x i : V} (hi : A x i = 1) (y : V) : B x y * B y i = 0 := by
  have h1 := h.sqB x i
  have hxi : x ≠ i := fun h' => by rw [h', h.diagA] at hi; omega
  rw [hi, ite_eq_right hxi, zero_add, sub_self, sum_eq_zero_iff_of_nonneg fun z _ => by
    rcases h.zoB x z with h2 | h2 <;> rcases h.zoB z i with h' | h' <;> simp [h2, h']] at h1
  exact h1 y (mem_univ y)

/-- For a far vertex `y`, its number of far neighbours in `A` is `(A B)_{xy}`. This uses only the
equation for `A²`. -/
theorem far_degree (h : Half k A B) {x y : V} (hB : B x y = 1) (hA : A x y = 0) :
    ∑ z, far A B x z * A z y = ∑ i, A x i * B i y := by
  have hxy : x ≠ y := fun h' => by rw [h', h.diagB] at hB; omega
  have hc : ∀ z, A x z * A z y = 0 := fun z => by
    have h1 := h.sqA x y
    rw [hB, ite_eq_right hxy, zero_add, sub_self, sum_eq_zero_iff_of_nonneg fun z _ => by
      rcases h.zoA x z with h2 | h2 <;> rcases h.zoA z y with h' | h' <;> simp [h2, h']] at h1
    exact h1 z (mem_univ z)
  have h1 : ∑ z, far A B x z * A z y = ∑ z, B x z * A z y := sum_congr rfl fun z _ => by
    unfold far; linear_combination -(B x z) * hc z
  have h2 : ∑ z, ∑ i, A x i * A i z * A z y = ∑ i, ∑ z, A x i * A i z * A z y := sum_comm
  have h3 : ∀ z, ∑ i, A x i * A i z * A z y = (if x = z then (k - 1) * A z y else 0) + A z y -
      B x z * A z y := fun z => by
    rw [← sum_mul, h.sqA]; split_ifs <;> ring
  have h4 : ∀ i, ∑ z, A x i * A i z * A z y = (if i = y then (k - 1) * A x i else 0) + A x i -
      A x i * B i y := fun i => by
    simp only [mul_assoc, ← mul_sum, h.sqA]; split_ifs <;> ring
  have h5 : ∑ z, A z y = k := by rw [← h.rowA y]; exact sum_congr rfl fun z _ => h.symA z y
  rw [sum_congr rfl fun z _ => h3 z, sum_congr rfl fun i _ => h4 i, sum_sub_distrib,
    sum_sub_distrib, sum_add_distrib, sum_add_distrib, h.rowA, h5] at h2
  simp [hA] at h2
  rw [h1, h2]

/-- **At most `k / 2` edges of `A` join far vertices**, if `B` has no 4-cycles. The left side counts
each of these edges twice. -/
theorem far_edges_le (h : Half k A B) (hB : ∀ x y, x ≠ y → ∑ z, B x z * B z y ≤ 1) (x : V) :
    ∑ y, ∑ z, far A B x z * A z y * far A B x y ≤ k := by
  have hnn : ∀ u, far A B x u = 0 ∨ (far A B x u = 1 ∧ B x u = 1 ∧ A x u = 0) := fun u => by
    unfold far
    rcases h.zoB x u with h1 | h1 <;> rcases h.zoA x u with h2 | h2 <;> simp [h1, h2]
  calc ∑ y, ∑ z, far A B x z * A z y * far A B x y
      = ∑ y, ∑ i, A x i * B i y * far A B x y := sum_congr rfl fun y _ => by
        rw [← sum_mul, ← sum_mul]
        rcases hnn y with h1 | ⟨-, h1, h2⟩
        · rw [h1, mul_zero, mul_zero]
        · rw [far_degree h h1 h2]
    _ = ∑ i, ∑ y, A x i * B i y * far A B x y := sum_comm
    _ ≤ ∑ i, A x i := sum_le_sum fun i _ => by
        rcases h.zoA x i with h1 | h1
        · simp [h1]
        · have hxi : i ≠ x := fun h' => by rw [h', h.diagA] at h1; omega
          rw [h1]
          refine le_trans (sum_le_sum fun y _ => ?_) (hB i x hxi)
          rw [one_mul, h.symB y x]
          rcases hnn y with h2 | ⟨h2, h4, -⟩
          · rw [h2, mul_zero]
            rcases h.zoB i y with h3 | h3 <;> rcases h.zoB x y with h5 | h5 <;> simp [h3, h5]
          · rw [h2, h4]
    _ = k := h.rowA x

/-- **No edge of `A` joins two far vertices.** -/
theorem far_independent (h : Pair k A B) {x y z : V} (hy : far A B x y = 1) (hz : far A B x z = 1) :
    A y z = 0 := by
  have split : ∀ {u}, far A B x u = 1 → B x u = 1 ∧ A x u = 0 := fun {u} hu => by
    unfold far at hu
    rcases h.zoB x u with h1 | h1 <;> rcases h.zoA x u with h2 | h2 <;> simp [h1, h2] at hu ⊢
  obtain ⟨z1, z2⟩ := split hz
  have h1 := far_degree h.toHalf z1 z2
  have h2 : ∑ i, A x i * B i z = 0 := sum_eq_zero fun i _ => by
    rcases h.zoA x i with h3 | h3
    · rw [h3, zero_mul]
    · have := no_common h h3 z
      rw [z1, one_mul, h.symB] at this
      rw [this, mul_zero]
  have hnn : ∀ u, 0 ≤ far A B x u * A u z := fun u => by
    unfold far
    rcases h.zoB x u with h1 | h1 <;> rcases h.zoA x u with h2 | h2 <;>
      rcases h.zoA u z with h3 | h3 <;> simp [h1, h2, h3]
  rw [h2, sum_eq_zero_iff_of_nonneg fun u _ => hnn u] at h1
  have h3 := h1 y (mem_univ y)
  rwa [hy, one_mul] at h3

/-- **`B` pairs the far vertices.** Each far vertex of `x` has exactly one far neighbour in `B`. With
`x` they form triangles of `B`. -/
theorem far_matched (h : Pair k A B) {x y : V} (hy : far A B x y = 1) :
    ∃! z, far A B x z = 1 ∧ B y z = 1 := by
  have hnn : ∀ u, far A B x u = 0 ∨ far A B x u = 1 := fun u => by
    unfold far
    rcases h.zoB x u with h1 | h1 <;> rcases h.zoA x u with h2 | h2 <;> simp [h1, h2]
  have hy' : B x y = 1 ∧ A x y = 0 := by
    unfold far at hy
    rcases h.zoB x y with h1 | h1 <;> rcases h.zoA x y with h2 | h2 <;> simp [h1, h2] at hy ⊢
  have hxy : x ≠ y := fun h' => by rw [h', h.diagB] at hy'; omega
  have h1 := h.sqB x y
  rw [hy'.2, ite_eq_right hxy, zero_add, sub_zero] at h1
  have h2 : ∑ z, far A B x z * B z y = 1 := by
    rw [← h1]
    refine sum_congr rfl fun z _ => ?_
    unfold far
    rcases h.zoA x z with h3 | h3
    · rw [h3]; ring
    · have := no_common h h3 y
      rw [hy'.1, one_mul, h.symB] at this
      rw [this]; ring
  have h3 : ((univ.filter fun z => far A B x z = 1 ∧ B y z = 1).card : ℤ) = 1 := by
    refine Eq.trans ?_ h2
    rw [card_filter]; push_cast
    refine sum_congr rfl fun z _ => ?_
    rw [h.symB z y]
    rcases hnn z with h4 | h4 <;> rcases h.zoB y z with h5 | h5 <;> rw [h4, h5] <;> simp
  obtain ⟨z, hz⟩ := card_eq_one.1 (by exact_mod_cast h3 : _ = 1)
  have hm : ∀ u, (far A B x u = 1 ∧ B y u = 1) ↔ u = z := fun u => by
    have := Finset.ext_iff.1 hz u
    simpa using this
  exact ⟨z, (hm z).2 rfl, fun u hu => (hm u).1 hu⟩

end Far

/-! ### Traces -/

section Spectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The dimension of an eigenspace is the trace of an idempotent that projects onto it. -/
theorem finrank_eigenspace (a E : Matrix V V ℝ) (θ : ℝ) (hE : E * E = E) (h1 : a * E = θ • E)
    (h2 : ∀ v, a *ᵥ v = θ • v → E *ᵥ v = v) :
    (Module.finrank ℝ (Module.End.eigenspace (toLin' a) θ) : ℝ) = trace E := by
  have h3 : IsIdempotentElem (toLin' E) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← toLin'_mul, hE]
  have h4 := (LinearMap.isProj_range_iff_isIdempotentElem (toLin' E)).2 h3
  rw [← trace_toLin'_eq, h4.trace]
  congr 1
  have : Module.End.eigenspace (toLin' a) θ = LinearMap.range (toLin' E) := by
    ext v
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_range]
    constructor
    · intro hv; exact ⟨v, h2 v hv⟩
    · rintro ⟨w, rfl⟩
      rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h1, smul_mulVec]
  rw [this]

variable {k : ℤ} {A B : Matrix V V ℤ}

/-- the matrices over the reals -/
def re (A : Matrix V V ℤ) : Matrix V V ℝ := A.map (Int.castRingHom ℝ)

theorem re_mul (A B : Matrix V V ℤ) : re (A * B) = re A * re B := Matrix.map_mul

theorem trace_re (A : Matrix V V ℤ) : trace (re A) = ((trace A : ℤ) : ℝ) := by
  simp [trace, re]

/-- the all-ones matrix -/
def allOne : Matrix V V ℝ := Matrix.of fun _ _ => 1

/-- The facts about `A`, `B` and `D = A - B` that give the spectrum. -/
structure Alg (k : ℝ) (a b J : Matrix V V ℝ) : Prop where
  aa : a * a = (k - 1) • (1 : Matrix V V ℝ) + J - b
  bb : b * b = (k - 1) • (1 : Matrix V V ℝ) + J - a
  aJ : a * J = k • J
  bJ : b * J = k • J
  Ja : J * a = k • J
  Jb : J * b = k • J
  JJ : J * J = (k ^ 2 + 1) • J

theorem Pair.alg (h : Pair k A B) : Alg (k : ℝ) (re A) (re B) allOne := by
  have key : ∀ {A B : Matrix V V ℤ}, Pair k A B →
      re A * re A = ((k : ℝ) - 1) • (1 : Matrix V V ℝ) + allOne - re B ∧
      re A * allOne = (k : ℝ) • allOne ∧ allOne * re A = (k : ℝ) • allOne := fun {A B} h => by
    refine ⟨?_, ?_, ?_⟩
    · rw [← re_mul]
      ext x y
      simp only [re, allOne, Matrix.map_apply, Matrix.mul_apply, h.sqA, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
      split_ifs <;> simp
    · ext x y
      have := congrArg (Int.cast : ℤ → ℝ) (h.rowA x)
      push_cast at this
      simp [re, allOne, Matrix.mul_apply, this]
    · ext x y
      have := congrArg (Int.cast : ℤ → ℝ) (h.rowA y)
      push_cast at this
      simp only [re, allOne, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, one_mul,
        Matrix.smul_apply, smul_eq_mul, mul_one, h.symA _ y]
      simpa using this
  obtain ⟨a1, a2, a3⟩ := key h
  obtain ⟨b1, b2, b3⟩ := key h.swap
  refine ⟨a1, b1, a2, b2, a3, b3, ?_⟩
  ext x y
  have := congrArg (Int.cast : ℤ → ℝ) h.card
  push_cast at this
  simp [allOne, Matrix.mul_apply, this]

namespace Alg

variable {k : ℝ} {a b J : Matrix V V ℝ}

theorem DJ (h : Alg k a b J) : (a - b) * J = 0 := by rw [sub_mul, h.aJ, h.bJ, sub_self]
theorem JD (h : Alg k a b J) : J * (a - b) = 0 := by rw [mul_sub, h.Ja, h.Jb, sub_self]

theorem comm (h : Alg k a b J) : a * b = b * a := by
  have hb : b = (k - 1) • (1 : Matrix V V ℝ) + J - a * a := by rw [h.aa]; abel
  rw [hb]
  simp only [mul_sub, mul_add, sub_mul, add_mul, h.aJ, h.Ja, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    one_mul, mul_assoc]

/-- `b D = D - a D` -/
theorem bD (h : Alg k a b J) : b * (a - b) = (a - b) - a * (a - b) := by
  rw [mul_sub, mul_sub, h.aa, h.bb, ← h.comm]; abel

theorem aD_comm (h : Alg k a b J) : (a - b) * a = a * (a - b) := by
  rw [sub_mul, mul_sub, h.comm]

/-- `a² D = a D + (k - 2) D` -/
theorem aaD (h : Alg k a b J) : a * (a * (a - b)) = a * (a - b) + (k - 2) • (a - b) := by
  rw [← mul_assoc, h.aa, sub_mul, add_mul, h.JD, h.bD, Matrix.smul_mul, one_mul]
  module

/-- `D² = 2 a D - D` -/
theorem DD (h : Alg k a b J) : (a - b) * (a - b) = (2 : ℝ) • (a * (a - b)) - (a - b) := by
  rw [sub_mul, h.bD]; module

theorem aDD (h : Alg k a b J) : a * ((a - b) * (a - b)) = a * (a - b) + (2 * (k - 2)) • (a - b) := by
  rw [h.DD, mul_sub, Matrix.mul_smul, h.aaD]; module

/-- `D³ = (4 k - 7) D` -/
theorem DDD (h : Alg k a b J) : (a - b) * ((a - b) * (a - b)) = (4 * k - 7) • (a - b) := by
  rw [h.DD, mul_sub, Matrix.mul_smul, ← mul_assoc, h.aD_comm, mul_assoc, h.DD, mul_sub,
    Matrix.mul_smul, h.aaD]
  module

/-- The projection onto the roots of `x² - x = k - 2`. -/
noncomputable def P (k : ℝ) (a b : Matrix V V ℝ) : Matrix V V ℝ := (4 * k - 7)⁻¹ • ((a - b) * (a - b))

/-- The projection onto the roots of `x² + x = k - 1`. -/
noncomputable def Q (k : ℝ) (a b J : Matrix V V ℝ) : Matrix V V ℝ := 1 - (k ^ 2 + 1)⁻¹ • J - P k a b

theorem DP (h : Alg k a b J) (hk : 4 * k - 7 ≠ 0) : (a - b) * P k a b = a - b := by
  rw [P, Matrix.mul_smul, h.DDD, smul_smul, inv_mul_cancel₀ hk, one_smul]

theorem PP (h : Alg k a b J) (hk : 4 * k - 7 ≠ 0) : P k a b * P k a b = P k a b := by
  nth_rewrite 1 [P]
  rw [Matrix.smul_mul, mul_assoc, h.DP hk]; rfl

theorem PJ (h : Alg k a b J) : P k a b * J = 0 := by
  rw [P, Matrix.smul_mul, mul_assoc, h.DJ, mul_zero, smul_zero]

theorem JP (h : Alg k a b J) : J * P k a b = 0 := by
  rw [P, Matrix.mul_smul, ← mul_assoc, h.JD, zero_mul, smul_zero]

theorem aP_comm (h : Alg k a b J) : P k a b * a = a * P k a b := by
  rw [P, Matrix.smul_mul, Matrix.mul_smul, mul_assoc, h.aD_comm, ← mul_assoc, h.aD_comm, mul_assoc]

theorem aaP (h : Alg k a b J) : a * (a * P k a b) = a * P k a b + (k - 2) • P k a b := by
  have : a * (a * ((a - b) * (a - b))) = (a * (a * (a - b))) * (a - b) := by noncomm_ring
  simp only [P, Matrix.mul_smul]
  rw [this, h.aaD, add_mul, Matrix.smul_mul, mul_assoc]
  module

theorem hn (k : ℝ) : k ^ 2 + 1 ≠ 0 := by positivity

theorem JQ (h : Alg k a b J) : J * Q k a b J = 0 := by
  rw [Q, mul_sub, mul_sub, h.JP, Matrix.mul_smul, h.JJ, smul_smul, inv_mul_cancel₀ (hn k), one_smul,
    mul_one, sub_self, sub_zero]

theorem QJ (h : Alg k a b J) : Q k a b J * J = 0 := by
  rw [Q, sub_mul, sub_mul, h.PJ, Matrix.smul_mul, h.JJ, smul_smul, inv_mul_cancel₀ (hn k), one_smul,
    one_mul, sub_self, sub_zero]

theorem PQ (h : Alg k a b J) (hk : 4 * k - 7 ≠ 0) : P k a b * Q k a b J = 0 := by
  rw [Q, mul_sub, mul_sub, h.PP hk, Matrix.mul_smul, h.PJ]; simp

theorem QQ (h : Alg k a b J) (hk : 4 * k - 7 ≠ 0) : Q k a b J * Q k a b J = Q k a b J := by
  nth_rewrite 1 [Q]
  rw [sub_mul, sub_mul, h.PQ hk, Matrix.smul_mul, h.JQ]; simp

theorem DQ (h : Alg k a b J) (hk : 4 * k - 7 ≠ 0) : (a - b) * Q k a b J = 0 := by
  rw [Q, mul_sub, mul_sub, h.DP hk, Matrix.mul_smul, h.DJ]; simp

theorem aQ_comm (h : Alg k a b J) : Q k a b J * a = a * Q k a b J := by
  rw [Q, sub_mul, sub_mul, mul_sub, mul_sub, h.aP_comm, Matrix.smul_mul, Matrix.mul_smul, h.aJ, h.Ja,
    one_mul, mul_one]

theorem aaQ (h : Alg k a b J) (hk : 4 * k - 7 ≠ 0) :
    a * (a * Q k a b J) = -(a * Q k a b J) + (k - 1) • Q k a b J := by
  have h1 := h.DQ hk
  rw [sub_mul, sub_eq_zero] at h1
  rw [← mul_assoc, h.aa, sub_mul, add_mul, h.JQ, ← h1, Matrix.smul_mul, one_mul]
  module

end Alg

/-- The general shape: `R` projects onto the two roots of `x² - ε x = d` with `s² = 1 + 4 d`; this
is the dimension of one of the two eigenspaces. -/
theorem half_space (a R : Matrix V V ℝ) (ε d s : ℝ) (hε : ε ^ 2 = 1) (hs : s ^ 2 = 1 + 4 * d)
    (hs0 : s ≠ 0) (hR : R * R = R) (hc : R * a = a * R) (h1 : a * (a * R) = ε • (a * R) + d • R)
    (h2 : ∀ v, a *ᵥ v = ((ε + s) / 2) • v → R *ᵥ v = v) :
    2 * (Module.finrank ℝ (Module.End.eigenspace (toLin' a) ((ε + s) / 2)) : ℝ) =
      trace R + (2 * trace (a * R) - ε * trace R) / s := by
  let E : Matrix V V ℝ := (1 / 2 : ℝ) • R + (1 / (2 * s)) • ((2 : ℝ) • (a * R) - ε • R)
  have haE : a * E = ((ε + s) / 2) • E := by
    simp only [E]
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_sub, Matrix.mul_smul, Matrix.mul_smul, h1]
    have hd : d = (s ^ 2 - ε ^ 2) / 4 := by rw [hs, hε]; ring
    rw [hd]
    match_scalars <;> field_simp <;> ring
  have hRE : R * E = E := by
    simp only [E]
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_sub, Matrix.mul_smul, Matrix.mul_smul, hR,
      ← mul_assoc R a R, hc, mul_assoc, hR]
  have hEE : E * E = E := by
    have : E * E = (1 / 2 : ℝ) • (R * E) + (1 / (2 * s)) • ((2 : ℝ) • (a * (R * E)) - ε • (R * E)) := by
      nth_rewrite 1 [show E = (1 / 2 : ℝ) • R + (1 / (2 * s)) • ((2 : ℝ) • (a * R) - ε • R) from rfl]
      simp only [add_mul, sub_mul, Matrix.smul_mul, mul_assoc]
    rw [this, hRE, haE]
    clear_value E
    match_scalars; field_simp; ring
  have hv : ∀ v, a *ᵥ v = ((ε + s) / 2) • v → E *ᵥ v = v := fun v hv => by
    have h3 := h2 v hv
    simp only [E]
    rw [add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, h3,
      hv]
    match_scalars; field_simp; ring
  rw [finrank_eigenspace a E _ hEE haE hv]
  simp only [E, trace_add, trace_sub, trace_smul, smul_eq_mul]
  field_simp

end Spectrum

end GenMoore
