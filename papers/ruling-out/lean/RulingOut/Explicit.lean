import Mathlib

/-!
# Two explicit integer matrices

`N₁ / 325` and `N₂ / 56` are symmetric with zero diagonal and satisfy `M² + M = 56 I + J`,
`M 1 = 57 · 1`. Here they are written with Kronecker products, without denominators.
-/

open Matrix Kronecker

namespace RulingOut

/-- The all-one matrix. -/
abbrev J (n : Type*) : Matrix n n ℤ := of fun _ _ => 1

section
variable {n m : Type*} [Fintype n] [Fintype m]

theorem J_mul_J : J n * J n = (Fintype.card n : ℤ) • J n := by
  ext; simp [Matrix.mul_apply]

theorem JJc (c : ℕ) (h : Fintype.card n = c) : J n * J n = (c : ℤ) • J n := by rw [J_mul_J, h]

omit [Fintype n] [Fintype m] in
theorem J_kron : J n ⊗ₖ J m = J (n × m) := by ext; simp

end

/-- The conditions, for the matrix `N / D`. -/
structure StandIn {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n ℤ) (D : ℤ) : Prop where
  card : Fintype.card n = 3250
  symm : N.IsSymm
  diag : ∀ i, N i i = 0
  row : N * J n = (57 * D) • J n
  quad : N * N + D • N = (D * D) • ((56 : ℤ) • 1 + J n)

/-! ### The first matrix -/

/-- `n I - J`. -/
abbrev U (k : ℕ) : Matrix (Fin k) (Fin k) ℤ := (k : ℤ) • 1 - J (Fin k)

theorem U_apply (k : ℕ) (i j : Fin k) : U k i j = k * (if i = j then 1 else 0) - 1 := by
  simp only [U, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]

theorem UU (k : ℕ) : U k * U k = (k : ℤ) • U k := by
  simp only [U, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, J_mul_J,
    Fintype.card_fin]; module

theorem UJ (k : ℕ) : U k * J (Fin k) = 0 := by
  simp only [U, sub_mul, smul_mul_assoc, one_mul, J_mul_J, Fintype.card_fin]; module

theorem JU (k : ℕ) : J (Fin k) * U k = 0 := by
  simp only [U, mul_sub, mul_smul_comm, mul_one, J_mul_J, Fintype.card_fin]; module

theorem JJ (k : ℕ) : J (Fin k) * J (Fin k) = (k : ℤ) • J (Fin k) := by
  simp only [J_mul_J, Fintype.card_fin]

theorem U_symm (k : ℕ) : (U k)ᵀ = U k := by
  ext i j; rw [transpose_apply, U_apply, U_apply]; simp only [eq_comm]

theorem J_symm (n : Type*) : (J n)ᵀ = J n := rfl

abbrev I₁ := Fin 2 × (Fin 5 × Fin 5 × Fin 5) × Fin 13

/-- `125` times a projection of rank 72. -/
def P : Matrix (Fin 5 × Fin 5 × Fin 5) (Fin 5 × Fin 5 × Fin 5) ℤ :=
  U 5 ⊗ₖ (U 5 ⊗ₖ U 5) + U 5 ⊗ₖ (J _ ⊗ₖ J _) + J _ ⊗ₖ (U 5 ⊗ₖ J _)

theorem PP : P * P = (125 : ℤ) • P := by
  simp only [P, add_mul, mul_add, ← mul_kronecker_mul, UU, UJ, JU, JJ, kronecker_smul,
    smul_kronecker, zero_kronecker, kronecker_zero, Nat.cast_ofNat]
  module

theorem PJ : P * J _ = 0 := by
  simp only [P, add_mul, ← J_kron, ← mul_kronecker_mul, UJ, zero_kronecker, kronecker_zero, add_zero]

theorem P_symm : Pᵀ = P := by
  simp only [P, transpose_add, ← kroneckerMap_transpose, U_symm, J_symm]

theorem JP : J _ * P = 0 := by
  have := congrArg transpose PJ
  rwa [transpose_mul, P_symm, J_symm, transpose_zero] at this

def A₁ : Matrix I₁ I₁ ℤ := (1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ (P ⊗ₖ U 13)
def B₁ : Matrix I₁ I₁ ℤ := ((3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) + (5 : ℤ) • J _) ⊗ₖ (J _ ⊗ₖ J _)
def N₁ : Matrix I₁ I₁ ℤ := (3 : ℤ) • A₁ + B₁ - (2600 : ℤ) • 1

theorem AA₁ : A₁ * A₁ = (1625 : ℤ) • A₁ := by
  simp only [A₁, ← mul_kronecker_mul, one_mul, PP, UU, kronecker_smul, smul_kronecker,
    Nat.cast_ofNat, smul_smul]; norm_num

theorem AB₁ : A₁ * B₁ = 0 := by
  simp only [A₁, B₁, ← mul_kronecker_mul, PJ, zero_kronecker, kronecker_zero]
theorem BA₁ : B₁ * A₁ = 0 := by
  simp only [A₁, B₁, ← mul_kronecker_mul, JP, zero_kronecker, kronecker_zero]
theorem AJ₁ : A₁ * J _ = 0 := by
  simp only [A₁, ← J_kron (n := Fin 2), ← J_kron (n := Fin 5 × Fin 5 × Fin 5), ← mul_kronecker_mul, PJ,
    zero_kronecker, kronecker_zero]

/-- Equality in the first factor. -/
def C₁ : Matrix I₁ I₁ ℤ := (1 : Matrix (Fin 2) (Fin 2) ℤ) ⊗ₖ J _

theorem CC₁ : C₁ * C₁ = (1625 : ℤ) • C₁ := by
  rw [C₁, ← mul_kronecker_mul, one_mul, JJc 1625 (by simp), kronecker_smul]; rfl
theorem CJ₁ : C₁ * J _ = (1625 : ℤ) • J _ := by
  rw [C₁, ← J_kron (n := Fin 2), ← mul_kronecker_mul, one_mul, JJc 1625 (by simp), kronecker_smul]; rfl
theorem JC₁ : J _ * C₁ = (1625 : ℤ) • J _ := by
  rw [C₁, ← J_kron (n := Fin 2), ← mul_kronecker_mul, mul_one, JJc 1625 (by simp), kronecker_smul, J_kron]; rfl
theorem JJ₁ : J I₁ * J _ = (3250 : ℤ) • J _ := by rw [JJc 3250 (by simp)]; rfl
theorem B₁_eq : B₁ = (3 : ℤ) • C₁ + (5 : ℤ) • J _ := by
  simp only [B₁, C₁, add_kronecker, smul_kronecker, J_kron]

theorem BB₁ : B₁ * B₁ + (-4875 : ℤ) • B₁ = (105625 : ℤ) • J _ := by
  simp only [B₁_eq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, CC₁, CJ₁, JC₁, JJ₁]; module

theorem BJ₁ : B₁ * J _ = (57 * 325 + 2600 : ℤ) • J _ := by
  simp only [B₁_eq, add_mul, smul_mul_assoc, CJ₁, JJ₁]; module

theorem standIn₁ : StandIn N₁ 325 where
  card := by simp
  symm := by
    simp only [Matrix.IsSymm, N₁, A₁, B₁, transpose_sub, transpose_add, transpose_smul, transpose_one,
      ← kroneckerMap_transpose, U_symm, J_symm, P_symm]
  diag := by
    rintro ⟨a, ⟨b, c, d⟩, e⟩
    simp only [N₁, A₁, B₁, P, U_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul, ite_true]; norm_num
  row := by
    simp only [N₁, sub_mul, add_mul, smul_mul_assoc, one_mul, AJ₁, BJ₁]; module
  quad := by
    have h := BB₁
    simp only [N₁, sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      AA₁, AB₁, BA₁]
    linear_combination (norm := module) h

/-! ### The second matrix -/

abbrev F := Fin 2 × Fin 2 × Fin 2 × Fin 7
abbrev Leaf := (Fin 3 × Fin 19) × F

/-- The pieces of the matrix on the leaves. -/
def X₁ : Matrix Leaf Leaf ℤ := 1 ⊗ₖ J _
def X₂ : Matrix Leaf Leaf ℤ := 1 ⊗ₖ (U 2 ⊗ₖ 1)
def X₃ : Matrix Leaf Leaf ℤ := 1 ⊗ₖ (J _ ⊗ₖ (U 2 ⊗ₖ (J _ ⊗ₖ J _)))
def X₄ : Matrix Leaf Leaf ℤ := (J _ ⊗ₖ 1) ⊗ₖ (J _ ⊗ₖ (J _ ⊗ₖ (U 2 ⊗ₖ J _)))
def L : Matrix Leaf Leaf ℤ :=
  J _ + (7 : ℤ) • X₁ + (420 : ℤ) • X₂ + (15 : ℤ) • X₃ + (5 : ℤ) • X₄ - (448 : ℤ) • 1

theorem card57 : J (Fin 3 × Fin 19) * J _ = (57 : ℤ) • J _ := by rw [JJc 57 (by simp)]; rfl
theorem card56 : J F * J _ = (56 : ℤ) • J _ := by rw [JJc 56 (by simp)]; rfl
theorem cardL : J Leaf * J _ = (3192 : ℤ) • J _ := by rw [JJc 3192 (by simp)]; rfl
theorem J_F : J F = J _ ⊗ₖ (J _ ⊗ₖ (J _ ⊗ₖ J _)) := by simp only [J_kron]
theorem J_L : J Leaf = (J _ ⊗ₖ J _) ⊗ₖ J _ := by simp only [J_kron]

/-- Multiply Kronecker products factor by factor. -/
macro "kron" : tactic => `(tactic| simp only [X₁, X₂, X₃, X₄, J_L, J_F, ← mul_kronecker_mul, UU, UJ, JU, JJ,
  one_mul, mul_one, kronecker_smul, smul_kronecker, zero_kronecker, kronecker_zero, smul_zero, smul_smul,
  Nat.cast_ofNat] <;> norm_num)

theorem X11 : X₁ * X₁ = (56 : ℤ) • X₁ := by
  rw [X₁, ← mul_kronecker_mul, card56, one_mul, kronecker_smul]
theorem X1J : X₁ * J _ = (56 : ℤ) • J _ := by
  rw [X₁, ← J_kron (n := Fin 3 × Fin 19), ← mul_kronecker_mul, card56, one_mul, kronecker_smul]
theorem JX1 : J _ * X₁ = (56 : ℤ) • J _ := by
  rw [X₁, ← J_kron (n := Fin 3 × Fin 19), ← mul_kronecker_mul, card56, mul_one, kronecker_smul]
theorem X22 : X₂ * X₂ = (2 : ℤ) • X₂ := by kron
theorem X33 : X₃ * X₃ = (56 : ℤ) • X₃ := by kron
theorem X44 : X₄ * X₄ = (168 : ℤ) • X₄ := by kron
theorem X2J : X₂ * J _ = 0 := by kron
theorem JX2 : J _ * X₂ = 0 := by kron
theorem X3J : X₃ * J _ = 0 := by kron
theorem JX3 : J _ * X₃ = 0 := by kron
theorem X4J : X₄ * J _ = 0 := by kron
theorem JX4 : J _ * X₄ = 0 := by kron
theorem X12 : X₁ * X₂ = 0 := by kron
theorem X21 : X₂ * X₁ = 0 := by kron
theorem X13 : X₁ * X₃ = 0 := by kron
theorem X31 : X₃ * X₁ = 0 := by kron
theorem X14 : X₁ * X₄ = 0 := by kron
theorem X41 : X₄ * X₁ = 0 := by kron
theorem X23 : X₂ * X₃ = 0 := by kron
theorem X32 : X₃ * X₂ = 0 := by kron
theorem X24 : X₂ * X₄ = 0 := by kron
theorem X42 : X₄ * X₂ = 0 := by kron
theorem X34 : X₃ * X₄ = 0 := by kron
theorem X43 : X₄ * X₃ = 0 := by kron

theorem L_symm : Lᵀ = L := by
  simp only [L, X₁, X₂, X₃, X₄, transpose_sub, transpose_add, transpose_smul, transpose_one,
    ← kroneckerMap_transpose, U_symm, J_symm]

theorem L_diag (i : Leaf) : L i i = 0 := by
  obtain ⟨⟨a, b⟩, c, d, e, g⟩ := i
  simp only [L, X₁, X₂, X₃, X₄, U_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply_eq, Matrix.of_apply, smul_eq_mul, ite_true]; norm_num

theorem L_J : L * J _ = (56 * 56 : ℤ) • J _ := by
  simp only [L, sub_mul, add_mul, smul_mul_assoc, one_mul, cardL, X1J, X2J, X3J, X4J]; module

theorem L_quad : L * L + (56 : ℤ) • L = (56 * 56 : ℤ) • ((56 : ℤ) • 1 + J _ - X₁) := by
  simp only [L, sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    cardL, X11, X1J, JX1, X22, X33, X44, X2J, JX2, X3J, JX3, X4J, JX4, X12, X21, X13, X31, X14, X41, X23,
    X32, X24, X42, X34, X43]
  module

/-- The root, its 57 neighbours, and the leaves. The rows of the root and of its neighbours are those of
a Moore graph (times 56). -/
abbrev I₂ := Unit ⊕ (Fin 3 × Fin 19) ⊕ Leaf

def N₂ : Matrix I₂ I₂ ℤ := of fun
  | .inl _, .inl _ => 0
  | .inl _, .inr (.inl _) => 56
  | .inl _, .inr (.inr _) => 0
  | .inr (.inl _), .inl _ => 56
  | .inr (.inl _), .inr (.inl _) => 0
  | .inr (.inl a), .inr (.inr x) => 56 * if a = x.1 then 1 else 0
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr x), .inr (.inl a) => 56 * if a = x.1 then 1 else 0
  | .inr (.inr x), .inr (.inr y) => L x y

theorem X₁_apply (x y : Leaf) : X₁ x y = if x.1 = y.1 then 1 else 0 := by
  simp only [X₁, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply, mul_one]

/-- Sum of `L` over one fibre. -/
theorem fibre_sum (a : Fin 3 × Fin 19) (y : Leaf) :
    ∑ x : Leaf, (if a = x.1 then 1 else 0) * L x y = 56 - 56 * (if a = y.1 then 1 else 0) := by
  have h : X₁ * L = (56 : ℤ) • J _ - (56 : ℤ) • X₁ := by
    simp only [L, mul_sub, mul_add, mul_smul_comm, mul_one, X1J, X11, X12, X13, X14]; module
  have h1 := congrFun (congrFun h (a, 0)) y
  rw [Matrix.mul_apply] at h1
  simp only [X₁_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one] at h1
  exact h1

theorem fibre_sum' (a : Fin 3 × Fin 19) (y : Leaf) :
    ∑ x : Leaf, L y x * (if a = x.1 then 1 else 0) = 56 - 56 * (if a = y.1 then 1 else 0) := by
  rw [← fibre_sum a y]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, show L y x = L x y from congrFun (congrFun L_symm x) y]

theorem L_row (x : Leaf) : ∑ y, L x y = 56 * 56 := by
  have h := congrFun (congrFun L_J x) x
  rw [Matrix.mul_apply] at h
  simpa using h

theorem L_quad_apply (x y : Leaf) : ∑ z, L x z * L z y =
    56 * 56 * (56 * (if x = y then 1 else 0) + 1 - (if x.1 = y.1 then 1 else 0)) - 56 * L x y := by
  have h := congrFun (congrFun L_quad x) y
  rw [Matrix.add_apply, Matrix.mul_apply] at h
  simp only [X₁_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    Matrix.one_apply] at h
  linear_combination h

theorem fibre_card (a b : Fin 3 × Fin 19) :
    ∑ x : Leaf, (if a = x.1 then (1 : ℤ) else 0) * (if b = x.1 then 1 else 0) =
      56 * if a = b then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Finset.card_univ, ← Finset.mul_sum, eq_comm]

theorem standIn₂ : StandIn N₂ 56 where
  card := by simp
  symm := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;> try rfl
    exact congrFun (congrFun L_symm i) j
  diag := by
    rintro (i | i | i) <;> try rfl
    exact L_diag i
  row := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type]
    rcases i with i | i | i
    · simp [N₂]
    · have h : ∑ x : Leaf, (if i = x.1 then (1 : ℤ) else 0) = 56 := by
        have := fibre_card i i
        rw [if_pos rfl, mul_one] at this
        rw [← this]; exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
      simp only [N₂, Matrix.of_apply, ← Finset.mul_sum, h]; simp
    · simp only [N₂, Matrix.of_apply, L_row]; simp
  quad := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
    rcases i with i | i | i <;> rcases j with j | j | j
    · simp [N₂]
    · simp [N₂]
    · simp [N₂]
    · simp [N₂]
    · have := fibre_card i j
      simp only [N₂, Matrix.of_apply]
      rw [show (∑ x : Leaf, 56 * (if i = x.1 then (1 : ℤ) else 0) * (56 * if j = x.1 then 1 else 0)) =
        56 * 56 * (56 * if i = j then 1 else 0) by
          rw [← this, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      simp; split_ifs <;> norm_num
    · simp only [N₂, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, fibre_sum]; simp; split_ifs <;> simp_all <;> try ring
    · simp [N₂]
    · simp only [N₂, Matrix.of_apply]
      rw [show (∑ x : Leaf, L i x * (56 * if j = x.1 then (1 : ℤ) else 0)) =
        56 * (56 - 56 * if j = i.1 then 1 else 0) by
          rw [← fibre_sum', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      simp; split_ifs <;> simp_all <;> try ring
    · simp only [N₂, Matrix.of_apply, L_quad_apply]; simp; split_ifs <;> simp_all <;> try ring

end RulingOut
