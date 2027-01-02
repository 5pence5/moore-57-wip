import Mathlib

/-!
# Diameter three: the usual parameter conditions do not give the cube root

`Feasible` collects the usual necessary conditions on the intersection array
`{k, b₁, b₂; 1, c₂, c₃}` of a primitive distance-regular graph of diameter three.  `family` gives an
array for every whole number `t ≥ 3` that satisfies all of them, and in which the vertices at
distance two outnumber all others by more than any bound of the form
`k₂ ^ (2 / 3) ≤ C * (1 + k + k₃)` allows (`no_cube_root`).  Nothing here says that such graphs exist.
-/

open Finset Matrix

namespace Three

/-- The matrix of the numbers `p^h_{1j}`. -/
def M₁ (k a₁ a₂ a₃ b₁ b₂ c₂ c₃ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, k, 0, 0; 1, a₁, b₁, 0; 0, c₂, a₂, b₂; 0, 0, c₃, a₃]

/-- The sizes of the four distance classes. -/
def size (k k₂ k₃ : ℤ) : Fin 4 → ℚ := ![1, k, k₂, k₃]

/-- The usual necessary conditions on an intersection array `{k, b₁, b₂; 1, c₂, c₃}` of a primitive
distance-regular graph of diameter three with class sizes `1, k, k₂, k₃`. -/
structure Feasible (k b₁ b₂ c₂ c₃ k₂ k₃ : ℤ) : Prop where
  /-- The numbers in the array are positive and monotone. -/
  mono : 1 ≤ c₂ ∧ c₂ ≤ c₃ ∧ c₃ ≤ k ∧ 1 ≤ b₂ ∧ b₂ ≤ b₁ ∧ b₁ < k ∧ c₂ ≤ b₁
  /-- The class sizes. -/
  sizes : k * b₁ = k₂ * c₂ ∧ k₂ * b₂ = k₃ * c₃
  /-- There is an even number of odd degrees in each distance class, and the number of triangles is
  whole. -/
  parity : 2 ∣ k * (k - b₁ - 1) ∧ 2 ∣ k₂ * (k - b₂ - c₂) ∧ 2 ∣ k₃ * (k - c₃) ∧
    6 ∣ (1 + k + k₂ + k₃) * k * (k - b₁ - 1)
  /-- All intersection numbers `p^h_{ij}` are whole and not negative.  The graph is neither bipartite
  nor antipodal. -/
  counts : ∃ M₂ M₃ : Matrix (Fin 4) (Fin 4) ℤ,
    let A := M₁ k (k - b₁ - 1) (k - b₂ - c₂) (k - c₃) b₁ b₂ c₂ c₃
    (∀ h j, ∑ i, A h i * A i j = (if h = j then k else 0) + (k - b₁ - 1) * A h j + c₂ * M₂ h j) ∧
    (∀ h j, ∑ i, A h i * M₂ i j = b₁ * A h j + (k - b₂ - c₂) * M₂ h j + c₃ * M₃ h j) ∧
    (∀ i j, 0 ≤ A i j ∧ 0 ≤ M₂ i j ∧ 0 ≤ M₃ i j) ∧ 0 < k - b₁ - 1 ∧ 0 < M₃ 3 1
  /-- There are three eigenvalues besides `k`.  Their multiplicities are whole and positive, and the
  Krein conditions hold. -/
  spectrum : ∃ (θ : Fin 3 → ℤ) (u : Fin 3 → Fin 4 → ℚ) (m : Fin 3 → ℤ),
    Function.Injective θ ∧ (∀ i, θ i < k) ∧
    (∀ i, u i 0 = 1 ∧ θ i = k * u i 1 ∧
      θ i * u i 1 = 1 + (k - b₁ - 1) * u i 1 + b₁ * u i 2 ∧
      θ i * u i 2 = c₂ * u i 1 + (k - b₂ - c₂) * u i 2 + b₂ * u i 3 ∧
      θ i * u i 3 = c₃ * u i 2 + (k - c₃) * u i 3) ∧
    (∀ i, 0 < m i ∧ m i * ∑ h, size k k₂ k₃ h * u i h ^ 2 = 1 + k + k₂ + k₃) ∧
    ∀ i j l, 0 ≤ ∑ h, size k k₂ k₃ h * u i h * u j h * u l h

/-- Clears the denominators `2q - 3` and `2q² - 3q - 1`, which are named first. -/
local macro "clear_denoms" : tactic => `(tactic| (
  generalize hw : 2 * $(Lean.mkIdent `q) - 3 = w at *
  generalize hy : 2 * $(Lean.mkIdent `q) ^ 2 - 3 * $(Lean.mkIdent `q) - 1 = y at *
  field_simp
  all_goals try simp only [← hw, ← hy]
  all_goals ring))

/-- The sequences attached to the three eigenvalues, with `q = t`. -/
def U₀ (q : ℚ) : Fin 4 → ℚ :=
    ![1, (2 * q ^ 2 - 2 * q - 1) / (q ^ 2 * (2 * q - 3)), -1 / (q ^ 2 * (2 * q - 3)),
      -1 / (q * (2 * q - 3))]
/-- The sequence for the eigenvalue `-1`. -/
def U₁ (q : ℚ) : Fin 4 → ℚ :=
    ![1, -1 / (q ^ 2 * (2 * q - 3)), -1 / (q ^ 2 * (2 * q - 3)),
      (2 * q ^ 2 - 3 * q - 1) / (q * (q + 1) * (2 * q - 3))]
/-- The sequence for the eigenvalue `-t`. -/
def U₂ (q : ℚ) : Fin 4 → ℚ :=
    ![1, -1 / (q * (2 * q - 3)), 2 / (q * (2 * q - 3) * (2 * q ^ 2 - 3 * q - 1)),
      -1 / (q * (2 * q - 3))]

/-- The sum in the Krein conditions. -/
def krein (q : ℚ) (x y z : Fin 4 → ℚ) : ℚ :=
  1 * x 0 * y 0 * z 0 + q ^ 2 * (2 * q - 3) * x 1 * y 1 * z 1 +
    q ^ 2 * (2 * q - 3) * (2 * q ^ 2 - 3 * q - 1) * x 2 * y 2 * z 2 +
    q * (q + 1) * (2 * q - 3) * x 3 * y 3 * z 3

lemma krein_swap (q : ℚ) (x y z : Fin 4 → ℚ) : krein q x y z = krein q y x z := by
  unfold krein; ring

lemma krein_swap' (q : ℚ) (x y z : Fin 4 → ℚ) : krein q x y z = krein q x z y := by
  unfold krein; ring

lemma krein₀₀₀ {q : ℚ} (hq : 3 ≤ q) : 0 ≤ krein q (U₀ q) (U₀ q) (U₀ q) := by
  have g1 : 0 < q := by linarith
  have g2 : 0 < 2 * q - 3 := by linarith
  have g3 : 0 < 2 * q ^ 2 - 3 * q - 1 := by nlinarith
  have g4 : 0 < q - 1 := by linarith
  have g5 : 0 < q - 2 := by linarith
  have g6 : 0 < q + 1 := by linarith
  have g7 : 0 < 2 * q - 1 := by linarith
  have n1 := g1.ne'
  have n2 := g2.ne'
  have n3 := g3.ne'
  have n6 := g6.ne'
  have : krein q (U₀ q) (U₀ q) (U₀ q) =
      3 * (q - 1) ^ 2 * (2 * q + 1) * (2 * q ^ 2 - 3 * q - 1)/(q ^ 3 * (2 * q - 3) ^ 2) := by
    simp only [krein, U₀, U₁, U₂, Matrix.cons_val]
    clear_denoms
  rw [this]
  positivity

lemma krein₀₀₁ {q : ℚ} (hq : 3 ≤ q) : 0 ≤ krein q (U₀ q) (U₀ q) (U₁ q) := by
  have g1 : 0 < q := by linarith
  have g2 : 0 < 2 * q - 3 := by linarith
  have g3 : 0 < 2 * q ^ 2 - 3 * q - 1 := by nlinarith
  have g4 : 0 < q - 1 := by linarith
  have g5 : 0 < q - 2 := by linarith
  have g6 : 0 < q + 1 := by linarith
  have g7 : 0 < 2 * q - 1 := by linarith
  have n1 := g1.ne'
  have n2 := g2.ne'
  have n3 := g3.ne'
  have n6 := g6.ne'
  have : krein q (U₀ q) (U₀ q) (U₁ q) =
      (q - 1) ^ 2 * (2 * q + 1) * (2 * q ^ 2 - 3 * q - 1)/(q ^ 3 * (2 * q - 3) ^ 2) := by
    simp only [krein, U₀, U₁, U₂, Matrix.cons_val]
    clear_denoms
  rw [this]
  positivity

lemma krein₀₀₂ {q : ℚ} (hq : 3 ≤ q) : 0 ≤ krein q (U₀ q) (U₀ q) (U₂ q) := by
  have g1 : 0 < q := by linarith
  have g2 : 0 < 2 * q - 3 := by linarith
  have g3 : 0 < 2 * q ^ 2 - 3 * q - 1 := by nlinarith
  have g4 : 0 < q - 1 := by linarith
  have g5 : 0 < q - 2 := by linarith
  have g6 : 0 < q + 1 := by linarith
  have g7 : 0 < 2 * q - 1 := by linarith
  have n1 := g1.ne'
  have n2 := g2.ne'
  have n3 := g3.ne'
  have n6 := g6.ne'
  have g8 : 0 < 2 * q ^ 2 - 5 * q + 1 := by
    have hx : 0 ≤ q - 3 := by linarith
    have : 2 * q ^ 2 - 5 * q + 1 = 2 * (q - 3) ^ 2 + 7 * (q - 3) + 4 := by ring
    rw [this]
    positivity
  have : krein q (U₀ q) (U₀ q) (U₂ q) =
      (q - 1) ^ 2 * (2 * q + 1) * (2 * q ^ 2 - 5 * q + 1)/(q ^ 3 * (2 * q - 3) ^ 2) := by
    simp only [krein, U₀, U₁, U₂, Matrix.cons_val]
    clear_denoms
  rw [this]
  positivity

lemma krein₀₁₁ {q : ℚ} (hq : 3 ≤ q) : 0 ≤ krein q (U₀ q) (U₁ q) (U₁ q) := by
  have g1 : 0 < q := by linarith
  have g2 : 0 < 2 * q - 3 := by linarith
  have g3 : 0 < 2 * q ^ 2 - 3 * q - 1 := by nlinarith
  have g4 : 0 < q - 1 := by linarith
  have g5 : 0 < q - 2 := by linarith
  have g6 : 0 < q + 1 := by linarith
  have g7 : 0 < 2 * q - 1 := by linarith
  have n1 := g1.ne'
  have n2 := g2.ne'
  have n3 := g3.ne'
  have n6 := g6.ne'
  have : krein q (U₀ q) (U₁ q) (U₁ q) =
      (q - 1) ^ 4 * (2 * q + 1) ^ 2/(q ^ 3 * (q + 1) * (2 * q - 3) ^ 2) := by
    simp only [krein, U₀, U₁, U₂, Matrix.cons_val]
    clear_denoms
  rw [this]
  positivity

lemma krein₀₁₂ {q : ℚ} (hq : 3 ≤ q) : 0 ≤ krein q (U₀ q) (U₁ q) (U₂ q) := by
  have g1 : 0 < q := by linarith
  have g2 : 0 < 2 * q - 3 := by linarith
  have g3 : 0 < 2 * q ^ 2 - 3 * q - 1 := by nlinarith
  have g4 : 0 < q - 1 := by linarith
  have g5 : 0 < q - 2 := by linarith
  have g6 : 0 < q + 1 := by linarith
  have g7 : 0 < 2 * q - 1 := by linarith
  have n1 := g1.ne'
  have n2 := g2.ne'
  have n3 := g3.ne'
  have n6 := g6.ne'
  have : krein q (U₀ q) (U₁ q) (U₂ q) =
      (q - 1) ^ 3 * (2 * q - 1) * (2 * q + 1)/(q ^ 3 * (2 * q - 3) ^ 2) := by
    simp only [krein, U₀, U₁, U₂, Matrix.cons_val]
    clear_denoms
  rw [this]
  positivity

lemma krein₀₂₂ {q : ℚ} (hq : 3 ≤ q) : 0 ≤ krein q (U₀ q) (U₂ q) (U₂ q) := by
  have g1 : 0 < q := by linarith
  have g2 : 0 < 2 * q - 3 := by linarith
  have g3 : 0 < 2 * q ^ 2 - 3 * q - 1 := by nlinarith
  have g4 : 0 < q - 1 := by linarith
  have g5 : 0 < q - 2 := by linarith
  have g6 : 0 < q + 1 := by linarith
  have g7 : 0 < 2 * q - 1 := by linarith
  have n1 := g1.ne'
  have n2 := g2.ne'
  have n3 := g3.ne'
  have n6 := g6.ne'
  have : krein q (U₀ q) (U₂ q) (U₂ q) =
      (q - 2) * (q - 1) ^ 2 * (2 * q - 1) ^ 2 * (2 * q + 1)/(q ^ 2 * (2 * q - 3) ^ 2 * (2 * q ^ 2 - 3 * q - 1)) := by
    simp only [krein, U₀, U₁, U₂, Matrix.cons_val]
    clear_denoms
  rw [this]
  positivity

lemma krein₁₁₁ {q : ℚ} (hq : 3 ≤ q) : 0 ≤ krein q (U₁ q) (U₁ q) (U₁ q) := by
  have g1 : 0 < q := by linarith
  have g2 : 0 < 2 * q - 3 := by linarith
  have g3 : 0 < 2 * q ^ 2 - 3 * q - 1 := by nlinarith
  have g4 : 0 < q - 1 := by linarith
  have g5 : 0 < q - 2 := by linarith
  have g6 : 0 < q + 1 := by linarith
  have g7 : 0 < 2 * q - 1 := by linarith
  have n1 := g1.ne'
  have n2 := g2.ne'
  have n3 := g3.ne'
  have n6 := g6.ne'
  have g8 : 0 < 6 * q ^ 3 - 5 * q ^ 2 - 6 * q - 3 := by
    have hx : 0 ≤ q - 3 := by linarith
    have : 6 * q ^ 3 - 5 * q ^ 2 - 6 * q - 3 = 6 * (q - 3) ^ 3 + 49 * (q - 3) ^ 2 + 126 * (q - 3) + 96 := by ring
    rw [this]
    positivity
  have : krein q (U₁ q) (U₁ q) (U₁ q) =
      (q - 1) ^ 3 * (2 * q + 1) * (6 * q ^ 3 - 5 * q ^ 2 - 6 * q - 3)/(q ^ 3 * (q + 1) ^ 2 * (2 * q - 3) ^ 2) := by
    simp only [krein, U₀, U₁, U₂, Matrix.cons_val]
    clear_denoms
  rw [this]
  positivity

lemma krein₁₁₂ {q : ℚ} (hq : 3 ≤ q) : 0 ≤ krein q (U₁ q) (U₁ q) (U₂ q) := by
  have g1 : 0 < q := by linarith
  have g2 : 0 < 2 * q - 3 := by linarith
  have g3 : 0 < 2 * q ^ 2 - 3 * q - 1 := by nlinarith
  have g4 : 0 < q - 1 := by linarith
  have g5 : 0 < q - 2 := by linarith
  have g6 : 0 < q + 1 := by linarith
  have g7 : 0 < 2 * q - 1 := by linarith
  have n1 := g1.ne'
  have n2 := g2.ne'
  have n3 := g3.ne'
  have n6 := g6.ne'
  have : krein q (U₁ q) (U₁ q) (U₂ q) =
      (q - 1) ^ 4 * (2 * q + 1) ^ 2/(q ^ 3 * (q + 1) * (2 * q - 3) ^ 2) := by
    simp only [krein, U₀, U₁, U₂, Matrix.cons_val]
    clear_denoms
  rw [this]
  positivity

lemma krein₁₂₂ {q : ℚ} (hq : 3 ≤ q) : 0 ≤ krein q (U₁ q) (U₂ q) (U₂ q) := by
  have g1 : 0 < q := by linarith
  have g2 : 0 < 2 * q - 3 := by linarith
  have g3 : 0 < 2 * q ^ 2 - 3 * q - 1 := by nlinarith
  have g4 : 0 < q - 1 := by linarith
  have g5 : 0 < q - 2 := by linarith
  have g6 : 0 < q + 1 := by linarith
  have g7 : 0 < 2 * q - 1 := by linarith
  have n1 := g1.ne'
  have n2 := g2.ne'
  have n3 := g3.ne'
  have n6 := g6.ne'
  have : krein q (U₁ q) (U₂ q) (U₂ q) =
      (q - 2) * (q - 1) ^ 2 * (2 * q - 1) ^ 2 * (2 * q + 1)/(q ^ 2 * (2 * q - 3) ^ 2 * (2 * q ^ 2 - 3 * q - 1)) := by
    simp only [krein, U₀, U₁, U₂, Matrix.cons_val]
    clear_denoms
  rw [this]
  positivity

lemma krein₂₂₂ {q : ℚ} (hq : 3 ≤ q) : 0 ≤ krein q (U₂ q) (U₂ q) (U₂ q) := by
  have g1 : 0 < q := by linarith
  have g2 : 0 < 2 * q - 3 := by linarith
  have g3 : 0 < 2 * q ^ 2 - 3 * q - 1 := by nlinarith
  have g4 : 0 < q - 1 := by linarith
  have g5 : 0 < q - 2 := by linarith
  have g6 : 0 < q + 1 := by linarith
  have g7 : 0 < 2 * q - 1 := by linarith
  have n1 := g1.ne'
  have n2 := g2.ne'
  have n3 := g3.ne'
  have n6 := g6.ne'
  have g8 : 0 < 4 * q ^ 4 - 16 * q ^ 3 + 15 * q ^ 2 + 2 * q + 1 := by
    have hx : 0 ≤ q - 3 := by linarith
    have : 4 * q ^ 4 - 16 * q ^ 3 + 15 * q ^ 2 + 2 * q + 1 = 4 * (q - 3) ^ 4 + 32 * (q - 3) ^ 3 + 87 * (q - 3) ^ 2 + 92 * (q - 3) + 34 := by ring
    rw [this]
    positivity
  have : krein q (U₂ q) (U₂ q) (U₂ q) =
      (q - 1) ^ 2 * (2 * q - 1) * (2 * q + 1) * (4 * q ^ 4 - 16 * q ^ 3 + 15 * q ^ 2 + 2 * q + 1)/(q ^ 2 * (2 * q - 3) ^ 2 * (2 * q ^ 2 - 3 * q - 1) ^ 2) := by
    simp only [krein, U₀, U₁, U₂, Matrix.cons_val]
    clear_denoms
  rw [this]
  positivity

/-- For every `t ≥ 3` the array
`{t²(2t-3), (t-1)(2t²-3t-1), t+1; 1, t-1, t(2t²-3t-1)}` satisfies the usual conditions. -/
theorem family (t : ℤ) (ht : 3 ≤ t) :
    Feasible (t ^ 2 * (2 * t - 3)) ((t - 1) * (2 * t ^ 2 - 3 * t - 1)) (t + 1) (t - 1)
      (t * (2 * t ^ 2 - 3 * t - 1)) (t ^ 2 * (2 * t - 3) * (2 * t ^ 2 - 3 * t - 1))
      (t * (t + 1) * (2 * t - 3)) := by
  have h1 : 0 < t := by omega
  have h2 : 0 < 2 * t - 3 := by omega
  have h3 : 0 < 2 * t ^ 2 - 3 * t - 1 := by nlinarith
  have h4 : 0 < t - 1 := by omega
  have h5 : 0 < t - 2 := by omega
  have h6 : 0 < 2 * t + 1 := by omega
  have h7 : 0 < 2 * t - 1 := by omega
  have h8 : 0 < t ^ 2 - t - 1 := by nlinarith
  obtain ⟨c, hc⟩ : 2 ∣ t * (t + 1) := (Int.even_mul_succ_self t).two_dvd
  have e1 : t ^ 2 * (2 * t - 3) - (t - 1) * (2 * t ^ 2 - 3 * t - 1) - 1 = 2 * (t ^ 2 - t - 1) := by
    ring
  have e2 : t ^ 2 * (2 * t - 3) - (t + 1) - (t - 1) = t * (t - 2) * (2 * t + 1) := by ring
  have e3 : t ^ 2 * (2 * t - 3) - t * (2 * t ^ 2 - 3 * t - 1) = t := by ring
  refine ⟨⟨by omega, by nlinarith, by nlinarith, by omega, by nlinarith, by nlinarith,
    by nlinarith⟩, ⟨by ring, by ring⟩, ?_, ?_, ?_⟩
  · rw [e1, e2, e3]
    refine ⟨⟨t ^ 2 * (2 * t - 3) * (t ^ 2 - t - 1), by ring⟩,
      ⟨t * (2 * t - 3) * (t ^ 3 - t ^ 2 - c) * (t * (t - 2) * (2 * t + 1)), by
        linear_combination (-(t * (2 * t - 3) * (t * (t - 2) * (2 * t + 1)))) * hc⟩,
      ⟨c * (2 * t - 3) * t, by linear_combination (2 * t - 3) * t * hc⟩, ?_⟩
    have h : (3 : ℤ) ∣ t * (t - 1) * (2 * t - 1) := by
      obtain ⟨d, hd | hd | hd⟩ : ∃ d, t = 3 * d ∨ t = 3 * d + 1 ∨ t = 3 * d + 2 :=
        ⟨t / 3, by omega⟩
      · exact ⟨d * (t - 1) * (2 * t - 1), by rw [hd]; ring⟩
      · exact ⟨t * d * (2 * t - 1), by rw [hd]; ring⟩
      · exact ⟨t * (t - 1) * (2 * d + 1), by rw [hd]; ring⟩
    obtain ⟨d, hd⟩ := h
    exact ⟨d * ((t - 1) ^ 2 * (2 * t + 1) * t * (2 * t - 3) * (t ^ 2 - t - 1)), by
      linear_combination
        (2 * (t - 1) ^ 2 * (2 * t + 1) * t * (2 * t - 3) * (t ^ 2 - t - 1)) * hd⟩
  · have h9 : 0 < 4 * t ^ 5 - 12 * t ^ 4 + 3 * t ^ 3 + 7 * t ^ 2 + 7 * t + 1 := by
      have : 4 * t ^ 5 - 12 * t ^ 4 + 3 * t ^ 3 + 7 * t ^ 2 + 7 * t + 1
        = 4 * t ^ 4 * (t - 3) + 3 * t ^ 3 + 7 * t ^ 2 + 7 * t + 1 := by ring
      have : 0 ≤ 4 * t ^ 4 * (t - 3) := by
        have : 0 ≤ t - 3 := by omega
        positivity
      have : 0 < 3 * t ^ 3 + 7 * t ^ 2 + 7 * t + 1 := by positivity
      linarith
    refine ⟨!![0, 0, t ^ 2 * (2 * t - 3) * (2 * t ^ 2 - 3 * t - 1), 0;
        0, (t - 1) * (2 * t ^ 2 - 3 * t - 1),
          t * (t - 2) * (2 * t + 1) * (2 * t ^ 2 - 3 * t - 1), (t + 1) * (2 * t ^ 2 - 3 * t - 1);
        1, t * (t - 2) * (2 * t + 1), 4 * t ^ 5 - 12 * t ^ 4 + 3 * t ^ 3 + 7 * t ^ 2 + 7 * t + 1,
          (t - 2) * (t + 1) * (2 * t + 1);
        0, t * (2 * t ^ 2 - 3 * t - 1), t * (t - 2) * (2 * t + 1) * (2 * t ^ 2 - 3 * t - 1),
          t * (2 * t ^ 2 - 3 * t - 1)],
      !![0, 0, 0, t * (t + 1) * (2 * t - 3);
        0, 0, (t + 1) * (2 * t ^ 2 - 3 * t - 1), t + 1;
        0, t + 1, (t - 2) * (t + 1) * (2 * t + 1), t + 1;
        1, t, t * (2 * t ^ 2 - 3 * t - 1), 2 * t ^ 2 - 3 * t - 1], ?_⟩
    rw [e1, e2, e3]
    refine ⟨?_, ?_, ?_, by positivity, by simpa using h1⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [M₁, Fin.sum_univ_four] <;> ring
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [M₁, Fin.sum_univ_four] <;> ring
    · intro i j
      refine ⟨?_, ?_, ?_⟩ <;> fin_cases i <;> fin_cases j <;> simp [M₁] <;>
        first | positivity | nlinarith
  · obtain ⟨q, hq⟩ : ∃ q : ℚ, q = t := ⟨_, rfl⟩
    have g0 : (3 : ℚ) ≤ q := by rw [hq]; exact_mod_cast ht
    have g1 : 0 < q := by linarith
    have g2 : 0 < 2 * q - 3 := by linarith
    have g3 : 0 < 2 * q ^ 2 - 3 * q - 1 := by nlinarith
    have g4 : 0 < q - 1 := by linarith
    have g5 : 0 < q - 2 := by linarith
    have g6 : 0 < q + 1 := by linarith
    have n1 := g1.ne'
    have n2 := g2.ne'
    have n3 := g3.ne'
    have n6 := g6.ne'
    obtain ⟨d, hd⟩ : 2 ∣ t * (t - 1) := by
      have := (Int.even_mul_succ_self (t - 1)).two_dvd
      rwa [sub_add_cancel, mul_comm] at this
    have hd' : (q * (q - 1) : ℚ) = 2 * d := by rw [hq]; exact_mod_cast hd
    have hc' : (q * (q + 1) : ℚ) = 2 * c := by rw [hq]; exact_mod_cast hc
    refine ⟨![2 * t ^ 2 - 2 * t - 1, -1, -t],
      ![U₀ q, U₁ q, U₂ q],
      ![d * (2 * t - 3) * (2 * t - 1), c * (2 * t - 3) * (2 * t - 1),
        t * (t - 1) * (2 * t - 3) * (2 * t ^ 2 - 3 * t - 1)], ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> nlinarith
    · intro i
      fin_cases i <;> simp <;> nlinarith
    · intro i
      fin_cases i <;> simp [U₀, U₁, U₂] <;> rw [← hq] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> clear_denoms
    · have hd0 : 0 < d := by nlinarith
      have hc0 : 0 < c := by nlinarith
      intro i
      fin_cases i <;> simp [size, Fin.sum_univ_four, U₀, U₁, U₂] <;> rw [← hq]
      · refine ⟨by positivity, ?_⟩
        rw [show (d : ℚ) = q * (q - 1) / 2 by linarith]
        clear_denoms
      · refine ⟨by positivity, ?_⟩
        rw [show (c : ℚ) = q * (q + 1) / 2 by linarith]
        clear_denoms
      · refine ⟨by positivity, ?_⟩
        clear_denoms
    · have key : ∀ x y z : Fin 4 → ℚ, ∑ h, size (t ^ 2 * (2 * t - 3))
          (t ^ 2 * (2 * t - 3) * (2 * t ^ 2 - 3 * t - 1)) (t * (t + 1) * (2 * t - 3)) h *
            x h * y h * z h = krein q x y z := by
        intro x y z
        simp only [size, krein, Fin.sum_univ_four, Matrix.cons_val, hq]
        push_cast
        ring
      intro i j l
      rw [key]
      fin_cases i <;> fin_cases j <;> fin_cases l
      · change 0 ≤ krein q (U₀ q) (U₀ q) (U₀ q)
        exact krein₀₀₀ g0
      · change 0 ≤ krein q (U₀ q) (U₀ q) (U₁ q)
        exact krein₀₀₁ g0
      · change 0 ≤ krein q (U₀ q) (U₀ q) (U₂ q)
        exact krein₀₀₂ g0
      · change 0 ≤ krein q (U₀ q) (U₁ q) (U₀ q)
        rw [krein_swap' q (U₀ q) (U₁ q) (U₀ q)]
        exact krein₀₀₁ g0
      · change 0 ≤ krein q (U₀ q) (U₁ q) (U₁ q)
        exact krein₀₁₁ g0
      · change 0 ≤ krein q (U₀ q) (U₁ q) (U₂ q)
        exact krein₀₁₂ g0
      · change 0 ≤ krein q (U₀ q) (U₂ q) (U₀ q)
        rw [krein_swap' q (U₀ q) (U₂ q) (U₀ q)]
        exact krein₀₀₂ g0
      · change 0 ≤ krein q (U₀ q) (U₂ q) (U₁ q)
        rw [krein_swap' q (U₀ q) (U₂ q) (U₁ q)]
        exact krein₀₁₂ g0
      · change 0 ≤ krein q (U₀ q) (U₂ q) (U₂ q)
        exact krein₀₂₂ g0
      · change 0 ≤ krein q (U₁ q) (U₀ q) (U₀ q)
        rw [krein_swap q (U₁ q) (U₀ q) (U₀ q),
          krein_swap' q (U₀ q) (U₁ q) (U₀ q)]
        exact krein₀₀₁ g0
      · change 0 ≤ krein q (U₁ q) (U₀ q) (U₁ q)
        rw [krein_swap q (U₁ q) (U₀ q) (U₁ q)]
        exact krein₀₁₁ g0
      · change 0 ≤ krein q (U₁ q) (U₀ q) (U₂ q)
        rw [krein_swap q (U₁ q) (U₀ q) (U₂ q)]
        exact krein₀₁₂ g0
      · change 0 ≤ krein q (U₁ q) (U₁ q) (U₀ q)
        rw [krein_swap' q (U₁ q) (U₁ q) (U₀ q),
          krein_swap q (U₁ q) (U₀ q) (U₁ q)]
        exact krein₀₁₁ g0
      · change 0 ≤ krein q (U₁ q) (U₁ q) (U₁ q)
        exact krein₁₁₁ g0
      · change 0 ≤ krein q (U₁ q) (U₁ q) (U₂ q)
        exact krein₁₁₂ g0
      · change 0 ≤ krein q (U₁ q) (U₂ q) (U₀ q)
        rw [krein_swap' q (U₁ q) (U₂ q) (U₀ q),
          krein_swap q (U₁ q) (U₀ q) (U₂ q)]
        exact krein₀₁₂ g0
      · change 0 ≤ krein q (U₁ q) (U₂ q) (U₁ q)
        rw [krein_swap' q (U₁ q) (U₂ q) (U₁ q)]
        exact krein₁₁₂ g0
      · change 0 ≤ krein q (U₁ q) (U₂ q) (U₂ q)
        exact krein₁₂₂ g0
      · change 0 ≤ krein q (U₂ q) (U₀ q) (U₀ q)
        rw [krein_swap q (U₂ q) (U₀ q) (U₀ q),
          krein_swap' q (U₀ q) (U₂ q) (U₀ q)]
        exact krein₀₀₂ g0
      · change 0 ≤ krein q (U₂ q) (U₀ q) (U₁ q)
        rw [krein_swap q (U₂ q) (U₀ q) (U₁ q),
          krein_swap' q (U₀ q) (U₂ q) (U₁ q)]
        exact krein₀₁₂ g0
      · change 0 ≤ krein q (U₂ q) (U₀ q) (U₂ q)
        rw [krein_swap q (U₂ q) (U₀ q) (U₂ q)]
        exact krein₀₂₂ g0
      · change 0 ≤ krein q (U₂ q) (U₁ q) (U₀ q)
        rw [krein_swap q (U₂ q) (U₁ q) (U₀ q),
          krein_swap' q (U₁ q) (U₂ q) (U₀ q),
          krein_swap q (U₁ q) (U₀ q) (U₂ q)]
        exact krein₀₁₂ g0
      · change 0 ≤ krein q (U₂ q) (U₁ q) (U₁ q)
        rw [krein_swap q (U₂ q) (U₁ q) (U₁ q),
          krein_swap' q (U₁ q) (U₂ q) (U₁ q)]
        exact krein₁₁₂ g0
      · change 0 ≤ krein q (U₂ q) (U₁ q) (U₂ q)
        rw [krein_swap q (U₂ q) (U₁ q) (U₂ q)]
        exact krein₁₂₂ g0
      · change 0 ≤ krein q (U₂ q) (U₂ q) (U₀ q)
        rw [krein_swap' q (U₂ q) (U₂ q) (U₀ q),
          krein_swap q (U₂ q) (U₀ q) (U₂ q)]
        exact krein₀₂₂ g0
      · change 0 ≤ krein q (U₂ q) (U₂ q) (U₁ q)
        rw [krein_swap' q (U₂ q) (U₂ q) (U₁ q),
          krein_swap q (U₂ q) (U₁ q) (U₂ q)]
        exact krein₁₂₂ g0
      · change 0 ≤ krein q (U₂ q) (U₂ q) (U₂ q)
        exact krein₂₂₂ g0

/-- No bound `k₂ ^ 2 ≤ C * (1 + k + k₃) ^ 3` follows from the usual conditions, so they do not give
the cube root for diameter three. -/
theorem no_cube_root (C : ℤ) : ∃ k b₁ b₂ c₂ c₃ k₂ k₃ : ℤ, Feasible k b₁ b₂ c₂ c₃ k₂ k₃ ∧
    C * (1 + k + k₃) ^ 3 < k₂ ^ 2 := by
  obtain ⟨t, h4, hC⟩ : ∃ t : ℤ, 4 ≤ t ∧ 64 * C < t :=
    ⟨max 4 (64 * C + 1), le_max_left _ _, by have := le_max_right 4 (64 * C + 1); omega⟩
  refine ⟨_, _, _, _, _, _, _, family t (by omega), ?_⟩
  have ht : 0 < t := by omega
  have a : 0 ≤ 1 + t ^ 2 * (2 * t - 3) + t * (t + 1) * (2 * t - 3) := by
    have : 0 < 2 * t - 3 := by omega
    positivity
  have b : 1 + t ^ 2 * (2 * t - 3) + t * (t + 1) * (2 * t - 3) ≤ 4 * t ^ 3 := by nlinarith
  have c : t ^ 5 ≤ t ^ 2 * (2 * t - 3) * (2 * t ^ 2 - 3 * t - 1) := by
    have hx : 0 ≤ t - 4 := by omega
    have : t ^ 2 * (2 * t - 3) * (2 * t ^ 2 - 3 * t - 1) - t ^ 5
        = t ^ 2 * (3 * (t - 4) ^ 3 + 24 * (t - 4) ^ 2 + 55 * (t - 4) + 31) := by ring
    have : 0 ≤ t ^ 2 * (3 * (t - 4) ^ 3 + 24 * (t - 4) ^ 2 + 55 * (t - 4) + 31) := by positivity
    linarith
  have d := pow_le_pow_left₀ a b 3
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ t ^ 5) c 2
  have p : 0 < t ^ 9 := by positivity
  rcases le_or_gt C 0 with h | h
  · nlinarith [pow_nonneg a 3, mul_nonneg (neg_nonneg.mpr h) (pow_nonneg a 3),
      (by positivity : 0 < t ^ 10)]
  · calc C * (1 + t ^ 2 * (2 * t - 3) + t * (t + 1) * (2 * t - 3)) ^ 3
        ≤ C * (4 * t ^ 3) ^ 3 := by gcongr
      _ = 64 * C * t ^ 9 := by ring
      _ < t * t ^ 9 := by gcongr
      _ = (t ^ 5) ^ 2 := by ring
      _ ≤ _ := e

/-- In these arrays the number of vertices that are not at distance two grows exactly like the power
`3 / 5` of the number `v` of all vertices. -/
theorem power (t : ℤ) (ht : 3 ≤ t) :
    let v := 1 + t ^ 2 * (2 * t - 3) + t ^ 2 * (2 * t - 3) * (2 * t ^ 2 - 3 * t - 1) +
      t * (t + 1) * (2 * t - 3)
    let L := 1 + t ^ 2 * (2 * t - 3) + t * (t + 1) * (2 * t - 3)
    10 * v ^ 3 ≤ L ^ 5 ∧ L ^ 5 ≤ 50 * v ^ 3 := by
  intro v L
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ t = x + 3 := ⟨t - 3, by omega, by ring⟩
  constructor
  · have : L ^ 5 - 10 * v ^ 3 = 384 * x ^ 15 + 17920 * x ^ 14 + 373600 * x ^ 13 + 4667200 * x ^ 12 +
        39332040 * x ^ 11 + 237866432 * x ^ 10 + 1069525170 * x ^ 9 + 3648067460 * x ^ 8 +
        9530935860 * x ^ 7 + 19092805600 * x ^ 6 + 29110616401 * x ^ 5 + 33195271360 * x ^ 4 +
        27417551360 * x ^ 3 + 15490892800 * x ^ 2 + 5355348480 * x ^ 1 + 854221824 := by
      simp only [v, L]; ring
    have : 0 ≤ 384 * x ^ 15 + 17920 * x ^ 14 + 373600 * x ^ 13 + 4667200 * x ^ 12 +
        39332040 * x ^ 11 + 237866432 * x ^ 10 + 1069525170 * x ^ 9 + 3648067460 * x ^ 8 +
        9530935860 * x ^ 7 + 19092805600 * x ^ 6 + 29110616401 * x ^ 5 + 33195271360 * x ^ 4 +
        27417551360 * x ^ 3 + 15490892800 * x ^ 2 + 5355348480 * x ^ 1 + 854221824 := by positivity
    linarith
  · have : 50 * v ^ 3 - L ^ 5 = 2176 * x ^ 15 + 74240 * x ^ 14 + 1168160 * x ^ 13 + 11234240 * x ^ 12 +
        73760280 * x ^ 11 + 349711168 * x ^ 10 + 1234636550 * x ^ 9 + 3297383020 * x ^ 8 +
        6696153420 * x ^ 7 + 10296228640 * x ^ 6 + 11817789359 * x ^ 5 + 9851243840 * x ^ 4 +
        5683893760 * x ^ 3 + 2080025600 * x ^ 2 + 402347520 * x ^ 1 + 23858176 := by
      simp only [v, L]; ring
    have : 0 ≤ 2176 * x ^ 15 + 74240 * x ^ 14 + 1168160 * x ^ 13 + 11234240 * x ^ 12 +
        73760280 * x ^ 11 + 349711168 * x ^ 10 + 1234636550 * x ^ 9 + 3297383020 * x ^ 8 +
        6696153420 * x ^ 7 + 10296228640 * x ^ 6 + 11817789359 * x ^ 5 + 9851243840 * x ^ 4 +
        5683893760 * x ^ 3 + 2080025600 * x ^ 2 + 402347520 * x ^ 1 + 23858176 := by positivity
    linarith

end Three
