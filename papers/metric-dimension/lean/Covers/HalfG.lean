import Covers.HalfF
import Covers.HalfC

/-! # Diameter three beats the square root: the theorem -/

open Finset Matrix Lines

namespace Half

variable {V : Type*} [Fintype V] [DecidableEq V]

section graph

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k b₁ b₂ c₂ c₃ : ℕ}

local notation "J" => (Matrix.of fun _ _ => 1 : Matrix V V ℝ)
local notation "A" => G.adjMatrix ℝ

/-- **the bound on the degree** -/
theorem degree_le (h : HasArray G k b₁ b₂ c₂ c₃) {x₀ y₀ : V} (h3 : G.dist x₀ y₀ = 3)
    (hp : ¬ (c₃ = k ∧ b₂ = 1)) {X : ℕ} (hX : 2 ≤ X) (hcX : c₂ ≤ X) (hsX : b₂ ≤ X)
    (hv : k ^ 2 ≤ X * Fintype.card V) : k ≤ 2 ^ 60 * X ^ 25 := by
  have d := dat_of h h3 hp hX hcX hsX hv
  set l : ℤ := (k:ℤ) - 1 - b₁ with hl
  set a : ℤ := (k:ℤ) - c₃ with ha
  set v : ℤ := (Fintype.card V : ℤ) with hvd
  have hX' : (2:ℤ) ≤ X := d.hX
  have hvpos : (0:ℝ) < Fintype.card V := by
    have : Nonempty V := ⟨x₀⟩
    exact_mod_cast Fintype.card_pos
  have cub := cubic h
  have r0 : (J) x₀ x₀ = 1 := rfl
  have aj := adj_J h
  have hw : ((c₂:ℝ) * c₃) * Fintype.card V = (k:ℝ) ^ 3 - (((k:ℝ) - 1 - b₁) - c₂ + ((k - c₃) - b₂)) * k ^ 2
      + (((k - c₃) - b₂) * (((k:ℝ) - 1 - b₁) - c₂) - (k - c₂) - b₂ * c₂) * k
      - (-(((k:ℝ) - c₃) - b₂) * (k - c₂) + b₂ * c₂) := by
    have := congrArg (fun M => (M * J) x₀ x₀) cub
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, aj, J_J, smul_mul, mul_smul_comm, one_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, r0] at this
    linarith
  have c1 : (1:ℝ) ≤ c₂ := by exact_mod_cast d.hc
  have c2 : (1:ℝ) ≤ b₂ := by exact_mod_cast d.hs
  have c3 : (1:ℝ) ≤ c₃ := by have := d.hc₃; rw [ha] at this; have : (1:ℤ) ≤ c₃ := by linarith
                             exact_mod_cast this
  have c4 : (0:ℝ) ≤ (k:ℝ) - 1 - b₁ := by have := d.hl; rw [hl] at this; exact_mod_cast this
  have c5 : (1:ℝ) ≤ b₁ := by have := d.hb; rw [hl] at this; have : (1:ℤ) ≤ b₁ := by linarith
                             exact_mod_cast this
  obtain ⟨x, y, z, hxy, hyz, s1, s2, s3⟩ := roots_of (k := k) (l := (k:ℝ) - 1 - b₁) (s := b₂) (c := c₂)
    (a := k - c₃) (w := c₂ * c₃) (v := Fintype.card V) (by linarith) c4 (by linarith) (by linarith)
    (by linarith) (by positivity) (by rw [hw]; ring)
  have ta2 : (A * A).trace = (Fintype.card V : ℝ) * k := by
    rw [adj_sq h, trace_add, trace_add, trace_smul, trace_smul, trace_smul, SimpleGraph.trace_adjMatrix, trace_one]
    have : (D G 2).trace = 0 := by simp [Matrix.trace, D]
    rw [this]; simp; ring
  obtain ⟨m₁, m₂, m₃, t0, t1, t2⟩ := counts_three hvpos.ne' aj (J_adj h) J_J hxy hyz s1 s2 s3 (by rw [hw]; ring)
    (by rw [← cub]; congr 2; ring) (SimpleGraph.trace_adjMatrix _ _) ta2 (by simp [Matrix.trace]) trace_one
  have tri := trichotomy (E₁ := l - c₂ + (a - b₂)) (E₂ := (a - b₂) * (l - c₂) - (k - c₂) - b₂ * c₂)
    (E₃ := -((a - b₂) * (k - c₂)) + b₂ * c₂) (t₀ := v - 1) (t₁ := -k) (t₂ := k * v - k ^ 2)
    (by rw [s1, hl, ha]; push_cast; ring) (by rw [s2, hl, ha]; push_cast; ring)
    (by rw [s3, ha]; push_cast; ring) (by rw [t0, hvd]; push_cast; ring) (by rw [t1]; push_cast; ring)
    (by rw [t2, hvd]; push_cast; ring)
  have main : (k:ℤ) ≤ Q X := by
    rcases tri with ⟨e₁, e₂, e₃, n₁, n₂, n₃, p1, p2, p3, q1, q2, q3, q4, q5, q6⟩ |
      ⟨e, S, P, m, n, p1, p2, q1, q2, q3, q4, q5, q6, q7⟩ | ⟨m, p1, p2⟩
    · have H : TrA k l b₂ c₂ a v e₁ e₂ e₃ n₁ n₂ n₃ := ⟨q1, q2, q3, q4, q5, q6, p1, p2, p3⟩
      by_cases hg : a = b₂ - 1
      · have h0 : (-1 - e₁) * ((-1 - e₂) * (-1 - e₃)) = 0 := by
          have h1 := H.s1; have h2 := H.s2; have h3 := H.s3
          rw [hg] at h1 h2 h3
          linear_combination (-1) * h1 - h2 - h3
        rcases mul_eq_zero.mp h0 with h' | h'
        · obtain rfl : e₁ = -1 := by linarith
          exact (minus_A d H hg)
        rcases mul_eq_zero.mp h' with h' | h'
        · obtain rfl : e₂ = -1 := by linarith
          exact (minus_A d H.rot hg)
        · obtain rfl : e₃ = -1 := by linarith
          exact (minus_A d H.rot.rot hg)
      · exact (whole_A d H hg)
    · have H : TrB k l b₂ c₂ a v e S P m n := ⟨q1, q2, q3, q4, q5, q6, p1, p2, q7⟩
      by_cases hg : a = b₂ - 1
      · exact (minus_B d H hg)
      · exact whole_B d H hg
    · by_contra hk
      push Not at hk
      have h1 : (X:ℤ) * 4 ≤ k := by
        have := (show Bd (X:ℤ) ((X:ℤ) * 4) 10 10 by bd hX').leQ hX' (by norm_num) (by norm_num)
        linarith
      have h2 := d.big h1
      have h3 := d.kpos
      have h4 : m ∣ (k:ℤ) := ⟨-(l - c₂ + (a - b₂)), by linear_combination p2⟩
      have := Int.le_of_dvd (by linarith) h4
      linarith
  unfold Q at main
  exact_mod_cast main

/-- **Diameter three beats the square root.**  In a distance-regular graph of diameter three that is not
an antipodal cover, the vertices not in the second distance class number at least a constant times
`v ^ (1/2 + 1/100)`. -/
theorem beats_root (h : HasArray G k b₁ b₂ c₂ c₃) {x₀ y₀ : V} (h3 : G.dist x₀ y₀ = 3)
    (hp : ¬ (c₃ = k ∧ b₂ = 1)) :
    (Fintype.card V) ^ 51 ≤ 2 ^ 271 *
      (Fintype.card V - (univ.filter fun z => G.dist x₀ z = 2).card) ^ 100 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ := basics h h3 rfl rfl
  have deg := fun X hX hcX hsX hv => degree_le h h3 hp (X := X) hX hcX hsX hv
  generalize (univ.filter fun z => G.dist x₀ z = 2).card = n₂ at *
  generalize (univ.filter fun z => G.dist x₀ z = 3).card = n₃ at *
  generalize Fintype.card V = v at *
  obtain ⟨L, hL⟩ : ∃ L, L = v - n₂ := ⟨_, rfl⟩
  have hL' : L = 1 + k + n₃ := by omega
  have hvL : v = L + n₂ := by omega
  rw [← hL]
  have hL1 : 1 ≤ L := by omega
  rcases le_total v (2 * L) with hs | hs
  · calc v ^ 51 ≤ (2 * L) ^ 51 := by gcongr
      _ = 2 ^ 51 * L ^ 51 := mul_pow _ _ _
      _ ≤ 2 ^ 271 * L ^ 100 := by gcongr <;> omega
  · have hv0 : 0 < v := by omega
    have hkL : k ^ 2 ≤ L ^ 2 := by gcongr; omega
    have hn : v ≤ 2 * n₂ := by omega
    have e1 : c₂ * n₂ ≤ k ^ 2 := by rw [a7, pow_two]; gcongr; omega
    have e2 : b₂ * n₂ ≤ L ^ 2 := by
      rw [← a8, pow_two]; gcongr <;> omega
    have e3 : n₂ ≤ k ^ 2 := by nlinarith
    set X := 4 * L ^ 2 / v + 2 with hX
    have f1 : 4 * L ^ 2 < (4 * L ^ 2 / v + 1) * v := by
      have := Nat.lt_mul_div_succ (4 * L ^ 2) hv0
      linarith
    have f2 : X * v ≤ 8 * L ^ 2 := by
      have := Nat.div_mul_le_self (4 * L ^ 2) v
      rw [hX]; nlinarith
    have f3 : ∀ m, m * v ≤ 4 * L ^ 2 → m ≤ X := by
      intro m hm
      have : m * v < (4 * L ^ 2 / v + 1) * v := hm.trans_lt f1
      have := lt_of_mul_lt_mul_right this (Nat.zero_le v)
      omega
    have hk := deg X (Nat.le_add_left 2 _) (f3 _ (by nlinarith)) (f3 _ (by nlinarith)) (by nlinarith)
    have g1 : v ≤ 2 ^ 121 * X ^ 50 := by
      calc v ≤ 2 * k ^ 2 := by omega
        _ ≤ 2 * (2 ^ 60 * X ^ 25) ^ 2 := by gcongr
        _ = _ := by ring
    calc v ^ 51 = v * v ^ 50 := by rw [← pow_succ']
      _ ≤ 2 ^ 121 * X ^ 50 * v ^ 50 := by gcongr
      _ = 2 ^ 121 * (X * v) ^ 50 := by rw [mul_pow, mul_assoc]
      _ ≤ 2 ^ 121 * (8 * L ^ 2) ^ 50 := by gcongr
      _ = 2 ^ 121 * 8 ^ 50 * L ^ 100 := by rw [mul_pow, ← pow_mul, mul_assoc]
      _ = 2 ^ 271 * L ^ 100 := by rw [show (8:ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add]

end graph

end Half
