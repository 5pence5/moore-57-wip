import Mathlib
/-! # A group identity: `aba = baab` and `bab = abba` imply `a ^ 10 = 1`

These two relations present the binary icosahedral group. The proof reduces `a ^ 10`
to `1` in 24 steps, each using one of the relations. It was found by a computer search. -/
namespace PetersenParity
set_option maxRecDepth 20000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
theorem pow_ten_two {Γ : Type*} [Group Γ] {a b : Γ} (h1 : a * b * a = b * a * a * b)
    (h2 : b * a * b = a * b * b * a) : a ^ 10 = 1 := by
  have r0 : a^(2:ℤ) * b * a⁻¹ * b⁻¹ * a⁻¹ * b = 1 := by
    have e : a^(2:ℤ) * b * a⁻¹ * b⁻¹ * a⁻¹ * b = (b⁻¹) * (a * b * a * (b * a * a * b)⁻¹)^(-1:ℤ) * (b⁻¹)⁻¹ := by group
    rw [e, h1]; group
  have r1 : b * a * b⁻¹ * a⁻¹ * b⁻¹ * a * b = 1 := by
    have e : b * a * b⁻¹ * a⁻¹ * b⁻¹ * a * b = (b⁻¹ * a⁻¹) * (b * a * b * (a * b * b * a)⁻¹)^(-1:ℤ) * (b⁻¹ * a⁻¹)⁻¹ := by group
    rw [e, h2]; group
  have r2 : b⁻¹ * a⁻¹ * b * a^(2:ℤ) * b * a⁻¹ = 1 := by
    have e : b⁻¹ * a⁻¹ * b * a^(2:ℤ) * b * a⁻¹ = (a * b⁻¹ * a^(-2:ℤ) * b⁻¹) * (a * b * a * (b * a * a * b)⁻¹)^(-1:ℤ) * (a * b⁻¹ * a^(-2:ℤ) * b⁻¹)⁻¹ := by group
    rw [e, h1]; group
  have r3 : a * b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ) = 1 := by
    have e : a * b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ) = (b^(-2:ℤ) * a⁻¹) * (b * a * b * (a * b * b * a)⁻¹)^(-1:ℤ) * (b^(-2:ℤ) * a⁻¹)⁻¹ := by group
    rw [e, h2]; group
  have r4 : a * b⁻¹ * a^(-2:ℤ) * b⁻¹ * a * b = 1 := by
    have e : a * b⁻¹ * a^(-2:ℤ) * b⁻¹ * a * b = (b⁻¹ * a⁻¹) * (a * b * a * (b * a * a * b)⁻¹)^(1:ℤ) * (b⁻¹ * a⁻¹)⁻¹ := by group
    rw [e, h1]; group
  have r5 : b⁻¹ * a⁻¹ * b * a * b * a⁻¹ * b⁻¹ = 1 := by
    have e : b⁻¹ * a⁻¹ * b * a * b * a⁻¹ * b⁻¹ = (b * a * b⁻¹ * a⁻¹ * b⁻¹) * (b * a * b * (a * b * b * a)⁻¹)^(1:ℤ) * (b * a * b⁻¹ * a⁻¹ * b⁻¹)⁻¹ := by group
    rw [e, h2]; group
  have r6 : a * b * a * b⁻¹ * a^(-2:ℤ) * b⁻¹ = 1 := by
    have e : a * b * a * b⁻¹ * a^(-2:ℤ) * b⁻¹ = (1) * (a * b * a * (b * a * a * b)⁻¹)^(1:ℤ) * (1)⁻¹ := by group
    rw [e, h1]; group
  have r7 : a * b^(2:ℤ) * a * b⁻¹ * a⁻¹ * b⁻¹ = 1 := by
    have e : a * b^(2:ℤ) * a * b⁻¹ * a⁻¹ * b⁻¹ = (1) * (b * a * b * (a * b * b * a)⁻¹)^(-1:ℤ) * (1)⁻¹ := by group
    rw [e, h2]; group
  have r8 : b⁻¹ * a * b^(2:ℤ) * a * b⁻¹ * a⁻¹ = 1 := by
    have e : b⁻¹ * a * b^(2:ℤ) * a * b⁻¹ * a⁻¹ = (a * b * a⁻¹ * b^(-2:ℤ) * a⁻¹) * (b * a * b * (a * b * b * a)⁻¹)^(-1:ℤ) * (a * b * a⁻¹ * b^(-2:ℤ) * a⁻¹)⁻¹ := by group
    rw [e, h2]; group
  have r9 : a * b * a⁻¹ * b⁻¹ * a⁻¹ * b * a = 1 := by
    have e : a * b * a⁻¹ * b⁻¹ * a⁻¹ * b * a = (a⁻¹ * b⁻¹) * (a * b * a * (b * a * a * b)⁻¹)^(-1:ℤ) * (a⁻¹ * b⁻¹)⁻¹ := by group
    rw [e, h1]; group
  have r10 : b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ) * a = 1 := by
    have e : b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ) * a = (a⁻¹ * b^(-2:ℤ) * a⁻¹) * (b * a * b * (a * b * b * a)⁻¹)^(-1:ℤ) * (a⁻¹ * b^(-2:ℤ) * a⁻¹)⁻¹ := by group
    rw [e, h2]; group
  have glue : ∀ x p q B n : Γ, x = p * q * p⁻¹ * (B * n * B⁻¹) → q = 1 → n = 1 → x = 1 := by
    rintro x p q B n rfl rfl rfl; simp
  have s24 : (1 : Γ) = 1 := rfl
  have s23 : b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ) * a = 1 := by
    have e : b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ) * a = (1) * (b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ) * a) * (1)⁻¹ * ((1) * (1) * (1)⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r10 s24
  have s22 : b⁻¹ * a * b * a⁻¹ * b * a = 1 := by
    have e : b⁻¹ * a * b * a⁻¹ * b * a = (b⁻¹) * (a * b * a⁻¹ * b⁻¹ * a⁻¹ * b * a) * (b⁻¹)⁻¹ * ((b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ) * a) * (b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ) * a) * (b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ) * a)⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r9 s23
  have s21 : b^(-2:ℤ) * a * b^(3:ℤ) * a = 1 := by
    have e : b^(-2:ℤ) * a * b^(3:ℤ) * a = (b⁻¹) * (b⁻¹ * a * b^(2:ℤ) * a * b⁻¹ * a⁻¹) * (b⁻¹)⁻¹ * ((b⁻¹ * a * b * a⁻¹ * b * a) * (b⁻¹ * a * b * a⁻¹ * b * a) * (b⁻¹ * a * b * a⁻¹ * b * a)⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r8 s22
  have s20 : b^(-3:ℤ) * a * b^(2:ℤ) * a * b^(2:ℤ) * a = 1 := by
    have e : b^(-3:ℤ) * a * b^(2:ℤ) * a * b^(2:ℤ) * a = (b^(-2:ℤ)) * (b⁻¹ * a * b^(2:ℤ) * a * b⁻¹ * a⁻¹) * (b^(-2:ℤ))⁻¹ * ((b^(-2:ℤ) * a * b^(3:ℤ) * a) * (b^(-2:ℤ) * a * b^(3:ℤ) * a) * (b^(-2:ℤ) * a * b^(3:ℤ) * a)⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r8 s21
  have s19 : b^(-3:ℤ) * a * b * a * b^(2:ℤ) * a * b * a = 1 := by
    have e : b^(-3:ℤ) * a * b * a * b^(2:ℤ) * a * b * a = (b^(-3:ℤ) * a * b) * (a * b^(2:ℤ) * a * b⁻¹ * a⁻¹ * b⁻¹) * (b^(-3:ℤ) * a * b)⁻¹ * ((b^(-3:ℤ) * a * b^(2:ℤ) * a * b^(2:ℤ) * a) * (b^(-3:ℤ) * a * b^(2:ℤ) * a * b^(2:ℤ) * a) * (b^(-3:ℤ) * a * b^(2:ℤ) * a * b^(2:ℤ) * a)⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r7 s20
  have s18 : b^(-3:ℤ) * a^(2:ℤ) * b^(2:ℤ) * a * b * a * b * a = 1 := by
    have e : b^(-3:ℤ) * a^(2:ℤ) * b^(2:ℤ) * a * b * a * b * a = (b^(-3:ℤ) * a) * (a * b^(2:ℤ) * a * b⁻¹ * a⁻¹ * b⁻¹) * (b^(-3:ℤ) * a)⁻¹ * ((b^(-3:ℤ) * a * b * a * b^(2:ℤ) * a * b * a) * (b^(-3:ℤ) * a * b * a * b^(2:ℤ) * a * b * a) * (b^(-3:ℤ) * a * b * a * b^(2:ℤ) * a * b * a)⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r7 s19
  have s17 : b^(-3:ℤ) * a^(2:ℤ) * b * a * b^(2:ℤ) * a^(2:ℤ) * b * a = 1 := by
    have e : b^(-3:ℤ) * a^(2:ℤ) * b * a * b^(2:ℤ) * a^(2:ℤ) * b * a = (b^(-3:ℤ) * a^(2:ℤ) * b) * (a * b^(2:ℤ) * a * b⁻¹ * a⁻¹ * b⁻¹) * (b^(-3:ℤ) * a^(2:ℤ) * b)⁻¹ * ((b^(-3:ℤ) * a^(2:ℤ) * b^(2:ℤ) * a * b * a * b * a) * (b^(-3:ℤ) * a^(2:ℤ) * b^(2:ℤ) * a * b * a * b * a) * (b^(-3:ℤ) * a^(2:ℤ) * b^(2:ℤ) * a * b * a * b * a)⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r7 s18
  have s16 : b^(-3:ℤ) * a^(2:ℤ) * b * a * b * a * b * a^(2:ℤ) = 1 := by
    have e : b^(-3:ℤ) * a^(2:ℤ) * b * a * b * a * b * a^(2:ℤ) = (b^(-3:ℤ) * a^(2:ℤ) * b * a * b) * (a * b * a * b⁻¹ * a^(-2:ℤ) * b⁻¹) * (b^(-3:ℤ) * a^(2:ℤ) * b * a * b)⁻¹ * ((b^(-3:ℤ) * a^(2:ℤ) * b * a * b^(2:ℤ) * a^(2:ℤ) * b * a) * (b^(-3:ℤ) * a^(2:ℤ) * b * a * b^(2:ℤ) * a^(2:ℤ) * b * a) * (b^(-3:ℤ) * a^(2:ℤ) * b * a * b^(2:ℤ) * a^(2:ℤ) * b * a)⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r6 s17
  have s15 : b^(-4:ℤ) * a^(2:ℤ) * b * a * b * a^(2:ℤ) * b * a = 1 := by
    have e : b^(-4:ℤ) * a^(2:ℤ) * b * a * b * a^(2:ℤ) * b * a = (b^(-4:ℤ) * a^(2:ℤ) * b * a * b * a) * (a * b * a * b⁻¹ * a^(-2:ℤ) * b⁻¹) * (b^(-4:ℤ) * a^(2:ℤ) * b * a * b * a)⁻¹ * ((b^(-4:ℤ) * a^(2:ℤ) * b * a * b * a * b * a^(2:ℤ)) * (b^(-3:ℤ) * a^(2:ℤ) * b * a * b * a * b * a^(2:ℤ)) * (b^(-4:ℤ) * a^(2:ℤ) * b * a * b * a * b * a^(2:ℤ))⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r6 s16
  have s14 : b^(-4:ℤ) * a^(2:ℤ) * b * a^(2:ℤ) * b * a^(2:ℤ) = 1 := by
    have e : b^(-4:ℤ) * a^(2:ℤ) * b * a^(2:ℤ) * b * a^(2:ℤ) = (b^(-4:ℤ) * a^(2:ℤ) * b * a) * (a * b * a * b⁻¹ * a^(-2:ℤ) * b⁻¹) * (b^(-4:ℤ) * a^(2:ℤ) * b * a)⁻¹ * ((b^(-4:ℤ) * a^(2:ℤ) * b * a * b * a^(2:ℤ) * b * a) * (b^(-4:ℤ) * a^(2:ℤ) * b * a * b * a^(2:ℤ) * b * a) * (b^(-4:ℤ) * a^(2:ℤ) * b * a * b * a^(2:ℤ) * b * a)⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r6 s15
  have s13 : b^(-4:ℤ) * a^(3:ℤ) * b * a^(3:ℤ) = 1 := by
    have e : b^(-4:ℤ) * a^(3:ℤ) * b * a^(3:ℤ) = (b^(-4:ℤ) * a^(2:ℤ)) * (a * b * a * b⁻¹ * a^(-2:ℤ) * b⁻¹) * (b^(-4:ℤ) * a^(2:ℤ))⁻¹ * ((b^(-4:ℤ) * a^(2:ℤ) * b * a^(2:ℤ) * b * a^(2:ℤ)) * (b^(-4:ℤ) * a^(2:ℤ) * b * a^(2:ℤ) * b * a^(2:ℤ)) * (b^(-4:ℤ) * a^(2:ℤ) * b * a^(2:ℤ) * b * a^(2:ℤ))⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r6 s14
  have s12 : b^(-4:ℤ) * a^(4:ℤ) * b * a * b⁻¹ * a = 1 := by
    have e : b^(-4:ℤ) * a^(4:ℤ) * b * a * b⁻¹ * a = (b^(-4:ℤ) * a^(3:ℤ)) * (a * b * a * b⁻¹ * a^(-2:ℤ) * b⁻¹) * (b^(-4:ℤ) * a^(3:ℤ))⁻¹ * ((b^(-4:ℤ) * a^(3:ℤ) * b * a^(3:ℤ)) * (b^(-4:ℤ) * a^(3:ℤ) * b * a^(3:ℤ)) * (b^(-4:ℤ) * a^(3:ℤ) * b * a^(3:ℤ))⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r6 s13
  have s11 : b^(-4:ℤ) * a^(4:ℤ) * b⁻¹ * a⁻¹ * b * a^(2:ℤ) = 1 := by
    have e : b^(-4:ℤ) * a^(4:ℤ) * b⁻¹ * a⁻¹ * b * a^(2:ℤ) = (b^(-4:ℤ) * a^(4:ℤ)) * (b⁻¹ * a⁻¹ * b * a * b * a⁻¹ * b⁻¹) * (b^(-4:ℤ) * a^(4:ℤ))⁻¹ * ((b^(-4:ℤ) * a^(4:ℤ) * b * a * b⁻¹ * a) * (b^(-4:ℤ) * a^(4:ℤ) * b * a * b⁻¹ * a) * (b^(-4:ℤ) * a^(4:ℤ) * b * a * b⁻¹ * a)⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r5 s12
  have s10 : b^(-5:ℤ) * a^(5:ℤ) = 1 := by
    have e : b^(-5:ℤ) * a^(5:ℤ) = (b^(-5:ℤ) * a^(4:ℤ)) * (a * b⁻¹ * a^(-2:ℤ) * b⁻¹ * a * b) * (b^(-5:ℤ) * a^(4:ℤ))⁻¹ * ((b^(-5:ℤ) * a^(4:ℤ) * b⁻¹ * a⁻¹ * b * a^(2:ℤ)) * (b^(-4:ℤ) * a^(4:ℤ) * b⁻¹ * a⁻¹ * b * a^(2:ℤ)) * (b^(-5:ℤ) * a^(4:ℤ) * b⁻¹ * a⁻¹ * b * a^(2:ℤ))⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r4 s11
  have s9 : b^(-3:ℤ) * a * b⁻¹ * a⁻¹ * b⁻¹ * a^(6:ℤ) = 1 := by
    have e : b^(-3:ℤ) * a * b⁻¹ * a⁻¹ * b⁻¹ * a^(6:ℤ) = (b^(-3:ℤ)) * (a * b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ)) * (b^(-3:ℤ))⁻¹ * ((b^(-5:ℤ) * a^(5:ℤ)) * (b^(-5:ℤ) * a^(5:ℤ)) * (b^(-5:ℤ) * a^(5:ℤ))⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r3 s10
  have s8 : b^(-4:ℤ) * a⁻¹ * b * a * b⁻¹ * a^(6:ℤ) = 1 := by
    have e : b^(-4:ℤ) * a⁻¹ * b * a * b⁻¹ * a^(6:ℤ) = (b^(-3:ℤ)) * (b⁻¹ * a⁻¹ * b * a^(2:ℤ) * b * a⁻¹) * (b^(-3:ℤ))⁻¹ * ((b^(-3:ℤ) * a * b⁻¹ * a⁻¹ * b⁻¹ * a^(6:ℤ)) * (b^(-3:ℤ) * a * b⁻¹ * a⁻¹ * b⁻¹ * a^(6:ℤ)) * (b^(-3:ℤ) * a * b⁻¹ * a⁻¹ * b⁻¹ * a^(6:ℤ))⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r2 s9
  have s7 : b^(-2:ℤ) * a * b^(-2:ℤ) * a^(6:ℤ) = 1 := by
    have e : b^(-2:ℤ) * a * b^(-2:ℤ) * a^(6:ℤ) = (b^(-2:ℤ)) * (a * b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ)) * (b^(-2:ℤ))⁻¹ * ((b^(-4:ℤ) * a⁻¹ * b * a * b⁻¹ * a^(6:ℤ)) * (b^(-4:ℤ) * a⁻¹ * b * a * b⁻¹ * a^(6:ℤ)) * (b^(-4:ℤ) * a⁻¹ * b * a * b⁻¹ * a^(6:ℤ))⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r3 s8
  have s6 : b^(-3:ℤ) * a⁻¹ * b * a^(2:ℤ) * b⁻¹ * a^(6:ℤ) = 1 := by
    have e : b^(-3:ℤ) * a⁻¹ * b * a^(2:ℤ) * b⁻¹ * a^(6:ℤ) = (b^(-2:ℤ)) * (b⁻¹ * a⁻¹ * b * a^(2:ℤ) * b * a⁻¹) * (b^(-2:ℤ))⁻¹ * ((b^(-2:ℤ) * a * b^(-2:ℤ) * a^(6:ℤ)) * (b^(-2:ℤ) * a * b^(-2:ℤ) * a^(6:ℤ)) * (b^(-2:ℤ) * a * b^(-2:ℤ) * a^(6:ℤ))⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r2 s7
  have s5 : b⁻¹ * a * b⁻¹ * a * b⁻¹ * a^(6:ℤ) = 1 := by
    have e : b⁻¹ * a * b⁻¹ * a * b⁻¹ * a^(6:ℤ) = (b⁻¹) * (a * b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ)) * (b⁻¹)⁻¹ * ((b^(-3:ℤ) * a⁻¹ * b * a^(2:ℤ) * b⁻¹ * a^(6:ℤ)) * (b^(-3:ℤ) * a⁻¹ * b * a^(2:ℤ) * b⁻¹ * a^(6:ℤ)) * (b^(-3:ℤ) * a⁻¹ * b * a^(2:ℤ) * b⁻¹ * a^(6:ℤ))⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r3 s6
  have s4 : b^(-2:ℤ) * a⁻¹ * b * a^(3:ℤ) * b⁻¹ * a^(6:ℤ) = 1 := by
    have e : b^(-2:ℤ) * a⁻¹ * b * a^(3:ℤ) * b⁻¹ * a^(6:ℤ) = (b⁻¹) * (b⁻¹ * a⁻¹ * b * a^(2:ℤ) * b * a⁻¹) * (b⁻¹)⁻¹ * ((b⁻¹ * a * b⁻¹ * a * b⁻¹ * a^(6:ℤ)) * (b⁻¹ * a * b⁻¹ * a * b⁻¹ * a^(6:ℤ)) * (b⁻¹ * a * b⁻¹ * a * b⁻¹ * a^(6:ℤ))⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r2 s5
  have s3 : b⁻¹ * a^(2:ℤ) * b⁻¹ * a^(7:ℤ) = 1 := by
    have e : b⁻¹ * a^(2:ℤ) * b⁻¹ * a^(7:ℤ) = (b⁻¹ * a^(2:ℤ) * b⁻¹ * a^(6:ℤ)) * (a * b⁻¹ * a⁻¹ * b⁻¹ * a * b^(2:ℤ)) * (b⁻¹ * a^(2:ℤ) * b⁻¹ * a^(6:ℤ))⁻¹ * ((b⁻¹ * a^(2:ℤ) * b⁻¹ * a^(6:ℤ)) * (b^(-2:ℤ) * a⁻¹ * b * a^(3:ℤ) * b⁻¹ * a^(6:ℤ)) * (b⁻¹ * a^(2:ℤ) * b⁻¹ * a^(6:ℤ))⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r3 s4
  have s2 : b⁻¹ * a⁻¹ * b * a^(9:ℤ) * b⁻¹ * a = 1 := by
    have e : b⁻¹ * a⁻¹ * b * a^(9:ℤ) * b⁻¹ * a = (1) * (b⁻¹ * a⁻¹ * b * a^(2:ℤ) * b * a⁻¹) * (1)⁻¹ * ((a * b⁻¹ * a^(7:ℤ)) * (b⁻¹ * a^(2:ℤ) * b⁻¹ * a^(7:ℤ)) * (a * b⁻¹ * a^(7:ℤ))⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r2 s3
  have s1 : b⁻¹ * a^(8:ℤ) * b⁻¹ * a * b * a = 1 := by
    have e : b⁻¹ * a^(8:ℤ) * b⁻¹ * a * b * a = (b⁻¹ * a^(8:ℤ) * b⁻¹ * a) * (b * a * b⁻¹ * a⁻¹ * b⁻¹ * a * b) * (b⁻¹ * a^(8:ℤ) * b⁻¹ * a)⁻¹ * ((b⁻¹ * a^(8:ℤ) * b⁻¹ * a) * (b⁻¹ * a⁻¹ * b * a^(9:ℤ) * b⁻¹ * a) * (b⁻¹ * a^(8:ℤ) * b⁻¹ * a)⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r1 s2
  have s0 : a^(10:ℤ) = 1 := by
    have e : a^(10:ℤ) = (1) * (a^(2:ℤ) * b * a⁻¹ * b⁻¹ * a⁻¹ * b) * (1)⁻¹ * ((b⁻¹ * a * b * a) * (b⁻¹ * a^(8:ℤ) * b⁻¹ * a * b * a) * (b⁻¹ * a * b * a)⁻¹) := by
      group; try simp [sq, mul_assoc]
    exact glue _ _ _ _ _ e r0 s1
  simpa using s0

/-- The form used in `Rotation.lean`, with three generators. -/
theorem pow_ten {Γ : Type*} [Group Γ] {a b c : Γ} (h1 : c * a = a * b * c) (h2 : b * c = c * a * b)
    (h3 : a * b = b * c * a) : a ^ 10 = 1 := by
  have hc : c = b⁻¹ * a * b * a⁻¹ := by rw [show b⁻¹ * a * b = b⁻¹ * (a * b) by group, h3]; group
  subst hc
  have e1 : b⁻¹ * a * b = a * a * b * a⁻¹ := by
    have := h1; simp only [mul_assoc] at this ⊢
    simpa using this
  have e2 : a * b * a⁻¹ = b⁻¹ * a * b * b := by
    have := h2; simp only [mul_assoc] at this ⊢
    simpa using this
  refine pow_ten_two (a := a) (b := b) ?_ ?_
  · calc a * b * a = b * (b⁻¹ * a * b) * a := by group
      _ = b * a * a * b := by rw [e1]; group
  · calc b * a * b = b * (a * b * a⁻¹) * a := by group
      _ = a * b * b * a := by rw [e2]; group
end PetersenParity
