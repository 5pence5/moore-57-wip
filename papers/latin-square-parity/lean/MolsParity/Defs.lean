import Mathlib

/-!
# Orthogonal arrays and their parities

Definitions follow N. Francetić, S. Herke, I. M. Wanless,
*Parity of sets of mutually orthogonal Latin squares* (arXiv:1703.04764).
Columns are indexed by `Fin k`, symbols by `Fin n`, rows by `Fin n × Fin n`.
-/

open Equiv Equiv.Perm

namespace MolsParity

/-- Parity of a permutation as an element of `ZMod 2`: `0` if even and `1` if odd. -/
def par {α : Type*} [DecidableEq α] [Fintype α] (σ : Perm α) : ZMod 2 :=
  if sign σ = 1 then 0 else 1

/-- The defining property of an orthogonal array, for any row type `R` and symbol type `S`:
in any two distinct columns every ordered pair of symbols occurs in exactly one row. -/
def IsOA {R S : Type*} {k : ℕ} (A : R → Fin k → S) : Prop :=
  ∀ i j, i ≠ j → Function.Bijective fun r => (A r i, A r j)

/-- An orthogonal array `OA(k, n)`, with rows indexed by the pairs of symbols. -/
structure OA (k n : ℕ) where
  /-- the entry in a given row and column -/
  entry : Fin n × Fin n → Fin k → Fin n
  isOA : IsOA entry

namespace OA
variable {k n : ℕ} (A : OA k n)

/-- The permutation `σ_{ij}` sending a row to its entries in columns `i` and `j`. -/
noncomputable def sigma {i j : Fin k} (h : i ≠ j) : Perm (Fin n × Fin n) :=
  Equiv.ofBijective (fun r => (A.entry r i, A.entry r j)) (A.isOA i j h)

theorem rho_bijective {c i j : Fin k} (hci : c ≠ i) (hcj : c ≠ j) (s : Fin n) :
    Function.Bijective fun y => A.entry ((A.sigma hci).symm (s, y)) j := by
  rw [← Finite.injective_iff_bijective]
  intro y y' h
  have key : ∀ z, A.entry ((A.sigma hci).symm (s, z)) c = s := fun z =>
    congrArg Prod.fst ((A.sigma hci).apply_symm_apply (s, z))
  have : (A.sigma hci).symm (s, y) = (A.sigma hci).symm (s, y') :=
    (A.isOA c j hcj).1 (Prod.ext ((key y).trans (key y').symm) h)
  simpa using this

/-- The permutation `ρ_s(c, i, j)` of the symbols: it sends the entry in column `i` to the entry
in column `j`, over the rows whose entry in column `c` is `s` (see `rho_entry`). -/
noncomputable def rho {c i j : Fin k} (hci : c ≠ i) (hcj : c ≠ j) (s : Fin n) : Perm (Fin n) :=
  Equiv.ofBijective _ (A.rho_bijective hci hcj s)

/-- `ρ_s(c, i, j)` does what Definition 2.1 of Francetić–Herke–Wanless says. -/
theorem rho_entry {c i j : Fin k} (hci : c ≠ i) (hcj : c ≠ j) (r : Fin n × Fin n) :
    A.rho hci hcj (A.entry r c) (A.entry r i) = A.entry r j := by
  have : (A.sigma hci).symm (A.entry r c, A.entry r i) = r :=
    (A.sigma hci).symm_apply_apply r
  simp [rho, this]

/-- The `τ`-parity `τ^c_{ij}` (Definition 2.1 of Francetić–Herke–Wanless). -/
noncomputable def tau {c i j : Fin k} (hci : c ≠ i) (hcj : c ≠ j) : ZMod 2 :=
  ∑ s, par (A.rho hci hcj s)

end OA

/-- The pairs `i < j` of columns. -/
abbrev Pairs (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

/-- The parity vector of an orthogonal array. -/
noncomputable def OA.parityVector {k n : ℕ} (A : OA k n) (p : Pairs k) : ZMod 2 :=
  par (A.sigma p.2.ne)

/-- A plausible `τ`-parity for `(k, n)`: a vector satisfying the identities (2.1), (2.2), (2.9)
of Francetić–Herke–Wanless. `τ c i j` stands for `τ^c_{ij}`; only its values at distinct
`c, i, j` matter. -/
structure Plausible (k n : ℕ) (τ : Fin k → Fin k → Fin k → ZMod 2) : Prop where
  symm : ∀ c i j, c ≠ i → c ≠ j → i ≠ j → τ c i j = τ c j i
  trans : ∀ c i j l, c ≠ i → c ≠ j → c ≠ l → i ≠ j → i ≠ l → j ≠ l →
    τ c i j = τ c i l + τ c l j
  cyclic : ∀ c i j, c ≠ i → c ≠ j → i ≠ j →
    τ c i j + τ i c j + τ j c i = (n.choose 2 : ZMod 2)

/-- A `τ`-parity is actual for `(k, n)` if some `OA(k, n)` has it. -/
def Actual (k n : ℕ) (τ : Fin k → Fin k → Fin k → ZMod 2) : Prop :=
  ∃ A : OA k n, ∀ c i j (hci : c ≠ i) (hcj : c ≠ j), i ≠ j → A.tau hci hcj = τ c i j

section par
variable {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]

theorem par_mul (σ τ : Perm α) : par (σ * τ) = par σ + par τ := by
  unfold par
  rw [Perm.sign_mul]
  rcases Int.units_eq_one_or (sign σ) with h | h <;>
    rcases Int.units_eq_one_or (sign τ) with h' | h' <;> rw [h, h'] <;> decide

theorem par_trans (σ τ : Perm α) : par (σ.trans τ) = par σ + par τ := by
  rw [add_comm]; exact par_mul τ σ

@[simp] theorem par_one : par (1 : Perm α) = 0 := by simp [par]

theorem par_symm (σ : Perm α) : par σ.symm = par σ := by simp [par]

theorem par_permCongr (e : α ≃ β) (σ : Perm α) : par (e.permCongr σ) = par σ := by
  simp [par]

theorem par_prodCongrRight (σ : α → Perm β) : par (prodCongrRight σ) = ∑ a, par (σ a) := by
  have h : ∀ s : Finset α, (if ∏ a ∈ s, sign (σ a) = 1 then (0 : ZMod 2) else 1)
      = ∑ a ∈ s, par (σ a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
      unfold par
      rcases Int.units_eq_one_or (sign (σ a)) with h | h <;>
        rcases Int.units_eq_one_or (∏ a ∈ s, sign (σ a)) with h' | h' <;> rw [h, h'] <;> decide
  rw [← h, par, sign_prodCongrRight]

theorem par_sumCongr (σ : Perm α) (τ : Perm β) : par (Equiv.sumCongr σ τ) = par σ + par τ := by
  unfold par
  rw [sign_sumCongr]
  rcases Int.units_eq_one_or (sign σ) with h | h <;>
    rcases Int.units_eq_one_or (sign τ) with h' | h' <;> rw [h, h'] <;> decide

end par

end MolsParity
