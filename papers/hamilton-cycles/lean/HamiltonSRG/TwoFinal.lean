import HamiltonSRG.Main
import HamiltonSRG.TwoMain
import HamiltonSRG.TwoParam
import HamiltonSRG.TwoSixteen

/-! # μ = 2, part 7: the reduction to three graphs, and the graphs on 16 and 56 vertices -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

theorem S_cast (k : ℕ) (f : ℕ → ℤ) (B : Finset ℕ) :
    S k (fun g => ((f g : ℤ) : ℝ)) B = ((S k f B : ℤ) : ℝ) := by
  unfold S; push_cast; rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v k l : ℕ}

namespace Setup
variable (m : Setup G k) (hs : G.IsSRGWith v k l 2)
include m hs

/-- Proposition 7.4: the graph on 56 vertices. -/
theorem case56 (hv : v = 56) (hk : k = 10) (hl : l = 0)
    (hZ : #{t ∈ range m.L | m.IsZ1 t} ≤ 5) : False := by
  classical
  subst hv hk hl
  let HF := univ.filter m.H
  have hHF : ∀ y, y ∈ HF ↔ m.H y := fun y => by simp [HF]
  have T := m.total hs (fun g => ((W10 g : ℤ) : ℝ)) 25 25 5 1 le_rfl (by norm_num) (by norm_num)
    le_rfl (by norm_num) (fun _ => m.tri0 hs rfl)
    (fun B ne lt => by
      have := weight_56 B ne lt
      rw [S_cast]; exact_mod_cast this) HF hHF
  rw [S_cast, S_W10] at T
  have L0 : 0 ≤ ∑ t ∈ range m.L, (m.loss 1 t : ℝ) := by
    rw [← Int.cast_sum]; exact_mod_cast sum_nonneg fun t ht =>
      m.loss_nonneg 1 le_rfl (by norm_num) (fun _ => m.tri0 hs rfl) (mem_range.1 ht)
  have H1 : (1 : ℝ) ≤ #HF := by exact_mod_cast m.HF_pos hs HF hHF
  have Z5 : (#{t ∈ range m.L | m.IsZ1 t} : ℝ) ≤ 5 := by exact_mod_cast hZ
  push_cast at T
  linarith

/-- Proposition 7.3: the graph on 16 vertices. -/
theorem case16 (hv : v = 16) (hk : k = 5) (hl : l = 0)
    (hZ : #{t ∈ range m.L | m.IsZ1 t} = 0) : False := by
  classical
  subst hv hk hl
  let HF := univ.filter m.H
  have hHF : ∀ y, y ∈ HF ↔ m.H y := fun y => by simp [HF]
  have T := m.total hs (fun g => (((g : ℤ) - 3 : ℤ) : ℝ)) 4 4 1 1 le_rfl (by norm_num)
    (by norm_num) le_rfl (by norm_num) (fun _ => m.tri0 hs rfl)
    (fun B ne lt => by
      have := weight_16 B ne lt
      rw [S_cast (f := fun g => (g : ℤ) - 3), one_mul]; exact_mod_cast this) HF hHF
  rw [S_cast (f := fun g => (g : ℤ) - 3), S_W5] at T
  have L0 : 0 ≤ ∑ t ∈ range m.L, (m.loss 1 t : ℝ) := by
    rw [← Int.cast_sum]; exact_mod_cast sum_nonneg fun t ht =>
      m.loss_nonneg 1 le_rfl (by norm_num) (fun _ => m.tri0 hs rfl) (mem_range.1 ht)
  have H1 : (1 : ℝ) ≤ #HF := by exact_mod_cast m.HF_pos hs HF hHF
  have E := m.E_ge
  rw [hZ] at E
  have E' : (5 : ℝ) ≤ #{t ∈ range m.L | ¬ m.N t} := by exact_mod_cast E
  rw [hZ] at T
  push_cast at T
  linarith

/-- The reduction: a missed vertex forces one of the graphs on 16, 56 or 352 vertices, with
the Hoffman bound on `S ∪ {h} ∪ Z₁`. -/
theorem reduce (hv : 2 * k + 2 ≤ v) (hk : 2 < k) :
    (v = 16 ∧ k = 5 ∧ l = 0 ∧ #{t ∈ range m.L | m.IsZ1 t} = 0) ∨
    (v = 56 ∧ k = 10 ∧ l = 0 ∧ #{t ∈ range m.L | m.IsZ1 t} ≤ 5) ∨
    (v = 352 ∧ k = 26 ∧ l = 0 ∧ #{t ∈ range m.L | m.IsZ1 t} ≤ 39) := by
  obtain ⟨r, n, f, hr, hn, ek, el, mult⟩ := eigen hs hv hk
  obtain ⟨X, cX, ind⟩ := m.indep_X
  have hX := hoffman_nat hs le_rfl ek el hr hn X (by omega) ind
  rw [cX] at hX
  have p := param hs (by omega)
  have h5 := m.five hs (by omega)
  have h5' : k ^ 2 + 5 * k + 9 * l * k + 45 ≤ 18 * (k + 1 + #{t ∈ range m.L | m.IsZ1 t}) := by
    have : (k : ℝ) ^ 2 + 5 * k + 9 * l * k + 45 ≤ 18 * (k + 1 + #{t ∈ range m.L | m.IsZ1 t}) := by
      linarith
    exact_mod_cast this
  have h6 : l = 0 → 12 ≤ k → k ^ 2 + 17 * k + 21 ≤ 18 * (k + 1 + #{t ∈ range m.L | m.IsZ1 t}) := by
    intro l0 k12
    have h := m.six hs l0 k12
    have : (k : ℝ) ^ 2 + 17 * k + 21 ≤ 18 * (k + 1 + #{t ∈ range m.L | m.IsZ1 t}) := by linarith
    exact_mod_cast this
  push_cast at p
  rcases two_params hr hn ek el mult p hv hX h5' h6 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
  · have : r ≤ 3 := by nlinarith
    interval_cases r <;> (try omega)
    (left; refine ⟨rfl, rfl, rfl, ?_⟩; nlinarith)
  · have : r ≤ 8 := by nlinarith
    interval_cases r <;> (try omega)
    (right; left; refine ⟨rfl, rfl, rfl, ?_⟩; nlinarith)
  · have : r ≤ 24 := by nlinarith
    interval_cases r <;> (try omega)
    (right; right; refine ⟨rfl, rfl, rfl, ?_⟩; nlinarith)

end Setup

/-- Every case except `(352, 26, 0, 2)`: a strongly regular graph with `μ = 2` has a Hamilton
cycle, provided a set-up on 352 vertices with at most 39 restarts is impossible. -/
theorem isHamiltonian_two_of (hs : G.IsSRGWith v k l 2) (hv : 3 ≤ v)
    (h352 : v = 352 → k = 26 → l = 0 → ∀ m : Setup G k, #{t ∈ range m.L | m.IsZ1 t} ≤ 39 → False) :
    G.IsHamiltonian := by
  obtain ⟨c, L, h⟩ := exists_cycle hs le_rfl hv
  refine h.isHamiltonian fun x => ?_
  by_contra hx
  push Not at hx
  obtain ⟨b, ⟨m0⟩⟩ := h.exists_miss hx
  obtain ⟨sv, sk⟩ := sizes m0 hs le_rfl
  obtain ⟨m, -⟩ := h.exists_setup hx hs le_rfl
  rcases m.reduce hs sv sk with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · exact m.case16 hs e1 e2 e3 e4
  · exact m.case56 hs e1 e2 e3 e4
  · exact h352 e1 e2 e3 m e4

end HamSRG
