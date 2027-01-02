import HamiltonSRG.TwoGen
import HamiltonSRG.TwoRange

/-! # μ = 2, part 6: the general inequality (Proposition 5.2 and Lemma 7.1) -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {v k l : ℕ}

namespace Setup
variable (m : Setup G k) (hs : G.IsSRGWith v k l 2)
include m hs

theorem tri0 (l0 : l = 0) (i : Fin k) (y z : V) (e : G.Adj y z) (a : G.Adj (m.s i) y) :
    ¬ G.Adj (m.s i) z := by
  intro b
  have := hs.of_adj y z e
  rw [l0] at this
  have : m.s i ∈ G.commonNeighbors y z := ⟨a.symm, b.symm⟩
  simp_all

theorem HF_pos (HF : Finset V) (hHF : ∀ y, y ∈ HF ↔ m.H y) : 1 ≤ #HF :=
  card_pos.2 ⟨m.h, (hHF _).2 m.hH⟩

theorem two_v : 2 * (v : ℝ) = k ^ 2 + (1 - l) * k + 2 := by
  have v0 : 0 < v := by rw [← hs.card]; exact Fintype.card_pos_iff.2 ⟨m.h⟩
  have p := param hs v0
  push_cast at p; linarith

/-- The inequality at the start of Section 7, times 18: `k² + 5k + 9λk + 46 ≤ 18 (k + 1 + z₁)`. -/
theorem five (k2 : 2 ≤ k) :
    (k : ℝ) ^ 2 + 5 * k + 9 * l * k + 46 ≤ 18 * (k + 1 + #{t ∈ range m.L | m.IsZ1 t}) := by
  classical
  let HF := univ.filter m.H
  have hHF : ∀ y, y ∈ HF ↔ m.H y := fun y => by simp [HF]
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have T := m.total hs (fun g => 2 * min ((g : ℝ) / k) (1 / 3) - 2 / 3 - 1 / 9) (8 / 9) 1 (2 / k) 0
    (by omega) k2 (by positivity) (by norm_num) (by norm_num) (by intro h; omega)
    (fun B ne lt => by
      have := weight_third k2 B ne lt
      have e : 2 / (k : ℝ) * (sp B ne) = 2 * (sp B ne) / k := by ring
      push_cast; linarith) HF hHF
  have L0 : 0 ≤ ∑ t ∈ range m.L, (m.loss 0 t : ℝ) := by
    rw [← Int.cast_sum]; exact_mod_cast sum_nonneg fun t ht =>
      m.loss_nonneg 0 (by omega) k2 (by intro h; omega) (mem_range.1 ht)
  have S0 := S_third_range k2 (k := k)
  have E := m.E_ge
  have H1 := m.HF_pos hs HF hHF
  have tv := m.two_v hs
  set Z : ℝ := (#{t ∈ range m.L | m.IsZ1 t} : ℝ)
  set E' : ℝ := (#{t ∈ range m.L | ¬ m.N t} : ℝ)
  have E'' : (k : ℝ) + Z ≤ E' := by simp only [Z, E']; exact_mod_cast E
  have H1' : (1 : ℝ) ≤ #HF := by exact_mod_cast H1
  have key : 2 / (k : ℝ) * (((k : ℝ) - 1 + (0 : ℕ)) * (E' + k + Z)) ≤ 2 * (E' + k + Z) - 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ k0]
    have : (2 * (E' + k + Z) - 4) * k - 2 * (((k : ℝ) - 1 + ((0 : ℕ) : ℝ)) * (E' + k + Z)) =
        2 * (E' + k + Z) - 4 * k := by push_cast; ring
    have Z0 : 0 ≤ Z := by positivity
    linarith
  have w0 : 0 ≤ 2 / (k : ℝ) * ∑ t ∈ range m.L, (m.loss 0 t : ℝ) := by positivity
  push_cast at T key
  have tv' : 2 * (v : ℝ) = k ^ 2 + k - l * k + 2 := by rw [tv]; ring
  linarith

/-- Lemma 7.1, times 18: with `λ = 0` and `k ≥ 12`, `k² + 17k + 22 ≤ 18 (k + 1 + z₁)`. -/
theorem six (l0 : l = 0) (k12 : 12 ≤ k) :
    (k : ℝ) ^ 2 + 17 * k + 22 ≤ 18 * (k + 1 + #{t ∈ range m.L | m.IsZ1 t}) := by
  classical
  have k2 : 2 ≤ k := by omega
  let HF := univ.filter m.H
  have hHF : ∀ y, y ∈ HF ↔ m.H y := fun y => by simp [HF]
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have k12' : (12 : ℝ) ≤ k := by exact_mod_cast k12
  have T := m.total hs (fun g => 2 * min ((g : ℝ) / k) (1 / 3) - 2 / 3 - 1 / 9 - 2 / k / 3)
    (8 / 9 + 2 * (2 / k) / 3) 1 (2 / k) 1 le_rfl k2 (by positivity)
    (by have : 2 / (k : ℝ) ≤ 1 / 6 := by rw [div_le_iff₀ k0]; linarith
        linarith)
    (by norm_num) (fun _ => m.tri0 hs l0)
    (fun B ne lt => by
      have := weight_third' k2 B ne lt
      push_cast; linarith) HF hHF
  have L0 : 0 ≤ ∑ t ∈ range m.L, (m.loss 1 t : ℝ) := by
    rw [← Int.cast_sum]; exact_mod_cast sum_nonneg fun t ht =>
      m.loss_nonneg 1 le_rfl k2 (fun _ => m.tri0 hs l0) (mem_range.1 ht)
  have S0 := S_third_range k2 (k := k)
  have Ssub := S_sub_const (k := k) (fun g => 2 * min ((g : ℝ) / k) (1 / 3) - 2 / 3 - 1 / 9)
    (2 / k / 3) (range k)
  rw [card_range] at Ssub
  rw [Ssub] at T
  have H1 := m.HF_pos hs HF hHF
  have tv := m.two_v hs
  rw [l0] at tv
  set Z : ℝ := (#{t ∈ range m.L | m.IsZ1 t} : ℝ)
  set E' : ℝ := (#{t ∈ range m.L | ¬ m.N t} : ℝ)
  have H1' : (1 : ℝ) ≤ #HF := by exact_mod_cast H1
  have e1 : 2 / (k : ℝ) * (((k : ℝ) - 1 + (1 : ℕ)) * (E' + k + Z)) = 2 * (E' + k + Z) := by
    field_simp; push_cast; ring
  have e2 : 2 / (k : ℝ) / 3 * ((k : ℝ) * (k - 1)) = 2 * (k - 1) / 3 := by field_simp
  have e3 : 2 * (8 / 9 + 2 * (2 / (k : ℝ)) / 3) * (k : ℝ) ^ 2 = 16 * k ^ 2 / 9 + 8 * k / 3 := by
    field_simp; ring
  have w0 : 0 ≤ 2 / (k : ℝ) * ∑ t ∈ range m.L, (m.loss 1 t : ℝ) := by positivity
  rw [e1, e3] at T
  push_cast at T
  rw [e2] at T
  have tv' : 2 * (v : ℝ) = k ^ 2 + k + 2 := by rw [tv]; push_cast; ring
  linarith

end Setup
end HamSRG
