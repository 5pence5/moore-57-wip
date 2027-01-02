import QuantumDesigns.Words
import QuantumDesigns.Main

/-! Steiner systems with blocks of any size `k ≥ 3`, and their block graphs. -/

open Finset

variable {A : Type*} [CStarAlgebra A]

open Classical in
/-- A linear space with `k` points on every line and `r` lines on every point. -/
theorem LinSpace.regular {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop} {k r : ℕ}
    (S : LinSpace I) (hk : ∀ B, #{p | I p B} = k) (hr : ∀ p, #{B | I p B} = r) :
    Regular I k r (k - 1) where
  lin := S.lin
  size := hk
  deg := hr
  cross := by
    intro B c p q hBc hB hc hq hqp
    have hqc : ¬ I q c := fun h => hBc (S.lin p q B c hqp.symm hB hq hc h)
    rw [cross_eq S.lin hBc hB hc hq hqp]
    have : ({s | I s c ∧ s ≠ p ∧ Coll I s q} : Finset P) = ({s | I s c} : Finset P).erase p := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, S.join s q (by rintro rfl; exact hqc h.2)⟩⟩
    rw [this, Finset.card_erase_of_mem (by simpa using hc), hk]

open Classical in
/-- **Block graphs of Steiner systems** `S(2, k, v)` with `r > 2 (k - 1)^2 + 1` blocks on each
point: quantum isomorphic graphs come from isomorphic systems. -/
theorem space_graphs {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
    {I : P → L → Prop} {I' : P' → L' → Prop} {k r : ℕ} (S : LinSpace I) (S' : LinSpace I')
    (hk : ∀ B, #{p | I p B} = k) (hk' : ∀ B, #{p | I' p B} = k)
    (hr : ∀ p, #{B | I p B} = r) (hr' : ∀ p, #{B | I' p B} = r)
    (h : 2 * ((k - 1) * (k - 1)) < r - 1) (h3 : 3 ≤ r)
    [Nontrivial A] (Q : QGraph I I' A) : QSys.SysIso I I' := by
  obtain ⟨Q'⟩ := Q.exists_qsys (S.regular hk hr) (S'.regular hk' hr') h h3
  exact (space_rigid S S' Q').2 inferInstance
