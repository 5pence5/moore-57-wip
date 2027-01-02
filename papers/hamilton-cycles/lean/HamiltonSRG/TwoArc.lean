import HamiltonSRG.TwoPairs
import HamiltonSRG.TwoSwitch2
import HamiltonSRG.TwoHoff

/-! # μ = 2, part 13: arcs on 352 vertices -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem pv_nx {L t : ℕ} (ht : t < L) : pv L (nx L t) = t := by
  unfold nx pv
  by_cases h : t + 1 < L
  · rw [Nat.mod_eq_of_lt h, show t + 1 + L - 1 = t + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ht]
  · rw [show t + 1 = L by omega, Nat.mod_self, show 0 + L - 1 = t by omega, Nat.mod_eq_of_lt ht]

theorem pv_inj {L t u : ℕ} (ht : t < L) (hu : u < L) (e : pv L t = pv L u) : t = u := by
  rw [← nx_pv _ ht, ← nx_pv _ hu, e]

namespace Setup
variable {k : ℕ} (m : Setup G k)

theorem nS_of_N {t : ℕ} (h : m.N t) : ¬ m.IsS t := fun ⟨i, e⟩ => m.not_S_of_N h i e

theorem rk_pv {t : ℕ} (ht : t < m.L) (h : ¬ m.IsS (pv m.L t)) : m.rk (pv m.L t) = m.rk t := by
  have := m.rk_succ (t := pv m.L t) (fun j e => h ⟨j, e⟩)
  rw [← this, ← rk_mod, show (pv m.L t + 1) % m.L = nx m.L (pv m.L t) from rfl, nx_pv _ ht]

theorem rk_nx {t : ℕ} (h : ¬ m.IsS t) : m.rk (nx m.L t) = m.rk t := by
  rw [show nx m.L t = (t + 1) % m.L from rfl, rk_mod, rk_succ]
  intro j e; exact h ⟨j, e⟩

end Setup

namespace Setup
variable (m : Setup G 26)

/-- the index met first going forward from `t` -/
def arc (t : ℕ) : Fin 26 := ⟨m.r0 t % 26, Nat.mod_lt _ (by norm_num)⟩

theorem rk_arc (t : ℕ) : m.rk t (m.arc t) = 0 := by
  have := m.r0_le t
  unfold rk arc; simp only
  rcases Nat.lt_or_ge (m.r0 t) 26 with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.add_sub_cancel_left, Nat.mod_self]
  · rw [show m.r0 t = 26 by omega]

theorem rk_zero {t : ℕ} {i : Fin 26} : m.rk t i = 0 ↔ i = m.arc t :=
  ⟨fun h => m.rk_inj t (by rw [h, m.rk_arc]), fun h => h ▸ m.rk_arc t⟩

theorem rk_run (t d : ℕ) (h : ∀ j < d, ¬ m.IsS (t + j)) : m.rk (t + d) = m.rk t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, m.rk_succ (fun j e => h d (by omega) ⟨j, e⟩), ih (fun j hj => h j (by omega))]

/-- Going forward from `t` to `u` without meeting an index keeps the arc. -/
theorem arc_eq_of_dist {t u : ℕ} (hu : u < m.L) (hd : m.dist t u < m.ord t (m.arc t)) :
    m.arc u = m.arc t := by
  have nS : ∀ j ≤ m.dist t u, ¬ m.IsS (t + j) := by
    rintro j hj ⟨i, e⟩
    have e2 : m.c (m.ord t i + t) = m.c (j + t) := by rw [m.c_ord, add_comm j, e]
    rw [m.lng.eq_iff] at e2
    have h1 := m.ord_lt t i; have h2 := m.dist_lt t u
    have : m.ord t i = j := by
      have := Nat.ModEq.add_right_cancel' t e2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at this
    have : ¬ m.ord t i < m.ord t (m.arc t) := by rw [m.ord_lt_iff, m.rk_arc]; omega
    omega
  have r := m.rk_run t (m.dist t u) (fun j hj => nS j hj.le)
  have e : (t + m.dist t u) % m.L = u := by
    have := m.c_dist t u; rw [m.lng.eq_iff, Nat.mod_eq_of_lt hu, add_comm] at this; exact this
  have : m.rk u = m.rk t := by rw [← e, rk_mod, r]
  exact ((m.rk_zero).1 (by rw [this, m.rk_arc])).symm

/-- rank `0` at the start of a run: the vertex before it is adjacent to the first index met -/
theorem adj_arc {t : ℕ} (ht : t < m.L) (hN : m.N (pv m.L t)) (h0 : m.lo (pv m.L t) = 0) :
    G.Adj (m.s (m.arc t)) (m.c (pv m.L t)) := by
  obtain ⟨q, hq, e⟩ := m.lo_mem hN
  rw [m.rk_pv ht (m.nS_of_N hN)] at e
  have : m.rk t q = 0 := by omega
  rw [m.rk_zero] at this
  subst this; exact m.mem_A.1 hq

/-- A restart with rank `0` before it, next to an empty position whose successor is occupied:
both are in the same arc. -/
theorem arc_pair {t u : ℕ} (ht : t < m.L) (hu : u < m.L) (z : m.IsZ1 t) (h0 : m.lo (pv m.L t) = 0)
    (zu : ¬ m.N u ∧ ¬ m.IsS u ∧ m.N (nx m.L u)) (adj : G.Adj (m.c t) (m.c u)) :
    m.arc u = m.arc t := by
  have P : m.Pair2 t u := ⟨ht, hu, z, zu, adj⟩
  have hq : G.Adj (m.s (m.arc t)) (m.c (t + m.L - 1)) := by
    rw [← m.c_pv]; exact m.adj_arc ht z.2.2.1 h0
  obtain ⟨p, hp0, e⟩ := m.hi_mem z.2.2.2.1
  rw [m.rk_nx z.2.1] at e
  have hp : G.Adj (m.s p) (m.c (t + 1)) := by rw [m.mem_A, m.c_nx] at hp0; exact hp0
  have qp : m.ord t (m.arc t) < m.ord t p := by
    rw [m.ord_lt_iff, m.rk_arc]; have := z.2.2.2.2; omega
  exact m.arc_eq_of_dist hu (Pair2.half m P hq hp qp)

end Setup
end HamSRG
