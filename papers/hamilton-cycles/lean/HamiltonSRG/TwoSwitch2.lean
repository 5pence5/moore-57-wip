import HamiltonSRG.TwoSwitch

/-! # μ = 2, part 11: Lemma 4.1 for a restart next to any empty position -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

namespace Setup
variable {k : ℕ} (m : Setup G k)
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- a restart `z` at `t` next to an empty position `z'` at `u` whose successor is occupied -/
structure Pair2 (t u : ℕ) : Prop where
  ht : t < m.L
  hu : u < m.L
  zt : m.IsZ1 t
  zu : ¬ m.N u ∧ ¬ m.IsS u ∧ m.N (nx m.L u)
  adj : G.Adj (m.c t) (m.c u)

/-- Positions seen from `t`: nothing chosen sits at `0`, `1`, `w` or `w + 1`, and `2 ≤ w ≤ L - 2`. -/
theorem Pair2.facts {t u : ℕ} (P : m.Pair2 t u) :
    2 ≤ m.dist t u ∧ m.dist t u + 2 ≤ m.L ∧ ∀ i, m.ord t i ≠ 0 ∧ m.ord t i ≠ 1 ∧
      m.ord t i ≠ m.dist t u ∧ m.ord t i ≠ m.dist t u + 1 := by
  obtain ⟨ht, hu, ⟨n0, nS, npv, nnx, _⟩, ⟨n0', nS', nnx'⟩, adj⟩ := P
  have L3 := m.three
  have cw := m.c_dist t u
  have w1 : m.c (m.dist t u + 1 + t) = m.c (u + 1) := by
    rw [show m.dist t u + 1 + t = (m.dist t u + t) + 1 by ring]
    rw [m.lng.eq_iff] at cw ⊢
    rw [Nat.add_mod, cw, ← Nat.add_mod]
  have d0 : m.dist t u ≠ 0 := fun e => by
    rw [e, zero_add] at cw; rw [cw] at adj; exact G.loopless.irrefl _ adj
  have d1 : m.dist t u ≠ 1 := fun e => by
    apply n0'
    show (m.A (m.c u)).Nonempty
    rw [← cw, e, add_comm, ← m.c_nx]; exact nnx
  have d2 : m.dist t u ≠ m.L - 1 := fun e => by
    apply n0'
    show (m.A (m.c u)).Nonempty
    rw [← cw, e, show m.L - 1 + t = t + m.L - 1 by omega, ← m.c_pv]; exact npv
  have dl := m.dist_lt t u
  refine ⟨by omega, by omega, fun i => ⟨fun e => nS ⟨i, m.ord_eq_zero.1 e⟩,
    fun e => ?_, fun e => nS' ⟨i, by rw [← cw, ← e, m.c_ord]⟩, fun e => ?_⟩⟩
  · exact m.not_S_of_N nnx i (by rw [m.c_nx]; exact m.ord_eq_one.1 e)
  · have := m.not_S_of_N nnx' i
    rw [m.c_nx, ← w1, ← e, m.c_ord] at this; exact this rfl

/-- The first half of Lemma 4.2: from `z`, the index `q` is not met before `z'`. -/
theorem Pair2.half {t u : ℕ} (P : m.Pair2 t u) {q p : Fin k} (hq : G.Adj (m.s q) (m.c (t + m.L - 1)))
    (hp : G.Adj (m.s p) (m.c (t + 1))) (qp : m.ord t q < m.ord t p) :
    m.dist t u < m.ord t q := by
  obtain ⟨d2, dL, F⟩ := Pair2.facts m P
  obtain ⟨p', hp'0, -⟩ := m.hi_mem P.zu.2.2
  have hp' : G.Adj (m.s p') (m.c (u + 1)) := by rw [m.mem_A, m.c_nx] at hp'0; exact hp'0
  let c' : ℕ → V := fun x => m.c (x + t)
  have h' := m.lng.shift t
  have o' := m.o.shift t
  have cs : ∀ i, c' (m.ord t i) = m.s i := fun i => m.c_ord t i
  have ca : ∀ i, c' (m.ord t i - 1) = m.a i := fun i => m.c_ord_pred (F i).1
  have hH : ∀ i, ∃ x, m.H x ∧ G.Adj (c' (m.ord t i - 1)) x := fun i => by
    obtain ⟨x, hx, e⟩ := m.aH i; exact ⟨x, hx, by rw [ca]; exact e⟩
  have c0 : c' 0 = m.c t := by simp [c']
  have c1 : c' 1 = m.c (t + 1) := by simp [c', add_comm]
  have cm : c' (m.L - 1) = m.c (t + m.L - 1) := by
    simp only [c']; congr 1; have := m.three; omega
  have cw : c' (m.dist t u) = m.c u := m.c_dist t u
  have cw1 : c' (m.dist t u + 1) = m.c (u + 1) := by
    simp only [c']
    have := m.c_dist t u
    rw [m.lng.eq_iff] at this ⊢
    rw [show m.dist t u + 1 + t = (m.dist t u + t) + 1 by ring, Nat.add_mod, this, ← Nat.add_mod]
  have zz : G.Adj (c' 0) (c' (m.dist t u)) := by rw [c0, cw]; exact P.adj
  have a2 : G.Adj (c' (m.ord t p')) (c' (m.dist t u + 1)) := by rw [cs, cw1]; exact hp'
  by_contra hlt
  push Not at hlt
  have hlt : m.ord t q < m.dist t u := lt_of_le_of_ne hlt (F q).2.2.1
  have b1 : G.Adj (c' (m.ord t q)) (c' (m.L - 1)) := by rw [cs, cm]; exact hq
  have a1 : G.Adj (c' (m.ord t p)) (c' 1) := by rw [cs, c1]; exact hp
  have ol := m.ord_lt t
  obtain ⟨x, hx, ex⟩ := hH q
  obtain ⟨x', hx', ex'⟩ := hH p'
  obtain ⟨y, hy, ey⟩ := hH p
  -- (Y) forces `q = p'`
  have qp' : q = p' := by
    by_contra ne
    have ne' : m.ord t q ≠ m.ord t p' := fun e => ne (m.s_inj (by rw [← cs, e, cs]))
    have f1 := F p'; have f2 := F q
    rcases Nat.lt_or_ge (m.ord t p') (m.ord t q) with l | l
    · exact swY2 h' o' (P' := m.ord t p') (R := m.ord t q) (by omega) l hlt dL hx' hx ex' ex b1 a2 zz
    · rcases Nat.lt_or_ge (m.ord t p') (m.dist t u) with l' | l'
      · exact swY3 h' o' (P' := m.ord t p') (R := m.ord t q) (by omega) (by omega) l' dL hx' hx ex'
          ex b1 a2 zz
      · exact swY1 h' o' (P' := m.ord t p') (R := m.ord t q) (by omega) hlt (by omega) (ol p') hx' hx
          ex' ex b1 a2 zz
  subst qp'
  -- then (X)
  have f1 := F q; have f2 := F p
  rcases Nat.lt_or_ge (m.ord t p) (m.dist t u) with l | l
  · exact swX1 h' o' (P' := m.ord t q) (P := m.ord t p) (by omega) qp l dL hx hy ex ey a1 a2 zz
  · exact swX2 h' o' (P' := m.ord t q) (P := m.ord t p) (by omega) hlt (by omega) (ol p) hx hy ex ey
      a1 a2 zz

end Setup

end HamSRG
