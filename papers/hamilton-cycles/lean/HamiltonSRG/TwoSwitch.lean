import HamiltonSRG.TwoCount

/-! # μ = 2, part 3: the two switches (Lemma 4.1)

The zero `z` is at position `0` and `z'` at position `w`, with `z ∼ z'`. An index is a position
`X` with `c (X - 1)` a neighbour of `H`, and `s = c X`. Each lemma writes down a closed walk through
the whole cycle and part of `H`, which is impossible for a longest cycle. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {c : ℕ → V} {L : ℕ} {H : V → Prop}

theorem seg4 (c : ℕ → V) {x y z u a b d e n : ℕ} (hy : y = x + a) (hz : z = y + b) (hu : u = z + d)
    (hn : n = a + b + d + e) : seg c x n = seg c x a ++ seg c y b ++ seg c z d ++ seg c u e := by
  subst hy hz hu hn
  rw [seg_add, seg_add, seg_add]
  simp only [Nat.add_assoc]

theorem perm_of_multiset {l l' : List V} (e : (l : Multiset V) = l') : l.Perm l' :=
  Multiset.coe_eq_coe.1 e

section
variable (h : Long G c L) (o : Off G c H)
include h

theorem segP (x m y : ℕ) (hm : 1 ≤ m) (hy : y + 1 = x + m) : Pth G (seg c x m) (c x) (c y) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain rfl : y = x + n := by omega
  exact h.seg_pth x n

theorem cL : c L = c 0 := by simpa using h.per 0

include o

/-- (X), order `z, p', p, z'` -/
theorem swX1 {P' P w : ℕ} {x x' : V} (h2 : 2 ≤ P') (h12 : P' < P) (h23 : P < w) (h3 : w + 2 ≤ L)
    (hx' : H x') (hx : H x) (e1 : G.Adj (c (P' - 1)) x') (e2 : G.Adj (c (P - 1)) x)
    (a1 : G.Adj (c P) (c 1)) (a2 : G.Adj (c P') (c (w + 1))) (zz : G.Adj (c 0) (c w)) : False := by
  obtain ⟨Q, hQ, nQ, iQ⟩ := o.link x' x hx' hx
  have s1 := segP h 1 (P' - 1) (P' - 1) (by omega) (by omega)
  have s2 := (segP h P' (P - P') (P - 1) (by omega) (by omega)).reverse
  have s3 := segP h (w + 1) (L - w) L (by omega) (by omega)
  rw [cL h] at s3
  have s4 := (segP h P (w - P + 1) w (by omega) (by omega)).reverse
  refine no_longer h o ((((s1.append e1 hQ).append e2.symm s2).append a2 s3).append zz s4) a1
    hQ nQ iQ [] (by simp) (by simp) (x := 1) ?_
  rw [seg4 c (n := L) (x := 1) (a := P' - 1) (b := P - P') (d := w - P + 1) (e := L - w) (y := P') (z := P)
    (u := w + 1) (by omega) (by omega) (by omega) (by omega)]
  apply perm_of_multiset
  simp only [← Multiset.coe_add, Multiset.coe_reverse, List.append_nil]
  abel

/-- (X), order `z, p', z', p` -/
theorem swX2 {P' P w : ℕ} {x x' : V} (h2 : 2 ≤ P') (h12 : P' < w) (h23 : w + 2 ≤ P) (h3 : P < L)
    (hx' : H x') (hx : H x) (e1 : G.Adj (c (P' - 1)) x') (e2 : G.Adj (c (P - 1)) x)
    (a1 : G.Adj (c P) (c 1)) (a2 : G.Adj (c P') (c (w + 1))) (zz : G.Adj (c 0) (c w)) : False := by
  obtain ⟨Q, hQ, nQ, iQ⟩ := o.link x' x hx' hx
  have s1 := segP h 1 (P' - 1) (P' - 1) (by omega) (by omega)
  have s2 := (segP h (w + 1) (P - w - 1) (P - 1) (by omega) (by omega)).reverse
  have s3 := segP h P' (w - P' + 1) w (by omega) (by omega)
  have s4 := (segP h P (L - P + 1) L (by omega) (by omega)).reverse
  rw [cL h] at s4
  refine no_longer h o ((((s1.append e1 hQ).append e2.symm s2).append a2.symm s3).append zz.symm s4)
    a1 hQ nQ iQ [] (by simp) (by simp) (x := 1) ?_
  rw [seg4 c (n := L) (x := 1) (a := P' - 1) (b := w - P' + 1) (d := P - w - 1) (e := L - P + 1) (y := P')
    (z := w + 1) (u := P) (by omega) (by omega) (by omega) (by omega)]
  apply perm_of_multiset
  simp only [← Multiset.coe_add, Multiset.coe_reverse, List.append_nil]
  abel

/-- (Y), order `z, q, z', p'` -/
theorem swY1 {P' R w : ℕ} {x x' : V} (h1 : 1 ≤ R) (h12 : R < w) (h23 : w + 2 ≤ P') (h3 : P' < L)
    (hx' : H x') (hx : H x) (e1 : G.Adj (c (P' - 1)) x') (e2 : G.Adj (c (R - 1)) x)
    (b1 : G.Adj (c R) (c (L - 1))) (a2 : G.Adj (c P') (c (w + 1))) (zz : G.Adj (c 0) (c w)) :
    False := by
  obtain ⟨Q, hQ, nQ, iQ⟩ := o.link x' x hx' hx
  have s1 := segP h (w + 1) (P' - w - 1) (P' - 1) (by omega) (by omega)
  have s2 := (segP h 0 R (R - 1) (by omega) (by omega)).reverse
  have s3 := (segP h R (w - R + 1) w (by omega) (by omega)).reverse
  have s4 := (segP h P' (L - P') (L - 1) (by omega) (by omega)).reverse
  refine no_longer h o ((((s1.append e1 hQ).append e2.symm s2).append zz s3).append b1 s4) a2
    hQ nQ iQ [] (by simp) (by simp) (x := 0) ?_
  rw [seg4 c (n := L) (x := 0) (a := R) (b := w - R + 1) (d := P' - w - 1) (e := L - P') (y := R)
    (z := w + 1) (u := P') (by omega) (by omega) (by omega) (by omega)]
  apply perm_of_multiset
  simp only [← Multiset.coe_add, Multiset.coe_reverse, List.append_nil]
  abel

/-- (Y), order `z, p', q, z'` -/
theorem swY2 {P' R w : ℕ} {x x' : V} (h1 : 1 ≤ P') (h12 : P' < R) (h23 : R < w) (h3 : w + 2 ≤ L)
    (hx' : H x') (hx : H x) (e1 : G.Adj (c (P' - 1)) x') (e2 : G.Adj (c (R - 1)) x)
    (b1 : G.Adj (c R) (c (L - 1))) (a2 : G.Adj (c P') (c (w + 1))) (zz : G.Adj (c 0) (c w)) :
    False := by
  obtain ⟨Q, hQ, nQ, iQ⟩ := o.link x' x hx' hx
  have s1 := segP h (w + 1) (L - w - 1) (L - 1) (by omega) (by omega)
  have s2 := segP h R (w - R + 1) w (by omega) (by omega)
  have s3 := segP h 0 P' (P' - 1) (by omega) (by omega)
  have s4 := (segP h P' (R - P') (R - 1) (by omega) (by omega)).reverse
  refine no_longer h o ((((s1.append b1.symm s2).append zz.symm s3).append e1 hQ).append e2.symm s4)
    a2 hQ nQ iQ [] (by simp) (by simp) (x := 0) ?_
  rw [seg4 c (n := L) (x := 0) (a := P') (b := R - P') (d := w - R + 1) (e := L - w - 1) (y := P')
    (z := R) (u := w + 1) (by omega) (by omega) (by omega) (by omega)]
  apply perm_of_multiset
  simp only [← Multiset.coe_add, Multiset.coe_reverse, List.append_nil]
  abel

/-- (Y), order `z, q, p', z'` -/
theorem swY3 {P' R w : ℕ} {x x' : V} (h1 : 1 ≤ R) (h12 : R < P') (h23 : P' < w) (h3 : w + 2 ≤ L)
    (hx' : H x') (hx : H x) (e1 : G.Adj (c (P' - 1)) x') (e2 : G.Adj (c (R - 1)) x)
    (b1 : G.Adj (c R) (c (L - 1))) (a2 : G.Adj (c P') (c (w + 1))) (zz : G.Adj (c 0) (c w)) :
    False := by
  obtain ⟨Q, hQ, nQ, iQ⟩ := o.link x' x hx' hx
  have s1 := segP h (w + 1) (L - w - 1) (L - 1) (by omega) (by omega)
  have s2 := segP h R (P' - R) (P' - 1) (by omega) (by omega)
  have s3 := (segP h 0 R (R - 1) (by omega) (by omega)).reverse
  have s4 := (segP h P' (w - P' + 1) w (by omega) (by omega)).reverse
  refine no_longer h o ((((s1.append b1.symm s2).append e1 hQ).append e2.symm s3).append zz s4)
    a2 hQ nQ iQ [] (by simp) (by simp) (x := 0) ?_
  rw [seg4 c (n := L) (x := 0) (a := R) (b := P' - R) (d := w - P' + 1) (e := L - w - 1) (y := R)
    (z := P') (u := w + 1) (by omega) (by omega) (by omega) (by omega)]
  apply perm_of_multiset
  simp only [← Multiset.coe_add, Multiset.coe_reverse, List.append_nil]
  abel

end

/-! ### Lemma 4.2: single zeros with positive jumps are not adjacent -/

theorem mod2 {x L : ℕ} (h : x < 2 * L) : x % L = if x < L then x else x - L := by
  split_ifs with q
  · exact Nat.mod_eq_of_lt q
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

namespace Setup
variable {k : ℕ} (m : Setup G k)

/-- forward distance from position `t` to position `u` -/
def dist (t u : ℕ) : ℕ := (u % m.L + m.L - t % m.L) % m.L

theorem dist_spec (t u : ℕ) : (t % m.L ≤ u % m.L ∧ m.dist t u = u % m.L - t % m.L) ∨
    (u % m.L < t % m.L ∧ m.dist t u = u % m.L + m.L - t % m.L) := by
  have := omod (Nat.mod_lt u m.Lpos) (Nat.mod_lt t m.Lpos)
  unfold dist; rw [this]; split_ifs with q
  · exact Or.inl ⟨q, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

theorem dist_lt (t u : ℕ) : m.dist t u < m.L := Nat.mod_lt _ m.Lpos

theorem c_dist (t u : ℕ) : m.c (m.dist t u + t) = m.c u := by
  rw [m.lng.eq_iff, Nat.add_mod, Nat.mod_eq_of_lt (m.dist_lt t u)]
  have := Nat.mod_lt t m.Lpos; have := Nat.mod_lt u m.Lpos
  rcases m.dist_spec t u with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
  · rw [show u % m.L - t % m.L + t % m.L = u % m.L by omega, Nat.mod_mod]
  · rw [show u % m.L + m.L - t % m.L + t % m.L = u % m.L + m.L by omega, Nat.add_mod_right,
      Nat.mod_mod]

theorem ord_dist (t : ℕ) (i : Fin k) : m.ord t i = m.dist t (m.pos i) := by
  unfold ord dist; rw [Nat.mod_eq_of_lt (m.lt i)]

/-- distances add up round the circle -/
theorem ord_shift (t u : ℕ) (i : Fin k) :
    m.ord t i = (m.ord u i + m.dist t u) % m.L := by
  have := Nat.mod_lt t m.Lpos; have := Nat.mod_lt u m.Lpos; have := m.lt i
  have hs := m.dist_spec t u
  rw [m.ord_dist, m.ord_dist, mod2 (by have := m.dist_lt u (m.pos i); have := m.dist_lt t u; omega)]
  have h1 := m.dist_spec t (m.pos i); have h2 := m.dist_spec u (m.pos i)
  rw [Nat.mod_eq_of_lt (m.lt i)] at h1 h2
  rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
    rcases hs with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;> rw [b1, b2, b3] <;> split_ifs <;> omega

theorem c_ord_pred {t : ℕ} {i : Fin k} (h0 : m.ord t i ≠ 0) : m.c (m.ord t i - 1 + t) = m.a i := by
  have e := m.c_ord t i
  rw [s, m.lng.eq_iff, show m.ord t i + t = (m.ord t i - 1 + t) + 1 by omega] at e
  rw [a, m.lng.eq_iff]
  have L3 := m.three
  have hh : (m.ord t i - 1 + t) % m.L = ((m.ord t i - 1 + t) + 1 + (m.L - 1)) % m.L := by
    rw [show (m.ord t i - 1 + t) + 1 + (m.L - 1) = (m.ord t i - 1 + t) + m.L by omega,
      Nat.add_mod_right]
  rw [hh, Nat.add_mod, e, ← Nat.add_mod]
  congr 1; have := m.lt i; omega

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem c_pv (t : ℕ) : m.c (pv m.L t) = m.c (t + m.L - 1) := m.lng.mod _

/-- what a single zero with positive jump gives: `s q ∼ z⁻`, `s p ∼ z⁺`, and `q` comes first -/
theorem z1_data {t : ℕ} (ht : t < m.L) (z : m.IsZ1 t) : ∃ q p, G.Adj (m.s q) (m.c (t + m.L - 1)) ∧
    G.Adj (m.s p) (m.c (t + 1)) ∧ m.ord t q < m.ord t p := by
  obtain ⟨n0, nS, npv, nnx, lt⟩ := z
  obtain ⟨q, hq, eq⟩ := m.lo_mem npv
  obtain ⟨p, hp, ep⟩ := m.hi_mem nnx
  have r1 : m.rk (nx m.L t) = m.rk t := by
    rw [show nx m.L t = (t + 1) % m.L from rfl, rk_mod, rk_succ]
    intro j e; exact nS ⟨j, e⟩
  have r2 : m.rk (pv m.L t) = m.rk t := by
    have := rk_succ m (t := pv m.L t) (m.not_S_of_N npv)
    rw [← this, ← rk_mod, show (pv m.L t + 1) % m.L = nx m.L (pv m.L t) from rfl, nx_pv _ ht]
  rw [r2] at eq; rw [r1] at ep
  rw [m.mem_A, m.c_pv] at hq
  rw [m.mem_A, m.c_nx] at hp
  exact ⟨q, p, hq, hp, (m.ord_lt_iff t q p).2 (by omega)⟩

/-- the facts about a zero `z'` at `u` seen from a zero `z` at `t` -/
structure Pair (t u : ℕ) : Prop where
  ht : t < m.L
  hu : u < m.L
  zt : m.IsZ1 t
  zu : m.IsZ1 u
  adj : G.Adj (m.c t) (m.c u)

theorem Pair.symm {t u : ℕ} (P : m.Pair t u) : m.Pair u t := ⟨P.hu, P.ht, P.zu, P.zt, P.adj.symm⟩

/-- Positions seen from `t`: nothing chosen sits at `0`, `1`, `w` or `w + 1`, and `2 ≤ w ≤ L - 2`. -/
theorem Pair.facts {t u : ℕ} (P : m.Pair t u) :
    2 ≤ m.dist t u ∧ m.dist t u + 2 ≤ m.L ∧ ∀ i, m.ord t i ≠ 0 ∧ m.ord t i ≠ 1 ∧
      m.ord t i ≠ m.dist t u ∧ m.ord t i ≠ m.dist t u + 1 := by
  obtain ⟨ht, hu, ⟨n0, nS, npv, nnx, _⟩, ⟨n0', nS', npv', nnx', _⟩, adj⟩ := P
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
theorem Pair.half {t u : ℕ} (P : m.Pair t u) {q p : Fin k} (hq : G.Adj (m.s q) (m.c (t + m.L - 1)))
    (hp : G.Adj (m.s p) (m.c (t + 1))) (qp : m.ord t q < m.ord t p) :
    m.dist t u < m.ord t q := by
  obtain ⟨d2, dL, F⟩ := Pair.facts m P
  obtain ⟨q', p', hq', hp', _⟩ := m.z1_data P.hu P.zu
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

/-- **Lemma 4.2.** Two single zeros with positive jumps are not adjacent. -/
theorem z1_nonadj {t u : ℕ} (ht : t < m.L) (hu : u < m.L) (zt : m.IsZ1 t) (zu : m.IsZ1 u) :
    ¬ G.Adj (m.c t) (m.c u) := by
  intro adj
  have P : m.Pair t u := ⟨ht, hu, zt, zu, adj⟩
  obtain ⟨d2, dL, F⟩ := Pair.facts m P
  obtain ⟨q, p, hq, hp, qp⟩ := m.z1_data ht zt
  obtain ⟨q', p', hq', hp', qp'⟩ := m.z1_data hu zu
  have A1 := Pair.half m P hq hp qp
  have A2 := Pair.half m (Pair.symm m P) hq' hp' qp'
  let c' : ℕ → V := fun x => m.c (x + t)
  have h' := m.lng.shift t
  have o' := m.o.shift t
  have cs : ∀ i, c' (m.ord t i) = m.s i := fun i => m.c_ord t i
  have ca : ∀ i, c' (m.ord t i - 1) = m.a i := fun i => m.c_ord_pred (F i).1
  have hH : ∀ i, ∃ x, m.H x ∧ G.Adj (c' (m.ord t i - 1)) x := fun i => by
    obtain ⟨x, hx, e⟩ := m.aH i; exact ⟨x, hx, by rw [ca]; exact e⟩
  have c1 : c' 1 = m.c (t + 1) := by simp [c', add_comm]
  have cw : c' (m.dist t u) = m.c u := m.c_dist t u
  have cw1 : c' (m.dist t u + 1) = m.c (u + 1) := by
    simp only [c']
    have := m.c_dist t u
    rw [m.lng.eq_iff] at this ⊢
    rw [show m.dist t u + 1 + t = (m.dist t u + t) + 1 by ring, Nat.add_mod, this, ← Nat.add_mod]
  have zz : G.Adj (m.c (0 + t)) (c' (m.dist t u)) := by rw [cw, zero_add]; exact adj
  have a2 : G.Adj (c' (m.ord t p')) (c' (m.dist t u + 1)) := by rw [cs, cw1]; exact hp'
  have a1 : G.Adj (c' (m.ord t p)) (c' 1) := by rw [cs, c1]; exact hp
  -- the two distances add up to `L`
  have du : m.dist u t = m.L - m.dist t u := by
    have := Nat.mod_lt t m.Lpos; have := Nat.mod_lt u m.Lpos
    rcases m.dist_spec t u with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases m.dist_spec u t with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
      omega
  have sh := m.ord_shift t u p'
  have sh' := m.ord_shift t u q'
  have l1 := m.ord_lt u p'; have l2 := m.ord_lt u q'
  rw [mod2 (by have := m.dist_lt t u; omega)] at sh sh'
  rw [du] at A2
  have hP' : m.ord t p' < m.dist t u := by rw [sh]; split_ifs <;> omega
  obtain ⟨x', hx', ex'⟩ := hH p'
  obtain ⟨y, hy, ey⟩ := hH p
  have f1 := F p'; have f2 := F p
  exact swX2 h' o' (P' := m.ord t p') (P := m.ord t p) (by omega) hP' (by omega) (m.ord_lt t p)
    hx' hy ex' ey a1 a2 zz
end Setup

end HamSRG
