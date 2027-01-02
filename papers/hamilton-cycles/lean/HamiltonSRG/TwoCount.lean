import HamiltonSRG.TwoSetup
import HamiltonSRG.TwoWeight

/-! # μ = 2, part 2: counting round the cycle with zeros, blocks and jumps -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset


/-! ### Going once round a cycle of positions -/

section tele
variable (L : ℕ)

/-- next and previous position -/
def nx (t : ℕ) : ℕ := (t + 1) % L
def pv (t : ℕ) : ℕ := (t + L - 1) % L

theorem nx_pv {t : ℕ} (ht : t < L) : nx L (pv L t) = t := by
  unfold nx pv
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · rw [Nat.mod_eq_of_lt (show 0 + L - 1 < L by omega), show 0 + L - 1 + 1 = L by omega,
      Nat.mod_self]
  · rw [show t + L - 1 = (t - 1) + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show t - 1 < L by omega), show t - 1 + 1 = t by omega, Nat.mod_eq_of_lt ht]

theorem pv_lt (hL : 0 < L) (t : ℕ) : pv L t < L := Nat.mod_lt _ hL
theorem nx_lt (hL : 0 < L) (t : ℕ) : nx L t < L := Nat.mod_lt _ hL

theorem sum_pv (hL : 0 < L) (f : ℕ → ℤ) : ∑ t ∈ range L, f (pv L t) = ∑ t ∈ range L, f t := by
  have := sum_next L (fun t => f (pv L t))
  rw [← this]
  refine sum_congr rfl fun t ht => ?_
  rw [show (t + 1) % L = nx L t from rfl]
  congr 1
  unfold pv nx
  have ht := mem_range.1 ht
  rcases Nat.lt_or_ge (t + 1) L with q | q
  · rw [Nat.mod_eq_of_lt q, show t + 1 + L - 1 = t + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ht]
  · rw [show t + 1 = L by omega, Nat.mod_self, Nat.mod_eq_of_lt (show 0 + L - 1 < L by omega)]
    omega

variable (n : ℕ → Prop) [DecidablePred n] (g g' : ℕ → ℤ) (c : ℤ)

/-- The contribution of position `t`: a step between two nonempty sets, or a zero that carries
the end of the set after it and the start of the set before it. -/
def step (t : ℕ) : ℤ :=
  if n t then (if n (nx L t) then g' (nx L t) - g t + c else 0)
  else (if n (nx L t) then g' (nx L t) else 0) - (if n (pv L t) then g (pv L t) - c else 0)

theorem tele (hL : 0 < L) : ∑ t ∈ range L, (if n t then g' t - g t + c else 0) =
    ∑ t ∈ range L, step L n g g' c t := by
  let G' : ℕ → ℤ := fun t => if n t then g' t else 0
  let H : ℕ → ℤ := fun t => if n t then g t - c else 0
  let R : ℕ → ℤ := fun t => if n t ∧ ¬ n (nx L t) then H t else 0
  have pt : ∀ t ∈ range L, step L n g g' c t = G' (nx L t) - H t + (R t - R (pv L t)) := by
    intro t ht
    have e := nx_pv L (mem_range.1 ht)
    simp only [step, G', H, R, e]
    by_cases a : n t <;> by_cases b : n (nx L t) <;> by_cases d : n (pv L t) <;>
      simp [a, b, d] <;> ring
  rw [sum_congr rfl pt, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_pv L hL R,
    sub_self, add_zero]
  have := sum_next L G'
  rw [show (∑ t ∈ range L, G' (nx L t)) = ∑ t ∈ range L, G' ((t + 1) % L) from rfl, this,
    ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [G', H]; split_ifs <;> ring

/-- moving charge along a block of zeros costs nothing in total -/
def move (t : ℕ) : ℤ := if n t then 0 else
  ((if n (nx L t) then 0 else 1) - (if n (pv L t) then 0 else 1))

theorem sum_move (hL : 0 < L) : ∑ t ∈ range L, move L n t = 0 := by
  let R : ℕ → ℤ := fun t => if n t then 0 else (if n (nx L t) then 0 else 1)
  have pt : ∀ t ∈ range L, move L n t = R t - R (pv L t) := by
    intro t ht
    have e := nx_pv L (mem_range.1 ht)
    simp only [move, R, e]
    by_cases a : n t <;> by_cases d : n (pv L t) <;> simp [a, d]
  rw [sum_congr rfl pt, sum_sub_distrib, sum_pv L hL R, sub_self]

end tele

/-! ### Ranks of the chosen indices seen from a position -/

namespace Setup
variable {V : Type*} {G : SimpleGraph V} {k : ℕ} (m : Setup G k)

/-- how many chosen `s i` lie strictly before position `t` -/
def r0 (t : ℕ) : ℕ := #{j : Fin k | m.pos j < t % m.L}

/-- the place of index `i` in the order in which the `s j` are met going forward from `t` -/
def rk (t : ℕ) (i : Fin k) : ℕ := ((i : ℕ) + k - m.r0 t) % k

theorem cnt (r : ℕ) (i : Fin k) : (i : ℕ) < #{j : Fin k | m.pos j < r} ↔ m.pos i < r := by
  constructor
  · intro hi
    by_contra hn
    have : ({j | m.pos j < r} : Finset (Fin k)) ⊆ Finset.Iio i := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      rw [mem_Iio, ← m.mono.lt_iff_lt]; omega
    have := card_le_card this
    rw [Fin.card_Iio] at this; omega
  · intro hi
    have : Finset.Iic i ⊆ ({j | m.pos j < r} : Finset (Fin k)) := by
      intro j hj
      rw [mem_Iic, ← m.mono.le_iff_le] at hj
      simp only [mem_filter, mem_univ, true_and]; omega
    have := card_le_card this
    rw [Fin.card_Iic] at this; omega

theorem r0_le (t : ℕ) : m.r0 t ≤ k := by
  unfold r0; simpa using card_le_univ ({j | m.pos j < t % m.L} : Finset (Fin k))

theorem rk_eq (t : ℕ) (i : Fin k) :
    m.rk t i = if m.r0 t ≤ i then i - m.r0 t else i + k - m.r0 t := by
  have := m.r0_le t; have := i.2
  unfold rk
  split_ifs with h
  · rw [show (i : ℕ) + k - m.r0 t = (i - m.r0 t) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem rk_lt (t : ℕ) (i : Fin k) : m.rk t i < k := by
  rw [rk_eq]; have := i.2; split_ifs <;> omega

theorem rk_inj (t : ℕ) : Function.Injective (m.rk t) := fun i j e => by
  rw [rk_eq, rk_eq] at e; have := i.2; have := j.2; have := m.r0_le t
  ext; split_ifs at e <;> omega

theorem rk_spec (t : ℕ) (i : Fin k) : (m.r0 t ≤ i ∧ m.rk t i = i - m.r0 t) ∨
    ((i : ℕ) < m.r0 t ∧ m.rk t i = i + k - m.r0 t) := by
  rw [rk_eq]; split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

theorem ord_spec (t : ℕ) (i : Fin k) : (t % m.L ≤ m.pos i ∧ m.ord t i = m.pos i - t % m.L) ∨
    (m.pos i < t % m.L ∧ m.ord t i = m.pos i + m.L - t % m.L) := by
  rw [ord_eq]; split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

theorem ord_lt_iff (t : ℕ) (i j : Fin k) : m.ord t i < m.ord t j ↔ m.rk t i < m.rk t j := by
  have ci := m.cnt (t % m.L) i; have cj := m.cnt (t % m.L) j
  have hij : m.pos i < m.pos j ↔ (i : ℕ) < j := m.mono.lt_iff_lt
  have hji : m.pos j < m.pos i ↔ (j : ℕ) < i := m.mono.lt_iff_lt
  have := m.lt i; have := m.lt j; have := Nat.mod_lt t m.Lpos; have := m.r0_le t
  have := i.2; have := j.2
  change _ ↔ _ at ci cj
  rw [show #{j : Fin k | m.pos j < t % m.L} = m.r0 t from rfl] at ci cj
  rcases m.rk_spec t i with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases m.rk_spec t j with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  rcases m.ord_spec t i with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases m.ord_spec t j with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
  omega

theorem rk_mod (t : ℕ) : m.rk (t % m.L) = m.rk t := by
  funext i; simp [rk, r0]

/-- Seen from the next position, nothing changes unless `c t` is one of the `s i`. -/
theorem rk_succ {t : ℕ} (ht : ∀ j, m.c t ≠ m.s j) : m.rk (t + 1) = m.rk t := by
  have L3 := m.three
  have ne : ∀ j, m.pos j ≠ t % m.L := fun j e => ht j (by
    rw [s, m.lng.eq_iff, Nat.mod_eq_of_lt (m.lt j), e])
  funext i
  unfold rk r0
  rw [succ_mod t m.L (by omega)]
  split_ifs with q
  · congr 3
    ext j; simp only [mem_filter, mem_univ, true_and]
    have := ne j; omega
  · have e1 : ({j | m.pos j < 0} : Finset (Fin k)) = ∅ := by ext j; simp
    have e2 : ({j | m.pos j < t % m.L} : Finset (Fin k)) = univ := by
      ext j; simp only [mem_filter, mem_univ, true_and, iff_true]
      have := ne j; have := m.lt j; omega
    rw [e1, e2, card_empty, card_univ, Fintype.card_fin]
    have := i.2
    rw [Nat.add_sub_cancel, Nat.sub_zero, Nat.add_mod_right]

theorem cd_rk (t : ℕ) (i j : Fin k) : cd k (m.rk t i) (m.rk t j) = cd k i j := by
  have := i.2; have := j.2; have := m.r0_le t
  unfold cd
  rcases m.rk_spec t i with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases m.rk_spec t j with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  rw [a2, b2] <;> omega

end Setup

/-! ### The count of spans -/

namespace Setup
variable {V : Type*} {G : SimpleGraph V} {k : ℕ} (m : Setup G k)
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- the indices `i` with `s i ∼ y` -/
def A (y : V) : Finset (Fin k) := {i | G.Adj (m.s i) y}

theorem mem_A {y : V} {i : Fin k} : i ∈ m.A y ↔ G.Adj (m.s i) y := by simp [A]

/-- position `t` carries a nonempty set -/
def N (t : ℕ) : Prop := (m.A (m.c t)).Nonempty

instance : DecidablePred m.N := fun t => by unfold N; infer_instance

/-- first and last place of the set at `t`, read from `t` -/
def lo (t : ℕ) : ℤ := if h : m.N t then ((m.A (m.c t)).inf' h (m.rk t) : ℕ) else 0
def hi (t : ℕ) : ℤ := if h : m.N t then ((m.A (m.c t)).sup' h (m.rk t) : ℕ) else 0

/-- `c t` is one of the chosen `s i` -/
def IsS (t : ℕ) : Prop := ∃ i, m.c t = m.s i

instance : DecidablePred m.IsS := fun t => by unfold IsS; infer_instance

/-- a single zero with a positive jump -/
def IsZ1 (t : ℕ) : Prop := ¬ m.N t ∧ ¬ m.IsS t ∧ m.N (pv m.L t) ∧ m.N (nx m.L t) ∧
  m.lo (pv m.L t) < m.hi (nx m.L t)

instance : DecidablePred m.IsZ1 := fun t => by unfold IsZ1; infer_instance

/-- what a position may contribute to twice the sum of spans -/
def cap (c : ℕ) (t : ℕ) : ℤ :=
  if m.N t then 0 else if m.IsS t ∨ m.IsZ1 t then 2 * ((k : ℤ) - 1 + c) else (k : ℤ) - 1 + c

/-- what it leaves unused -/
def loss (c : ℕ) (t : ℕ) : ℤ :=
  m.cap c t - 2 * step m.L m.N m.lo m.hi c t - ((k : ℤ) - 1 - c) * move m.L m.N t

theorem N_of_adj {t : ℕ} {i : Fin k} (e : G.Adj (m.s i) (m.c t)) : m.N t := ⟨i, m.mem_A.2 e⟩

theorem not_S_of_N {t : ℕ} (h : m.N t) (i : Fin k) : m.c t ≠ m.s i := by
  intro e
  obtain ⟨j, hj⟩ := h
  rw [m.mem_A, e] at hj
  exact m.indep j i hj

theorem c_nx (t : ℕ) : m.c (nx m.L t) = m.c (t + 1) := m.lng.mod _
theorem c_pv_succ {t : ℕ} (ht : t < m.L) : m.c (pv m.L t + 1) = m.c t := by
  rw [← m.lng.mod (pv m.L t + 1), show (pv m.L t + 1) % m.L = nx m.L (pv m.L t) from rfl,
    nx_pv _ ht]

theorem lo_le_rk {t : ℕ} (h : m.N t) {i : Fin k} (hi : i ∈ m.A (m.c t)) : m.lo t ≤ m.rk t i := by
  rw [lo, dif_pos h, Nat.cast_le]; exact inf'_le _ hi

theorem rk_le_hi {t : ℕ} (h : m.N t) {i : Fin k} (hi : i ∈ m.A (m.c t)) : (m.rk t i : ℤ) ≤ m.hi t := by
  rw [Setup.hi, dif_pos h, Nat.cast_le]; exact le_sup' _ hi

theorem lo_mem {t : ℕ} (h : m.N t) : ∃ i ∈ m.A (m.c t), m.lo t = m.rk t i := by
  obtain ⟨i, hm, e⟩ := exists_mem_eq_inf' h (m.rk t)
  exact ⟨i, hm, by rw [lo, dif_pos h, e]⟩

theorem hi_mem {t : ℕ} (h : m.N t) : ∃ i ∈ m.A (m.c t), m.hi t = m.rk t i := by
  obtain ⟨i, hm, e⟩ := exists_mem_eq_sup' h (m.rk t)
  exact ⟨i, hm, by rw [Setup.hi, dif_pos h, e]⟩

theorem lo_nonneg (t : ℕ) : 0 ≤ m.lo t := by unfold lo; split_ifs <;> positivity

theorem hi_le (t : ℕ) (k1 : 1 ≤ k) : m.hi t ≤ k - 1 := by
  unfold hi; split_ifs with h
  · obtain ⟨i, _, e⟩ := exists_mem_eq_sup' h (m.rk t)
    rw [e]; have := m.rk_lt t i; omega
  · omega

/-- Consecutive nonempty sets move backwards; strictly when there are no triangles. -/
theorem step_le (c : ℕ) (tri : c = 1 → ∀ i y z, G.Adj y z → G.Adj (m.s i) y → ¬ G.Adj (m.s i) z)
    (hc : c ≤ 1) {t : ℕ} (h : m.N t) (h' : m.N (nx m.L t)) :
    m.hi (nx m.L t) ≤ m.lo t - c := by
  obtain ⟨p, hp, ep⟩ := m.hi_mem h'
  obtain ⟨q, hq, eq⟩ := m.lo_mem h
  rw [ep, eq]
  have r : m.rk (nx m.L t) = m.rk t := by
    rw [show nx m.L t = (t + 1) % m.L from rfl, rk_mod, rk_succ]
    exact m.not_S_of_N h
  rw [r]
  rw [m.mem_A, m.c_nx] at hp
  rw [m.mem_A] at hq
  by_cases pq : p = q
  · subst pq
    rcases Nat.eq_zero_or_pos c with c0 | c1
    · subst c0; simp
    · exact absurd hp (tri (by omega) p _ _ (m.lng.adj t) hq)
  · have := (m.ord_lt_iff t p q).1 (m.back hp hq pq)
    omega

theorem S_nbrs {t : ℕ} (ht : t < m.L) (h : m.IsS t) : m.N (pv m.L t) ∧ m.N (nx m.L t) := by
  obtain ⟨i, e⟩ := h
  constructor
  · have := m.lng.adj (pv m.L t)
    rw [m.c_pv_succ ht, e] at this
    exact m.N_of_adj this.symm
  · have := m.lng.adj t
    rw [e, ← m.c_nx] at this
    exact m.N_of_adj this

theorem loss_nonneg (c : ℕ) (hc : c ≤ 1) (k2 : 2 ≤ k)
    (tri : c = 1 → ∀ i y z, G.Adj y z → G.Adj (m.s i) y → ¬ G.Adj (m.s i) z) {t : ℕ}
    (ht : t < m.L) : 0 ≤ m.loss c t := by
  have l0 := m.lo_nonneg (pv m.L t); have l1 := m.hi_le (nx m.L t) (by omega)
  unfold loss cap step move
  by_cases a : m.N t
  · by_cases b : m.N (nx m.L t)
    · have := m.step_le c tri hc a b
      simp only [a, b, ite_true]; linarith
    · simp [a, b]
  · by_cases b : m.N (nx m.L t) <;> by_cases d : m.N (pv m.L t)
    · by_cases z : m.IsS t ∨ m.IsZ1 t
      · simp only [a, b, d, z, ite_true, ite_false, or_true]; push_cast; linarith
      · have : m.hi (nx m.L t) ≤ m.lo (pv m.L t) := by
          by_contra q; push Not at z; exact z.2 ⟨a, z.1, d, b, by linarith⟩
        simp only [a, b, d, z, ite_true, ite_false]; push_cast; nlinarith
    · have z : ¬ (m.IsS t ∨ m.IsZ1 t) := by
        rintro (z | z)
        · exact d (m.S_nbrs ht z).1
        · exact d z.2.2.1
      simp only [a, b, d, z, ite_true, ite_false]; push_cast; linarith
    · have z : ¬ (m.IsS t ∨ m.IsZ1 t) := by
        rintro (z | z)
        · exact b (m.S_nbrs ht z).2
        · exact b z.2.2.2.1
      simp only [a, b, d, z, ite_true, ite_false]; push_cast; linarith
    · have z : ¬ (m.IsS t ∨ m.IsZ1 t) := by
        rintro (z | z)
        · exact b (m.S_nbrs ht z).2
        · exact b z.2.2.2.1
      simp only [a, b, d, z, ite_true, ite_false]; push_cast; linarith

/-- **The count (cap).** Twice the spans plus `c`, over the nonempty sets on the cycle, plus the
losses, equal the caps of the empty positions. -/
theorem spans_eq (c : ℕ) :
    2 * ∑ t ∈ range m.L, (if m.N t then m.hi t - m.lo t + c else 0) +
      ∑ t ∈ range m.L, m.loss c t = ∑ t ∈ range m.L, m.cap c t := by
  have e1 := tele m.L m.N m.lo m.hi c m.Lpos
  have e2 := sum_move m.L m.N m.Lpos
  simp only [loss, sum_sub_distrib, ← mul_sum]
  rw [e1, e2]; ring

end Setup

end HamSRG
