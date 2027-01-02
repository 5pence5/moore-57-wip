import HamiltonSRG.Final

/-! # μ = 2, part 1: a longest cycle with `k` chosen indices

We keep `k` of the neighbours of `H` on the cycle, always including every cycle neighbour of one
vertex `h` of `H`. Positions on the cycle are natural numbers read modulo `L`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

/-- `Long.exists_miss` with the set of positions named (the proof is copied from `Miss.lean`). -/
theorem Long.exists_miss_P {c : ℕ → V} {L : ℕ} (h : Long G c L) {x : V} (hx : ∀ t, c t ≠ x) :
    ∃ P : Finset ℕ, (∀ u, u ∈ P ↔ u < L ∧ ∃ z, Comp G c x z ∧ G.Adj (c (u + L - 1)) z) ∧
      Nonempty (Miss G #P) := by
  classical
  have h3 := h.three
  let H := Comp G c x
  have o : Off G c H := comp_off c x
  let P : Finset ℕ := (range L).filter fun u => ∃ z, H z ∧ G.Adj (c (u + L - 1)) z
  let pos := P.orderEmbOfFin rfl
  have hpos : ∀ i, pos i < L ∧ ∃ z, H z ∧ G.Adj (c (pos i + L - 1)) z := fun i => by
    have := P.orderEmbOfFin_mem rfl i
    exact ⟨mem_range.1 (mem_filter.1 this).1, (mem_filter.1 this).2⟩
  have surj : ∀ u ∈ P, ∃ i, pos i = u := fun u hu => by
    have : u ∈ Set.range pos := by rw [Finset.range_orderEmbOfFin]; exact hu
    exact this
  have csucc : ∀ i, c (pos i + L - 1 + 1) = c (pos i) := fun i => by
    rw [show pos i + L - 1 + 1 = pos i + L by omega, h.per]
  have cnt : ∀ t (i : Fin #P), (i : ℕ) < #{j | pos j ≤ t} ↔ pos i ≤ t := by
    intro t i
    constructor
    · intro hi
      by_contra hn
      have : ({j | pos j ≤ t} : Finset (Fin #P)) ⊆ Finset.Iio i := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj
        rw [mem_Iio, ← pos.lt_iff_lt]; omega
      have := card_le_card this
      rw [Fin.card_Iio] at this; omega
    · intro hi
      have : Finset.Iic i ⊆ ({j | pos j ≤ t} : Finset (Fin #P)) := by
        intro j hj
        rw [mem_Iic, ← pos.le_iff_le] at hj
        simp only [mem_filter, mem_univ, true_and]; omega
      have := card_le_card this
      rw [Fin.card_Iic] at this; omega
  have cle : ∀ t, #{j : Fin #P | pos j ≤ t} ≤ #P := fun t => by
    simpa using card_le_univ ({j | pos j ≤ t} : Finset (Fin #P))
  have sind : ∀ i j, ¬ G.Adj (c (pos i)) (c (pos j)) := by
    have key : ∀ i j, pos i < pos j → ¬ G.Adj (c (pos i)) (c (pos j)) := by
      intro i j hij
      obtain ⟨z, hz, e⟩ := (hpos i).2
      obtain ⟨z', hz', e'⟩ := (hpos j).2
      have := succ_indep h o (u := pos i + L - 1) (w := pos j + L - 1) (by omega)
        (by have := (hpos j).1; omega) hz hz' e e'
      rwa [csucc, csucc] at this
    intro i j
    rcases lt_trichotomy (pos i) (pos j) with q | q | q
    · exact key i j q
    · rw [q]; exact G.loopless.irrefl _
    · exact fun a => key j i q a.symm
  refine ⟨P, fun u => by simp only [P, H, mem_filter, mem_range], ⟨⟨L, c, fun t => #{j : Fin #P | pos j ≤ t} % #P, fun i => c (pos i),
    fun i => c (pos i + L - 1), H, x, by omega, h.inj, fun t hb => Nat.mod_lt _ hb, ?_,
    fun i => ⟨pos i, (hpos i).1, rfl⟩, sind, comp_self hx, fun x hx t _ => o.off x hx t,
    ?_, ?_, fun i => ⟨(pos i + L - 1) % L, Nat.mod_lt _ (by omega), h.mod _⟩, ?_, ?_, ?_⟩⟩⟩
  · intro i j e
    exact pos.injective (h.inj _ _ (hpos i).1 (hpos j).1 e)
  · intro i w hw e
    obtain ⟨z, hz, e'⟩ := (hpos i).2
    exact succ_not h o hz hw e' (by rw [csucc]; exact e)
  · intro i j e
    obtain ⟨z, hz, e'⟩ := (hpos i).2
    obtain ⟨z', hz', e''⟩ := (hpos j).2
    exact succ_not h o hz hz' e' (by rw [csucc, e]; exact e'')
  · intro w z hw e
    by_cases on : ∃ t, c t = z
    · right
      obtain ⟨t, rfl⟩ := on
      have lt : (t + 1) % L < L := Nat.mod_lt _ (by omega)
      have q : c ((t + 1) % L + L - 1) = c t := by
        rw [h.eq_iff]
        have : ((t + 1) % L + L - 1) + 1 ≡ t + 1 [MOD L] := by
          rw [show (t + 1) % L + L - 1 + 1 = (t + 1) % L + L by omega]
          simp [Nat.ModEq]
        exact Nat.ModEq.add_right_cancel' 1 this
      obtain ⟨i, hi⟩ := surj ((t + 1) % L)
        (by simp only [P, mem_filter, mem_range]; exact ⟨lt, w, hw, by rw [q]; exact e.symm⟩)
      exact ⟨i, by rw [hi, q]⟩
    · left; push Not at on; exact comp_step hw e on
  · intro z hz p q e e'
    have hz' : ∀ t, c t ≠ z := fun t => by
      rw [← h.mod]; exact hz _ (Nat.mod_lt _ (by omega))
    by_contra ne
    have key : ∀ i j, pos i < pos j → G.Adj (c (pos i)) z → G.Adj (c (pos j)) z → False := by
      intro i j hij e e'
      obtain ⟨z1, hz1, e1⟩ := (hpos i).2
      obtain ⟨z2, hz2, e2⟩ := (hpos j).2
      refine succ_off h o (u := pos i + L - 1) (w := pos j + L - 1) (z := z) (by omega)
        (by have := (hpos j).1; omega) hz1 hz2 e1 e2 hz' ?_ (by rwa [csucc]) (by rwa [csucc])
      intro hh
      exact succ_not h o hz1 hh e1 (by rwa [csucc])
    rcases lt_trichotomy (pos p) (pos q) with l | l | l
    · exact key p q l e e'
    · exact ne (pos.injective l)
    · exact key q p l e' e
  · intro t ht p q hp hq
    have hp' : G.Adj (c (pos p)) (c (t + 1)) := by rwa [h.mod] at hp
    have n1 : ∀ i, pos i ≠ (t + 1) % L := fun i e => sind p i (by rw [e]; exact hp)
    have n0 : ∀ i, pos i ≠ t := fun i e => sind q i (by rw [e]; exact hq)
    have ee : #{j : Fin #P | pos j ≤ (t + 1) % L} % #P = #{j : Fin #P | pos j ≤ t} % #P := by
      by_cases tl : t + 1 < L
      · rw [Nat.mod_eq_of_lt tl]
        rw [Nat.mod_eq_of_lt tl] at n1
        congr 2; ext j
        have := n1 j
        simp only [mem_filter, mem_univ, true_and]; omega
      · have tl : t + 1 = L := by omega
        rw [tl, Nat.mod_self]
        rw [tl, Nat.mod_self] at n1
        have e1 : ({j | pos j ≤ 0} : Finset (Fin #P)) = ∅ := by
          ext j; have := n1 j; simp; omega
        have e2 : ({j | pos j ≤ t} : Finset (Fin #P)) = univ := by
          ext j; have := (hpos j).1; simp; omega
        rw [e1, e2]; simp
    refine ⟨ee, ?_⟩
    by_contra hlt
    push Not at hlt
    -- positions counted from `t`
    let r : Fin #P → ℕ := fun i => if pos i ≤ t then pos i + L - t else pos i - t
    have rc : ∀ i, c (r i + t) = c (pos i) := fun i => by
      simp only [r]; split_ifs
      · rw [show pos i + L - t + t = pos i + L by omega, h.per]
      · rw [show pos i - t + t = pos i by omega]
    have rc1 : ∀ i, 2 ≤ r i → c (r i - 1 + t) = c (pos i + L - 1) := fun i hi => by
      simp only [r] at hi ⊢; split_ifs at hi ⊢ with hh
      · congr 1; omega
      · rw [← h.per]; congr 1; omega
    have r2 : ∀ i, 2 ≤ r i ∧ r i < L := fun i => by
      have a1 := n0 i; have a2 := n1 i; have a3 := (hpos i).1
      have a4 : (t + 1) % L = if t + 1 < L then t + 1 else 0 := by
        split_ifs with q
        · exact Nat.mod_eq_of_lt q
        · rw [show t + 1 = L by omega, Nat.mod_self]
      rw [a4] at a2
      simp only [r]; split_ifs at a2 ⊢ <;> omega
    have rlt : r q < r p := by
      have c1 := cnt t p; have c2 := cnt t q; have c3 := cle t
      have mono : (q : ℕ) < p ↔ pos q < pos p := by rw [pos.lt_iff_lt]; rfl
      have p1 := (hpos p).1; have q1 := (hpos q).1
      have p2 := p.2; have q2 := q.2
      simp only [r]
      rcases Nat.lt_or_ge (#{j : Fin #P | pos j ≤ t}) #P with l | l
      · rw [Nat.mod_eq_of_lt l] at hlt
        simp only [lab] at hlt
        split_ifs at hlt ⊢ <;> omega
      · have l' : #{j : Fin #P | pos j ≤ t} = #P := by omega
        rw [l', Nat.mod_self] at hlt
        simp only [lab] at hlt
        split_ifs at hlt ⊢ <;> omega
    obtain ⟨z, hz, e⟩ := (hpos q).2
    obtain ⟨z', hz', e'⟩ := (hpos p).2
    refine backwards (h.shift t) (o.shift t) (r2 q).1 rlt (r2 p).2 hz hz' ?_ ?_ ?_ ?_
    · simpa only [rc1 q (r2 q).1] using e
    · simpa only [rc1 p (r2 p).1] using e'
    · simpa only [rc q, zero_add] using hq
    · simpa only [rc p, add_comm 1 t] using hp'

/-- A longest cycle `c` of length `L`, a set `H` off it containing `h`, and `k` chosen positions
`pos 0 < … < pos (k-1)` of successors `s i = c (pos i)` of neighbours `a i = c (pos i - 1)` of `H`.
Every neighbour of `h` on the cycle is one of the chosen `a i`. -/
structure Setup (G : SimpleGraph V) (k : ℕ) where
  L : ℕ
  c : ℕ → V
  H : V → Prop
  h : V
  lng : Long G c L
  o : Off G c H
  hH : H h
  pos : Fin k → ℕ
  mono : StrictMono pos
  lt : ∀ i, pos i < L
  aH : ∀ i, ∃ z, H z ∧ G.Adj (c (pos i + L - 1)) z
  full : ∀ t, G.Adj h (c t) → ∃ i, c t = c (pos i + L - 1)

namespace Setup
variable {k : ℕ} (m : Setup G k)

def s (i : Fin k) : V := m.c (m.pos i)
def a (i : Fin k) : V := m.c (m.pos i + m.L - 1)

theorem three : 3 ≤ m.L := m.lng.three

theorem as (i : Fin k) : G.Adj (m.a i) (m.s i) := by
  have := m.lng.adj (m.pos i + m.L - 1)
  have t := m.three
  rwa [show m.pos i + m.L - 1 + 1 = m.pos i + m.L by omega, m.lng.per] at this

theorem ss (i : Fin k) : G.Adj (m.s i) (m.c (m.pos i + 1)) := m.lng.adj _

theorem csucc (i : Fin k) : m.c (m.pos i + m.L - 1 + 1) = m.s i := by
  have t := m.three
  rw [show m.pos i + m.L - 1 + 1 = m.pos i + m.L by omega, m.lng.per]; rfl

theorem indep (i j : Fin k) : ¬ G.Adj (m.s i) (m.s j) := by
  have key : ∀ i j, m.pos i < m.pos j → ¬ G.Adj (m.s i) (m.s j) := by
    intro i j hij
    obtain ⟨z, hz, e⟩ := m.aH i
    obtain ⟨z', hz', e'⟩ := m.aH j
    have t := m.three
    have := succ_indep m.lng m.o (u := m.pos i + m.L - 1) (w := m.pos j + m.L - 1) (by omega)
      (by have := m.lt j; omega) hz hz' e e'
    rwa [m.csucc, m.csucc] at this
  rcases lt_trichotomy (m.pos i) (m.pos j) with q | q | q
  · exact key i j q
  · rw [m.mono.injective q]; exact G.loopless.irrefl _
  · exact fun a => key j i q a.symm

theorem sH (i : Fin k) {x : V} (hx : m.H x) : ¬ G.Adj (m.s i) x := by
  obtain ⟨z, hz, e'⟩ := m.aH i
  intro e
  exact succ_not m.lng m.o hz hx e' (by rw [m.csucc]; exact e)

theorem s_inj : Function.Injective m.s := fun i j e => by
  have h := m.lng.eq_iff.1 e
  rw [Nat.mod_eq_of_lt (m.lt i), Nat.mod_eq_of_lt (m.lt j)] at h
  exact m.mono.injective h

/-- Lemma 2.1(b): a vertex off the cycle and off `H` sees at most one `s i`. -/
theorem one {z : V} (hz : ∀ t, m.c t ≠ z) (nz : ¬ m.H z) {p q : Fin k} (e : G.Adj (m.s p) z)
    (e' : G.Adj (m.s q) z) : p = q := by
  by_contra ne
  have t := m.three
  have key : ∀ i j, m.pos i < m.pos j → G.Adj (m.s i) z → G.Adj (m.s j) z → False := by
    intro i j hij e e'
    obtain ⟨z1, hz1, e1⟩ := m.aH i
    obtain ⟨z2, hz2, e2⟩ := m.aH j
    exact succ_off m.lng m.o (u := m.pos i + m.L - 1) (w := m.pos j + m.L - 1) (z := z) (by omega)
      (by have := m.lt j; omega) hz1 hz2 e1 e2 hz nz (by rwa [m.csucc]) (by rwa [m.csucc])
  rcases lt_trichotomy (m.pos p) (m.pos q) with l | l | l
  · exact key p q l e e'
  · exact ne (m.mono.injective l)
  · exact key q p l e' e

theorem omod {a b L : ℕ} (ha : a < L) (hb : b < L) :
    (a + L - b) % L = if b ≤ a then a - b else a + L - b := by
  split_ifs with h
  · rw [show a + L - b = (a - b) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

/-- forward distance on the cycle from position `t` to `s i` -/
def ord (t : ℕ) (i : Fin k) : ℕ := (m.pos i + m.L - t % m.L) % m.L

theorem Lpos : 0 < m.L := by have := m.three; omega

theorem ord_eq (t : ℕ) (i : Fin k) : m.ord t i =
    if t % m.L ≤ m.pos i then m.pos i - t % m.L else m.pos i + m.L - t % m.L :=
  omod (m.lt i) (Nat.mod_lt _ m.Lpos)

theorem ord_lt (t : ℕ) (i : Fin k) : m.ord t i < m.L := Nat.mod_lt _ m.Lpos

theorem c_ord (t : ℕ) (i : Fin k) : m.c (m.ord t i + t) = m.s i := by
  rw [s, m.lng.eq_iff, Nat.add_mod, Nat.mod_eq_of_lt (m.ord_lt t i), m.ord_eq]
  have := m.lt i; have := Nat.mod_lt t m.Lpos
  split_ifs with h
  · rw [show m.pos i - t % m.L + t % m.L = m.pos i by omega]
  · rw [show m.pos i + m.L - t % m.L + t % m.L = m.pos i + m.L by omega, Nat.add_mod_right]

/-- `ord t i = 0` exactly when `c t = s i` -/
theorem ord_eq_zero {t : ℕ} {i : Fin k} : m.ord t i = 0 ↔ m.c t = m.s i := by
  have := m.lt i; have := Nat.mod_lt t m.Lpos
  rw [s, m.lng.eq_iff, Nat.mod_eq_of_lt (m.lt i), m.ord_eq]
  split_ifs <;> omega

theorem succ_mod (t : ℕ) (L : ℕ) (hL : 1 < L) :
    (t + 1) % L = if t % L + 1 < L then t % L + 1 else 0 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt hL]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have := Nat.mod_lt t (show 0 < L by omega)
    rw [show t % L + 1 = L by omega, Nat.mod_self]

theorem ord_eq_one {t : ℕ} {i : Fin k} : m.ord t i = 1 ↔ m.c (t + 1) = m.s i := by
  have := m.lt i; have L3 := m.three
  have := Nat.mod_lt t m.Lpos
  rw [s, m.lng.eq_iff, Nat.mod_eq_of_lt (m.lt i), m.ord_eq, succ_mod t m.L (by omega)]
  split_ifs <;> omega

/-- Lemma 2.1(c): if `s q ∼ c t` and `s p ∼ c (t+1)` with `p ≠ q`, then `s p` comes first after `t`. -/
theorem back {t : ℕ} {p q : Fin k} (hp : G.Adj (m.s p) (m.c (t + 1))) (hq : G.Adj (m.s q) (m.c t))
    (ne : p ≠ q) : m.ord t p < m.ord t q := by
  have L3 := m.three
  have n0 : ∀ i, m.ord t i ≠ 0 := fun i e => m.indep q i (by rw [← m.ord_eq_zero.1 e]; exact hq)
  have n1 : ∀ i, m.ord t i ≠ 1 := fun i e => m.indep p i (by rw [← m.ord_eq_one.1 e]; exact hp)
  have ni : m.ord t p ≠ m.ord t q := fun e => ne (m.s_inj (by rw [← m.c_ord t p, e, m.c_ord]))
  by_contra hlt
  have hlt : m.ord t q < m.ord t p := by omega
  have c1 : ∀ i, m.c (m.ord t i - 1 + t) = m.a i := fun i => by
    have := n0 i
    have e := m.c_ord t i
    rw [s, m.lng.eq_iff, show m.ord t i + t = (m.ord t i - 1 + t) + 1 by omega] at e
    rw [a, m.lng.eq_iff]
    have hh : (m.ord t i - 1 + t) % m.L = ((m.ord t i - 1 + t) + 1 + (m.L - 1)) % m.L := by
      rw [show (m.ord t i - 1 + t) + 1 + (m.L - 1) = (m.ord t i - 1 + t) + m.L by omega,
        Nat.add_mod_right]
    rw [hh, Nat.add_mod, e, ← Nat.add_mod]
    congr 1; have := m.lt i; omega
  obtain ⟨z, hz, e⟩ := m.aH q
  obtain ⟨z', hz', e'⟩ := m.aH p
  refine backwards (m.lng.shift t) (m.o.shift t) (p := m.ord t p) (q := m.ord t q)
    (by have := n0 q; have := n1 q; omega) hlt (m.ord_lt t p) hz hz' ?_ ?_ ?_ ?_
  · rw [c1 q]; exact e
  · rw [c1 p]; exact e'
  · rw [m.c_ord, zero_add]; exact hq
  · rw [m.c_ord, add_comm 1 t]; exact hp

end Setup
section exist
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {v k l μ : ℕ}

/-- A longest cycle that misses `x` gives a `Setup` with `h = x`. -/
theorem Long.exists_setup {c : ℕ → V} {L : ℕ} (lng : Long G c L) {x : V} (hx : ∀ t, c t ≠ x)
    (hs : G.IsSRGWith v k l μ) (h2 : 2 ≤ μ) : ∃ m : Setup G k, m.h = x := by
  classical
  obtain ⟨P, hP, ⟨m0⟩⟩ := lng.exists_miss_P hx
  have kP : k ≤ #P := k_le m0 hs h2
  have L3 := lng.three
  let Ph := P.filter fun u => G.Adj x (c (u + L - 1))
  have cPh : #Ph ≤ k := by
    have : (Ph.image fun u => c (u + L - 1)) ⊆ G.neighborFinset x := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hy
      rw [mem_neighborFinset]; exact (mem_filter.1 hu).2
    have inj : Set.InjOn (fun u => c (u + L - 1)) (Ph : Set ℕ) := by
      intro u hu w hw e
      have hu' := ((hP u).1 (mem_filter.1 hu).1).1
      have hw' := ((hP w).1 (mem_filter.1 hw).1).1
      have := lng.eq_iff.1 e
      have e1 : (u + L - 1) % L = (w + L - 1) % L := this
      rcases Nat.eq_zero_or_pos u with rfl | hu0 <;> rcases Nat.eq_zero_or_pos w with rfl | hw0
      · rfl
      · rw [Nat.mod_eq_of_lt (by omega), show w + L - 1 = (w - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at e1; omega
      · rw [Nat.mod_eq_of_lt (show 0 + L - 1 < L by omega), show u + L - 1 = (u - 1) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at e1; omega
      · rw [show u + L - 1 = (u - 1) + L by omega, show w + L - 1 = (w - 1) + L by omega,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at e1; omega
    have := card_le_card this
    rw [card_image_of_injOn inj, card_neighborFinset_eq_degree, hs.regular.degree_eq] at this
    exact this
  obtain ⟨K, hK1, hK2, hK⟩ := exists_subsuperset_card_eq (filter_subset _ P) cPh kP
  let pos := K.orderEmbOfFin hK
  have mem : ∀ i, pos i ∈ P := fun i => hK2 (K.orderEmbOfFin_mem hK i)
  refine ⟨⟨L, c, Comp G c x, x, lng, comp_off c x, comp_self hx, pos, pos.strictMono,
    fun i => ((hP _).1 (mem i)).1, fun i => ((hP _).1 (mem i)).2, ?_⟩, rfl⟩
  intro t e
  let u := (t + 1) % L
  have hu : c (u + L - 1) = c t := by
    rw [lng.eq_iff]
    have : (u + L - 1) + 1 ≡ t + 1 [MOD L] := by
      rw [show u + L - 1 + 1 = u + L by omega]
      simp [Nat.ModEq, u]
    exact Nat.ModEq.add_right_cancel' 1 this
  have uP : u ∈ P := (hP u).2 ⟨Nat.mod_lt _ (by omega), x, comp_self hx, by rw [hu]; exact e.symm⟩
  have uK : u ∈ K := hK1 (mem_filter.2 ⟨uP, by rw [hu]; exact e⟩)
  have : u ∈ Set.range pos := by rw [Finset.range_orderEmbOfFin]; exact uK
  obtain ⟨i, hi⟩ := this
  exact ⟨i, by rw [← hu]; simp only [pos] at hi; rw [hi]⟩

end exist

end HamSRG
