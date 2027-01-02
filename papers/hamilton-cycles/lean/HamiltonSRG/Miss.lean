import HamiltonSRG.Cycle

/-! # What a longest cycle looks like when it misses a vertex, and how to count with it -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

/-- The place of `i` when the `b` indices are read round the circle, starting at `e`. -/
def lab (b e i : ℕ) : ℕ := if e ≤ i then i - e else i + b - e

variable {V : Type*} {G : SimpleGraph V}

/-- A longest cycle `y 0, …, y (L-1)` that misses `h`. `H` is the part of the rest of the graph
that contains `h`, `a i` are its neighbours on the cycle in order, and `s i` comes after `a i`. -/
structure Miss (G : SimpleGraph V) (b : ℕ) where
  L : ℕ
  y : ℕ → V
  e : ℕ → ℕ
  s : Fin b → V
  a : Fin b → V
  H : V → Prop
  h : V
  Lpos : 0 < L
  inj : ∀ i j, i < L → j < L → y i = y j → i = j
  epos : ∀ t, 0 < b → e t < b
  s_inj : Function.Injective s
  s_on : ∀ i, ∃ t < L, y t = s i
  indep : ∀ i j, ¬ G.Adj (s i) (s j)
  hH : H h
  off : ∀ x, H x → ∀ t < L, y t ≠ x
  sH : ∀ i x, H x → ¬ G.Adj (s i) x
  sa : ∀ i j, s i ≠ a j
  a_on : ∀ i, ∃ t < L, y t = a i
  nbr : ∀ x z, H x → G.Adj x z → H z ∨ ∃ i, z = a i
  one : ∀ z, (∀ t < L, y t ≠ z) → ∀ p q, G.Adj (s p) z → G.Adj (s q) z → p = q
  back : ∀ t < L, ∀ p q, G.Adj (s p) (y ((t + 1) % L)) → G.Adj (s q) (y t) →
    e ((t + 1) % L) = e t ∧ lab b (e t) p ≤ lab b (e t) q

theorem Long.exists_miss' {c : ℕ → V} {L : ℕ} (h : Long G c L) {x : V} (hx : ∀ t, c t ≠ x) :
    ∃ b, ∃ m : Miss G b, m.L = L ∧ m.y = c := by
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
  refine ⟨#P, ⟨L, c, fun t => #{j : Fin #P | pos j ≤ t} % #P, fun i => c (pos i),
    fun i => c (pos i + L - 1), H, x, by omega, h.inj, fun t hb => Nat.mod_lt _ hb, ?_,
    fun i => ⟨pos i, (hpos i).1, rfl⟩, sind, comp_self hx, fun x hx t _ => o.off x hx t,
    ?_, ?_, fun i => ⟨(pos i + L - 1) % L, Nat.mod_lt _ (by omega), h.mod _⟩, ?_, ?_, ?_⟩, rfl, rfl⟩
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

theorem Long.exists_miss {c : ℕ → V} {L : ℕ} (h : Long G c L) {x : V} (hx : ∀ t, c t ≠ x) :
    ∃ b, Nonempty (Miss G b) := by
  obtain ⟨b, m, _⟩ := h.exists_miss' hx
  exact ⟨b, ⟨m⟩⟩

/-! ### Going once round the cycle -/

theorem sum_next (L : ℕ) (f : ℕ → ℤ) : ∑ t ∈ range L, f ((t + 1) % L) = ∑ t ∈ range L, f t := by
  rcases L with _ | n
  · simp
  · rw [sum_range_succ, sum_range_succ' f, Nat.mod_self]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [Nat.mod_eq_of_lt (by have := mem_range.1 ht; omega)]

/-- Sets that move backwards have short spans in total. -/
theorem spans {b L M : ℕ} (A : ℕ → Finset (Fin b)) (φ : ℕ → Fin b → ℕ) (hM : ∀ t i, φ t i ≤ M)
    (mono : ∀ t < L, ∀ p ∈ A ((t + 1) % L), ∀ q ∈ A t, φ ((t + 1) % L) p ≤ φ t q) (D : ℕ → ℕ)
    (hD : ∀ t < L, (A t).Nonempty → ∃ p ∈ A t, ∃ q ∈ A t, φ t q + D t ≤ φ t p) :
    ∑ t ∈ range L with (A t).Nonempty, D t ≤ M * #{t ∈ range L | ¬ (A t).Nonempty} := by
  classical
  let g : ℕ → ℤ := fun t => if h : (A t).Nonempty then ((A t).inf' h (φ t) : ℕ) else M
  let g' : ℕ → ℤ := fun t => ((A t).sup (φ t) : ℕ)
  have step : ∀ t ∈ range L, g' ((t + 1) % L) ≤ g t := by
    intro t ht
    have lt := mem_range.1 ht
    simp only [g, g']
    split_ifs with h
    · rw [Nat.cast_le, Finset.le_inf'_iff]
      intro q hq
      exact Finset.sup_le fun p hp => mono t lt p hp q hq
    · rw [Nat.cast_le]; exact Finset.sup_le fun p _ => hM _ _
  have tot : ∑ t ∈ range L, (g' t - g t) ≤ 0 := by
    rw [sum_sub_distrib, ← sum_next L g', ← sum_sub_distrib]
    exact sum_nonpos fun t ht => by have := step t ht; omega
  have pt : ∀ t ∈ range L, ((if (A t).Nonempty then (D t : ℤ) else 0)) -
      (if ¬ (A t).Nonempty then (M : ℤ) else 0) ≤ g' t - g t := by
    intro t ht
    by_cases h : (A t).Nonempty
    · obtain ⟨p, hp, q, hq, le⟩ := hD t (mem_range.1 ht) h
      have h1 : φ t p ≤ (A t).sup (φ t) := Finset.le_sup hp
      have h2 : (A t).inf' h (φ t) ≤ φ t q := Finset.inf'_le _ hq
      simp only [g, g', h, dite_eq_left, ite_true, not_true, ite_false]
      omega
    · simp only [g, g', h, dite_eq_right, ite_false, not_false_eq_true, ite_true]
      rw [not_nonempty_iff_eq_empty.1 h]; simp
  have := (sum_le_sum pt).trans tot
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, nsmul_eq_mul] at this
  have h2 : ((∑ t ∈ range L with (A t).Nonempty, D t : ℕ) : ℤ) ≤
      ((M * #{t ∈ range L | ¬ (A t).Nonempty} : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast h2

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- the indices of the `s i` adjacent to `v` -/
def Miss.A {b : ℕ} (m : Miss G b) (v : V) : Finset (Fin b) := {i | G.Adj (m.s i) v}

theorem Miss.mem_A {b : ℕ} (m : Miss G b) {v : V} {i : Fin b} : i ∈ m.A v ↔ G.Adj (m.s i) v := by
  simp [Miss.A]

/-- **The count.** `val` is a weight for sets of indices, and `φ e` a labelling that increases
round the circle from `e`, with values at most `M`. -/
theorem Miss.count {b : ℕ} (m : Miss G b) (val : Finset (Fin b) → ℝ) (φ : ℕ → Fin b → ℕ)
    (M : ℕ) (w Q : ℝ) (w0 : 0 ≤ w) (wQ : w * M ≤ Q) (hM : ∀ e i, φ e i ≤ M)
    (mono : ∀ e < b, ∀ p q : Fin b, lab b e p ≤ lab b e q → φ e p ≤ φ e q)
    (v0 : val ∅ ≤ 0) (v1 : ∀ i, val {i} ≤ Q)
    (hv : ∀ e < b, ∀ A : Finset (Fin b), A.Nonempty → ∃ p ∈ A, ∃ q ∈ A, φ e q ≤ φ e p ∧
      val A ≤ Q + w * ((φ e p - φ e q : ℕ) : ℝ)) :
    ∑ v, val (m.A v) ≤ Q * ((Fintype.card V : ℝ) - 1 - b) + w * M * b := by
  classical
  have Q0 : 0 ≤ Q := le_trans (by positivity) wQ
  have bpos : ∀ v, (m.A v).Nonempty → 0 < b := fun v ⟨i, _⟩ => i.pos
  have ch : ∀ t, ∃ D : ℕ, (m.A (m.y t)).Nonempty → (∃ p ∈ m.A (m.y t), ∃ q ∈ m.A (m.y t),
      φ (m.e t) q + D ≤ φ (m.e t) p) ∧ val (m.A (m.y t)) ≤ Q + w * D := by
    intro t
    by_cases h : (m.A (m.y t)).Nonempty
    · obtain ⟨p, hp, q, hq, l, hl⟩ := hv (m.e t) (m.epos t (bpos _ h)) _ h
      exact ⟨φ (m.e t) p - φ (m.e t) q, fun _ => ⟨⟨p, hp, q, hq, by omega⟩, hl⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose D hD using ch
  have sp := spans (L := m.L) (fun t => m.A (m.y t)) (fun t => φ (m.e t)) (fun t i => hM _ i)
    (fun t ht p hp q hq => by
      obtain ⟨e, l⟩ := m.back t ht p q (m.mem_A.1 hp) (m.mem_A.1 hq)
      rw [e]
      exact mono _ (m.epos t p.pos) p q l) D (fun t _ h => (hD t h).1)
  let Z := (range m.L).filter fun t => ¬ (m.A (m.y t)).Nonempty
  have inj : Set.InjOn m.y (range m.L : Set ℕ) := fun i hi j hj e =>
    m.inj i j (by simpa using hi) (by simpa using hj) e
  have bZ : b ≤ #Z := by
    choose τ hτ hτ' using m.s_on
    have : (univ.image τ) ⊆ Z := by
      intro t ht
      obtain ⟨i, _, rfl⟩ := mem_image.1 ht
      refine mem_filter.2 ⟨mem_range.2 (hτ i), ?_⟩
      rintro ⟨j, hj⟩
      rw [hτ', m.mem_A] at hj
      exact m.indep _ _ hj
    have := card_le_card this
    rwa [card_image_of_injective _ (fun i j e => m.s_inj (by rw [← hτ', ← hτ', e])), card_univ,
      Fintype.card_fin] at this
  let C := (range m.L).image m.y
  have on : ∑ v ∈ C, val (m.A v) ≤ Q * m.L + w * (M * #Z) - Q * #Z := by
    rw [sum_image inj]
    have pt : ∀ t ∈ range m.L, val (m.A (m.y t)) ≤ Q +
        (if (m.A (m.y t)).Nonempty then w * D t else 0) -
        (if ¬ (m.A (m.y t)).Nonempty then Q else 0) := by
      intro t _
      by_cases h : (m.A (m.y t)).Nonempty
      · simpa [h] using (hD t h).2
      · simp only [h, ite_false, not_false_eq_true, ite_true]
        rw [not_nonempty_iff_eq_empty.1 h]; linarith
    refine (sum_le_sum pt).trans ?_
    rw [sum_sub_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← mul_sum, sum_const,
      sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
    have : ((∑ t ∈ range m.L with (m.A (m.y t)).Nonempty, D t : ℕ) : ℝ) ≤ ((M * #Z : ℕ) : ℝ) :=
      Nat.cast_le.2 sp
    push_cast at this
    have := mul_le_mul_of_nonneg_left this w0
    change _ ≤ _ - Q * (#Z : ℝ)
    linarith
  have hh : m.h ∈ univ \ C := by
    simp only [C, mem_sdiff, mem_univ, true_and, mem_image, mem_range, not_exists, not_and]
    exact fun t ht => m.off _ m.hH t ht
  have offc : ∑ v ∈ univ \ C, val (m.A v) ≤ Q * ((Fintype.card V : ℝ) - m.L) - Q := by
    rw [← sum_erase_add _ _ hh]
    have z : m.A m.h = ∅ := by
      ext i; rw [m.mem_A]; simpa using m.sH i _ m.hH
    have : ∑ v ∈ (univ \ C).erase m.h, val (m.A v) ≤ ∑ v ∈ (univ \ C).erase m.h, Q := by
      refine sum_le_sum fun v hv => ?_
      have hv' : ∀ t < m.L, m.y t ≠ v := fun t ht e => by
        have := (mem_sdiff.1 (mem_of_mem_erase hv)).2
        exact this (mem_image.2 ⟨t, mem_range.2 ht, e⟩)
      rcases (m.A v).eq_empty_or_nonempty with e | ⟨i, hi⟩
      · rw [e]; linarith
      · have : m.A v = {i} := by
          ext j
          rw [mem_singleton]
          exact ⟨fun hj => m.one v hv' j i (m.mem_A.1 hj) (m.mem_A.1 hi), fun e => e ▸ hi⟩
        rw [this]; exact v1 i
    rw [sum_const, card_erase_of_mem hh, card_sdiff_of_subset (subset_univ _), card_univ,
      card_image_of_injOn inj, card_range, nsmul_eq_mul] at this
    have pos := card_pos.2 ⟨_, hh⟩
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_image_of_injOn inj, card_range] at pos
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
    push_cast at this
    rw [z]; linarith
  rw [← sum_sdiff (subset_univ C)]
  have b' : (b : ℝ) ≤ #Z := by exact_mod_cast bZ
  have := mul_le_mul_of_nonneg_left b' (sub_nonneg.2 wQ)
  linarith

end HamSRG
