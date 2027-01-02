import MetricDimension.ArcWin

/-! The first two rounds in a quotient of prime order `p ≥ 5`, `p ≠ 7`. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

section
variable {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I} {p : ℕ} {M : ℕ} {q : Fin 3 → I → ZMod p} {H : ℤ} {m : ℕ}

/-- The arcs of the first round begin at `0, 0, 1`. -/
def st0 (p : ℕ) (e : Fin 3) : ZMod p := if e = 2 then 1 else 0
lemma st0_sum (o : Fin 3) : (st0 p o + st0 p (o + 1) + st0 p (o + 2) : ZMod p) = 1 := by
  rw [← sum3]; simp [st0]

/-- The lines that were not hit in the first round. -/
def AK (m : ℕ) (e : Fin 3) (r : ZMod p) : Prop := ∃ i : ℤ, 0 ≤ i ∧ i ≤ m ∧ r = st0 p e + i

/-- The second round, `p = 3m+2`. In direction `o` the arc is shifted. -/
theorem second_two [NeZero p] {u : ℕ} (hm : m = 2 * u + 1) (hp : p = 3 * m + 2) (g : Game L M q (2 * m + 1)) (N : Fin 3 → ZMod p → Prop) (o : Fin 3)
    (n0 : ∀ r, N o r → r - st0 p o ≠ (2 * m : ℤ)) (n1 : ∀ e, e ≠ o → ∀ r, N e r → r - st0 p e ≠ (2 * m + 1 : ℤ)) : WinK L M q (mkK (AK m) N) := by
  have pc : (p : ℤ) = 6 * u + 5 := by rw [hp, hm]; push_cast; ring
  have mc : (m : ℤ) = 2 * u + 1 := by rw [hm]; push_cast; ring
  have pz : ((6 * u + 5 : ℤ) : ZMod p) = 0 := by rw [← pc]; simp
  have hh := hits_two m u (by omega)
  rw [show 3 * (m : ℤ) + 2 = p by rw [pc, mc]; ring] at hh
  let c : Fin 3 → ZMod p := fun e => st0 p e + ((if e = o then 5 * u + 3 else 5 * u + 4 : ℤ) : ZMod p)
  have c0 : c o = st0 p o + (5 * u + 3 : ℤ) := by simp only [c, ↓reduceIte]
  have c1 : c (o + 1) = st0 p (o + 1) + (5 * u + 4 : ℤ) := by simp only [c]; rw [ite_eq_right (n10 o)]
  have c2 : c (o + 2) = st0 p (o + 2) + (5 * u + 4 : ℤ) := by simp only [c]; rw [ite_eq_right (n20 o)]
  have s := st0_sum (p := p) o
  have v1 : ∀ j k i : ℤ, 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m → 0 ≤ i → i ≤ m → st0 p (o + 1) + (i : ZMod p) + (c (o + 1 + 1) - j) + (c (o + 1 + 2) - k) ≠ 0 := fun j k i j0 j1 k0 k1 i0 i1 e => by
    rw [f11, f12, c0, c2] at e
    exact cast_ne (p := p) 1 (i + 1 + 10 * u + 7 - j - k) (by omega) (by omega) (by push_cast at *; linear_combination e - s)
  have v2 : ∀ j k i : ℤ, 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m → 0 ≤ i → i ≤ m → st0 p (o + 2) + (i : ZMod p) + (c (o + 2 + 1) - j) + (c (o + 2 + 2) - k) ≠ 0 := fun j k i j0 j1 k0 k1 i0 i1 e => by
    rw [f21, f22, c0, c1] at e
    exact cast_ne (p := p) 1 (i + 1 + 10 * u + 7 - j - k) (by omega) (by omega) (by push_cast at *; linear_combination e - s)
  have v : ∀ e, e ≠ o → ∀ r : ZMod p, AK m e r → ¬ ∃ j k : ℤ, 0 ≤ j ∧ j ≤ m ∧ 0 ≤ k ∧ k ≤ m ∧ r + (c (e + 1) - j) + (c (e + 2) - k) = 0 := by
    rintro e eo r ⟨i, i0, i1, rfl⟩ ⟨j, k, j0, j1, k0, k1, h⟩
    rcases three_cov o e with rfl | rfl | rfl
    · exact eo rfl
    · exact v1 j k i j0 j1 k0 k1 i0 i1 h
    · exact v2 j k i j0 j1 k0 k1 i0 i1 h
  refine arc_step2 (m := m) g (by rw [pc, mc]; ring) (by omega) (by omega) (tk_win_two hp (by omega) g) hh c ?_ _ _ ?_ (fun e r h => ?_) ?_
  · rw [sum3 _ o, c0, c1, c2]; push_cast at *; linear_combination s + 3 * pz
  · rintro e r ⟨i, i0, i1, rfl⟩ j j0 j1 h
    have h : ((i + j - (if e = o then 5 * u + 3 else 5 * u + 4) : ℤ) : ZMod p) = 0 := by
      simp only [c] at h; push_cast at *; linear_combination h
    split_ifs at h
    · exact cast_ne (-1) _ (by omega) (by omega) h
    · exact cast_ne (-1) _ (by omega) (by omega) h
  · intro x
    rcases three_cov o e with rfl | rfl | rfl
    · rw [c1, c2] at x
      rcases h with h | ⟨i, i0, i1, rfl⟩
      · exact n0 r h (by push_cast [mc] at *; linear_combination x - s - 2 * pz)
      · exact cast_ne (p := p) 1 (i + 1 + 10 * u + 8 - m) (by omega) (by omega) (by push_cast [mc] at *; linear_combination x - s)
    · rw [f11, f12, c0, c2] at x
      rcases h with h | ⟨i, i0, i1, rfl⟩
      · exact n1 _ (n10 o) r h (by push_cast [mc] at *; linear_combination x - s - 2 * pz)
      · exact cast_ne (p := p) 1 (i + 1 + 10 * u + 7 - m) (by omega) (by omega) (by push_cast [mc] at *; linear_combination x - s)
    · rw [f21, f22, c0, c1] at x
      rcases h with h | ⟨i, i0, i1, rfl⟩
      · exact n1 _ (n20 o) r h (by push_cast [mc] at *; linear_combination x - s - 2 * pz)
      · exact cast_ne (p := p) 1 (i + 1 + 10 * u + 7 - m) (by omega) (by omega) (by push_cast [mc] at *; linear_combination x - s)
  · intro r t _ _ _ d e de kd ke vd ve
    by_cases h : d = o
    · exact v e (fun x => de (h.trans x.symm)) _ ke ve
    · exact v d h _ kd vd

/-- **The first round**: if the game is won from the arcs with one named line, or with the lines of one probe, then it is won. -/
theorem arc_first [NeZero p] (g : Game L M q H) (hp : (p : ℤ) = H + 1 + m) (H0 : 0 ≤ H) {S : ℤ} {P : (Fin 3 → ℤ) → Prop} (hh : Hits p H S P)
    (hc : ((3 * m + 1 + S : ℤ) : ZMod p) = 0)
    (w1 : ∀ d r, WinK L M q (mkK (AK m) fun e x => e = d ∧ x = r))
    (w2 : ∀ r t : Fin 3 → _, r 0 + r 1 + r 2 = 0 → P t → (∀ d, r d = st0 p d + m + t d ∧ ∀ v : ℤ, 1 ≤ v → v ≤ H → r d = st0 p d + m + v → t d = v) →
      WinK L M q (mkK (AK m) fun e x => x = r e)) : WinK L M q (mkK (fun _ _ => True) fun _ _ => False) := by
  have un : ∀ {e} {r : ZMod p}, (∀ v : ℤ, 1 ≤ v → v ≤ H → r ≠ st0 p e + m + v) → AK m e r := fun {e r} h => by
    obtain ⟨j, a, b, rfl⟩ := unhit hp H0 h
    exact ⟨m - j, by omega, by omega, by push_cast; ring⟩
  refine WinK.step g.latin (g.round S P hh (fun e => st0 p e + m) (by
      have := sum3 (st0 p) 0
      have s := st0_sum (p := p) 0
      rw [← this] at s
      push_cast at *; linear_combination s + hc)) g.six (ok := fun t => t 0 + t 1 + t 2 = 0) g.sum _
    ⟨_, w1 0 0, fun t _ u _ d => mkK_K.mpr (un (u d))⟩ (fun d r => ⟨_, w1 d r, fun t _ td u _ => ⟨mkK_N.mpr ⟨rfl, rfl⟩, fun e ed => mkK_K.mpr (un (u e ed))⟩⟩)
    fun r ⟨r0, t, ht, hr⟩ => ⟨_, w2 r t r0 ht hr, fun d t' _ _ u _ => ⟨mkK_N.mpr rfl, fun e ed => mkK_K.mpr (un (u e ed))⟩⟩

/-- **The strategy for `p = 3m+2`.** -/
theorem win_arc_two [NeZero p] {u : ℕ} (hm : m = 2 * u + 1) (hp : p = 3 * m + 2) (g : Game L M q (2 * m + 1)) :
    WinK L M q (mkK (fun _ _ => True) fun _ _ => False) := by
  have pc : (p : ℤ) = 3 * m + 2 := by rw [hp]; push_cast; ring
  have pz : ((3 * m + 2 : ℤ) : ZMod p) = 0 := by rw [← pc]; simp
  have hh := hits_two_start m
  rw [← pc] at hh
  have ne : ((2 * m : ℤ) : ZMod p) ≠ (2 * m + 1 : ℤ) := fun h => cast_ne (p := p) 0 1 (by omega) (by omega) (by push_cast at *; linear_combination -h)
  refine arc_first (m := m) g (by rw [pc]; ring) (by positivity) hh (by push_cast at *; linear_combination 2 * pz) (fun d r => ?_) fun r t r0 ht hr => ?_
  · by_cases h : r - st0 p d = (2 * m + 1 : ℤ)
    · exact second_two hm hp g _ d (fun x ⟨_, hx⟩ => by rw [hx, h]; exact ne.symm) fun e ed x hx => absurd hx.1 ed
    · refine second_two hm hp g _ (d + 1) (fun x hx => absurd hx.1 (n10 d)) fun e _ x ⟨h1, h2⟩ => by rw [h1, h2]; exact h
  · let y : Fin 3 → ZMod p := fun e => r e - st0 p e
    have ys : y 0 + y 1 + y 2 = -1 := by
      have s := st0_sum (p := p) 0
      have := sum3 (st0 p) 0
      rw [← this] at s
      simp only [y]; linear_combination r0 - s
    have use : ∀ o, y o ≠ (2 * m : ℤ) → (∀ e, e ≠ o → y e ≠ (2 * m + 1 : ℤ)) → WinK L M q (mkK (AK m) fun e x => x = r e) := fun o h1 h2 =>
      second_two hm hp g _ o (fun x hx => by rw [hx]; exact h1) fun e eo x hx => by rw [hx]; exact h2 e eo
    have nn : ¬ (y 0 = (2 * m + 1 : ℤ) ∧ y 1 = (2 * m + 1 : ℤ)) := fun ⟨h1, h2⟩ => ht (by omega)
      ⟨(hr 0).2 (m + 1) (by omega) (by omega) (by simp only [y] at h1; push_cast at *; linear_combination h1),
        (hr 1).2 (m + 1) (by omega) (by omega) (by simp only [y] at h2; push_cast at *; linear_combination h2)⟩
    have a01 : y 0 = (2 * m + 1 : ℤ) → y 2 = (2 * m + 1 : ℤ) → y 1 = (2 * m + 1 : ℤ) := fun h1 h2 => by push_cast at *; linear_combination ys - h1 - h2 - 2 * pz
    have a12 : y 1 = (2 * m + 1 : ℤ) → y 2 = (2 * m + 1 : ℤ) → y 0 = (2 * m + 1 : ℤ) := fun h1 h2 => by push_cast at *; linear_combination ys - h1 - h2 - 2 * pz
    have all : y 0 = (2 * m : ℤ) → y 1 = (2 * m : ℤ) → y 2 ≠ (2 * m : ℤ) := fun h1 h2 h3 =>
      cast_ne (p := p) 0 3 (by omega) (by omega) (by push_cast at *; linear_combination h1 + h2 + h3 - ys + 2 * pz)
    have cov : ∀ {Q : Fin 3 → Prop} {o}, Q (o + 1) → Q (o + 2) → ∀ e, e ≠ o → Q e := fun {Q o} a b e eo => by
      rcases three_cov o e with rfl | rfl | rfl <;> [exact absurd rfl eo; exact a; exact b]
    by_cases h0 : y 0 = (2 * m + 1 : ℤ)
    · exact use 0 (by rw [h0]; exact ne.symm) (cov (fun h => nn ⟨h0, h⟩) fun h => nn ⟨h0, a01 h0 h⟩)
    by_cases h1 : y 1 = (2 * m + 1 : ℤ)
    · exact use 1 (by rw [h1]; exact ne.symm) (cov (fun h => nn ⟨a12 h1 h, h1⟩) h0)
    by_cases h2 : y 2 = (2 * m + 1 : ℤ)
    · exact use 2 (by rw [h2]; exact ne.symm) (cov h0 h1)
    by_cases h0' : y 0 = (2 * m : ℤ)
    · by_cases h1' : y 1 = (2 * m : ℤ)
      · exact use 2 (all h0' h1') (cov h0 h1)
      · exact use 1 h1' (cov h2 h0)
    · exact use 0 h0' (cov h1 h2)

/-- The second round, `p = 3m+1`, with three equal arcs. -/
theorem second_one [NeZero p] {u : ℕ} (hm : m = 2 * u) (u2 : 2 ≤ u) (hp : p = 3 * m + 1) (g : Game L M q (2 * m)) (N : Fin 3 → ZMod p → Prop)
    (n1 : ∀ e r, N e r → r - st0 p e ≠ (2 * m + 1 : ℤ)) : WinK L M q (mkK (AK m) N) := by
  have pc : (p : ℤ) = 6 * u + 1 := by rw [hp, hm]; push_cast; ring
  have mc : (m : ℤ) = 2 * u := by rw [hm]; push_cast; ring
  have pz : ((6 * u + 1 : ℤ) : ZMod p) = 0 := by rw [← pc]; simp
  have hh := (hits_one_odd m (u - 1) (by omega)).reflect
  rw [show 3 * (m : ℤ) + 1 = p by rw [pc, mc]; ring] at hh
  let c : Fin 3 → ZMod p := fun e => st0 p e + (5 * u : ℤ)
  have v : ∀ e (i j k : ℤ), 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m → st0 p e + i + (c (e + 1) - j) + (c (e + 2) - k) = 0 → i = 0 :=
    fun e i j k i0 i1 j0 j1 k0 k1 h => by
      by_contra n
      have s := st0_sum (p := p) e
      simp only [c] at h
      exact cast_ne (p := p) 1 (i + 1 + 10 * u - j - k) (by omega) (by omega) (by push_cast at *; linear_combination h - s)
  refine arc_step2 (m := m) g (by rw [pc, mc]; ring) (by omega) (by omega) (tk_win_one hp (by omega) g) hh c ?_ _ _ ?_ (fun e r h => ?_) ?_
  · have s := st0_sum (p := p) 0
    simp only [c]
    have e1 : ((u - 1 : ℕ) : ℤ) = u - 1 := by omega
    rw [e1, mc]
    show st0 p 0 + _ + (st0 p (0 + 1) + _) + (st0 p (0 + 2) + _) + _ = _
    push_cast at *; linear_combination s + 4 * pz
  · rintro e r ⟨i, i0, i1, rfl⟩ j j0 j1 h
    simp only [c] at h
    exact cast_ne (p := p) (-1) (i + j - 5 * u) (by omega) (by omega) (by push_cast at *; linear_combination h)
  · intro x
    have s := st0_sum (p := p) e
    simp only [c] at x
    rcases h with h | ⟨i, i0, i1, rfl⟩
    · exact n1 e r h (by push_cast [mc] at *; linear_combination x - s - 2 * pz)
    · exact cast_ne (p := p) 1 (i + 1 + 10 * u - m) (by omega) (by omega) (by push_cast [mc] at *; linear_combination x - s)
  · intro r t r0 ht hr d e de kd ke vd ve
    have z : ∀ {d}, AK m d (r d) → (∃ j k : ℤ, 0 ≤ j ∧ j ≤ m ∧ 0 ≤ k ∧ k ≤ m ∧ r d + (c (d + 1) - j) + (c (d + 2) - k) = 0) → r d = st0 p d :=
      fun {d} ⟨i, i0, i1, hi⟩ ⟨j, k, j0, j1, k0, k1, h⟩ => by
        rw [hi] at h ⊢
        rw [v d i j k i0 i1 j0 j1 k0 k1 h]; simp
    have a := z kd vd
    have b := z ke ve
    have tt : ∀ {d}, r d = st0 p d → t d = u + 1 := fun {d} h => (hr d).2 (u + 1) (by omega) (by omega) (by
      rw [h]; simp only [c]; push_cast at *; linear_combination -pz)
    have th : ∀ {d}, r (d + 1) = st0 p (d + 1) → r (d + 2) = st0 p (d + 2) → t d = u := fun {d} h1 h2 => (hr d).2 u (by omega) (by omega) (by
      have s := st0_sum (p := p) d
      have r0 := (sum3 r d).symm.trans r0
      simp only [c]; push_cast at *; linear_combination r0 - h1 - h2 - s - pz)
    have e1 : ((u - 1 : ℕ) : ℤ) = u - 1 := by omega
    have ht := ht (by omega)
    rw [e1, mc] at ht
    have goal : ∀ f, r (f + 1) = st0 p (f + 1) → r (f + 2) = st0 p (f + 2) → False := fun f h1 h2 => by
      have x0 := th h1 h2
      have x1 := tt h1
      have x2 := tt h2
      have w : ∀ {d} {a b : ℤ}, t d = a → 2 * (2 * (u : ℤ)) + 1 - a = b → (fun d => 2 * (2 * (u : ℤ)) + 1 - t d) d = b := fun {d a b} h h' => by rw [← h', ← h]
      fin_cases f
      · exact ht.1 ⟨w (d := 0) x0 (by ring), w (d := 1) x1 (by ring), w (d := 2) x2 (by ring)⟩
      · exact ht.2.1 ⟨w (d := 1) x0 (by ring), w (d := 2) x1 (by ring), w (d := 0) x2 (by ring)⟩
      · exact ht.2.2 ⟨w (d := 2) x0 (by ring), w (d := 0) x1 (by ring), w (d := 1) x2 (by ring)⟩
    rcases three_cov d e with rfl | rfl | rfl
    · exact de rfl
    · exact goal (d + 2) (by rw [f21]; exact a) (by rw [f22]; exact b)
    · exact goal (d + 1) (by rw [f11]; exact b) (by rw [f12]; exact a)

/-- Weights for the shifted second round. -/
lemma hits_shifted {u : ℕ} (u2 : 2 ≤ u) (o : Fin 3) : ∃ P, Hits (6 * u + 1) (4 * u) (3 * u + 1) P ∧ ∀ t, P t →
    ¬ (t o = 3 * u ∧ t (o + 1) = 3 * u + 1 ∧ t (o + 2) = 3 * u + 1) ∧ ¬ (t o = u ∧ t (o + 1) = 3 * u + 1) ∧ ¬ (t o = u ∧ t (o + 2) = 3 * u + 1) := by
  by_cases h : u = 2
  · subst h
    have turn : ∀ {P : (Fin 3 → ℤ) → Prop} {p L S : ℤ}, Hits p L S P → ∀ e, Hits p L S fun t => P fun d => t (d - e) := fun ⟨M, f, b, a1, a2, a3, a4, a5, a6, a7⟩ e =>
      ⟨M, _, b, (a1.turn e).weaken fun t ht => ⟨by
        have : t 0 + t 1 + t 2 = t (0 - e) + t (1 - e) + t (2 - e) := by
          fin_cases e
          · rfl
          · show _ = t 2 + t 0 + t 1; ring
          · show _ = t 1 + t 2 + t 0; ring
        rw [this]; exact ht.1, ht.2⟩, a2, fun d => a3 _, fun d => a4 _, fun d => a5 _, a6, a7⟩
    have e0 : (2 - (2 - o) : Fin 3) = o := by revert o; decide
    have e1 : (0 - (2 - o) : Fin 3) = o + 1 := by revert o; decide
    have e2 : (1 - (2 - o) : Fin 3) = o + 2 := by revert o; decide
    have h13 := turn hits_thirteen (2 - o)
    simp only [e0, e1, e2] at h13
    exact ⟨_, h13, fun t ht => ht⟩
  · have := hits_one_even (2 * u) u (by omega) (by omega)
    rw [show 3 * ((2 * u : ℕ) : ℤ) + 1 = 6 * u + 1 by push_cast; ring, show 2 * ((2 * u : ℕ) : ℤ) = 4 * u by push_cast; ring] at this
    exact ⟨_, this, fun t ht => ht rfl (by omega) o⟩

/-- The second round, `p = 3m+1`, with a shifted arc in direction `o`. -/
theorem second_shift [NeZero p] {u : ℕ} (hm : m = 2 * u) (u2 : 2 ≤ u) (hp : p = 3 * m + 1) (g : Game L M q (2 * m)) (N : Fin 3 → ZMod p → Prop) (o : Fin 3)
    (n0 : ∀ r, N o r → r - st0 p o ≠ (2 * m + 1 : ℤ)) (n1 : ∀ e, e ≠ o → ∀ r, N e r → r - st0 p e ≠ (2 * m : ℤ)) : WinK L M q (mkK (AK m) N) := by
  have pc : (p : ℤ) = 6 * u + 1 := by rw [hp, hm]; push_cast; ring
  have mc : (m : ℤ) = 2 * u := by rw [hm]; push_cast; ring
  have pz : ((6 * u + 1 : ℤ) : ZMod p) = 0 := by rw [← pc]; simp
  obtain ⟨P, hh, hP⟩ := hits_shifted u2 o
  rw [← pc, show (4 * u : ℤ) = 2 * m by rw [mc]; ring] at hh
  let c : Fin 3 → ZMod p := fun e => st0 p e + ((if e = o then 5 * u + 1 else 5 * u : ℤ) : ZMod p)
  have c0 : c o = st0 p o + (5 * u + 1 : ℤ) := by simp only [c, ↓reduceIte]
  have c1 : c (o + 1) = st0 p (o + 1) + (5 * u : ℤ) := by simp only [c]; rw [ite_eq_right (n10 o)]
  have c2 : c (o + 2) = st0 p (o + 2) + (5 * u : ℤ) := by simp only [c]; rw [ite_eq_right (n20 o)]
  have s := st0_sum (p := p) o
  have v0 : ∀ i j k : ℤ, 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m → st0 p o + (i : ZMod p) + (c (o + 1) - j) + (c (o + 2) - k) = 0 → i = 0 := fun i j k i0 i1 j0 j1 k0 k1 e => by
    by_contra n
    rw [c1, c2] at e
    exact cast_ne (p := p) 1 (i + 1 + 10 * u - j - k) (by omega) (by omega) (by push_cast at *; linear_combination e - s)
  have v1 : ∀ i j k : ℤ, 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m → st0 p (o + 1) + (i : ZMod p) + (c (o + 1 + 1) - j) + (c (o + 1 + 2) - k) = 0 → i = m := fun i j k i0 i1 j0 j1 k0 k1 e => by
    by_contra n
    rw [f11, f12, c0, c2] at e
    exact cast_ne (p := p) 1 (i + 1 + 10 * u + 1 - j - k) (by omega) (by omega) (by push_cast at *; linear_combination e - s)
  have v2 : ∀ i j k : ℤ, 0 ≤ i → i ≤ m → 0 ≤ j → j ≤ m → 0 ≤ k → k ≤ m → st0 p (o + 2) + (i : ZMod p) + (c (o + 2 + 1) - j) + (c (o + 2 + 2) - k) = 0 → i = m := fun i j k i0 i1 j0 j1 k0 k1 e => by
    by_contra n
    rw [f21, f22, c0, c1] at e
    exact cast_ne (p := p) 1 (i + 1 + 10 * u + 1 - j - k) (by omega) (by omega) (by push_cast at *; linear_combination e - s)
  refine arc_step2 (m := m) g (by rw [pc, mc]; ring) (by omega) (by omega) (tk_win_one hp (by omega) g) hh c ?_ _ _ ?_ (fun e r h => ?_) ?_
  · rw [sum3 _ o, c0, c1, c2]; push_cast at *; linear_combination s + 3 * pz
  · rintro e r ⟨i, i0, i1, rfl⟩ j j0 j1 h
    have h : ((i + j - (if e = o then 5 * u + 1 else 5 * u) : ℤ) : ZMod p) = 0 := by
      simp only [c] at h; push_cast at *; linear_combination h
    split_ifs at h
    · exact cast_ne (-1) _ (by omega) (by omega) h
    · exact cast_ne (-1) _ (by omega) (by omega) h
  · intro x
    rcases three_cov o e with rfl | rfl | rfl
    · rw [c1, c2] at x
      rcases h with h | ⟨i, i0, i1, rfl⟩
      · exact n0 r h (by push_cast [mc] at *; linear_combination x - s - 2 * pz)
      · exact cast_ne (p := p) 1 (i + 1 + 10 * u - m) (by omega) (by omega) (by push_cast [mc] at *; linear_combination x - s)
    · rw [f11, f12, c0, c2] at x
      rcases h with h | ⟨i, i0, i1, rfl⟩
      · exact n1 _ (n10 o) r h (by push_cast [mc] at *; linear_combination x - s - 2 * pz)
      · exact cast_ne (p := p) 1 (i + 1 + 10 * u + 1 - m) (by omega) (by omega) (by push_cast [mc] at *; linear_combination x - s)
    · rw [f21, f22, c0, c1] at x
      rcases h with h | ⟨i, i0, i1, rfl⟩
      · exact n1 _ (n20 o) r h (by push_cast [mc] at *; linear_combination x - s - 2 * pz)
      · exact cast_ne (p := p) 1 (i + 1 + 10 * u + 1 - m) (by omega) (by omega) (by push_cast [mc] at *; linear_combination x - s)
  · intro r t r0 ht hr
    let V : Fin 3 → Prop := fun d => AK m d (r d) ∧ ∃ j k : ℤ, 0 ≤ j ∧ j ≤ m ∧ 0 ≤ k ∧ k ≤ m ∧ r d + (c (d + 1) - j) + (c (d + 2) - k) = 0
    have r0 := (sum3 r o).symm.trans r0
    have t0 : V o → t o = u := fun ⟨⟨i, i0, i1, hi⟩, j, k, j0, j1, k0, k1, h⟩ => by
      rw [hi] at h
      rw [v0 i j k i0 i1 j0 j1 k0 k1 h] at hi
      exact (hr o).2 u (by omega) (by omega) (by rw [hi, c0]; push_cast at *; linear_combination -pz)
    have r1 : V (o + 1) → r (o + 1) = st0 p (o + 1) + (m : ℤ) := fun ⟨⟨i, i0, i1, hi⟩, j, k, j0, j1, k0, k1, h⟩ => by
      rw [hi] at h
      rw [v1 i j k i0 i1 j0 j1 k0 k1 h] at hi; exact hi
    have r2 : V (o + 2) → r (o + 2) = st0 p (o + 2) + (m : ℤ) := fun ⟨⟨i, i0, i1, hi⟩, j, k, j0, j1, k0, k1, h⟩ => by
      rw [hi] at h
      rw [v2 i j k i0 i1 j0 j1 k0 k1 h] at hi; exact hi
    have t1 : V (o + 1) → t (o + 1) = 3 * u + 1 := fun h =>
      (hr _).2 (3 * u + 1) (by omega) (by omega) (by rw [r1 h, c1, mc]; push_cast at *; linear_combination -pz)
    have t2 : V (o + 2) → t (o + 2) = 3 * u + 1 := fun h =>
      (hr _).2 (3 * u + 1) (by omega) (by omega) (by rw [r2 h, c2, mc]; push_cast at *; linear_combination -pz)
    obtain ⟨b1, b2, b3⟩ := hP t ht
    have x01 : V o → V (o + 1) → False := fun a b => b2 ⟨t0 a, t1 b⟩
    have x02 : V o → V (o + 2) → False := fun a b => b3 ⟨t0 a, t2 b⟩
    have x12 : V (o + 1) → V (o + 2) → False := fun a b => b1 ⟨(hr o).2 (3 * u) (by omega) (by omega) (by
      have := r1 a
      have := r2 b
      rw [c0]; push_cast [mc] at *; linear_combination r0 - r1 a - r2 b - s - 2 * pz), t1 a, t2 b⟩
    intro d e de kd ke vd ve
    have a : V d := ⟨kd, vd⟩
    have b : V e := ⟨ke, ve⟩
    have D := three_cov o d
    have E := three_cov o e
    rcases D with h | h | h <;> rcases E with h' | h' | h' <;> subst h <;> subst h'
    all_goals first | exact de rfl | exact x01 a b | exact x01 b a | exact x02 a b | exact x02 b a | exact x12 a b | exact x12 b a

/-- **The strategy for `p = 3m+1`, `p ≥ 13`.** -/
theorem win_arc_one [NeZero p] {u : ℕ} (hm : m = 2 * u) (u2 : 2 ≤ u) (hp : p = 3 * m + 1) (g : Game L M q (2 * m)) :
    WinK L M q (mkK (fun _ _ => True) fun _ _ => False) := by
  have pc : (p : ℤ) = 3 * m + 1 := by rw [hp]; push_cast; ring
  have pz : ((3 * m + 1 : ℤ) : ZMod p) = 0 := by rw [← pc]; simp
  have hh := hits_one_start m (by omega)
  rw [← pc] at hh
  have ne : ((2 * m + 1 : ℤ) : ZMod p) ≠ (2 * m : ℤ) := fun h => cast_ne (p := p) 0 1 (by omega) (by omega) (by push_cast at *; linear_combination h)
  refine arc_first (m := m) g (by rw [pc]; ring) (by positivity) hh (by
      have pp : (p : ZMod p) = 0 := ZMod.natCast_self p
      push_cast at *; linear_combination pz + pp) (fun d r => ?_) fun r t r0 ht hr => ?_
  · by_cases h : r - st0 p d = (2 * m + 1 : ℤ)
    · refine second_shift hm u2 hp g _ (d + 1) (fun x hx => absurd hx.1 (n10 d)) fun e _ x ⟨h1, h2⟩ => by rw [h1, h2, h]; exact ne
    · exact second_one hm u2 hp g _ fun e x ⟨h1, h2⟩ => by rw [h1, h2]; exact h
  · let y : Fin 3 → ZMod p := fun e => r e - st0 p e
    have ys : ∀ i, y i + y (i + 1) + y (i + 2) = -1 := fun i => by
      have s := st0_sum (p := p) i
      have r0 := (sum3 r i).symm.trans r0
      simp only [y]; linear_combination r0 - s
    have use : ∀ o, y o ≠ (2 * m + 1 : ℤ) → (∀ e, e ≠ o → y e ≠ (2 * m : ℤ)) → WinK L M q (mkK (AK m) fun e x => x = r e) := fun o h1 h2 =>
      second_shift hm u2 hp g _ o (fun x hx => by rw [hx]; exact h1) fun e eo x hx => by rw [hx]; exact h2 e eo
    by_cases ex : ∃ i, y i = (2 * m + 1 : ℤ)
    swap
    · exact second_one hm u2 hp g _ fun e x hx => by rw [hx]; exact fun h => ex ⟨e, h⟩
    obtain ⟨i, hi⟩ := ex
    have big : ∀ {e}, y e = (2 * m + 1 : ℤ) → t e = m + 1 := fun {e} h => (hr e).2 (m + 1) (by omega) (by omega) (by simp only [y] at h; push_cast at *; linear_combination h)
    have mid : ∀ {e}, y e = (2 * m : ℤ) → t e = m := fun {e} h => (hr e).2 m (by omega) (by omega) (by simp only [y] at h; push_cast at *; linear_combination h)
    have nn : ¬ (y (i + 1) = (2 * m : ℤ) ∧ y (i + 2) = (2 * m : ℤ)) := fun ⟨h1, h2⟩ => by
      have b := big hi
      have m1 := mid h1
      have m2 := mid h2
      fin_cases i
      · exact ht.1 ⟨b, m1, m2⟩
      · exact ht.2.1 ⟨b, m1, m2⟩
      · exact ht.2.2 ⟨b, m1, m2⟩
    have ysi := ys i
    have cov : ∀ {Q : Fin 3 → Prop} {o}, Q (o + 1) → Q (o + 2) → ∀ e, e ≠ o → Q e := fun {Q o} a b e eo => by
      rcases three_cov o e with rfl | rfl | rfl <;> [exact absurd rfl eo; exact a; exact b]
    have i0 : y i ≠ (2 * m : ℤ) := by rw [hi]; exact ne
    have s12 : y (i + 1) = (2 * m : ℤ) → y (i + 2) = (2 * m : ℤ) := fun h => by push_cast at *; linear_combination ysi - hi - h - 2 * pz
    have s21 : y (i + 2) = (2 * m : ℤ) → y (i + 1) = (2 * m : ℤ) := fun h => by push_cast at *; linear_combination ysi - hi - h - 2 * pz
    have h1 : y (i + 1) ≠ (2 * m : ℤ) := fun h => nn ⟨h, s12 h⟩
    have h2 : y (i + 2) ≠ (2 * m : ℤ) := fun h => nn ⟨s21 h, h⟩
    by_cases a : y (i + 1) = (2 * m + 1 : ℤ)
    · refine use (i + 2) (fun b => ?_) (cov (by rw [f21]; exact i0) (by rw [f22]; exact h1))
      exact cast_ne (p := p) 0 2 (by omega) (by omega) (by push_cast at *; linear_combination ysi - hi - a - b - 2 * pz)
    · exact use (i + 1) a (cov (by rw [f11]; exact h2) (by rw [f12]; exact i0))

end

end MetricDimension
