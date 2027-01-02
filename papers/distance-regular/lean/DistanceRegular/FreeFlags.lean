import DistanceRegular.FreeFamilies
/-! # Flag graphs of projective planes and of generalised hexagons of order `(s, s)`, `s` odd -/
namespace DistanceRegular.Free
open Finset Matrix
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {b c : ℕ → ℕ}

/-- **From involutions to groups.** If every automorphism of order two (or one) fixes a vertex, no group of
even order acts on the graph without fixed points; so the graph is not a Cayley graph when its number of
vertices is even. -/
theorem no_free_group [Nonempty V] (hfix : ∀ σ : G ≃g G, (∀ v, σ (σ v) = v) → ∃ v, σ v = v)
    {H : Type*} [Group H] [Finite H] (φ : H →* (G ≃g G)) (hfree : ∀ h v, φ h v = v → h = 1) :
    Odd (Nat.card H) := by
  by_contra ho
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 2
    (even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 ho))
  have h2 : x * x = 1 := by rw [← pow_two, ← hx, pow_orderOf_eq_one]
  obtain ⟨v, hv⟩ := hfix (φ x) fun v => by
    have := congrArg (fun f : G ≃g G => f v) (φ.map_mul x x)
    rw [h2, map_one] at this
    exact this.symm
  rw [hfree x v hv, orderOf_one] at hx
  exact absurd hx (by norm_num)

/-- The vertices at distance `i` from their image. -/
noncomputable def moved (σ : G ≃g G) (i : ℕ) : Finset V := {v | G.dist v (σ v) = i}

/-- **Moving one step in.** If `c (i+2) = 1` and `c (i+1) ≠ 0`, a vertex at distance `i + 2` from its image
under an involution has a neighbour at distance `i` from its image, and each such neighbour serves at
most `b i` vertices. -/
theorem IsDRG.moved_le (h : IsDRG G b c) (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v) {i : ℕ}
    (c2 : c (i + 2) = 1) (c1 : c (i + 1) ≠ 0) : #(moved σ (i + 2)) ≤ b i * #(moved σ i) := by
  have sub : moved σ (i + 2) ⊆ (moved σ i).biUnion
      fun u => {v | G.Adj u v ∧ G.dist (σ u) v = G.dist (σ u) u + 1} := by
    intro v hv
    have hv : G.dist v (σ v) = i + 2 := (mem_filter.1 hv).2
    have k1 := h.down (σ v) v
    rw [SimpleGraph.dist_comm, hv, c2] at k1
    obtain ⟨u, hu⟩ := card_pos.1 (k1 ▸ Nat.one_pos)
    obtain ⟨-, a1, d1⟩ := mem_filter.1 hu
    have d1 : G.dist u (σ v) = i + 1 := by rw [SimpleGraph.dist_comm]; omega
    have k2 := h.down u (σ v)
    rw [d1] at k2
    obtain ⟨z, hz⟩ := card_pos.1 (k2 ▸ Nat.pos_of_ne_zero c1)
    obtain ⟨-, a2, d2⟩ := mem_filter.1 hz
    have dz : G.dist v z = i + 1 := by
      have t1 := h.conn.dist_triangle (u := v) (v := u) (w := z)
      have t2 := h.conn.dist_triangle (u := v) (v := z) (w := σ v)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 a1] at t1
      rw [SimpleGraph.dist_eq_one_iff_adj.2 a2.symm, hv] at t2
      omega
    have ds : G.dist v (σ u) = i + 1 := by
      have := σ.dist_eq u (σ v)
      rw [h2, d1, SimpleGraph.dist_comm] at this; exact this
    have k3 := h.down v (σ v)
    rw [hv, c2] at k3
    have e : z = σ u := card_le_one.1 k3.le z (mem_filter.2 ⟨mem_univ _, a2, by omega⟩) (σ u)
      (mem_filter.2 ⟨mem_univ _, σ.map_rel_iff.2 a1, by omega⟩)
    rw [e] at d2
    exact mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_univ _, by omega⟩, mem_filter.2 ⟨mem_univ _, a1.symm, by
      rw [SimpleGraph.dist_comm, ds, SimpleGraph.dist_comm]; omega⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine (sum_congr rfl fun u hu => ?_).le
  rw [h.up, SimpleGraph.dist_comm, (mem_filter.1 hu).2]

/-- A sum over all vertices, sorted by the distance to the image. -/
theorem IsDRG.sum_moved (h : IsDRG G b c) (σ : G ≃g G) {d : ℕ} (hd : b d = 0) (g : ℕ → ℤ) :
    ∑ v, g (G.dist v (σ v)) = ∑ i ∈ range (d + 1), #(moved σ i) * g i := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (d + 1)) (g := fun v => G.dist v (σ v))
    (fun v _ => mem_range.2 (Nat.lt_succ_of_le (h.dist_le hd _ _)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl (g := fun _ => g i) fun v hv => by rw [(mem_filter.1 hv).2], sum_const, nsmul_eq_mul]
  rfl

theorem moved_zero (h : G.Connected) {σ : G ≃g G} (h1 : ∀ v, σ v ≠ v) : #(moved σ 0) = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun v _ e => h1 v (h.dist_eq_zero_iff.1 e).symm)

/-- If `T * T` is divisible by a prime `p`, so is the trace of `T`. -/
theorem dvd_trace {p : ℕ} [Fact p.Prime] (T C : Matrix V V ℤ) {s : ℤ} (hs : (p : ℤ) ∣ s)
    (h : T * T = s • C) : (p : ℤ) ∣ T.trace := by
  have n : IsNilpotent (T.map (Int.castRingHom (ZMod p))) := ⟨2, by
    rw [pow_two, ← Matrix.map_mul, h]
    ext x y
    change (((s • C) x y : ℤ) : ZMod p) = 0
    rw [Matrix.smul_apply, smul_eq_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hs.mul_right _⟩
  have := (Matrix.isNilpotent_trace_of_isNilpotent n).eq_zero
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← this, Matrix.trace, Matrix.trace]
  push_cast; rfl

/-! ### Projective planes -/

/-- Coefficients of `c₃ · M` as a polynomial in the adjacency matrix, for the array `hexB s 1, hexC 1`. -/
def plR (s : ℤ) (q : ℕ → ℤ) : ℕ → ℤ := fun j =>
  four (2 * (q 0 - 2 * s * q 2) + q 3 * (s - 1) * (2 * s))
    (2 * (q 1 - (s - 1) * q 2) + q 3 * (- (2 * s) + (s - 1) * (s - 1) - s))
    (2 * q 2 + q 3 * (-2 * (s - 1))) (q 3) j

/-- **Flag graphs of projective planes.** A distance-regular graph with array `{2s, s, s; 1, 1, 2}`,
`s > 1` odd: every automorphism of order two fixes a vertex. -/
theorem plane_flags {s : ℕ} (h : IsDRG G (hexB s 1) (hexC 1)) (hs : Odd s) (hs1 : 1 < s)
    (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v) : ∃ v, σ v = v := by
  by_contra hc
  push Not at hc
  have hN : Odd (((s^2 + s*1 + 1^2) * (s^2*1^2 + s*1 + 1) : ℕ) : ℤ) := by
    obtain ⟨u, rfl⟩ := hs
    exact ⟨8*u^4 + 24*u^3 + 30*u^2 + 18*u + 4, by push_cast; ring⟩
  have tr := free_sum σ h2 hc hN (hex_sq h)
  rw [h.sum_moved σ (d := 3) rfl] at tr
  have m0 := moved_zero h.conn hc
  have m2 : #(moved σ 2) = 0 := by
    have := h.moved_le σ h2 (i := 0) rfl (by simp [four])
    rw [m0] at this; simpa using this
  have hs' : (1 : ℤ) < s := by exact_mod_cast hs1
  have m1 : #(moved σ 1) = 0 := by
    simp only [sum_range_succ, range_zero, sum_empty, m0, m2, hexQ, four] at tr
    push_cast at tr
    have a : (0 : ℤ) < (s - 1) * (s^2 + s + 1) := mul_pos (by linarith) (by positivity)
    have : (#(moved σ 1) : ℤ) * ((s - 1) * (s^2 + s + 1)) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 this).resolve_right a.ne'
  have size : ∀ v : V, (Fintype.card V : ℤ) = s^3 + 2*s^2 + 2*s + 1 := by
    intro v
    have := h.mat_mul (d := 3) rfl 4 (plR s fun _ => 1) (e := 2) (by norm_num) (g := fun _ => 1)
      (g' := fun _ => 1) (g'' := fun _ => (s : ℤ)^3 + 2*s^2 + 2*s + 1)
      (by intro i hi; interval_cases i <;> simp [sum_range_succ, op, plR, four] <;> ring)
      (by intro i hi; interval_cases i <;> simp [sum_range_succ, op, plR, four] <;> ring)
    simpa [mat, Matrix.mul_apply] using congrFun (congrFun this v) v
  obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hps' : (p : ℤ) ∣ s := by exact_mod_cast hps
  let g : ℕ → ℤ := four (-2 * s) (-s) 1 2
  let g2 : ℕ → ℤ := four (6*s*(s + 1)) (5*s^2 + 2*s - 1) (4*s^2 - 5*s - 5) (4*(s^2 - 2*s - 2))
  have sq := h.mat_mul (d := 3) rfl 4 (plR s g) (e := 2) (by norm_num) (g := g)
      (g' := g) (g'' := fun i => s * g2 i)
      (by intro i hi; interval_cases i <;> simp [sum_range_succ, op, plR, four, g] <;> ring)
      (by intro i hi; interval_cases i <;> simp [sum_range_succ, op, plR, four, g, g2] <;> ring)
  have tt := dvd_trace (p := p) (Matrix.of fun x y => g (G.dist x (σ y))) (mat G g2) hps' (by
    ext x y
    have := congrFun (congrFun sq x) y
    simp only [Matrix.mul_apply, mat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    rw [← this]
    refine Fintype.sum_equiv σ.toEquiv _ _ fun z => ?_
    have := σ.dist_eq z (σ y)
    rw [h2] at this
    change _ = g (G.dist x (σ z)) * g (G.dist (σ z) y)
    rw [this])
  have tr2 : (Matrix.of fun x y => g (G.dist x (σ y))).trace = 2 * Fintype.card V := by
    have n3 : (#(moved σ 3) : ℤ) = Fintype.card V := by
      have := h.sum_moved σ (d := 3) rfl (fun _ => 1)
      simp only [sum_range_succ, range_zero, sum_empty, m0, m1, m2] at this
      simpa using this.symm
    change ∑ v, g (G.dist v (σ v)) = _
    rw [h.sum_moved σ (d := 3) rfl]
    simp only [sum_range_succ, range_zero, sum_empty, m0, m1, m2, n3, g, four]
    ring
  obtain ⟨v⟩ := h.conn.nonempty
  rw [tr2, size v] at tt
  have : (p : ℤ) ∣ 2 := by
    have e : (2 : ℤ) = 2 * ((s : ℤ)^3 + 2*s^2 + 2*s + 1) - s * (2*s^2 + 4*s + 4) := by ring
    rw [e]; exact dvd_sub tt (hps'.mul_right _)
  have p2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast this)
  subst p2
  exact Nat.not_even_iff_odd.2 hs (even_iff_two_dvd.2 hps)

/-! ### Flags of generalised hexagons -/

/-- A function on `{0,…,6}` given by its values. -/
def seven {α : Type*} [Zero α] (a b c d e f g : α) : ℕ → α
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => 0

abbrev flB (s : ℕ) : ℕ → ℕ := seven (2 * s) s s s s s 0
abbrev flC : ℕ → ℕ := seven 0 1 1 1 1 1 2

def flQ (s : ℤ) : ℕ → ℤ := seven (3*s^6 - 4*s^5 + 5*s^4 - 4*s^3 + 3*s^2)
  (-2*s^5 + 3*s^4 - 3*s^3 + 2*s^2) (s^4 - 2*s^3 + s^2) (-s^4 + s) (2*s^3 - s^2 + 2*s)
  (s^3 - 3*s^2 + 3*s - 1) (-2*s^2 + 4*s - 2)

def flR (s : ℤ) : ℕ → ℤ := seven
  (8*s^7 - 74*s^6 + 224*s^5 - 298*s^4 + 224*s^3 - 74*s^2 + 8*s)
  (4*s^7 - 76*s^6 + 376*s^5 - 728*s^4 + 728*s^3 - 376*s^2 + 76*s - 4)
  (-18*s^6 + 196*s^5 - 624*s^4 + 868*s^3 - 624*s^2 + 196*s - 18)
  (32*s^5 - 224*s^4 + 488*s^3 - 488*s^2 + 224*s - 32)
  (-28*s^4 + 128*s^3 - 194*s^2 + 128*s - 28) (12*s^3 - 36*s^2 + 36*s - 12) (-2*s^2 + 4*s - 2)

set_option maxHeartbeats 1600000 in
theorem fl_sq {s : ℕ} (h : IsDRG G (flB s) flC) :
    mat G (flQ s) * mat G (flQ s) = ((3 * s^2 * (s^4 + s^2 + 1) : ℕ) : ℤ) • mat G (flQ s) := by
  have := h.mat_mul (d := 6) rfl 7 (flR s) (e := 2) (by norm_num) (g := flQ s) (g' := flQ s)
    (g'' := fun i => ((3 * s^2 * (s^4 + s^2 + 1) : ℕ) : ℤ) * flQ s i)
    (by intro i hi; interval_cases i <;> simp [sum_range_succ, op, flR, flQ, seven] <;> ring)
    (by intro i hi; interval_cases i <;> simp [sum_range_succ, op, flR, flQ, seven] <;> ring)
  rw [this]; ext x y; simp [mat]

/-- **Flag graphs of generalised hexagons.** A distance-regular graph with array
`{2s, s, s, s, s, s; 1, 1, 1, 1, 1, 2}`, `s > 1` odd: every automorphism of order two fixes a vertex. -/
theorem hexagon_flags {s : ℕ} (h : IsDRG G (flB s) flC) (hs : Odd s) (hs1 : 1 < s)
    (σ : G ≃g G) (h2 : ∀ v, σ (σ v) = v) : ∃ v, σ v = v := by
  by_contra hc
  push Not at hc
  have hN : Odd ((3 * s^2 * (s^4 + s^2 + 1) : ℕ) : ℤ) := by
    rw [Int.odd_natCast]
    exact (Nat.odd_mul.2 ⟨by decide, hs.pow⟩).mul ((hs.pow.add_odd hs.pow).add_odd odd_one)
  have tr := free_sum σ h2 hc hN (fl_sq h)
  have tot := h.sum_moved σ (d := 6) rfl (fun _ => 1)
  rw [h.sum_moved σ (d := 6) rfl] at tr
  have m0 := moved_zero h.conn hc
  have m2 : #(moved σ 2) = 0 := by
    have := h.moved_le σ h2 (i := 0) rfl (by simp [seven])
    rw [m0] at this; simpa using this
  have m4 : #(moved σ 4) = 0 := by
    have := h.moved_le σ h2 (i := 2) rfl (by simp [seven])
    rw [m2] at this; simpa using this
  have m5 : (#(moved σ 5) : ℤ) ≤ s * #(moved σ 3) := by
    exact_mod_cast h.moved_le σ h2 (i := 3) rfl (by simp [seven])
  have hs' : (1 : ℤ) < s := by exact_mod_cast hs1
  have := h.conn.nonempty
  have n0 : (0 : ℤ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  simp only [sum_range_succ, range_zero, sum_empty, m0, m2, m4, flQ, seven] at tr tot
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at tot
  push_cast at tr tot
  obtain ⟨r, hr⟩ : ∃ r : ℤ, (s : ℤ) = r + 1 := ⟨s - 1, by ring⟩
  have r0 : 0 < r := by linarith
  have p1 : (0 : ℤ) ≤ #(moved σ 1) := by positivity
  have p3 : (0 : ℤ) ≤ #(moved σ 3) := by positivity
  have p6 : (0 : ℤ) ≤ #(moved σ 6) := by positivity
  generalize (#(moved σ 1) : ℤ) = a1 at *
  generalize (#(moved σ 3) : ℤ) = a3 at *
  generalize (#(moved σ 5) : ℤ) = a5 at *
  generalize (#(moved σ 6) : ℤ) = a6 at *
  rw [hr] at tr m5
  have t5 : 0 ≤ r^3 * ((r + 1) * a3 - a5) := mul_nonneg (by positivity) (by linarith)
  have q1 : 0 ≤ a1 * (r * (r + 1)^2 * (2*r^2 + 3*r + 3)) := by positivity
  have q3 : 0 ≤ a3 * (3 * r * (r + 1)^2) := by positivity
  have q6 : 0 ≤ a6 * (2 * r^2) := by positivity
  have sum0 : a1 * (r * (r + 1)^2 * (2*r^2 + 3*r + 3)) + a3 * (3 * r * (r + 1)^2) + a6 * (2 * r^2) +
      r^3 * ((r + 1) * a3 - a5) = 0 := by linear_combination -tr
  have z1 : a1 = 0 := (mul_eq_zero.1 (show a1 * (r * (r + 1)^2 * (2*r^2 + 3*r + 3)) = 0 by
    linarith)).resolve_right (by positivity)
  have z3 : a3 = 0 := (mul_eq_zero.1 (show a3 * (3 * r * (r + 1)^2) = 0 by
    linarith)).resolve_right (by positivity)
  have z6 : a6 = 0 := (mul_eq_zero.1 (show a6 * (2 * r^2) = 0 by
    linarith)).resolve_right (by positivity)
  rw [z3, mul_zero] at m5
  linarith

end DistanceRegular.Free
