import Covers.Babai

/-!
# Sizes of the distance classes, and the bound that improves with the diameter

With `k i` the number of vertices at distance `i`, the sequence is log-concave and rises up to
half the diameter.  So the largest class is at most `k (i-1)` times the `i`-th root of its size.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a shortest path there is a vertex at each intermediate distance. -/
lemma exists_between (hc : G.Connected) {x y : V} {m : ℕ} (hm : m ≤ G.dist x y) :
    ∃ z, G.dist x z = m ∧ G.dist z y = G.dist x y - m := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x y
  have a1 : G.dist x (w.getVert m) ≤ m := (SimpleGraph.dist_le (w.take m)).trans (by simp)
  have a2 : G.dist (w.getVert m) y ≤ G.dist x y - m :=
    (SimpleGraph.dist_le (w.drop m)).trans (by simp [hw])
  have a3 := hc.dist_triangle (u := x) (v := w.getVert m) (w := y)
  exact ⟨w.getVert m, by omega, by omega⟩

section
variable {p : ℕ → ℕ → ℕ} (hd : IsDistanceRegular G)
  (hp : ∀ x y i, (univ.filter (fun z => G.Adj x z ∧ G.dist z y = i)).card = p (G.dist x y) i)
include hp

lemma adj_dist (hc : G.Connected) {x z : V} (h : G.Adj x z) (y : V) :
    G.dist x y ≤ G.dist z y + 1 ∧ G.dist z y ≤ G.dist x y + 1 := by
  have h3 := hc.dist_triangle (u := x) (v := z) (w := y)
  have h4 := hc.dist_triangle (u := z) (v := x) (w := y)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at h3
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h.symm] at h4
  omega

/-- `c_i ≤ b_j` when `i + j` is at most the diameter. -/
lemma c_le_b (hc : G.Connected) {x y : V} {i j : ℕ} (h : G.dist x y = (i + 1) + j) :
    p (i + 1) i ≤ p j (j + 1) := by
  obtain ⟨z, h1, h2⟩ := exists_between hc (x := x) (y := y) (m := i + 1) (by omega)
  have h3 : G.dist z y = j := by omega
  have h4 : G.dist z x = i + 1 := by rw [G.dist_comm]; exact h1
  have e1 := hp z x i
  have e2 := hp z y (j + 1)
  rw [h4] at e1; rw [h3] at e2
  rw [← e1, ← e2]
  refine card_le_card fun t ht => ?_
  simp only [mem_filter, mem_univ, true_and] at ht ⊢
  have a1 := adj_dist hp hc ht.1 y
  have a2 := hc.dist_triangle (u := x) (v := t) (w := y)
  rw [G.dist_comm (u := x) (v := t)] at a2
  exact ⟨ht.1, by omega⟩

lemma c_mono (hc : G.Connected) {x y : V} {i : ℕ} (h : G.dist x y = i + 2) :
    p (i + 1) i ≤ p (i + 2) (i + 1) := by
  obtain ⟨z, h1, h2⟩ := exists_between hc (x := x) (y := y) (m := i + 1) (by omega)
  obtain ⟨u, h3, h4⟩ := exists_between hc (x := x) (y := y) (m := 1) (by omega)
  have h5 : G.dist y u = i + 1 := by rw [G.dist_comm]; omega
  have e1 := hp y u i
  have e2 := hp y x (i + 1)
  rw [h5] at e1; rw [G.dist_comm, h] at e2
  rw [← e1, ← e2]
  refine card_le_card fun t ht => ?_
  simp only [mem_filter, mem_univ, true_and] at ht ⊢
  have a1 := adj_dist hp hc ht.1 x
  have a2 := hc.dist_triangle (u := t) (v := u) (w := x)
  rw [G.dist_comm (u := u) (v := x)] at a2
  rw [G.dist_comm (u := y) (v := x)] at a1
  exact ⟨ht.1, by omega⟩

lemma b_mono (hc : G.Connected) {x y : V} {i : ℕ} (h : G.dist x y = i + 1) :
    p (i + 1) (i + 2) ≤ p i (i + 1) := by
  obtain ⟨u, h3, h4⟩ := exists_between hc (x := x) (y := y) (m := 1) (by omega)
  have h5 : G.dist y u = i := by rw [G.dist_comm]; omega
  have e1 := hp y u (i + 1)
  have e2 := hp y x (i + 2)
  rw [h5] at e1; rw [G.dist_comm, h] at e2
  rw [← e1, ← e2]
  refine card_le_card fun t ht => ?_
  simp only [mem_filter, mem_univ, true_and] at ht ⊢
  have a1 := adj_dist hp hc ht.1 u
  have a2 := hc.dist_triangle (u := t) (v := u) (w := x)
  rw [G.dist_comm (u := u) (v := x)] at a2
  exact ⟨ht.1, by omega⟩

include hd in
/-- `k_{i+1} c_{i+1} = k_i b_i`. -/
lemma k_step {x y : V} {i : ℕ} (h : G.dist x y = i + 1) :
    (sph G (i + 1) x).card * p (i + 1) i = (sph G i x).card * p i (i + 1) := by
  obtain ⟨z, h1, h2⟩ := exists_between hd.1 (x := x) (y := y) (m := i) (by omega)
  have := double_count hd (i := i) (j := 1) h h1
  rw [N_comm, N_one hp, N_comm, N_one hp, G.dist_comm, h, G.dist_comm, h1] at this
  exact this

lemma b_pos (hc : G.Connected) {x y : V} {i : ℕ} (h : G.dist x y = i + 1) : 0 < p i (i + 1) := by
  obtain ⟨z, h1, h2⟩ := exists_between hc (x := x) (y := y) (m := i) (by omega)
  have e := hp z x (i + 1)
  rw [G.dist_comm, h1] at e
  rw [← e, card_pos]
  refine ⟨y, ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  rw [← SimpleGraph.dist_eq_one_iff_adj, G.dist_comm (u := y)]
  omega

end

lemma sph_pos {x y : V} {i : ℕ} (h : G.dist x y = i) : 0 < (sph G i x).card :=
  card_pos.mpr ⟨y, by simpa using h⟩

/-- Log-concavity. -/
lemma k_concave (hd : IsDistanceRegular G) {x y : V} {i : ℕ} (h : G.dist x y = i + 2) :
    (sph G (i + 2) x).card * (sph G i x).card ≤ (sph G (i + 1) x).card ^ 2 := by
  obtain ⟨hc, p, hp⟩ := id hd
  obtain ⟨z, h1, -⟩ := exists_between hc (x := x) (y := y) (m := i + 1) (by omega)
  have e1 := k_step hd hp h
  have e2 := k_step hd hp h1
  have a1 := c_mono hp hc h
  have a2 := b_mono hp hc h1
  have a3 := c_pos hp hc (i := i + 1) h
  have a4 := b_pos hp hc h1
  have a5 := Nat.mul_le_mul a2 a1
  refine Nat.le_of_mul_le_mul_right (c := p (i + 2) (i + 1) * p i (i + 1)) ?_ (by positivity)
  calc _ = ((sph G (i + 2) x).card * p (i + 2) (i + 1)) * ((sph G i x).card * p i (i + 1)) := by ring
    _ = (sph G (i + 1) x).card ^ 2 * (p (i + 1) (i + 2) * p (i + 1) i) := by rw [e1, ← e2]; ring
    _ ≤ (sph G (i + 1) x).card ^ 2 * (p i (i + 1) * p (i + 2) (i + 1)) := Nat.mul_le_mul_left _ a5
    _ = _ := by ring

/-- `k_{i+1}^i ≤ k_i^{i+1}`. -/
lemma k_root (hd : IsDistanceRegular G) {x : V} (i : ℕ) :
    ∀ {y : V}, G.dist x y = i + 1 → (sph G (i + 1) x).card ^ i ≤ (sph G i x).card ^ (i + 1) := by
  induction i with
  | zero => intro y _; simpa using sph_pos (G := G) (x := x) (y := x) (by simp)
  | succ i ih =>
    intro y h
    obtain ⟨z, h1, -⟩ := exists_between hd.1 (x := x) (y := y) (m := i + 1) (by omega)
    have a1 := ih h1
    have a2 := Nat.pow_le_pow_left (k_concave hd h) (i + 1)
    have a3 := sph_pos h1
    rw [mul_pow] at a2
    refine Nat.le_of_mul_le_mul_right (c := (sph G (i + 1) x).card ^ i) ?_ (by positivity)
    calc _ ≤ (sph G (i + 2) x).card ^ (i + 1) * (sph G i x).card ^ (i + 1) := Nat.mul_le_mul_left _ a1
      _ ≤ _ := a2
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- The classes grow up to half the diameter. -/
lemma k_rise (hd : IsDistanceRegular G) {u w : V} {i : ℕ} (h : 2 * i + 1 ≤ G.dist u w) :
    (sph G i u).card ≤ (sph G (i + 1) u).card := by
  obtain ⟨hc, p, hp⟩ := id hd
  obtain ⟨y, h1, -⟩ := exists_between hc h
  obtain ⟨z, h2, -⟩ := exists_between hc (x := u) (y := w) (m := i + 1) (by omega)
  have a1 := c_le_b hp hc (i := i) (j := i) (h1.trans (by ring))
  have a2 := k_step hd hp h2
  have a3 := b_pos hp hc h2
  refine Nat.le_of_mul_le_mul_right (c := p i (i + 1)) ?_ a3
  rw [← a2]; exact Nat.mul_le_mul_left _ a1

/-- The largest class: its index can be taken at least `m` when `2 m - 1` is at most the
diameter. -/
lemma exists_largest (hd : IsDistanceRegular G) {u w : V} {D m : ℕ} (hD : ∀ x y, G.dist x y ≤ D)
    (huw : G.dist u w = D) (hm : 2 * m ≤ D + 1) :
    ∃ i, m ≤ i ∧ i ≤ D ∧ ∀ j x, (sph G j x).card ≤ (sph G i u).card := by
  have rise : ∀ n, n ≤ m → (sph G (m - n) u).card ≤ (sph G m u).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      refine le_trans ?_ (ih (by omega))
      have := k_rise hd (u := u) (w := w) (i := m - (n + 1)) (by omega)
      rwa [show m - (n + 1) + 1 = m - n by omega] at this
  obtain ⟨i, hi, hmax⟩ := exists_max_image (Icc m D) (fun i => (sph G i u).card)
    ⟨m, by simp; omega⟩
  rw [mem_Icc] at hi
  refine ⟨i, hi.1, hi.2, fun j x => ?_⟩
  rw [sph_const hd j x u]
  rcases le_total m j with h | h
  · rcases le_or_gt j D with h' | h'
    · exact hmax j (by simp [h, h'])
    · have : sph G j u = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro z hz
        have := hD u z; rw [mem_sph] at hz; omega
      rw [this]; simp
  · have := rise (m - j) (by omega)
    rw [show m - (m - j) = j by omega] at this
    exact this.trans (hmax m (by simp; omega))

lemma sph_add_le {x : V} {i j : ℕ} (h : i ≠ j) :
    (sph G i x).card + (sph G j x).card ≤ Fintype.card V := by
  rw [← card_union_of_disjoint]
  · exact card_le_univ _
  · rw [disjoint_left]; intro z h1 h2; rw [mem_sph] at h1 h2; exact h (h1.symm.trans h2)

/-- If `M^i ≤ C^(i+1) R^(i+1)` then `M / R ≤ C M^(1/(i+1))`. -/
lemma root_bound {M R C : ℝ} {i m : ℕ} (hm : 1 ≤ m) (hi : m ≤ i + 1) (hM : 1 ≤ M) (hR : 0 < R)
    (hC : 0 ≤ C) (h : M ^ i ≤ (C * R) ^ (i + 1)) : M / R ≤ C * M ^ ((1 : ℝ) / m) := by
  have hM0 : 0 ≤ M := by linarith
  have h1 : M ^ (i + 1) ≤ M * (C * R) ^ (i + 1) := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left h hM0
  have h2 : M ≤ M ^ ((1 : ℝ) / (i + 1 : ℕ)) * (C * R) := by
    refine le_of_pow_le_pow_left₀ (n := i + 1) (by omega) (by positivity) ?_
    rw [mul_pow, ← Real.rpow_natCast (M ^ _), ← Real.rpow_mul hM0, one_div,
      inv_mul_cancel₀ (by positivity), Real.rpow_one]
    exact h1
  have h3 : M ^ ((1 : ℝ) / (i + 1 : ℕ)) ≤ M ^ ((1 : ℝ) / m) := by
    refine Real.rpow_le_rpow_of_exponent_le hM ?_
    have : (0 : ℝ) < m := by exact_mod_cast hm
    exact one_div_le_one_div_of_le this (by exact_mod_cast hi)
  rw [div_le_iff₀ hR]
  calc M ≤ _ := h2
    _ ≤ M ^ ((1 : ℝ) / m) * (C * R) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

/-- From a bound on the largest class to a resolving set. -/
lemma finish (hd : IsDistanceRegular G) (hp : IsPrimitive G) {D m M : ℕ} {C : ℝ} (hD1 : 1 ≤ D)
    (hD : ∀ x y, G.dist x y ≤ D) (hM : ∀ i x, (sph G i x).card ≤ M) (hv : M < Fintype.card V)
    (hC : 0 ≤ C) (h : (M : ℝ) / (Fintype.card V - M) ≤ C * (M : ℝ) ^ ((1 : ℝ) / m)) :
    ∃ S : Finset V, Resolves G S ∧ (S.card : ℝ) <
      2 * D * (1 + C * (Fintype.card V : ℝ) ^ ((1 : ℝ) / m)) * Real.log (Fintype.card V) + 1 := by
  obtain ⟨S, h1, h2⟩ := babai hd hp hD1 hD hM hv
  refine ⟨S, h1, h2.trans_le ?_⟩
  have hMv : (M : ℝ) < Fintype.card V := by exact_mod_cast hv
  have hpos : (0 : ℝ) < Fintype.card V - M := by linarith
  have h3 : (Fintype.card V : ℝ) / (Fintype.card V - M) = 1 + M / (Fintype.card V - M) := by
    field_simp; ring
  have h4 : (M : ℝ) ^ ((1 : ℝ) / m) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / m) :=
    Real.rpow_le_rpow (by positivity) hMv.le (by positivity)
  have hlog : 0 ≤ Real.log (Fintype.card V) := Real.log_natCast_nonneg _
  rw [h3]
  have h5 := h.trans (mul_le_mul_of_nonneg_left h4 hC)
  gcongr

/-- **Metric dimension and diameter.**  A primitive distance-regular graph with `v` vertices and
diameter `D` has a resolving set with fewer than `2 D (1 + v^(1/m)) log v + 1` vertices, for
every `m ≥ 1` with `2 m ≤ D + 1`. -/
theorem metric_dimension_diameter (hd : IsDistanceRegular G) (hp : IsPrimitive G) {D m : ℕ}
    (hD : ∀ x y, G.dist x y ≤ D) (hD' : ∃ x y, G.dist x y = D) (hm1 : 1 ≤ m)
    (hm : 2 * m ≤ D + 1) :
    ∃ S : Finset V, Resolves G S ∧ (S.card : ℝ) <
      2 * D * (1 + (Fintype.card V : ℝ) ^ ((1 : ℝ) / m)) * Real.log (Fintype.card V) + 1 := by
  obtain ⟨u, w, huw⟩ := hD'
  obtain ⟨i, h1, h2, h3⟩ := exists_largest hd hD huw hm
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨y, hy, -⟩ := exists_between hd.1 (x := u) (y := w) (m := i + 1) (by omega)
  obtain ⟨z, hz, -⟩ := exists_between hd.1 (x := u) (y := w) (m := i) (by omega)
  have h4 := k_root hd i hy
  have h5 := sph_add_le (G := G) (x := u) (i := i + 1) (j := i) (by omega)
  have h6 := sph_pos hz
  have h7 := sph_pos hy
  have h5' : ((sph G i u).card : ℝ) ≤ Fintype.card V - (sph G (i + 1) u).card := by
    have : ((sph G (i + 1) u).card : ℝ) + (sph G i u).card ≤ Fintype.card V := by exact_mod_cast h5
    linarith
  have h6' : (0 : ℝ) < (sph G i u).card := by exact_mod_cast h6
  have := finish hd hp (D := D) (m := m) (C := 1) (by omega) hD h3 (by omega) zero_le_one
    (root_bound hm1 h1 (by exact_mod_cast h7) (by linarith) zero_le_one (by
      rw [one_mul]
      calc ((sph G (i + 1) u).card : ℝ) ^ i ≤ ((sph G i u).card : ℝ) ^ (i + 1) := by exact_mod_cast h4
        _ ≤ _ := pow_le_pow_left₀ h6'.le h5' _))
  simpa using this

end Covers
