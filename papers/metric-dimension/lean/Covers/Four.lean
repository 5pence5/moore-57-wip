import Covers.Growth

/-!
# Diameter four

In a primitive distance-regular graph of diameter four, the largest class misses at least
`k_2^(2/3) / 6` vertices.  Together with `metric_dimension_diameter` this gives the cube-root
bound for every primitive distance-regular graph of diameter at least four.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Covers

/-- The arithmetic for diameter four. -/
lemma four_arith {k α b c2 t c4 b3 k2 k3 k4 P R : ℝ} (hk : k = 1 + α + b) (hα : 0 ≤ α)
    (hb : k + 1 ≤ 3 * b) (hc2 : 1 ≤ c2) (hc2b : c2 ≤ b) (hc4 : c4 + t = k)
    (hk4 : 1 ≤ k4) (hk3 : 1 ≤ k3) (e4 : k4 * c4 = k3 * b3) (hR : b * t ≤ c2 * R) (hkR : k3 ≤ R)
    (hP : c2 * P + α * t + k = t ^ 2 + c4 * b3) (e2 : k2 * c2 = k * b)
    (hP1 : P = 0 ∨ 1 ≤ P ∧ k2 ≤ k4 * P ∧ P ≤ k4) (ht : t = 0 ∨ 1 ≤ t ∧ k ≤ k4 * t)
    (hQ : t = 0 → P = 0 → k3 ≤ k4 ^ 2) : k ^ 4 ≤ 216 * c2 ^ 2 * R ^ 3 := by
  have hb0 : 0 < b := by linarith
  have hk1 : 1 ≤ k := by linarith
  have hR0 : 1 ≤ R := hk3.trans hkR
  have t0 : 0 ≤ t := by rcases ht with h | h <;> linarith
  have P0 : 0 ≤ P := by rcases hP1 with h | h <;> linarith
  -- the case of a class of size about `k² / c2`
  have big : k ^ 2 ≤ 8 * c2 * R → k ^ 4 ≤ 216 * c2 ^ 2 * R ^ 3 := by
    intro h
    have h1 : (k ^ 2) ^ 3 ≤ (8 * c2 * R) ^ 3 := pow_le_pow_left₀ (by positivity) h 3
    have h2 : c2 ≤ k - 1 := by linarith
    have h3 : c2 * k ^ 4 * 512 ≤ 216 * (512 * (c2 ^ 3 * R ^ 3)) := by
      have h4 : 512 * c2 ≤ 216 * k ^ 2 := by nlinarith [sq_nonneg (k - 1)]
      have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ k ^ 4 by positivity)
      nlinarith
    have h6 : c2 * k ^ 4 ≤ c2 * (216 * c2 ^ 2 * R ^ 3) := by nlinarith
    exact le_of_mul_le_mul_left h6 (by linarith)
  have hkt : k * t ≤ 3 * (c2 * R) := by nlinarith
  rcases le_or_gt t (k / 2) with h | h
  · have hc : k / 2 ≤ c4 := by linarith
    have e5 : k4 * k ^ 2 ≤ 4 * (k3 * (c4 * b3)) := by
      have h1 : (k / 2) ^ 2 ≤ c4 ^ 2 := pow_le_pow_left₀ (by positivity) hc 2
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ k4 by linarith)
      have h3 : k3 * (c4 * b3) = k4 * c4 ^ 2 := by linear_combination -c4 * e4
      rw [h3]; nlinarith
    rcases ht with ht | ⟨ht, hk4t⟩
    · subst ht
      have hck : c4 = k := by linarith
      subst hck
      rcases hP1 with hP0 | ⟨hP1, hP2, hP3⟩
      · have hb3 : b3 = 1 := by
          have : c4 * (b3 - 1) = 0 := by rw [hP0] at hP; linarith
          rcases mul_eq_zero.mp this with h | h <;> linarith
        have h1 := hQ rfl hP0
        rw [hb3, mul_one] at e4
        have h2 : c4 ≤ k4 := by
          rw [← e4, sq] at h1; exact le_of_mul_le_mul_left h1 (by linarith)
        apply big
        nlinarith
      · rcases le_or_gt (c2 * P) c4 with h1 | h1
        · have h2 : b3 ≤ 2 := by
            have : c4 * b3 ≤ c4 * 2 := by nlinarith
            exact le_of_mul_le_mul_left this (by linarith)
          have h3 : k4 * c4 ≤ 2 * k3 := by rw [e4]; nlinarith
          have h4 : k2 ≤ k4 ^ 2 := by nlinarith
          have h5 : (k4 * c4) ^ 2 ≤ (2 * k3) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
          have h6 : c4 * (c4 / 3) ≤ c2 * k4 ^ 2 := by nlinarith
          have h7 : c4 ^ 4 ≤ 12 * c2 * k3 ^ 2 := by
            have a := mul_le_mul_of_nonneg_right h6 (show 0 ≤ c4 ^ 2 by positivity)
            have b := mul_le_mul_of_nonneg_left h5 (show 0 ≤ c2 by linarith)
            nlinarith
          have h8 : k3 ^ 2 ≤ R ^ 3 := by
            calc k3 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by linarith) hkR 2
              _ ≤ R ^ 3 := pow_le_pow_right₀ hR0 (by norm_num)
          have h9 : c2 ≤ c2 ^ 2 := by nlinarith
          calc c4 ^ 4 ≤ 12 * c2 * k3 ^ 2 := h7
            _ ≤ 12 * c2 ^ 2 * R ^ 3 := by gcongr
            _ ≤ _ := by gcongr; norm_num
        · apply big
          have h2 : c4 * b3 ≤ 2 * (c2 * P) := by linarith
          have h3 : P * c4 ^ 2 ≤ P * (8 * c2 * k3) := by
            have a := mul_le_mul_of_nonneg_right hP3 (show 0 ≤ c4 ^ 2 by positivity)
            have b := mul_le_mul_of_nonneg_left h2 (show 0 ≤ k3 by linarith)
            nlinarith
          have h4 := le_of_mul_le_mul_left h3 (by linarith)
          nlinarith
    · have hcb : c4 * b3 ≤ c2 * P + 2 * (k * t) := by nlinarith
      rcases le_or_gt (c2 * P) (2 * (k * t)) with h1 | h1
      · have h2 : k4 * k ^ 2 ≤ 16 * (k3 * (k * t)) := by
          have := mul_le_mul_of_nonneg_left (hcb.trans (by linarith : _ ≤ 4 * (k * t)))
            (show 0 ≤ k3 by linarith)
          linarith
        have h3 : k4 * k ≤ 16 * (k3 * t) := by
          have : k * (k4 * k) ≤ k * (16 * (k3 * t)) := by nlinarith
          exact le_of_mul_le_mul_left this (by linarith)
        have h4 : k ^ 2 ≤ 16 * (k3 * t ^ 2) := by
          have a := mul_le_mul_of_nonneg_right h3 t0
          have b := mul_le_mul_of_nonneg_right hk4t (show 0 ≤ k by linarith)
          nlinarith
        have h5 : (k * t) ^ 2 ≤ (3 * (c2 * R)) ^ 2 := pow_le_pow_left₀ (by positivity) hkt 2
        calc k ^ 4 = k ^ 2 * k ^ 2 := by ring
          _ ≤ k ^ 2 * (16 * (k3 * t ^ 2)) := by gcongr
          _ = 16 * k3 * (k * t) ^ 2 := by ring
          _ ≤ 16 * R * (3 * (c2 * R)) ^ 2 := by gcongr
          _ = 144 * (c2 ^ 2 * R ^ 3) := by ring
          _ ≤ 216 * (c2 ^ 2 * R ^ 3) := by gcongr; norm_num
          _ = _ := by ring
      · have hPp : 0 < P := by
          have : 0 < c2 * P := by nlinarith
          exact (mul_pos_iff_of_pos_left (by linarith)).mp this
        have hP3 : P ≤ k4 := by rcases hP1 with h | ⟨_, _, h⟩ <;> linarith
        apply big
        have h3 : P * k ^ 2 ≤ P * (8 * c2 * k3) := by
          have a := mul_le_mul_of_nonneg_right hP3 (show 0 ≤ k ^ 2 by positivity)
          have b := mul_le_mul_of_nonneg_left (hcb.trans (by linarith : _ ≤ 2 * (c2 * P)))
            (show 0 ≤ k3 by linarith)
          nlinarith
        have h4 := le_of_mul_le_mul_left h3 hPp
        nlinarith
  · apply big
    nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A positive count bounds the class sizes. -/
lemma le_of_N_pos (hd : IsDistanceRegular G) {x y : V} {h i j : ℕ} (hy : G.dist x y = h)
    (hN : 0 < N G i j x y) :
    (sph G i x).card ≤ (sph G h x).card * N G i j x y ∧ N G i j x y ≤ (sph G j x).card := by
  obtain ⟨z, hz⟩ := card_pos.mp hN
  simp only [mem_filter, mem_univ, true_and] at hz
  constructor
  · rw [double_count hd hy hz.1]
    refine Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨y, ?_⟩)
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hy, by rw [G.dist_comm]; exact hz.2⟩
  · rw [sph_const hd j x y]
    refine card_le_card fun t ht => ?_
    simp only [mem_filter, mem_univ, true_and] at ht
    rw [mem_sph, G.dist_comm]; exact ht.2

/-- In a primitive graph of diameter four, distance four is not transitive. -/
lemma not_antipodal (hd : IsDistanceRegular G) (hp : IsPrimitive G) (hD : ∀ x y, G.dist x y ≤ 4)
    {x y : V} (h : G.dist x y = 4) :
    0 < N G 1 4 x y ∨ 0 < N G 2 4 x y ∨ 0 < N G 3 4 x y := by
  by_contra q
  push Not at q
  have hne : x ≠ y := by rintro rfl; simp at h
  have hj := hp x y hne
  rw [h] at hj
  have key : ∀ {a b : V} (w : (DG G 4).Walk a b), G.dist x a = 0 ∨ G.dist x a = 4 →
      G.dist x b = 0 ∨ G.dist x b = 4 := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a s b e w ih =>
      intro ha
      apply ih
      rcases ha with ha | ha
      · rw [hd.1.dist_eq_zero_iff] at ha; subst ha; exact Or.inr e.2
      · have zero : ∀ j, N G j 4 x y = 0 → G.dist x s ≠ j := by
          intro j hj' hs
          rw [N_const hd j 4 (h.trans ha.symm), N, card_eq_zero, filter_eq_empty_iff] at hj'
          exact hj' (mem_univ s) ⟨hs, by rw [G.dist_comm]; exact e.2⟩
        have h1 := zero 1 (by omega)
        have h2 := zero 2 (by omega)
        have h3 := zero 3 (by omega)
        have := hD x s
        omega
  obtain ⟨z, hz, -⟩ := exists_between hd.1 (x := x) (y := y) (m := 1) (by omega)
  obtain ⟨w⟩ := hj.preconnected x z
  have := key w (Or.inl (by simp))
  omega

/-- `3 b_1 ≥ k + 1` when the diameter is at least three. -/
lemma b_large (hd : IsDistanceRegular G) {p : ℕ → ℕ → ℕ}
    (hp : ∀ x y i, (univ.filter (fun z => G.Adj x z ∧ G.dist z y = i)).card = p (G.dist x y) i)
    {u w : V} (h : 3 ≤ G.dist u w) :
    p 0 1 = 1 + p 1 1 + p 1 2 ∧ p 0 1 + 1 ≤ 3 * p 1 2 := by
  have hc := hd.1
  obtain ⟨x, h1, h2⟩ := exists_between hc (x := u) (y := w) (m := 1) (by omega)
  obtain ⟨v3, h3, -⟩ := exists_between hc h
  have cb : p 2 1 ≤ p 1 2 := c_le_b hp hc (i := 1) (j := 1) h3
  have bp : 0 < p 1 2 := by
    obtain ⟨v2, h4, -⟩ := exists_between hc (x := u) (y := w) (m := 2) (by omega)
    exact b_pos hp hc h4
  -- rename: `u ~ y`, and `z` another neighbour of `u` at distance two from `y`
  set y := x with hy
  have huy : G.Adj u y := SimpleGraph.dist_eq_one_iff_adj.mp h1
  have e0 := hp u u 1
  have e1 := hp u y 1
  have e2 := hp u y 2
  rw [SimpleGraph.dist_self] at e0
  rw [h1] at e1 e2
  have deg : ∀ q : V, (nb G u).card = p 0 1 := by
    intro _
    rw [← e0]; congr 1; ext z
    simp only [mem_nb, mem_filter, mem_univ, true_and, SimpleGraph.dist_eq_one_iff_adj]
    exact ⟨fun q => ⟨q, q.symm⟩, fun q => q.1⟩
  have com : ∀ z, G.Adj u z → (nb G u ∩ nb G z).card = p 1 1 := by
    intro z hz
    have := hp u z 1
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hz] at this
    rw [← this]; congr 1; ext t
    simp only [mem_inter, mem_nb, mem_filter, mem_univ, true_and, SimpleGraph.dist_eq_one_iff_adj,
      G.adj_comm t z]
  have part : nb G u = insert y (univ.filter (fun z => G.Adj u z ∧ G.dist z y = 1) ∪
      univ.filter (fun z => G.Adj u z ∧ G.dist z y = 2)) := by
    ext z
    simp only [mem_nb, mem_insert, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro hz
      have a := dist_le_two hz huy
      rcases Nat.eq_zero_or_pos (G.dist z y) with h0 | h0
      · exact Or.inl (hc.dist_eq_zero_iff.mp h0)
      · right
        rcases (by omega : G.dist z y = 1 ∨ G.dist z y = 2) with a | a
        · exact Or.inl ⟨hz, a⟩
        · exact Or.inr ⟨hz, a⟩
    · rintro (rfl | h | h)
      · exact huy
      · exact h.1
      · exact h.1
  have first : p 0 1 = 1 + p 1 1 + p 1 2 := by
    rw [← deg u, part, card_insert_of_notMem (by simp), card_union_of_disjoint, e1, e2]
    · ring
    · rw [disjoint_left]; intro z h1 h2
      simp only [mem_filter] at h1 h2; omega
  refine ⟨first, ?_⟩
  rw [← e2, card_pos] at bp
  obtain ⟨z, hz⟩ := bp
  simp only [mem_filter, mem_univ, true_and] at hz
  have hyz : ¬ G.Adj y z := by
    intro q; rw [G.adj_comm, ← SimpleGraph.dist_eq_one_iff_adj] at q; omega
  have hzy : y ≠ z := by rintro rfl; simp at hz
  have c1 := card_union_add_card_inter (nb G u ∩ nb G y) (nb G u ∩ nb G z)
  rw [com y huy, com z hz.1] at c1
  have c2 : ((nb G u ∩ nb G y) ∪ (nb G u ∩ nb G z)).card + 2 ≤ p 0 1 := by
    rw [← deg u, ← card_pair hzy, ← card_union_of_disjoint]
    · refine card_le_card fun t ht => ?_
      simp only [mem_union, mem_inter, mem_insert, mem_singleton] at ht
      rcases ht with (h | h) | (rfl | rfl)
      · exact h.1
      · exact h.1
      · simpa using huy
      · simpa using hz.1
    · rw [disjoint_left]; intro t ht ht'
      simp only [mem_union, mem_inter, mem_nb, mem_insert, mem_singleton] at ht ht'
      rcases ht' with rfl | rfl
      · rcases ht with h | h
        · exact G.loopless.irrefl _ h.2
        · exact hyz h.2.symm
      · rcases ht with h | h
        · exact hyz h.2
        · exact G.loopless.irrefl _ h.2
  have c3 : ((nb G u ∩ nb G y) ∩ (nb G u ∩ nb G z)).card + 1 ≤ p 2 1 := by
    have e := hp y z 1
    rw [G.dist_comm, hz.2] at e
    rw [← e]
    have : u ∉ (nb G u ∩ nb G y) ∩ (nb G u ∩ nb G z) := by simp
    rw [← card_insert_of_notMem this]
    refine card_le_card fun t ht => ?_
    simp only [mem_insert, mem_inter, mem_nb] at ht
    simp only [mem_filter, mem_univ, true_and, SimpleGraph.dist_eq_one_iff_adj]
    rcases ht with rfl | ht
    · exact ⟨huy.symm, hz.1⟩
    · exact ⟨ht.1.2, ht.2.2.symm⟩
  omega

/-- The two counts at distance four. -/
lemma counts_four (hd : IsDistanceRegular G) {p : ℕ → ℕ → ℕ}
    (hp : ∀ x y i, (univ.filter (fun z => G.Adj x z ∧ G.dist z y = i)).card = p (G.dist x y) i)
    (hD : ∀ x y, G.dist x y ≤ 4) {x y : V} (h : G.dist x y = 4) :
    p 2 1 * N G 2 2 x y = p 3 2 * p 4 3 ∧
    p 2 1 * N G 2 4 x y + p 1 1 * p 4 4 + p 0 1 = p 4 4 ^ 2 + p 4 3 * p 3 4 := by
  have hc := hd.1
  have sq := three_term hp hc 0
  have z42 : p 4 2 = 0 := by have := p_zero hp hc (x := x) (y := y) (i := 2) (by omega); rwa [h] at this
  have z41 : p 4 1 = 0 := by have := p_zero hp hc (x := x) (y := y) (i := 1) (by omega); rwa [h] at this
  have z45 : p 4 5 = 0 := by
    rw [← h, ← hp, card_eq_zero, filter_eq_empty_iff]
    rintro z - ⟨-, h2⟩; have := hD z y; omega
  constructor
  · have t := three_term hp hc 1
    have e : (DM G 1 * DM G 1) * DM G 2 = DM G 1 * (DM G 1 * DM G 2) := Matrix.mul_assoc _ _ _
    rw [show (2 : ℕ) = 1 + 1 from rfl, t] at e
    simp only [zero_add] at sq
    rw [sq, DM_zero hc] at e
    have e' := congrFun (congrFun e x) y
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, DM_mul_DM, N_one hp] at e'
    norm_num [h, DM, z42, z41] at e'
    have e2 : p 2 1 * N G 2 2 x y = p 3 2 * p 4 3 := by exact_mod_cast e'
    exact e2
  · have t := three_term hp hc 3
    have e : (DM G 1 * DM G 1) * DM G 4 = DM G 1 * (DM G 1 * DM G 4) := Matrix.mul_assoc _ _ _
    rw [show (4 : ℕ) = 3 + 1 from rfl, t] at e
    simp only [zero_add] at sq
    rw [sq, DM_zero hc] at e
    have e' := congrFun (congrFun e x) y
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, DM_mul_DM, N_one hp] at e'
    norm_num [h, DM, z45] at e'
    have e2 : p 0 1 + p 1 1 * p 4 4 + p 2 1 * N G 2 4 x y = p 3 4 * p 4 3 + p 4 4 * p 4 4 := by
      exact_mod_cast e'
    linarith

/-- **Diameter four.**  In a primitive distance-regular graph of diameter four, the square of the
size of the second class is at most `216` times the cube of the number of other vertices. -/
theorem second_class (hd : IsDistanceRegular G) (hpr : IsPrimitive G) (hD : ∀ x y, G.dist x y ≤ 4)
    {x y : V} (h : G.dist x y = 4) :
    ((sph G 2 x).card : ℝ) ^ 2 ≤ 216 * ((Fintype.card V : ℝ) - (sph G 2 x).card) ^ 3 := by
  obtain ⟨hc, p, hp⟩ := id hd
  obtain ⟨z1, d1, -⟩ := exists_between hc (x := x) (y := y) (m := 1) (by omega)
  obtain ⟨z2, d2, -⟩ := exists_between hc (x := x) (y := y) (m := 2) (by omega)
  obtain ⟨z3, d3, -⟩ := exists_between hc (x := x) (y := y) (m := 3) (by omega)
  obtain ⟨f1, f2⟩ := b_large hd hp (u := x) (w := y) (by omega)
  obtain ⟨g1, g2⟩ := counts_four hd hp hD h
  have s1 : (sph G 1 x).card = p 0 1 := by
    have := hp x x 1
    rw [SimpleGraph.dist_self] at this
    rw [← this]; congr 1; ext t
    simp only [mem_sph, mem_filter, mem_univ, true_and, SimpleGraph.dist_eq_one_iff_adj]
    exact ⟨fun q => ⟨q, q.symm⟩, fun q => q.1⟩
  have s2 := k_step hd hp (i := 1) d2
  have s4 := k_step hd hp (i := 3) h
  norm_num at s2 s4
  rw [s1] at s2
  have cb2 : p 2 1 ≤ p 1 2 := c_le_b hp hc (i := 1) (j := 1) d3
  have cb3 : p 3 2 ≤ p 1 2 := c_le_b hp hc (i := 2) (j := 1) h
  have c2p : 0 < p 2 1 := c_pos hp hc (i := 1) d2
  have k3p := sph_pos d3
  have k4p := sph_pos h
  -- the neighbours of a vertex, sorted by distance to a vertex at distance four
  have row : p 4 3 + p 4 4 = p 0 1 := by
    have e1 := hp x y 3
    have e2 := hp x y 4
    have e0 := hp x x 1
    rw [SimpleGraph.dist_self] at e0
    rw [h] at e1 e2
    rw [← e1, ← e2, ← e0, ← card_union_of_disjoint]
    · congr 1; ext t
      simp only [mem_union, mem_filter, mem_univ, true_and, SimpleGraph.dist_eq_one_iff_adj]
      constructor
      · rintro (q | q) <;> exact ⟨q.1, q.1.symm⟩
      · intro q
        have := (adj_dist hp hc q.1 y).1
        have := hD t y
        rcases (by omega : G.dist t y = 3 ∨ G.dist t y = 4) with a | a
        · exact Or.inl ⟨q.1, a⟩
        · exact Or.inr ⟨q.1, a⟩
    · rw [disjoint_left]; intro t q1 q2
      simp only [mem_filter] at q1 q2; omega
  have N22 : 2 * (sph G 2 x).card ≤ Fintype.card V + N G 2 2 x y := by
    have e : sph G 2 x ∩ sph G 2 y = univ.filter (fun z => G.dist x z = 2 ∧ G.dist z y = 2) := by
      ext t; simp only [mem_inter, mem_sph, mem_filter, mem_univ, true_and]; rw [G.dist_comm (u := y)]
    have a := card_union_add_card_inter (sph G 2 x) (sph G 2 y)
    rw [e, sph_const hd 2 y x] at a
    have b := card_le_univ (sph G 2 x ∪ sph G 2 y)
    rw [N]; omega
  have sum3 := sph_add_le (G := G) (x := x) (i := 2) (j := 3) (by omega)
  have N14 : N G 1 4 x y = p 4 4 := by rw [N_one hp, h]
  set k2 := (sph G 2 x).card
  set k3 := (sph G 3 x).card
  set k4 := (sph G 4 x).card
  set n := Fintype.card V
  have final := four_arith (k := p 0 1) (α := p 1 1) (b := p 1 2) (c2 := p 2 1) (t := p 4 4)
    (c4 := p 4 3) (b3 := p 3 4) (k2 := k2) (k3 := k3) (k4 := k4) (P := N G 2 4 x y)
    (R := n - k2) (by exact_mod_cast f1) (by positivity) (by exact_mod_cast f2)
    (by exact_mod_cast c2p) (by exact_mod_cast cb2) (by exact_mod_cast row)
    (by exact_mod_cast k4p) (by exact_mod_cast k3p) (by exact_mod_cast s4)
    (by
      have a1 : (2 * k2 : ℝ) ≤ n + N G 2 2 x y := by exact_mod_cast N22
      have a2 : (p 2 1 * N G 2 2 x y : ℝ) = p 3 2 * p 4 3 := by exact_mod_cast g1
      have a3 : (k2 * p 2 1 : ℝ) = p 0 1 * p 1 2 := by exact_mod_cast s2
      have a4 : (p 3 2 : ℝ) ≤ p 1 2 := by exact_mod_cast cb3
      have a5 : (p 4 3 : ℝ) + p 4 4 = p 0 1 := by exact_mod_cast row
      have a6 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℝ) (p 2 1))
      have a7 := mul_le_mul_of_nonneg_right a4 (Nat.cast_nonneg (α := ℝ) (p 4 3))
      rw [← a5] at a3
      nlinarith)
    (by have : (k2 + k3 : ℝ) ≤ n := by exact_mod_cast sum3
        linarith)
    (by exact_mod_cast g2) (by exact_mod_cast s2)
    (by
      rcases Nat.eq_zero_or_pos (N G 2 4 x y) with q | q
      · left; exact_mod_cast q
      · right
        obtain ⟨q1, q2⟩ := le_of_N_pos hd h q
        exact ⟨by exact_mod_cast q, by exact_mod_cast q1, by exact_mod_cast q2⟩)
    (by
      rcases Nat.eq_zero_or_pos (p 4 4) with q | q
      · left; exact_mod_cast q
      · right
        obtain ⟨q1, -⟩ := le_of_N_pos hd h (i := 1) (j := 4) (by rw [N14]; exact q)
        rw [N14, s1] at q1
        exact ⟨by exact_mod_cast q, by exact_mod_cast q1⟩)
    (by
      intro q1 q2
      have q1' : p 4 4 = 0 := by exact_mod_cast q1
      have q2' : N G 2 4 x y = 0 := by exact_mod_cast q2
      have q3 : 0 < N G 3 4 x y := by
        rcases not_antipodal hd hpr hD h with q | q | q
        · rw [N14] at q; omega
        · omega
        · exact q
      obtain ⟨q4, q5⟩ := le_of_N_pos hd h q3
      have : k3 ≤ k4 ^ 2 := q4.trans (by rw [sq]; exact Nat.mul_le_mul_left _ q5)
      exact_mod_cast this)
  have a3 : (k2 * p 2 1 : ℝ) = p 0 1 * p 1 2 := by exact_mod_cast s2
  have a8 : (p 1 2 : ℝ) ≤ p 0 1 := by
    have : p 1 2 ≤ p 0 1 := by omega
    exact_mod_cast this
  have a9 : (0 : ℝ) < p 2 1 := by exact_mod_cast c2p
  have a10 : (k2 * p 2 1 : ℝ) ^ 2 ≤ (p 0 1 : ℝ) ^ 4 := by
    rw [a3]
    calc (p 0 1 * p 1 2 : ℝ) ^ 2 ≤ (p 0 1 * p 0 1 : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have a11 : (p 2 1 : ℝ) ^ 2 * (k2 : ℝ) ^ 2 ≤ (p 2 1 : ℝ) ^ 2 * (216 * ((n : ℝ) - k2) ^ 3) := by
    calc _ = (k2 * p 2 1 : ℝ) ^ 2 := by ring
      _ ≤ _ := a10.trans final
      _ = _ := by ring
  exact le_of_mul_le_mul_left a11 (by positivity)

/-- **Cube-root bound.**  A primitive distance-regular graph with `v` vertices and diameter
`D ≥ 4` has a resolving set with fewer than `2 D (1 + 6 v^(1/3)) log v + 1` vertices. -/
theorem metric_dimension_cube_root (hd : IsDistanceRegular G) (hp : IsPrimitive G) {D : ℕ}
    (hD : ∀ x y, G.dist x y ≤ D) (hD' : ∃ x y, G.dist x y = D) (h4 : 4 ≤ D) :
    ∃ S : Finset V, Resolves G S ∧ (S.card : ℝ) <
      2 * D * (1 + 6 * (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3)) * Real.log (Fintype.card V) + 1 := by
  have hlog : 0 ≤ Real.log (Fintype.card V) := Real.log_natCast_nonneg _
  rcases Nat.lt_or_ge D 5 with h5 | h5
  · obtain rfl : D = 4 := by omega
    obtain ⟨u, w, huw⟩ := hD'
    obtain ⟨i, h1, h2, h3⟩ := exists_largest hd hD huw (m := 2) (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨y, hy, -⟩ := exists_between hd.1 (x := u) (y := w) (m := j + 1) (by omega)
    obtain ⟨z, hz, -⟩ := exists_between hd.1 (x := u) (y := w) (m := j) (by omega)
    have h5 := sph_add_le (G := G) (x := u) (i := j + 1) (j := j) (by omega)
    have h6 := sph_pos hz
    have h7 := sph_pos hy
    have h5' : ((sph G j u).card : ℝ) ≤ Fintype.card V - (sph G (j + 1) u).card := by
      have : ((sph G (j + 1) u).card : ℝ) + (sph G j u).card ≤ Fintype.card V := by exact_mod_cast h5
      linarith
    have h6' : (0 : ℝ) < (sph G j u).card := by exact_mod_cast h6
    have hR : (0 : ℝ) < Fintype.card V - (sph G (j + 1) u).card := by linarith
    have bound : ((sph G (j + 1) u).card : ℝ) / (Fintype.card V - (sph G (j + 1) u).card)
        ≤ 6 * ((sph G (j + 1) u).card : ℝ) ^ ((1 : ℝ) / (3 : ℕ)) := by
      rcases (by omega : j = 1 ∨ 2 ≤ j) with rfl | hj
      · refine root_bound (i := 2) (by omega) (by omega) (by exact_mod_cast h7) hR (by norm_num) ?_
        have := second_class hd hp hD huw
        norm_num at this ⊢
        calc _ ≤ _ := this
          _ = _ := by ring
      · refine root_bound (i := j) (by omega) (by omega) (by exact_mod_cast h7) hR (by norm_num) ?_
        have h8 := k_root hd j hy
        calc ((sph G (j + 1) u).card : ℝ) ^ j ≤ ((sph G j u).card : ℝ) ^ (j + 1) := by
              exact_mod_cast h8
          _ ≤ _ := pow_le_pow_left₀ h6'.le (by linarith) _
    have := finish hd hp (D := 4) (by omega) hD h3 (by omega) (by norm_num) bound
    norm_num at this ⊢
    exact this
  · obtain ⟨S, h1, h2⟩ := metric_dimension_diameter hd hp hD hD' (m := 3) (by omega) (by omega)
    refine ⟨S, h1, h2.trans_le ?_⟩
    have : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    norm_num at this ⊢
    gcongr
    linarith

end Covers
