import UniformPaths.Basic

/-!
# The path bound

A quantity `Φ i x y` for pairs at distance `i` that grows in a controlled way along an edge has an
average over each colour class that is at most `g i * r` times its average over the edges, where
every class of edges holds at least a `1/r` share of them.
-/

open Finset Classical

namespace UniformPaths

variable {V ι : Type*} [Fintype V] {G : SimpleGraph V} {c : V → V → ι}

/-- A family `Φ` that can be built up one edge at a time. -/
structure Steps (G : SimpleGraph V) (Φ : ℕ → V → V → ℝ) (α β g : ℕ → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ Φ 1 x y
  symm : ∀ x y, Φ 1 x y = Φ 1 y x
  α0 : ∀ i, 0 ≤ α i
  β0 : ∀ i, 0 ≤ β i
  g1 : g 1 = 1
  grow : ∀ i, 1 ≤ i → α i * g i + β i ≤ g (i + 1)
  step : ∀ i, 1 ≤ i → ∀ x z y, G.Adj z y → Φ (i + 1) x y ≤ α i * Φ i x z + β i * Φ 1 z y

/-- The average of `Φ 1` over the edges. -/
noncomputable def edgeAv (G : SimpleGraph V) (φ : V → V → ℝ) : ℝ := av (darts G) fun p => φ p.1 p.2

lemma edgeAv_nonneg {φ : V → V → ℝ} (h : ∀ x y, 0 ≤ φ x y) : 0 ≤ edgeAv G φ :=
  av_nonneg fun p _ => h p.1 p.2

/-- **The path bound.** -/
theorem path_bound (hc : Coherent G c) {r : ℝ} (hr : Share G c r) (hr0 : 0 ≤ r)
    (hG : G.Connected) {Φ : ℕ → V → V → ℝ} {α β g : ℕ → ℝ}
    (h : Steps G Φ α β g) : ∀ i, 1 ≤ i → ∀ x y, G.dist x y = i →
      av (cls c (c x y)) (fun p => Φ i p.1 p.2) ≤ g i * (r * edgeAv G (Φ 1)) := by
  have hE : ∀ {u v}, G.Adj u v → av (cls c (c u v)) (fun p => Φ 1 p.1 p.2) ≤ r * edgeAv G (Φ 1) :=
    fun huv => av_edge_le hc hr huv (fun p => h.symm _ _) fun p => h.nonneg _ _
  have hE0 : 0 ≤ r * edgeAv G (Φ 1) := mul_nonneg hr0 (edgeAv_nonneg h.nonneg)
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro x y hxy
    rw [h.g1, one_mul]; exact hE (SimpleGraph.dist_eq_one_iff_adj.1 hxy)
  | succ i hi ih =>
    intro x y hxy
    obtain ⟨z, hz, hzy⟩ : ∃ z, G.dist x z = i ∧ G.Adj z y := by
      obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist y x
      rw [SimpleGraph.dist_comm, hxy] at hw
      cases w with
      | nil => simp at hw
      | @cons _ z _ hyz w =>
        refine ⟨z, le_antisymm ?_ ?_, hyz.symm⟩
        · have := SimpleGraph.dist_le w.reverse
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this hw
          omega
        · have := hG.dist_triangle (u := x) (v := z) (w := y)
          rw [hxy, SimpleGraph.dist_eq_one_iff_adj.2 hyz.symm] at this
          omega
    have hadj : ∀ t ∈ tri c x z y, G.Adj t.2.1 t.2.2 := by
      intro t ht
      simp only [tri, mem_filter, mem_univ, true_and] at ht
      rw [← SimpleGraph.dist_eq_one_iff_adj, hc.dist_eq ht.2.1, SimpleGraph.dist_eq_one_iff_adj]
      exact hzy
    calc av (cls c (c x y)) (fun p => Φ (i + 1) p.1 p.2)
        = av (tri c x z y) (fun t => Φ (i + 1) t.1 t.2.2) :=
          (av_tri_xy hc x z y fun p => Φ (i + 1) p.1 p.2).symm
      _ ≤ av (tri c x z y) (fun t => α i * Φ i t.1 t.2.1 + β i * Φ 1 t.2.1 t.2.2) :=
          av_mono fun t ht => h.step i hi _ _ _ (hadj t ht)
      _ = α i * av (cls c (c x z)) (fun p => Φ i p.1 p.2) + β i * av (cls c (c z y)) (fun p => Φ 1 p.1 p.2) := by
          rw [av_add, av_mul, av_mul, av_tri_xz hc x z y fun p => Φ i p.1 p.2,
            av_tri_zy hc x z y fun p => Φ 1 p.1 p.2]
      _ ≤ α i * (g i * (r * edgeAv G (Φ 1))) + β i * (r * edgeAv G (Φ 1)) := by
          gcongr
          · exact h.α0 i
          · exact ih x z hz
          · exact h.β0 i
          · exact hE hzy
      _ = (α i * g i + β i) * (r * edgeAv G (Φ 1)) := by ring
      _ ≤ g (i + 1) * (r * edgeAv G (Φ 1)) :=
          mul_le_mul_of_nonneg_right (h.grow i hi) hE0

/-- Sum over all pairs, for one function `φ` that vanishes on the diagonal. -/
theorem pairs_bound (hc : Coherent G c) {r : ℝ} (hr : Share G c r) (hr0 : 0 ≤ r)
    (hG : G.Connected) {φ : V → V → ℝ} {α β g : ℕ → ℝ}
    (h : Steps G (fun _ => φ) α β g) (h0 : ∀ x, φ x x = 0) {D : ℕ} {M : ℝ}
    (hD : ∀ x y, G.dist x y ≤ D) (hM0 : 0 ≤ M) (hM : ∀ i, 1 ≤ i → i ≤ D → g i ≤ M) :
    ∑ x, ∑ y, φ x y ≤ (Fintype.card V : ℝ) ^ 2 * (M * (r * edgeAv G φ)) := by
  have := sum_le_of_classes (α := V × V) (fun p => c p.1 p.2) (fun p => φ p.1 p.2)
    (M * (r * edgeAv G φ)) ?_
  · rw [Fintype.sum_prod_type, Fintype.card_prod] at this
    push_cast at this
    rw [pow_two]; exact this
  rintro ⟨x, y⟩
  have hE := mul_nonneg hr0 (edgeAv_nonneg (G := G) h.nonneg)
  rcases eq_or_ne x y with rfl | hne
  · refine le_trans (le_of_eq ?_) (mul_nonneg hM0 hE)
    unfold av
    rw [sum_eq_zero, zero_div]
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    rw [hc.diag hp]; exact h0 _
  · have hpos := hG.pos_dist_of_ne hne
    refine (path_bound hc hr hr0 hG h _ hpos x y rfl).trans ?_
    exact mul_le_mul_of_nonneg_right (hM _ hpos (hD x y)) hE

/-- **The odd bound.** If every vertex is equally far from both ends of some edge, then a quantity
`ψ` at a vertex that is controlled along such a closed path is bounded by the edge average. -/
theorem odd_bound (hc : Coherent G c) {r : ℝ} (hr : Share G c r) (hr0 : 0 ≤ r)
    (hG : G.Connected) {Φ : ℕ → V → V → ℝ} {α β g : ℕ → ℝ}
    (h : Steps G Φ α β g) {ψ : V → ℝ} {A B : ℕ → ℝ} {D : ℕ} {M : ℝ}
    (hodd : ∀ x, ∃ u v, G.Adj u v ∧ G.dist x u = G.dist x v)
    (hD : ∀ x y, G.dist x y ≤ D) (hA : ∀ i, 0 ≤ A i)
    (hB : ∀ i, 0 ≤ B i)
    (hψ : ∀ i, 1 ≤ i → ∀ x u v, G.Adj u v → ψ x ≤ A i * Φ i x u + A i * Φ i x v + B i * Φ 1 u v)
    (hM : ∀ i, 1 ≤ i → i ≤ D → 2 * A i * g i + B i ≤ M) :
    ∑ x, ψ x ≤ Fintype.card V * (M * (r * edgeAv G (Φ 1))) := by
  refine sum_le_of_classes (fun x => c x x) ψ _ fun x => ?_
  obtain ⟨u, v, huv, hd⟩ := hodd x
  have hpos : 1 ≤ G.dist x u := by
    by_contra h0
    have h1 : G.dist x u = 0 := by omega
    have h2 := h1 ▸ hd
    rw [hG.dist_eq_zero_iff] at h1
    have h3 := hG.dist_eq_zero_iff.1 h2.symm
    exact huv.ne (h1.symm.trans h3)
  set i := G.dist x u with hi
  have hadj : ∀ t ∈ tri c x u v, G.Adj t.2.1 t.2.2 := by
    intro t ht
    simp only [tri, mem_filter, mem_univ, true_and] at ht
    rw [← SimpleGraph.dist_eq_one_iff_adj, hc.dist_eq ht.2.1, SimpleGraph.dist_eq_one_iff_adj]
    exact huv
  calc av {y | c y y = c x x} ψ = av (tri c x u v) (fun t => ψ t.1) := by
        rw [av_tri_xz hc x u v fun p => ψ p.1]; exact (av_cls_fst hc x u ψ).symm
    _ ≤ av (tri c x u v) (fun t => (A i * Φ i t.1 t.2.1 + A i * Φ i t.1 t.2.2)
          + B i * Φ 1 t.2.1 t.2.2) := av_mono fun t ht => hψ i hpos _ _ _ (hadj t ht)
    _ = A i * av (cls c (c x u)) (fun p => Φ i p.1 p.2)
          + A i * av (cls c (c x v)) (fun p => Φ i p.1 p.2)
          + B i * av (cls c (c u v)) (fun p => Φ 1 p.1 p.2) := by
        rw [av_add, av_add, av_mul, av_mul, av_mul, av_tri_xz hc x u v fun p => Φ i p.1 p.2,
          av_tri_xy hc x u v fun p => Φ i p.1 p.2, av_tri_zy hc x u v fun p => Φ 1 p.1 p.2]
    _ ≤ A i * (g i * (r * edgeAv G (Φ 1))) + A i * (g i * (r * edgeAv G (Φ 1))) + B i * (r * edgeAv G (Φ 1)) := by
        gcongr
        · exact hA i
        · exact path_bound hc hr hr0 hG h i hpos x u rfl
        · exact hA i
        · exact path_bound hc hr hr0 hG h i hpos x v hd.symm
        · exact hB i
        · exact av_edge_le hc hr huv (fun p => h.symm _ _) fun p => h.nonneg _ _
    _ = (2 * A i * g i + B i) * (r * edgeAv G (Φ 1)) := by ring
    _ ≤ M * (r * edgeAv G (Φ 1)) :=
        mul_le_mul_of_nonneg_right (hM i hpos (hD x u)) (mul_nonneg hr0 (edgeAv_nonneg h.nonneg))

/-- A connected graph that is not bipartite has, for each vertex, an edge with both ends at the
same distance from it. -/
theorem exists_level_edge (hG : G.Connected) (h : ¬ G.IsBipartite) (x : V) :
    ∃ u v, G.Adj u v ∧ G.dist x u = G.dist x v := by
  by_contra hcon
  push Not at hcon
  refine h ⟨SimpleGraph.Coloring.mk (fun u => (⟨G.dist x u % 2, Nat.mod_lt _ two_pos⟩ : Fin 2)) ?_⟩
  intro u v huv heq
  have h1 := hcon u v huv
  have h2 := hG.dist_triangle (u := x) (v := u) (w := v)
  have h3 := hG.dist_triangle (u := x) (v := v) (w := u)
  rw [SimpleGraph.dist_eq_one_iff_adj.2 huv] at h2
  rw [SimpleGraph.dist_eq_one_iff_adj.2 huv.symm] at h3
  have h4 := congrArg Fin.val heq
  simp only at h4
  omega

end UniformPaths
