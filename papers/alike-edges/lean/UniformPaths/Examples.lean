import UniformPaths.Basic

/-!
# Graphs with a coherent colouring

* Distance-regular graphs, coloured by distance, with `r = 1`.
* Any graph, coloured by the orbits of its automorphisms on ordered pairs. If the graph is
  edge-transitive then `r = 1`. If it is vertex-transitive and every edge orbit has at least `k/r`
  edges at a vertex, the share is `1/r`.
-/

open Finset Classical

namespace UniformPaths

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Distance-regular: connected, and the number of `z` at distances `i`, `j` from `x`, `y` depends
only on `i`, `j` and the distance of `x` and `y`. -/
def DistanceRegular (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ x y x' y', G.dist x y = G.dist x' y' → ∀ i j,
    #{z | G.dist x z = i ∧ G.dist z y = j} = #{z | G.dist x' z = i ∧ G.dist z y' = j}

theorem DistanceRegular.coherent (h : DistanceRegular G) : Coherent G G.dist where
  dist_eq := id
  diag := by
    intro x y u hxy
    rw [SimpleGraph.dist_self] at hxy
    exact h.1.dist_eq_zero_iff.1 hxy
  symm := by intro x y x' y' e; rw [G.dist_comm (u := y), e, G.dist_comm]
  num := by intro x y x' y' e a b; convert h.2 _ _ _ _ e a b

theorem DistanceRegular.share (G : SimpleGraph V) : Share G G.dist 1 := by
  intro u v huv
  rw [one_mul]
  have : darts G ⊆ cls G.dist (G.dist u v) ∪ cls G.dist (G.dist v u) := by
    intro p hp
    simp only [darts, cls, mem_filter, mem_univ, true_and, mem_union] at hp ⊢
    left
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hp, SimpleGraph.dist_eq_one_iff_adj.2 huv]
  exact_mod_cast card_le_card this

theorem DistanceRegular.regular [DecidableRel G.Adj] (h : DistanceRegular G) :
    ∃ k, G.IsRegularOfDegree k := by
  obtain ⟨x₀⟩ := h.1.nonempty
  refine ⟨G.degree x₀, fun x => ?_⟩
  have key : ∀ y, G.degree y = #{z | G.dist y z = 1 ∧ G.dist z y = 1} := by
    intro y
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp [SimpleGraph.dist_eq_one_iff_adj, G.adj_comm z y]
  rw [key, key]
  exact h.2 _ _ _ _ (by simp) 1 1

/-- Two ordered pairs are alike if an automorphism takes one to the other. -/
def pairSetoid (G : SimpleGraph V) : Setoid (V × V) where
  r p q := ∃ g : G ≃g G, g p.1 = q.1 ∧ g p.2 = q.2
  iseqv :=
    { refl := fun p => ⟨RelIso.refl _, rfl, rfl⟩
      symm := by
        rintro p q ⟨g, h1, h2⟩
        exact ⟨g.symm, by rw [← h1]; simp, by rw [← h2]; simp⟩
      trans := by
        rintro p q s ⟨g, h1, h2⟩ ⟨g', h3, h4⟩
        exact ⟨g.trans g', by simp [h1, h3], by simp [h2, h4]⟩ }

/-- The colouring by orbits of automorphisms. -/
def orb (G : SimpleGraph V) (x y : V) : Quotient (pairSetoid G) := Quotient.mk _ (x, y)

omit [Fintype V] in
lemma orb_eq {x y x' y' : V} : orb G x y = orb G x' y' ↔ ∃ g : G ≃g G, g x = x' ∧ g y = y' :=
  Quotient.eq (r := pairSetoid G)

omit [Fintype V] in
lemma orb_map (g : G ≃g G) (x y : V) : orb G (g x) (g y) = orb G x y :=
  (orb_eq.2 ⟨g, rfl, rfl⟩).symm

theorem orb_coherent (G : SimpleGraph V) : Coherent G (orb G) where
  dist_eq := by
    intro x y x' y' h
    obtain ⟨g, rfl, rfl⟩ := orb_eq.1 h
    exact (g.dist_eq x y).symm
  diag := by
    intro x y u h
    obtain ⟨g, h1, h2⟩ := orb_eq.1 h
    exact g.injective (h1.trans h2.symm)
  symm := by
    intro x y x' y' h
    obtain ⟨g, h1, h2⟩ := orb_eq.1 h
    exact orb_eq.2 ⟨g, h2, h1⟩
  num := by
    intro x y x' y' h a b
    obtain ⟨g, rfl, rfl⟩ := orb_eq.1 h
    refine card_bij (fun z _ => g z) ?_ (fun _ _ _ _ e => g.injective e) ?_
    · intro z hz; simpa [orb_map] using hz
    · intro w hw
      obtain ⟨z, rfl⟩ := g.surjective w
      exact ⟨z, by simpa [orb_map] using hw, rfl⟩

/-- Edge-transitive: some automorphism takes any edge to any other, in one of the two directions. -/
def EdgeTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v x y, G.Adj u v → G.Adj x y → ∃ g : G ≃g G, (g u = x ∧ g v = y) ∨ (g u = y ∧ g v = x)

theorem EdgeTransitive.share (h : EdgeTransitive G) : Share G (orb G) 1 := by
  intro u v huv
  rw [one_mul]
  have : darts G ⊆ cls (orb G) (orb G u v) ∪ cls (orb G) (orb G v u) := by
    rintro ⟨x, y⟩ hp
    simp only [darts, cls, mem_filter, mem_univ, true_and, mem_union] at hp ⊢
    obtain ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h u v x y huv hp
    · left; exact orb_map g u v
    · right; exact orb_map g v u
  exact_mod_cast card_le_card this

/-- Vertex-transitive, and each edge `uv` is alike with at least `k/r` edges `uw` at `u`. -/
theorem vertexTransitive_share [DecidableRel G.Adj] {k : ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (hv : ∀ x y : V, ∃ g : G ≃g G, g x = y) (hk : G.IsRegularOfDegree k)
    (h : ∀ u v, G.Adj u v → (k : ℝ) ≤ r * #{w | ∃ g : G ≃g G, g u = u ∧ g v = w}) :
    Share G (orb G) r := by
  intro u v huv
  have hrow : ∀ x, #{y | orb G x y = orb G u v} = #{w | ∃ g : G ≃g G, g u = u ∧ g v = w} := by
    intro x
    obtain ⟨g, rfl⟩ := hv u x
    refine (card_bij (fun w _ => g w) ?_ (fun _ _ _ _ e => g.injective e) ?_).symm
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      rw [orb_map]; exact (orb_eq.2 hw).symm
    · intro y hy
      obtain ⟨w, rfl⟩ := g.surjective y
      simp only [mem_filter, mem_univ, true_and, orb_map] at hy
      exact ⟨w, by simpa using orb_eq.1 hy.symm, rfl⟩
  have hcls : #(cls (orb G) (orb G u v))
      = Fintype.card V * #{w | ∃ g : G ≃g G, g u = u ∧ g v = w} := by
    have : #(cls (orb G) (orb G u v)) = ∑ x, #{y | orb G x y = orb G u v} := by
      simp only [cls, card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by congr
    rw [this, sum_congr rfl fun x _ => hrow x]; simp
  have hdarts : (#(darts G) : ℝ) = Fintype.card V * k := by
    have h1 : #(darts G) = ∑ x, G.degree x := by
      simp only [darts, card_filter, Fintype.sum_prod_type, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine sum_congr rfl fun x _ => ?_
      have : G.neighborFinset x = ({y | G.Adj x y} : Finset V) := by ext y; simp
      rw [this, card_filter]
      exact sum_congr rfl fun y _ => by congr
    rw [h1, sum_congr rfl fun x _ => hk x]; simp
  have hsub : (#(cls (orb G) (orb G u v)) : ℝ)
      ≤ #(cls (orb G) (orb G u v) ∪ cls (orb G) (orb G v u)) := by
    exact_mod_cast card_le_card subset_union_left
  calc (#(darts G) : ℝ) ≤ Fintype.card V * (r * #{w | ∃ g : G ≃g G, g u = u ∧ g v = w}) := by
        rw [hdarts]; exact mul_le_mul_of_nonneg_left (h u v huv) (by positivity)
    _ = r * #(cls (orb G) (orb G u v)) := by rw [hcls]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsub hr0

end UniformPaths
