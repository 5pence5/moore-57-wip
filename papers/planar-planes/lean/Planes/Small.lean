import Mathlib

/-!
# Six small planar graphs recognise the incidence graphs of projective planes

The six graphs are a vertex, an edge, a path with three vertices, and the cycles of length 3, 4 and 6.
-/

open scoped Classical

namespace Planes
universe u

/-- The number of homomorphisms from `F` to `X`. -/
noncomputable def homs {W V : Type*} (F : SimpleGraph W) (X : SimpleGraph V) : ℕ := Nat.card (F →g X)

variable {V : Type*} [Fintype V] (X : SimpleGraph V)

/-- Adjacency as a number. -/
noncomputable def adj (x y : V) : ℤ := if X.Adj x y then 1 else 0

/-- The degree. -/
noncomputable def dg (x : V) : ℤ := ∑ y, adj X x y

/-- The number of common neighbours. -/
noncomputable def cn (x y : V) : ℤ := ∑ z, adj X x z * adj X z y

variable {X}

omit [Fintype V] in
theorem adj_symm (x y : V) : adj X x y = adj X y x := by simp [adj, X.adj_comm]

theorem cn_symm (x y : V) : cn X x y = cn X y x :=
  Finset.sum_congr rfl fun z _ => by rw [adj_symm x z, adj_symm z y, mul_comm]

omit [Fintype V] in
theorem adj_nonneg (x y : V) : 0 ≤ adj X x y := by unfold adj; split_ifs <;> simp

omit [Fintype V] in
theorem adj_sq (x y : V) : adj X x y * adj X x y = adj X x y := by unfold adj; split_ifs <;> simp

theorem cn_nonneg (x y : V) : 0 ≤ cn X x y :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (adj_nonneg _ _) (adj_nonneg _ _)

theorem cn_self (x : V) : cn X x x = dg X x :=
  Finset.sum_congr rfl fun z _ => by rw [adj_symm z x, adj_sq]

theorem cn_ne_zero {x y : V} : cn X x y ≠ 0 ↔ ∃ z, X.Adj x z ∧ X.Adj z y := by
  constructor
  · intro h
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨z, ?_, ?_⟩ <;> by_contra h' <;> simp [adj, h'] at hz
  · rintro ⟨z, h1, h2⟩
    refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun z => adj X x z * adj X z y)
      (fun _ _ => mul_nonneg (adj_nonneg _ _) (adj_nonneg _ _)) (Finset.mem_univ z)))
    simp [adj, h1, h2]

/-! ### The six counts as sums -/

theorem sum_cons (n : ℕ) (g : (Fin (n + 1) → V) → ℤ) :
    ∑ f, g f = ∑ x, ∑ f : Fin n → V, g (Matrix.vecCons x f) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => V).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_nil (g : (Fin 0 → V) → ℤ) : ∑ f, g f = g ![] := by
  rw [Fintype.sum_unique]; exact congrArg g (Subsingleton.elim _ _)

theorem homs_eq {k : ℕ} (F : SimpleGraph (Fin k)) (Q : (Fin k → V) → Prop)
    (h : ∀ f : Fin k → V, Q f ↔ ∀ a b, F.Adj a b → X.Adj (f a) (f b)) :
    (homs F X : ℤ) = ∑ f : Fin k → V, if Q f then 1 else 0 := by
  let e : (F →g X) ≃ {f : Fin k → V // Q f} :=
    ⟨fun f => ⟨f, (h _).2 fun _ _ hab => f.map_rel hab⟩, fun f => ⟨f.1, fun {a b} hab => (h _).1 f.2 a b hab⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [homs, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

abbrev vertexG : SimpleGraph (Fin 1) := ⊥
abbrev edgeG : SimpleGraph (Fin 2) := ⊤
abbrev pathG : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3

theorem homs_vertex : (homs vertexG X : ℤ) = ∑ _x : V, 1 := by
  rw [homs_eq _ (fun _ => True) (by simp)]
  simp

theorem homs_edge : (homs edgeG X : ℤ) = ∑ x, dg X x := by
  rw [homs_eq _ (fun f => X.Adj (f 0) (f 1)) fun f => by
    simp only [Fin.forall_fin_two]; simp [X.adj_comm]]
  simp only [sum_cons, sum_nil]
  rfl

theorem homs_path : (homs pathG X : ℤ) = ∑ x, dg X x * dg X x := by
  rw [homs_eq _ (fun f => X.Adj (f 0) (f 1) ∧ X.Adj (f 1) (f 2)) fun f => by
    simp only [Fin.forall_fin_succ, SimpleGraph.pathGraph_adj]
    simp [X.adj_comm]
    intro _; exact X.adj_comm _ _]
  simp only [sum_cons, sum_nil]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [dg, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  change @ite ℤ (X.Adj x y ∧ X.Adj y z) (Classical.propDecidable _) 1 0 = _
  rw [adj_symm y x]
  by_cases h1 : X.Adj x y <;> by_cases h2 : X.Adj y z <;> simp [adj, h1, h2]

theorem homs_c3 : (homs (SimpleGraph.cycleGraph 3) X : ℤ) = ∑ x, ∑ y, adj X x y * cn X y x := by
  rw [homs_eq _ (fun f => X.Adj (f 0) (f 1) ∧ X.Adj (f 1) (f 2) ∧ X.Adj (f 2) (f 0)) fun f => by
    simp only [Fin.forall_fin_succ, SimpleGraph.cycleGraph_adj]
    simp [X.adj_comm]; tauto]
  simp only [sum_cons, sum_nil, cn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  change @ite ℤ (X.Adj x y ∧ X.Adj y z ∧ X.Adj z x) (Classical.propDecidable _) 1 0 = _
  by_cases h1 : X.Adj x y <;> by_cases h2 : X.Adj y z <;> by_cases h3 : X.Adj z x <;>
    simp [adj, h1, h2, h3]

theorem homs_c4 : (homs (SimpleGraph.cycleGraph 4) X : ℤ) = ∑ x, ∑ y, cn X x y * cn X x y := by
  rw [homs_eq _ (fun f => X.Adj (f 0) (f 1) ∧ X.Adj (f 1) (f 2) ∧ X.Adj (f 2) (f 3) ∧ X.Adj (f 3) (f 0)) fun f => by
    simp only [Fin.forall_fin_succ, SimpleGraph.cycleGraph_adj]
    simp [X.adj_comm]; tauto]
  simp only [sum_cons, sum_nil]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [cn, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun w _ => ?_
  rw [adj_symm x w, adj_symm w z]
  change @ite ℤ (X.Adj x y ∧ X.Adj y z ∧ X.Adj z w ∧ X.Adj w x) (Classical.propDecidable _) 1 0 = _
  by_cases h1 : X.Adj x y <;> by_cases h2 : X.Adj y z <;> by_cases h3 : X.Adj z w <;> by_cases h4 : X.Adj w x <;>
    simp [adj, h1, h2, h3, h4]

theorem homs_c6 : (homs (SimpleGraph.cycleGraph 6) X : ℤ) =
    ∑ x, ∑ y, ∑ z, cn X x y * cn X y z * cn X z x := by
  rw [homs_eq _ (fun f => (X.Adj (f 0) (f 1) ∧ X.Adj (f 1) (f 2)) ∧ (X.Adj (f 2) (f 3) ∧ X.Adj (f 3) (f 4)) ∧
      (X.Adj (f 4) (f 5) ∧ X.Adj (f 5) (f 0))) fun f => by
    simp only [Fin.forall_fin_succ, SimpleGraph.cycleGraph_adj]
    simp [X.adj_comm]; tauto]
  simp only [sum_cons, sum_nil]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h : ∀ z, cn X x y * cn X y z * cn X z x = ∑ u, ∑ v, ∑ w, if (X.Adj x u ∧ X.Adj u y) ∧
      (X.Adj y v ∧ X.Adj v z) ∧ (X.Adj z w ∧ X.Adj w x) then 1 else 0 := by
    intro z
    rw [cn, cn, cn, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [adj, ite_and]
    split_ifs <;> simp
  simp only [h]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by
    by_cases hh : (X.Adj x u ∧ X.Adj u y) ∧ (X.Adj y v ∧ X.Adj v z) ∧ (X.Adj z w ∧ X.Adj w x)
    · exact (ite_eq_left hh).trans (ite_eq_left hh).symm
    · exact (ite_eq_right hh).trans (ite_eq_right hh).symm

/-! ### The conditions -/

/-- The conditions that six counts can see: `n + 1` is the degree. -/
structure PlaneLike (X : SimpleGraph V) (n : ℤ) : Prop where
  deg : ∀ x, dg X x = n + 1
  one : ∀ x y, x ≠ y → cn X x y * (cn X x y - 1) = 0
  tri : ∀ x y, adj X x y * cn X y x = 0
  trans : ∀ x y z, cn X x y * cn X y z * (1 + (if z = x then n else 0) - cn X z x) = 0

theorem PlaneLike.le_one {n : ℤ} (h : PlaneLike X n) {x y : V} (hxy : x ≠ y) : cn X x y ≤ 1 := by
  rcases mul_eq_zero.1 (h.one x y hxy) with h | h <;> omega

theorem sum_cn_cn {k : ℤ} (h : ∀ x, dg X x = k) : ∑ x, ∑ y, ∑ z, cn X x y * cn X y z = ∑ _x : V, k ^ 4 := by
  have h1 : ∀ y, ∑ z, cn X y z = k ^ 2 := by
    intro y
    unfold cn
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have : ∀ w, ∑ z, adj X w z = k := h
    simp only [this, ← Finset.sum_mul]
    ring
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [← Finset.mul_sum, h1, ← Finset.sum_mul]; ring

theorem sum_trans {k n : ℤ} (h : ∀ x, dg X x = k) :
    ∑ x, ∑ y, ∑ z, cn X x y * cn X y z * (1 + (if z = x then n else 0) - cn X z x) =
      (homs vertexG X : ℤ) * k ^ 4 + n * homs (SimpleGraph.cycleGraph 4) X - homs (SimpleGraph.cycleGraph 6) X := by
  rw [homs_vertex, homs_c4, homs_c6, Finset.sum_mul, Finset.mul_sum]
  simp only [one_mul]
  rw [← sum_cn_cn h, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : n * (cn X x y * cn X x y) = ∑ z, cn X x y * cn X y z * if z = x then n else 0 := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [cn_symm y x]; ring
  rw [this, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem sum_cn : ∑ x, ∑ y, cn X x y = ∑ x, dg X x * dg X x := by
  have h2 : ∀ x, ∑ y, cn X x y = ∑ y, adj X x y * dg X y := fun x => by
    unfold cn; rw [Finset.sum_comm]; simp only [← Finset.mul_sum]; rfl
  simp only [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]; congr 1
  exact Finset.sum_congr rfl fun x _ => adj_symm x y

theorem sum_one : ∑ x, ∑ y, (if x = y then 0 else cn X x y * (cn X x y - 1)) =
    (homs (SimpleGraph.cycleGraph 4) X : ℤ) - 2 * homs pathG X + homs edgeG X := by
  have h1 : ∀ x y, (if x = y then 0 else cn X x y * (cn X x y - 1)) =
      cn X x y * cn X x y - cn X x y - if x = y then dg X x * dg X x - dg X x else 0 := by
    intro x y
    split_ifs with h
    · subst h; rw [cn_self]; ring
    · ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [homs_c4, homs_path, homs_edge, sum_cn]; ring

theorem sum_deg (k : ℤ) : ∑ x, (dg X x - k) * (dg X x - k) =
    (homs pathG X : ℤ) - 2 * k * homs edgeG X + k ^ 2 * homs vertexG X := by
  rw [homs_path, homs_edge, homs_vertex, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Five of the six counts carry over everything but the absence of triangles. -/
theorem half_transfer {W : Type*} [Fintype W] {Y : SimpleGraph W} {n : ℤ} (_ : 0 ≤ n) (h : PlaneLike Y n)
    (h1 : homs vertexG X = homs vertexG Y) (h2 : homs edgeG X = homs edgeG Y) (h3 : homs pathG X = homs pathG Y)
    (h5 : homs (SimpleGraph.cycleGraph 4) X = homs (SimpleGraph.cycleGraph 4) Y)
    (h6 : homs (SimpleGraph.cycleGraph 6) X = homs (SimpleGraph.cycleGraph 6) Y) : (∀ x, dg X x = n + 1) ∧
    (∀ x y, x ≠ y → cn X x y * (cn X x y - 1) = 0) ∧
    ∀ x y z, cn X x y * cn X y z * (1 + (if z = x then n else 0) - cn X z x) = 0 := by
  have deg : ∀ x, dg X x = n + 1 := by
    have e : ∑ x, (dg X x - (n + 1)) * (dg X x - (n + 1)) = 0 := by
      rw [sum_deg, h1, h2, h3, ← sum_deg]
      exact Finset.sum_eq_zero fun y _ => by rw [h.deg y]; ring
    intro x
    have := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_self_nonneg (dg X x - (n + 1))).1 e x (Finset.mem_univ x)
    exact sub_eq_zero.1 (mul_self_eq_zero.1 this)
  have one : ∀ x y, x ≠ y → cn X x y * (cn X x y - 1) = 0 := by
    have nn : ∀ x y, 0 ≤ if x = y then 0 else cn X x y * (cn X x y - 1) := by
      intro x y
      split_ifs
      · exact le_rfl
      · rcases (cn_nonneg (X := X) x y).eq_or_lt with h | h
        · rw [← h]; simp
        · exact mul_nonneg h.le (by omega)
    have e : ∑ x, ∑ y, (if x = y then 0 else cn X x y * (cn X x y - 1)) = 0 := by
      rw [sum_one, h2, h3, h5, ← sum_one]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hxy
      exacts [rfl, h.one x y hxy]
    intro x y hxy
    have e1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => nn x y).1 e x (Finset.mem_univ x)
    have e2 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => nn x y).1 e1 y (Finset.mem_univ y)
    rwa [ite_eq_right hxy] at e2
  refine ⟨deg, one, ?_⟩
  · have nn : ∀ x y z, 0 ≤ cn X x y * cn X y z * (1 + (if z = x then n else 0) - cn X z x) := by
      intro x y z
      refine mul_nonneg (mul_nonneg (cn_nonneg _ _) (cn_nonneg _ _)) ?_
      split_ifs with hz
      · subst hz; rw [cn_self, deg]; omega
      · rcases mul_eq_zero.1 (one z x hz) with h | h <;> omega
    have e : ∑ x, ∑ y, ∑ z, cn X x y * cn X y z * (1 + (if z = x then n else 0) - cn X z x) = 0 := by
      rw [sum_trans deg, h1, h5, h6, ← sum_trans h.deg]
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun z _ => h.trans x y z
    intro x y z
    have e1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      Finset.sum_nonneg fun z _ => nn x y z).1 e x (Finset.mem_univ x)
    have e2 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Finset.sum_nonneg fun z _ => nn x y z).1 e1 y
      (Finset.mem_univ y)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => nn x y z).1 e2 z (Finset.mem_univ z)

/-- **The six counts carry the conditions over from one graph to another.** -/
theorem PlaneLike.transfer {W : Type*} [Fintype W] {Y : SimpleGraph W} {n : ℤ} (n0 : 0 ≤ n) (h : PlaneLike Y n)
    (h1 : homs vertexG X = homs vertexG Y) (h2 : homs edgeG X = homs edgeG Y) (h3 : homs pathG X = homs pathG Y)
    (h4 : homs (SimpleGraph.cycleGraph 3) X = homs (SimpleGraph.cycleGraph 3) Y)
    (h5 : homs (SimpleGraph.cycleGraph 4) X = homs (SimpleGraph.cycleGraph 4) Y)
    (h6 : homs (SimpleGraph.cycleGraph 6) X = homs (SimpleGraph.cycleGraph 6) Y) : PlaneLike X n := by
  obtain ⟨deg, one, trans⟩ := half_transfer n0 h h1 h2 h3 h5 h6
  refine ⟨deg, one, ?_, trans⟩
  have nn : ∀ x y, 0 ≤ adj X x y * cn X y x := fun x y => mul_nonneg (adj_nonneg _ _) (cn_nonneg _ _)
  have e : ∑ x, ∑ y, adj X x y * cn X y x = 0 := by
    rw [← homs_c3, h4, homs_c3]
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => h.tri x y
  intro x y
  have e1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => nn x y).1 e x (Finset.mem_univ x)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => nn x y).1 e1 y (Finset.mem_univ y)

end Planes
