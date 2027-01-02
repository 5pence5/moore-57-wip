import Planes.Classical

/-!
# Five planar graphs are enough, and they combine into one

The path and the triangle can be left out. The number of paths is squeezed between two inequalities. Without the
triangle count, a side of the graph could be joined to itself. It would then be a regular graph in which any two
vertices have exactly one common neighbour, and the trace argument of the friendship theorem excludes this.

For planes of a given order, a disjoint union of copies of the five graphs does the work of all five.
-/

open Configuration Function Matrix
open scoped Classical LinearAlgebra.Projectivization

namespace Planes
universe u
variable {V : Type*} [Fintype V] {X : SimpleGraph V}

/-- No regular graph of degree at least three has exactly one common neighbour for any two vertices. -/
theorem no_friends {n : ℕ} (hn : 1 < n) (h : ∀ x y, cn X x y = 1 + if x = y then (n : ℤ) else 0)
    (hc : (Fintype.card V : ℤ) = n ^ 2 + n + 1) : False := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have := Fact.mk hp
  have n0 : ((n : ℤ) : ZMod p) = 0 := by rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hpn
  let M : Matrix V V (ZMod p) := Matrix.of fun x y => ((adj X x y : ℤ) : ZMod p)
  let J : Matrix V V (ZMod p) := Matrix.of fun _ _ => 1
  have hdeg : ∀ x, ∑ y, M x y = 1 := by
    intro x
    have h1 := h x x
    rw [cn_self, ite_eq_left rfl] at h1
    have := congrArg (Int.cast (R := ZMod p)) h1
    rw [dg, Int.cast_sum, Int.cast_add, n0, add_zero, Int.cast_one] at this
    exact this
  have h2 : M * M = J := by
    ext x y
    have := congrArg (Int.cast (R := ZMod p)) (h x y)
    rw [cn, Int.cast_sum] at this
    simp only [Int.cast_mul] at this
    refine (Matrix.mul_apply.trans this).trans ?_
    split_ifs
    · rw [Int.cast_add, n0, add_zero, Int.cast_one]; rfl
    · rw [add_zero, Int.cast_one]; rfl
  have h3 : M * J = J := by
    ext x y
    rw [Matrix.mul_apply]
    change ∑ z, M x z * 1 = 1
    simp only [mul_one]; exact hdeg x
  have h4 : ∀ m, M ^ (m + 2) = J := by
    intro m
    induction m with
    | zero => rw [zero_add, sq, h2]
    | succ m ih => rw [show m + 1 + 2 = (m + 2) + 1 by ring, pow_succ', ih, h3]
  have h5 := ZMod.trace_pow_card M
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hp.two_le
  have h6 : ∀ q, q = m + 2 → M ^ q = J := by rintro q rfl; exact h4 m
  rw [h6 p hm] at h5
  have h7 : J.trace = 1 := by
    have := congrArg (Int.cast (R := ZMod p)) hc
    push_cast at this
    have n0' : (n : ZMod p) = 0 := by simpa using n0
    rw [n0'] at this
    change ∑ _x : V, (1 : ZMod p) = 1
    simp [this]
  have h8 : M.trace = 0 := Finset.sum_eq_zero fun x _ => by
    change ((adj X x x : ℤ) : ZMod p) = 0; simp [adj]
  rw [h7, h8, zero_pow hp.ne_zero] at h5
  exact one_ne_zero h5

/-! ### The path and the triangle follow -/

section
variable {n : ℕ} (deg : ∀ x, dg X x = n + 1) (one : ∀ x y, x ≠ y → cn X x y * (cn X x y - 1) = 0)
  (trans : ∀ x y z, cn X x y * cn X y z * (1 + (if z = x then (n : ℤ) else 0) - cn X z x) = 0)
include deg one trans

/-- If the common-neighbour relation is transitive, adjacent vertices have no common neighbour. -/
theorem no_triangle (hn : 1 < n) (x y : V) (hxy : X.Adj x y) : cn X y x = 0 := by
  by_contra h0
  have sym : ∀ {a b}, cn X a b ≠ 0 → cn X b a ≠ 0 := fun h => by rwa [cn_symm]
  have tr : ∀ {a b c}, cn X a b ≠ 0 → cn X b c ≠ 0 → cn X a c ≠ 0 := by
    intro a b c h1 h2 h4
    have h3 := (mul_eq_zero.1 (trans a b c)).resolve_left (mul_ne_zero h1 h2)
    rw [cn_symm c a, h4] at h3
    split_ifs at h3 <;> omega
  have via : ∀ {a b w}, X.Adj a w → X.Adj w b → cn X a b ≠ 0 := fun h1 h2 => cn_ne_zero.2 ⟨_, h1, h2⟩
  let S : Set V := {z | cn X x z ≠ 0}
  have closed : ∀ z ∈ S, ∀ w, X.Adj z w → w ∈ S := by
    intro z hz w hw
    obtain ⟨u, h1, h2⟩ := cn_ne_zero.1 hz
    have hu : cn X x u ≠ 0 := tr (sym h0) (via hxy.symm h1)
    exact tr hu (via h2 hw)
  have val : ∀ a b, cn X a b ≠ 0 → cn X a b = 1 + if a = b then (n : ℤ) else 0 := by
    intro a b hab
    split_ifs with h
    · subst h; rw [cn_self, deg]; ring
    · have := (mul_eq_zero.1 (one a b h)).resolve_left hab
      omega
  have hcn : ∀ a b : S, cn (X.induce S) a b = cn X a.1 b.1 := by
    intro a b
    unfold cn
    have h1 : ∀ z : S, adj (X.induce S) a z * adj (X.induce S) z b = adj X a.1 z.1 * adj X z.1 b.1 := fun z => rfl
    simp only [h1]
    have h2 : ∑ z : S, adj X a.1 z.1 * adj X z.1 b.1 = ∑ z ∈ Finset.univ.filter (· ∈ S), adj X a.1 z * adj X z b.1 :=
      (Finset.sum_subtype _ (by simp) fun z => adj X a.1 z * adj X z b.1).symm
    refine h2.trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · rfl
    · have : ¬ X.Adj a.1 z := fun h => hz (closed a.1 a.2 z h)
      simp [adj, this]
  refine no_friends (X := X.induce S) hn (fun a b => ?_) ?_
  · rw [hcn, val a.1 b.1 (tr (sym a.2) b.2)]
    simp only [Subtype.ext_iff]
  · have h1 : ∑ y, cn X x y = (n + 1) * (n + 1) := by
      unfold cn; rw [Finset.sum_comm]; simp only [← Finset.mul_sum]
      have : ∀ w, ∑ z, adj X w z = n + 1 := deg
      simp only [this, ← Finset.sum_mul]
    have h2 : ∀ y, cn X x y = (if y ∈ S then 1 else 0) + if x = y then (n : ℤ) else 0 := by
      intro y
      by_cases hy : y ∈ S
      · rw [ite_eq_left hy, val x y hy]
      · have hne : x ≠ y := by rintro rfl; exact hy (by change cn X x x ≠ 0; rw [cn_self, deg]; positivity)
        rw [ite_eq_right hy, ite_eq_right hne, not_not.1 hy]; rfl
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
    rw [Finset.sum_boole] at h1
    have h3 : Fintype.card S = (Finset.univ.filter (· ∈ S)).card := Fintype.card_subtype _
    rw [h3]; linear_combination h1
end

variable {W : Type*} [Fintype W] {Y : SimpleGraph W} {n : ℕ}

theorem path_eq (h : PlaneLike Y n) (h1 : homs vertexG X = homs vertexG Y) (h2 : homs edgeG X = homs edgeG Y)
    (h5 : homs (SimpleGraph.cycleGraph 4) X = homs (SimpleGraph.cycleGraph 4) Y) : homs pathG X = homs pathG Y := by
  have a1 : (0 : ℤ) ≤ (homs (SimpleGraph.cycleGraph 4) X : ℤ) - 2 * homs pathG X + homs edgeG X := by
    rw [← sum_one]
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact le_rfl
    · rcases (cn_nonneg (X := X) x y).eq_or_lt with h | h
      · rw [← h]; simp
      · exact mul_nonneg h.le (by omega)
  have a2 : (homs (SimpleGraph.cycleGraph 4) Y : ℤ) - 2 * homs pathG Y + homs edgeG Y = 0 := by
    rw [← sum_one]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hxy
    exacts [rfl, h.one x y hxy]
  have a3 : (0 : ℤ) ≤ (homs pathG X : ℤ) - 2 * (n + 1) * homs edgeG X + (n + 1) ^ 2 * homs vertexG X := by
    rw [← sum_deg]; exact Finset.sum_nonneg fun x _ => mul_self_nonneg _
  have a4 : (homs pathG Y : ℤ) - 2 * (n + 1) * homs edgeG Y + (n + 1) ^ 2 * homs vertexG Y = 0 := by
    rw [← sum_deg]; exact Finset.sum_eq_zero fun x _ => by rw [h.deg x]; ring
  rw [h2, h5] at a1
  rw [h1, h2] at a3
  exact_mod_cast (by linarith : (homs pathG X : ℤ) = homs pathG Y)

/-- The five graphs give the same numbers of homomorphisms: one vertex, one edge, the cycles of lengths 4 and 6, and
the chamfered cube. -/
structure SameFive {V W : Type*} (X : SimpleGraph V) (Y : SimpleGraph W) : Prop where
  vertex : homs vertexG X = homs vertexG Y
  edge : homs edgeG X = homs edgeG Y
  c4 : homs (SimpleGraph.cycleGraph 4) X = homs (SimpleGraph.cycleGraph 4) Y
  c6 : homs (SimpleGraph.cycleGraph 6) X = homs (SimpleGraph.cycleGraph 6) Y
  cube : homs cubeG X = homs cubeG Y

/-- **Five counts determine the other two.** -/
theorem SameFive.sameCounts (hn : 1 < n) (h : PlaneLike Y n) (s : SameFive X Y) : SameCounts X Y := by
  have hp := path_eq h s.vertex s.edge s.c4
  obtain ⟨deg, one, trans⟩ := half_transfer (Int.natCast_nonneg _) h s.vertex s.edge hp s.c4 s.c6
  refine ⟨s.vertex, s.edge, hp, ?_, s.c4, s.c6, s.cube⟩
  zify
  rw [homs_c3, homs_c3, Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => h.tri x y]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hxy : X.Adj x y
  · rw [no_triangle deg one trans hn x y hxy, mul_zero]
  · simp [adj, hxy]

/-! ### Disjoint unions -/

/-- `a` disjoint copies of a graph. -/
def copies {U : Type*} (a : ℕ) (F : SimpleGraph U) : SimpleGraph (Fin a × U) where
  Adj x y := x.1 = y.1 ∧ F.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

theorem homs_copies {U V : Type*} (a : ℕ) (F : SimpleGraph U) (X : SimpleGraph V) :
    homs (copies a F) X = homs F X ^ a := by
  have e : (copies a F →g X) ≃ (Fin a → (F →g X)) :=
    ⟨fun f i => ⟨fun u => f (i, u), fun h => f.map_rel ⟨rfl, h⟩⟩,
     fun g => ⟨fun p => g p.1 p.2, fun {p q} h => by
      obtain ⟨i, u⟩ := p; obtain ⟨j, v⟩ := q; obtain ⟨h1, h2⟩ := h; cases h1; exact (g i).map_rel h2⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [homs, Nat.card_congr e, Nat.card_fun, Nat.card_fin]; rfl

/-- The disjoint union of two graphs. -/
def union {U U' : Type*} (F : SimpleGraph U) (G : SimpleGraph U') : SimpleGraph (U ⊕ U') where
  Adj x y := match x, y with
    | .inl a, .inl b => F.Adj a b
    | .inr a, .inr b => G.Adj a b
    | _, _ => False
  symm := ⟨by rintro (p | l) (q | k) h; exacts [h.symm, h, h, h.symm]⟩
  loopless := ⟨by rintro (p | l) h; exacts [h.ne rfl, h.ne rfl]⟩

theorem homs_union {U U' V : Type*} (F : SimpleGraph U) (G : SimpleGraph U') (X : SimpleGraph V) :
    homs (union F G) X = homs F X * homs G X := by
  have e : (union F G →g X) ≃ (F →g X) × (G →g X) :=
    ⟨fun f => ⟨⟨fun u => f (.inl u), fun h => f.map_rel (a := .inl _) (b := .inl _) h⟩,
        ⟨fun u => f (.inr u), fun h => f.map_rel (a := .inr _) (b := .inr _) h⟩⟩,
     fun g => ⟨Sum.elim g.1 g.2, by
      rintro (p | l) (q | k) h
      exacts [g.1.map_rel h, h.elim, h.elim, g.2.map_rel h]⟩,
     fun f => by ext (u | u) <;> rfl, fun _ => rfl⟩
  rw [homs, Nat.card_congr e, Nat.card_prod]; rfl

theorem homs_le {U V : Type*} [Fintype U] [Fintype V] (F : SimpleGraph U) (X : SimpleGraph V) :
    homs F X ≤ Fintype.card V ^ Fintype.card U := by
  rw [homs, ← Fintype.card_fun, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective (fun f : F →g X => (f : U → V)) DFunLike.coe_injective

/-- A high power separates the two factors. -/
theorem separate_lt {x y g h a B : ℕ} (hxy : x < y) (hx : x ≤ B) (hg : g ≤ B) (hh : 0 < h) (ha : B * B ≤ a) :
    x ^ a * g < y ^ a * h := by
  have hy : 0 < y := by omega
  rcases Nat.eq_zero_or_pos (x ^ a * g) with h0 | h0
  · rw [h0]; positivity
  have hx0 : 0 < x ∨ a = 0 := by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · right; by_contra ha0; simp [ha0] at h0
    · exact .inl h
  have hg0 : 0 < g := Nat.pos_of_mul_pos_left h0
  have hB : 0 < B := by omega
  have hx0 : 0 < x := hx0.resolve_right (by rintro rfl; nlinarith)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a from (Nat.mul_pos hB hB).trans_le ha)
  have h1 : x ^ (b + 1) + (b + 1) * x ^ b ≤ (x + 1) ^ (b + 1) := by
    have : ∀ m : ℕ, x ^ (m + 1) + (m + 1) * x ^ m ≤ (x + 1) ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ (x + 1)]
        refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
        have : 0 ≤ (m + 1) * x ^ m := Nat.zero_le _
        nlinarith [pow_succ x m, pow_succ x (m + 1)]
    exact this b
  have h2 : x ^ (b + 1) * g ≤ (b + 1) * x ^ b := by
    have : x * g ≤ b + 1 := (Nat.mul_le_mul hx hg).trans ha
    calc x ^ (b + 1) * g = x ^ b * (x * g) := by ring
      _ ≤ x ^ b * (b + 1) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have h3 : 0 < x ^ (b + 1) := by positivity
  have h4 : (x + 1) ^ (b + 1) ≤ y ^ (b + 1) := Nat.pow_le_pow_left hxy _
  have := Nat.le_mul_of_pos_right (y ^ (b + 1)) hh
  omega

theorem separate {x y g h a B : ℕ} (hg0 : 0 < g ∨ x ≤ y) (hh : 0 < h) (hy : y ≤ B) (hx : x < y → g ≤ B) (hhB : h ≤ B)
    (ha : B * B ≤ a) (e : x ^ a * g = y ^ a * h) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd e (separate_lt h1 (h1.le.trans hy) (hx h1) hh ha).ne
  · exact h1
  · exact absurd e (separate_lt h1 hy hhB (hg0.resolve_right (by omega)) ha).ne'

/-- `a` vertices, `b` edges, `c` cycles of length 4, `d` cycles of length 6 and one chamfered cube. -/
def oneG (a b c d : ℕ) := union (copies a vertexG) (union (copies b edgeG) (union (copies c (SimpleGraph.cycleGraph 4))
  (union (copies d (SimpleGraph.cycleGraph 6)) cubeG)))


theorem homs_pos {U V : Type*} [Finite U] [Finite V] {F : SimpleGraph U} {X : SimpleGraph V} (f : F →g X) :
    0 < homs F X := by
  have := Finite.of_injective (fun f : F →g X => (f : U → V)) DFunLike.coe_injective
  have : Nonempty (F →g X) := ⟨f⟩
  exact Nat.card_pos

/-- On graphs with `N` vertices, many copies of `F` next to `G` do the work of both. -/
theorem split_same {U U' V W : Type*} [Fintype U] [Fintype U'] [Fintype V] [Fintype W] {F : SimpleGraph U}
    {G : SimpleGraph U'} {X : SimpleGraph V} {Y : SimpleGraph W} {a : ℕ} (hV : Fintype.card V = Fintype.card W)
    (hF : 0 < homs F Y) (hG : 0 < homs G Y)
    (ha : ((Fintype.card W) ^ (Fintype.card U + Fintype.card U')) ^ 2 ≤ a)
    (e : homs (union (copies a F) G) X = homs (union (copies a F) G) Y) :
    homs F X = homs F Y ∧ homs G X = homs G Y := by
  rw [homs_union, homs_union, homs_copies, homs_copies] at e
  have hW : 0 < Fintype.card W ∨ Fintype.card U + Fintype.card U' = 0 := by
    by_contra hc
    push Not at hc
    have h0 : Fintype.card W = 0 := by omega
    have h1 := homs_le F Y
    have h2 := homs_le G Y
    rw [h0] at h1 h2
    rcases Nat.eq_zero_or_pos (Fintype.card U) with h | h
    · rw [zero_pow (by omega)] at h2; omega
    · rw [zero_pow (by omega)] at h1; omega
  have le1 : Fintype.card W ^ Fintype.card U ≤ Fintype.card W ^ (Fintype.card U + Fintype.card U') := by
    rcases hW with h | h
    · exact Nat.pow_le_pow_right h (by omega)
    · rw [h, show Fintype.card U = 0 by omega]
  have le2 : Fintype.card W ^ Fintype.card U' ≤ Fintype.card W ^ (Fintype.card U + Fintype.card U') := by
    rcases hW with h | h
    · exact Nat.pow_le_pow_right h (by omega)
    · rw [h, show Fintype.card U' = 0 by omega]
  have hg : 0 < homs G X ∨ homs F X ≤ homs F Y := by
    by_contra hc
    push Not at hc
    rw [Nat.le_zero.1 hc.1, mul_zero] at e
    exact absurd e (by positivity)
  have h1 := separate hg hG ((homs_le F Y).trans le1) (fun _ => ((homs_le G X).trans (by rw [hV])).trans le2)
    ((homs_le G Y).trans le2) (by rwa [← sq]) e
  refine ⟨h1, ?_⟩
  rw [h1] at e
  exact Nat.eq_of_mul_eq_mul_left (by positivity) e

theorem homs_vertex' {V : Type*} [Fintype V] (X : SimpleGraph V) : homs vertexG X = Fintype.card V := by
  zify; rw [homs_vertex]; simp

/-- Many single vertices fix the number of vertices. -/
theorem split_vertex {U' V W : Type*} [Fintype U'] [Fintype V] [Fintype W] {G : SimpleGraph U'} {X : SimpleGraph V}
    {Y : SimpleGraph W} {a : ℕ} (hG : 0 < homs G Y) (ha : ((Fintype.card W) ^ (1 + Fintype.card U')) ^ 2 ≤ a)
    (hW : 0 < Fintype.card W) (e : homs (union (copies a vertexG) G) X = homs (union (copies a vertexG) G) Y) :
    Fintype.card V = Fintype.card W ∧ homs G X = homs G Y := by
  rw [homs_union, homs_union, homs_copies, homs_copies, homs_vertex', homs_vertex'] at e
  have le1 : Fintype.card W ≤ Fintype.card W ^ (1 + Fintype.card U') := Nat.le_self_pow (by omega) _
  have le2 : Fintype.card W ^ Fintype.card U' ≤ Fintype.card W ^ (1 + Fintype.card U') :=
    Nat.pow_le_pow_right hW (by omega)
  have hg : 0 < homs G X ∨ Fintype.card V ≤ Fintype.card W := by
    by_contra hc
    push Not at hc
    rw [Nat.le_zero.1 hc.1, mul_zero] at e
    exact absurd e (by positivity)
  have h1 := separate hg hG le1 (fun h => ((homs_le G X).trans (Nat.pow_le_pow_left h.le _)).trans le2)
    ((homs_le G Y).trans le2) (by rwa [← sq]) e
  refine ⟨h1, ?_⟩
  rw [h1] at e
  exact Nat.eq_of_mul_eq_mul_left (by positivity) e

/-- **One count is enough.** For every `N` there are numbers `a, b, c, d` such that one count, from the disjoint union
of `a` vertices, `b` edges, `c` four-cycles, `d` six-cycles and one chamfered cube, does the work of all five, for
every graph `Y` with `N` vertices and at least one edge. -/
theorem one_count {N : ℕ} (hN : 0 < N) : ∃ a b c d : ℕ, ∀ {V W : Type*} [Fintype V] [Fintype W] {X : SimpleGraph V}
    {Y : SimpleGraph W}, Fintype.card W = N → 0 < homs cubeG Y → 0 < homs edgeG Y →
    0 < homs (SimpleGraph.cycleGraph 4) Y → 0 < homs (SimpleGraph.cycleGraph 6) Y →
    homs (oneG a b c d) X = homs (oneG a b c d) Y → SameFive X Y := by
  obtain ⟨d, hd⟩ : ∃ d, (N ^ (6 + Fintype.card (Fin 16 ⊕ Fin 16))) ^ 2 ≤ d := ⟨_, le_rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, (N ^ (4 + Fintype.card ((Fin d × Fin 6) ⊕ (Fin 16 ⊕ Fin 16)))) ^ 2 ≤ c := ⟨_, le_rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (N ^ (2 + Fintype.card ((Fin c × Fin 4) ⊕ ((Fin d × Fin 6) ⊕ (Fin 16 ⊕ Fin 16))))) ^ 2 ≤ b :=
    ⟨_, le_rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, (N ^ (1 + Fintype.card ((Fin b × Fin 2) ⊕ ((Fin c × Fin 4) ⊕ ((Fin d × Fin 6) ⊕
    (Fin 16 ⊕ Fin 16)))))) ^ 2 ≤ a := ⟨_, le_rfl⟩
  refine ⟨a, b, c, d, fun {V W} _ _ {X Y} hW p0 p2 p4 p6 e => ?_⟩
  subst hW
  have q6 : 0 < homs (union (copies d (SimpleGraph.cycleGraph 6)) cubeG) Y := by
    rw [homs_union, homs_copies]; positivity
  have q4 : 0 < homs (union (copies c (SimpleGraph.cycleGraph 4)) (union (copies d (SimpleGraph.cycleGraph 6)) cubeG)) Y := by
    rw [homs_union, homs_copies]; positivity
  have q2 : 0 < homs (union (copies b edgeG) (union (copies c (SimpleGraph.cycleGraph 4))
      (union (copies d (SimpleGraph.cycleGraph 6)) cubeG))) Y := by
    rw [homs_union, homs_copies]; positivity
  obtain ⟨hV, e⟩ := split_vertex q2 ha hN e
  obtain ⟨e2, e⟩ := split_same hV p2 q4 (by rw [Fintype.card_fin]; exact hb) e
  obtain ⟨e4, e⟩ := split_same hV p4 q6 (by rw [Fintype.card_fin]; exact hc) e
  obtain ⟨e6, e⟩ := split_same hV p6 p0 (by rw [Fintype.card_fin]; exact hd) e
  exact ⟨by rw [homs_vertex', homs_vertex', hV], e2, e4, e6, e⟩

/-! ### For planes -/

/-- A bipartite graph has a homomorphism to every graph with an edge. -/
theorem homs_pos_of_bipartite {U V : Type*} [Finite U] [Finite V] {F : SimpleGraph U} {X : SimpleGraph V}
    (c : U → Bool) (hc : ∀ x y, F.Adj x y → c x ≠ c y) {u v : V} (huv : X.Adj u v) : 0 < homs F X :=
  homs_pos ⟨fun x => if c x then u else v, fun {x y} h => by
    have := hc x y h
    cases h1 : c x <;> cases h2 : c y <;> simp_all [X.adj_comm]⟩

section
variable {P L V : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L] [Fintype V] {X : SimpleGraph V}

/-- **Recognition by five counts.** -/
theorem recognise_five (h : SameFive X (inc P L)) :
    ∃ (P' L' : Type u) (_ : Membership P' L') (_ : ProjectivePlane P' L') (_ : Fintype P') (_ : Fintype L'),
      Nonempty (inc P' L' ≃g X) ∧ ProjectivePlane.order P' L' = ProjectivePlane.order P L ∧
      failures P' L' = failures P L :=
  recognise (h.sameCounts (ProjectivePlane.one_lt_order P L) planeLike_inc)
end

/-- **Recognition by one count.** For every order `n` there are `a, b, c, d` such that the number of homomorphisms from
one graph, the disjoint union of `a` vertices, `b` edges, `c` four-cycles, `d` six-cycles and one chamfered cube, tells
whether a graph is the incidence graph of a plane of order `n` with a given number of failures of Desargues' theorem. -/
theorem recognise_one (n : ℕ) : ∃ a b c d : ℕ, ∀ {P L V : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P]
    [Fintype L] [Fintype V] {X : SimpleGraph V}, ProjectivePlane.order P L = n →
    homs (oneG a b c d) X = homs (oneG a b c d) (inc P L) →
    ∃ (P' L' : Type u) (_ : Membership P' L') (_ : ProjectivePlane P' L') (_ : Fintype P') (_ : Fintype L'),
      Nonempty (inc P' L' ≃g X) ∧ ProjectivePlane.order P' L' = n ∧ failures P' L' = failures P L := by
  obtain ⟨a, b, c, d, H⟩ := one_count (N := 2 * (n ^ 2 + n + 1)) (by positivity)
  refine ⟨a, b, c, d, fun {P L V} _ _ _ _ _ {X} hn e => ?_⟩
  subst hn
  have hW : Fintype.card (P ⊕ L) = 2 * (ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1) := by
    have h1 := card_P (P := P) (L := L)
    have h2 := card_L (P := P) (L := L)
    rw [Fintype.card_sum]; zify; rw [h1, h2]; ring
  obtain ⟨p, -, -, l, -, -, -, -, -, h, -⟩ := ProjectivePlane.exists_config (P := P) (L := L)
  have he : ∃ u v, (inc P L).Adj u v := by
    obtain ⟨p⟩ : Nonempty P := ⟨p⟩
    obtain ⟨l, hl, -⟩ := exists_line (L := L) p p
    exact ⟨.inl p, .inr l, hl⟩
  obtain ⟨u, v, huv⟩ := he
  refine recognise_five (H hW ?_ ?_ ?_ ?_ e)
  · refine homs_pos_of_bipartite (Sum.elim (fun _ => true) fun _ => false) ?_ huv
    rintro (i | i) (j | j) h <;> simp_all [cubeG]
  · exact homs_pos_of_bipartite (fun i => decide (i.1 % 2 = 0)) (by decide) huv
  · exact homs_pos_of_bipartite (fun i => decide (i.1 % 2 = 0))
      (by simp only [SimpleGraph.cycleGraph_adj]; decide) huv
  · exact homs_pos_of_bipartite (fun i => decide (i.1 % 2 = 0))
      (by simp only [SimpleGraph.cycleGraph_adj]; decide) huv

/-- **Five counts recognise the plane over a finite field.** -/
theorem five_counts {K V : Type u} [Field K] [Finite K] [DecidableEq K] [Fintype (ℙ K (Fin 3 → K))] [Fintype V]
    {X : SimpleGraph V} (h : SameFive X (inc (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)))) :
    Nonempty (X ≃g inc (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))) :=
  seven_counts (h.sameCounts (ProjectivePlane.one_lt_order _ _) planeLike_inc)

/-- **One count recognises the plane over a finite field.** -/
theorem single_count (K : Type u) [Field K] [Finite K] [DecidableEq K] [Fintype (ℙ K (Fin 3 → K))] :
    ∃ a b c d : ℕ, ∀ {V : Type u} [Fintype V] {X : SimpleGraph V},
      homs (oneG a b c d) X = homs (oneG a b c d) (inc (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))) →
      Nonempty (X ≃g inc (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K))) := by
  obtain ⟨a, b, c, d, H⟩ := recognise_one.{u} (ProjectivePlane.order (ℙ K (Fin 3 → K)) (ℙ K (Fin 3 → K)))
  refine ⟨a, b, c, d, fun {V} _ {X} e => ?_⟩
  obtain ⟨P', L', i1, i2, i3, i4, ⟨i⟩, ho, hf⟩ := H rfl e
  have hD : Desarguesian P' L' := failures_eq_zero.1 (hf.trans (failures_eq_zero.2 desarguesian_field))
  obtain ⟨e, f, hef⟩ := exists_iso (K := K) hD (by rw [ho, order_field])
  exact ⟨i.symm.trans ⟨Equiv.sumCongr e f, by
    rintro (p | l) (q | k)
    exacts [Iff.rfl, (hef p k).symm, (hef q l).symm, Iff.rfl]⟩⟩

end Planes
