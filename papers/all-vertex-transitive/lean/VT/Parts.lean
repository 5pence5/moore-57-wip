import UniformPaths.Select

/-!
# Parts of a graph, and cuts between them

`H` is a spanning subgraph, `F i` are bipartite connected subgraphs of `H` that cover its edges, and
every vertex is in at most one *part* `i`, which lies in `F i`. A vertex without a part is *removed*.
Each part has two *nodes* in the double cover. We bound the number of edges of `H` between two sets
of nodes from below.
-/

open Finset Classical

namespace VT

open UniformPaths

variable {V ι : Type} [Fintype V] [Fintype ι]

/-- The parts and their subgraphs. `C i` is the vertex set of `F i`, `c i` its two sides and `p` gives
the part of a vertex. Every vertex of `F i` has at least `r` neighbours in part `i`. -/
structure Parts (H : SimpleGraph V) (p : V → Option ι) (C : ι → V → Prop) (c : ι → V → Bool)
    (F : ι → SimpleGraph V) (r : ℕ) : Prop where
  ne : ∀ i, ∃ v, C i v
  mem : ∀ v i, p v = some i → C i v
  le : ∀ i x y, (F i).Adj x y → H.Adj x y
  ends : ∀ i x y, (F i).Adj x y → C i x ∧ C i y
  sides : ∀ i x y, (F i).Adj x y → c i x ≠ c i y
  conn : ∀ i x y, C i x → C i y → (F i).Reachable x y
  cover : ∀ x y, H.Adj x y → ∃ i, (F i).Adj x y
  nb : ∀ i v, C i v → r ≤ #{y | p y = some i ∧ (F i).Adj v y}

/-- Both sides of every part have the same size. -/
def Equal (p : V → Option ι) (c : ι → V → Bool) : Prop :=
  ∀ i, #{v | p v = some i ∧ c i v = true} = #{v | p v = some i ∧ c i v = false}

/-- The node of a vertex of the double cover. -/
def nd (p : V → Option ι) (c : ι → V → Bool) (b : V × Bool) : Option (ι × Bool) :=
  (p b.1).map fun i => (i, xor (c i b.1) b.2)

/-- The vertices of the double cover in the nodes of `Y`. -/
noncomputable def XY (p : V → Option ι) (c : ι → V → Bool) (Y : Finset (ι × Bool)) :
    Finset (V × Bool) := {b | ∃ z ∈ Y, nd p c b = some z}

/-- The vertices that lie in a lift of some `F i` whose node is on the other side of the cut. -/
noncomputable def Bad (p : V → Option ι) (C : ι → V → Prop) (c : ι → V → Bool)
    (Y : Finset (ι × Bool)) : Finset (V × Bool) :=
  {b | p b.1 ≠ none ∧ ∃ i, C i b.1 ∧ ¬ (b ∈ XY p c Y ↔ (i, xor (c i b.1) b.2) ∈ Y)}

variable {H : SimpleGraph V} {p : V → Option ι} {C : ι → V → Prop} {c : ι → V → Bool}
  {F : ι → SimpleGraph V} {r : ℕ} {Y : Finset (ι × Bool)}

lemma mem_XY {b : V × Bool} {i : ι} (h : p b.1 = some i) :
    b ∈ XY p c Y ↔ (i, xor (c i b.1) b.2) ∈ Y := by
  simp [XY, nd, h]

lemma not_mem_XY {b : V × Bool} (h : p b.1 = none) : b ∉ XY p c Y := by
  simp [XY, nd, h]

/-- The edges of `dbl K` across the cut, without removed vertices, and with first end in `Q`. -/
noncomputable def crossing (K : SimpleGraph V) (p : V → Option ι) (c : ι → V → Bool)
    (Y : Finset (ι × Bool)) (Q : V → Prop) : Finset (V × V) :=
  {e | K.Adj e.1 e.2 ∧ p e.1 ≠ none ∧ p e.2 ≠ none ∧ Q e.1 ∧
    ¬ ((e.1, false) ∈ XY p c Y ↔ (e.2, true) ∈ XY p c Y)}

/-- Every bad vertex has `r` edges across the cut, and each edge has two ends. -/
lemma bad_edges (hP : Parts H p C c F r) (Q : V → Prop) (hQ : ∀ x y, H.Adj x y → Q x → Q y) :
    r * #{b ∈ Bad p C c Y | Q b.1} ≤ 2 * #(crossing H p c Y Q) := by
  set B := ({b ∈ Bad p C c Y | Q b.1} : Finset (V × Bool)) with hB
  rcases B.eq_empty_or_nonempty with h0 | ⟨b₀, hb₀⟩
  · simp [h0]
  have h1 : ∀ b, ∃ i, b ∈ B → C i b.1 ∧ ¬ (b ∈ XY p c Y ↔ (i, xor (c i b.1) b.2) ∈ Y) := by
    intro b
    by_cases hb : b ∈ B
    · obtain ⟨i, hi⟩ := (mem_filter.1 (mem_filter.1 hb).1).2.2
      exact ⟨i, fun _ => hi⟩
    · exact ⟨(mem_filter.1 (mem_filter.1 hb₀).1).2.2.choose, fun h => absurd h hb⟩
  choose w hw using h1
  have hw1 := fun b hb => (hw b hb).1
  have hw2 := fun b hb => (hw b hb).2
  let S : Finset (Σ _ : V × Bool, V) := B.sigma fun b => {y | p y = some (w b) ∧ (F (w b)).Adj b.1 y}
  have s1 : r * #B ≤ #S := by
    rw [card_sigma, mul_comm]
    exact card_nsmul_le_sum _ _ _ fun b hb => hP.nb _ _ (hw1 b hb)
  refine s1.trans ?_
  refine card_le_mul_card_image_of_maps_to (f := fun e : (Σ _ : V × Bool, V) =>
    if e.1.2 = false then (e.1.1, e.2) else (e.2, e.1.1)) ?_ 2 ?_
  · rintro ⟨⟨v, j⟩, y⟩ h
    obtain ⟨h1, h2⟩ := mem_sigma.1 h
    obtain ⟨h3, h4⟩ := (mem_filter.1 h2).2
    simp only at h1 h3 h4
    have hb := (mem_filter.1 (mem_filter.1 h1).1).2.1
    have hq := (mem_filter.1 h1).2
    have hs := hP.sides _ _ _ h4
    have hx := hw2 _ h1
    have hadj := hP.le _ _ _ h4
    have hy : ∀ j', (y, j') ∈ XY p c Y ↔ (w (v, j), xor (c (w (v, j)) y) j') ∈ Y := fun j' =>
      mem_XY h3
    have hc : c (w (v, j)) y = !(c (w (v, j)) v) := by
      revert hs; cases c (w (v, j)) v <;> cases c (w (v, j)) y <;> simp
    simp only [crossing, mem_filter, mem_univ, true_and]
    simp only at hx hb hq
    cases j
    · simp only [ite_true]
      refine ⟨hadj, hb, by simp [h3], hq, ?_⟩
      rw [hy, hc]; simpa using hx
    · simp only [Bool.true_eq_false, ite_false]
      refine ⟨hadj.symm, by simp [h3], hb, hQ _ _ hadj hq, ?_⟩
      rw [hy, hc]
      intro k; exact hx (by simpa using k.symm)
  · rintro ⟨x, y⟩ -
    refine le_trans (card_le_card (t := {⟨(x, false), y⟩, ⟨(y, true), x⟩}) ?_) card_le_two
    rintro ⟨⟨v, j⟩, z⟩ h
    have := (mem_filter.1 h).2
    cases j <;> simp at this ⊢
    · exact ⟨this.1, this.2⟩
    · exact ⟨this.2, this.1⟩

/-- No edge of `dbl H` between vertices that are neither bad nor removed crosses the cut. -/
lemma no_cross (hP : Parts H p C c F r) {a b : V × Bool} (hab : (dbl H).Adj a b)
    (ha : p a.1 ≠ none) (hb : p b.1 ≠ none) (ha' : a ∉ Bad p C c Y) (hb' : b ∉ Bad p C c Y) :
    a ∈ XY p c Y ↔ b ∈ XY p c Y := by
  obtain ⟨i, hi⟩ := hP.cover _ _ hab.1
  have he := hP.ends _ _ _ hi
  have hs := hP.sides _ _ _ hi
  have k : ∀ d : V × Bool, p d.1 ≠ none → d ∉ Bad p C c Y → C i d.1 →
      (d ∈ XY p c Y ↔ (i, xor (c i d.1) d.2) ∈ Y) := by
    intro d h1 h2 h3
    by_contra h4
    exact h2 (mem_filter.2 ⟨mem_univ _, h1, i, h3, h4⟩)
  rw [k a ha ha' he.1, k b hb hb' he.2]
  have : xor (c i a.1) a.2 = xor (c i b.1) b.2 := by
    have h2 := hab.2
    revert hs h2
    cases c i a.1 <;> cases c i b.1 <;> cases a.2 <;> cases b.2 <;> simp
  rw [this]

/-- Two vertices in the same lift of `F i` are joined in it. -/
lemma lift_conn (hP : Parts H p C c F r) {i : ι} {a b : V × Bool} (ha : C i a.1) (hb : C i b.1)
    (h : xor (c i a.1) a.2 = xor (c i b.1) b.2) : (dbl H).Reachable a b := by
  have inv : ∀ a b : V × Bool, (dbl (F i)).Reachable a b →
      xor (c i a.1) a.2 = xor (c i b.1) b.2 := by
    rintro a b ⟨q⟩
    induction q with
    | nil => rfl
    | @cons u v w e _ ih =>
      rw [← ih]
      have h1 := hP.sides i _ _ e.1
      have h2 := e.2
      revert h1 h2
      cases c i u.1 <;> cases c i v.1 <;> cases u.2 <;> cases v.2 <;> simp
  obtain ⟨j, hj⟩ := dbl_lift' (hP.conn i _ _ ha hb) a.2
  have h3 := inv _ _ hj
  have : j = b.2 := by
    have h4 : xor (c i b.1) j = xor (c i b.1) b.2 := h3.symm.trans h
    revert h4; cases c i b.1 <;> cases j <;> cases b.2 <;> simp
  subst this
  exact hj.mono (dbl_mono fun x y h => hP.le i x y h)

/-- A node in a lift that is not empty has at least `r` vertices. -/
lemma node_large (hP : Parts H p C c F r) {i : ι} {v : V} (hv : C i v) (ε : Bool) :
    r ≤ #{b : V × Bool | p b.1 = some i ∧ xor (c i b.1) b.2 = ε} := by
  refine (hP.nb i v hv).trans (card_le_card_of_injOn (fun y => (y, xor (c i y) ε)) ?_ ?_)
  · intro y hy
    have := (mem_filter.1 hy).2
    simp [this.1]
  · intro y _ y' _ h; exact congrArg Prod.fst h

/-- `dbl H` stays connected inside a component when fewer than `κ` of its vertices are deleted. -/
def Robust (H : SimpleGraph V) (κ : ℕ) : Prop :=
  ∀ (D : Finset (V × Bool)) (a b : V × Bool), (dbl H).Reachable a b → a ∉ D → b ∉ D →
    #{d ∈ D | (dbl H).Reachable a d} < κ →
    ∀ X : Finset (V × Bool), a ∈ X → (∀ x ∈ X, ∀ y, y ∉ D → (dbl H).Adj x y → y ∈ X) → b ∈ X

/-- Inside a component with few bad vertices, all other vertices are on one side. -/
lemma one_side (hP : Parts H p C c F r) {κ : ℕ} (hR : Robust H κ) {a b : V × Bool}
    (hab : (dbl H).Reachable a b) (ha : p a.1 ≠ none) (hb : p b.1 ≠ none)
    (ha' : a ∉ Bad p C c Y) (hb' : b ∉ Bad p C c Y)
    (few : #{d | (dbl H).Reachable a d ∧ (p d.1 = none ∨ d ∈ Bad p C c Y)} < κ)
    (hX : a ∈ XY p c Y) : b ∈ XY p c Y := by
  let D : Finset (V × Bool) := {d | p d.1 = none ∨ d ∈ Bad p C c Y}
  have key := hR D a b hab (by simp [D, ha, ha']) (by simp [D, hb, hb'])
    (lt_of_le_of_lt (card_le_card fun d hd => by
      simp only [D, mem_filter, mem_univ, true_and] at hd ⊢; exact ⟨hd.2, hd.1⟩) few)
    {d | d ∈ XY p c Y ∧ d ∉ D} (by simp [hX, D, ha, ha']) ?_
  · exact (mem_filter.1 key).2.1
  · intro x hx y hy hxy
    obtain ⟨h1, h2⟩ := (mem_filter.1 hx).2
    refine mem_filter.2 ⟨mem_univ _, ?_, hy⟩
    simp only [D, mem_filter, mem_univ, true_and, not_or] at h2 hy
    exact (no_cross hP hxy h2.1 hy.1 h2.2 hy.2).1 h1

end VT
