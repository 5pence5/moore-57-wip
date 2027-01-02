import MetricDimension.Count

/-! The metric dimension of a Moore graph of diameter two and degree `k ≥ 3` is `2k - 3`. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Moore graph of diameter two and degree `k`: a strongly regular graph `(k²+1, k, 0, 1)`. -/
abbrev IsMoore (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  G.IsSRGWith (k ^ 2 + 1) k 0 1

lemma IsMoore.tri {k : ℕ} (h : IsMoore G k) {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj a c)
    (h3 : G.Adj b c) : False := by
  have := h.of_adj a b h1
  rw [Fintype.card_eq_zero_iff] at this
  exact this.false ⟨c, by simp [SimpleGraph.mem_commonNeighbors, h2, h3]⟩

lemma IsMoore.uniq {k : ℕ} (h : IsMoore G k) {a b c d : V} (hab : a ≠ b) (h1 : G.Adj a c)
    (h2 : G.Adj b c) (h3 : G.Adj a d) (h4 : G.Adj b d) : c = d := by
  have hn : ¬ G.Adj a b := fun hh => h.tri hh h1 h2
  have := h.of_not_adj hab hn
  obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp this
  have e1 := hx ⟨c, by simp [SimpleGraph.mem_commonNeighbors, h1, h2]⟩
  have e2 := hx ⟨d, by simp [SimpleGraph.mem_commonNeighbors, h3, h4]⟩
  exact congrArg Subtype.val (e1.trans e2.symm)

lemma IsMoore.diamTwo {k : ℕ} (h : IsMoore G k) : DiamTwo G := by
  intro a b hab hn
  have := h.of_not_adj hab hn
  obtain ⟨x, _⟩ := Fintype.card_eq_one_iff.mp this
  have := x.2
  rw [SimpleGraph.mem_commonNeighbors] at this
  exact ⟨x, this⟩

theorem lower {k : ℕ} (hk : 1 ≤ k) (h : IsMoore G k) (S : Finset V) (hS : Resolves G S) :
    2 * k ≤ S.card + 3 := by
  have b := resolving_bound hk (fun v => (h.regular v).le) h.diamTwo S hS
  rw [h.card] at b
  by_contra hlt
  obtain ⟨t, ht⟩ : ∃ t : ℕ, 2 * k = S.card + 4 + t := ⟨2 * k - (S.card + 4), by omega⟩
  have hs : (S.card : ℤ) = 2 * k - 4 - t := by
    have : (2 * k : ℤ) = S.card + 4 + t := by exact_mod_cast ht
    linarith
  rw [hs] at b
  push_cast at b
  have t0 : (0 : ℤ) ≤ t := by positivity
  nlinarith [mul_nonneg t0 (sq_nonneg (k : ℤ)), sq_nonneg (t : ℤ)]

/-- The neighbours of `a` or `b`, for an edge `ab`, without `a`, `b` and one neighbour `y` of `b`. -/
def edgeSet (G : SimpleGraph V) [DecidableRel G.Adj] (a b y : V) : Finset V :=
  (G.neighborFinset a).erase b ∪ ((G.neighborFinset b).erase a).erase y

theorem edgeSet_resolves {k : ℕ} (hk : 3 ≤ k) (h : IsMoore G k) {a b y : V} (hab : G.Adj a b)
    (hby : G.Adj b y) (hya : y ≠ a) :
    (edgeSet G a b y).card = 2 * k - 3 ∧ Resolves G (edgeSet G a b y) := by
  have deg : ∀ v, (G.neighborFinset v).card = k := fun v => by
    rw [G.card_neighborFinset_eq_degree]; exact h.regular v
  have hb : b ∈ G.neighborFinset a := by simpa using hab
  obtain ⟨x, hx, hxay⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by rw [deg]; exact lt_of_le_of_lt (Finset.card_le_two) (by omega) :
      ({a, y} : Finset V).card < (G.neighborFinset b).card)
  obtain ⟨z, hz, hzb⟩ := Finset.exists_mem_ne (by rw [deg]; omega : 1 < (G.neighborFinset a).card) b
  have hbx : G.Adj b x := by simpa using hx
  have haz : G.Adj a z := by simpa using hz
  simp only [mem_insert, mem_singleton, not_or] at hxay
  let A := (G.neighborFinset a).erase b
  let B := ((G.neighborFinset b).erase a).erase y
  have hA : ∀ v, v ∈ A ↔ v ≠ b ∧ G.Adj a v := fun v => by simp [A]
  have hB : ∀ v, v ∈ B ↔ v ≠ y ∧ v ≠ a ∧ G.Adj b v := fun v => by simp [B]
  have hdis : Disjoint A B := Finset.disjoint_left.mpr fun v h1 h2 =>
    h.tri hab ((hA v).mp h1).2 ((hB v).mp h2).2.2
  have cA : A.card = k - 1 := by rw [Finset.card_erase_of_mem hb, deg]
  have cB : B.card = k - 1 - 1 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, deg]
    · simpa using hab.symm
    · simp [hya, hby]
  change (A ∪ B).card = _ ∧ Resolves G (A ∪ B)
  refine ⟨by rw [Finset.card_union_of_disjoint hdis, cA, cB]; omega, ?_⟩
  intro u v huv
  by_contra hne
  -- equal distances: neither vertex is in the set, and they see the same members
  have adj : ∀ s ∈ A ∪ B, (G.Adj u s ↔ G.Adj v s) := fun s hs => by
    rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, huv s hs]
  have hd := h.diamTwo
  have pos : ∀ p q : V, p ≠ q → G.dist p q ≠ 0 := fun p q hpq => by
    by_cases e : G.Adj p q
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr e]; omega
    · rw [dist_eq_two hd hpq e]; omega
  have hu : u ∉ A ∪ B := fun hh => by
    have := huv u hh; rw [SimpleGraph.dist_self] at this; exact pos v u (Ne.symm hne) this.symm
  have hv : v ∉ A ∪ B := fun hh => by
    have := huv v hh; rw [SimpleGraph.dist_self] at this; exact pos u v hne this
  -- a vertex outside the set is `a`, `b`, `y`, or adjacent to one member on each side
  have key : ∀ p q : V, p ≠ q → p ∉ A ∪ B → q ∉ A ∪ B →
      (∀ s ∈ A ∪ B, (G.Adj p s ↔ G.Adj q s)) → p = a ∨ p = b ∨ p = y := by
    intro p q hpq hp hq had
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨pa, pb, py⟩ := hcon
    simp only [mem_union, not_or] at hp hq
    have npa : ¬ G.Adj p a := fun e => hp.1 ((hA p).mpr ⟨pb, e.symm⟩)
    have npb : ¬ G.Adj p b := fun e => hp.2 ((hB p).mpr ⟨py, pa, e.symm⟩)
    obtain ⟨i, i1, i2⟩ := hd p a pa npa
    have hib : i ≠ b := fun e => npb (e ▸ i1)
    have qi : G.Adj q i := (had i (mem_union_left _ ((hA i).mpr ⟨hib, i2⟩))).mp i1
    have qa : q ≠ a → ¬ G.Adj q a := fun _ e => h.tri e qi i2
    have qy : q ≠ y := fun e => hib (h.uniq (Ne.symm hya) i2 (e ▸ qi) hab hby.symm)
    have qb : q ≠ b := fun e => h.tri hab i2 (e ▸ qi)
    have hside : ∀ r : V, r ≠ b → ¬ G.Adj r b → G.Adj r i →
        (∀ j, G.Adj r j → G.Adj b j → j = y) → G.Adj r y := by
      intro r rb nrb _ hj
      obtain ⟨j, j1, j2⟩ := hd r b rb nrb
      exact hj j j1 j2 ▸ j1
    have both : ∀ j, G.Adj p j → G.Adj q j → G.Adj b j → False := fun j e1 e2 e3 => by
      have := h.uniq hpq i1 qi e1 e2
      exact h.tri hab i2 (this ▸ e3)
    have pyadj : G.Adj p y := hside p pb npb i1 fun j j1 j2 => by
      by_contra hjy
      have hja : j ≠ a := fun e => npa (e ▸ j1)
      exact both j j1 ((had j (mem_union_right _ ((hB j).mpr ⟨hjy, hja, j2⟩))).mp j1) j2
    by_cases hqa : q = a
    · -- `a` sees all of its neighbours but `b`; then `p` has the same common neighbours with `a`
      subst hqa
      have : 1 < A.card := by rw [cA]; omega
      obtain ⟨i', hi', hne'⟩ := Finset.exists_mem_ne this i
      have hi2 := (hA i').mp hi'
      exact hne' (h.uniq pa ((had i' (mem_union_left _ hi')).mpr hi2.2) hi2.2 i1 i2)
    have nqa := qa hqa
    have nqb : ¬ G.Adj q b := fun e => hq.2 ((hB q).mpr ⟨qy, hqa, e.symm⟩)
    have qyadj : G.Adj q y := hside q qb nqb qi fun j j1 j2 => by
      by_contra hjy
      have hja : j ≠ a := fun e => nqa (e ▸ j1)
      exact both j ((had j (mem_union_right _ ((hB j).mpr ⟨hjy, hja, j2⟩))).mpr j1) j1 j2
    exact both y pyadj qyadj hby
  have ku := key u v hne hu hv adj
  have kv := key v u (Ne.symm hne) hv hu fun s hs => (adj s hs).symm
  have hzS : z ∈ A ∪ B := mem_union_left _ ((hA z).mpr ⟨hzb, haz⟩)
  have hxS : x ∈ A ∪ B := mem_union_right _ ((hB x).mpr ⟨hxay.2, hxay.1, hbx⟩)
  have nab : ¬ G.Adj b z := fun e => h.tri hab haz e
  have nyz : ¬ G.Adj y z := fun e => hzb (h.uniq (Ne.symm hya) haz e hab hby.symm)
  have nyx : ¬ G.Adj y x := fun e => h.tri hby hbx e
  have az := adj z hzS
  have ax := adj x hxS
  rcases ku with rfl | rfl | rfl <;> rcases kv with rfl | rfl | rfl <;> simp_all

lemma IsMoore.edge {k : ℕ} (hk : 3 ≤ k) (h : IsMoore G k) :
    ∃ a b y : V, G.Adj a b ∧ G.Adj b y ∧ y ≠ a := by
  have deg : ∀ v, (G.neighborFinset v).card = k := fun v => by
    rw [G.card_neighborFinset_eq_degree]; exact h.regular v
  obtain ⟨a⟩ : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; positivity)
  obtain ⟨b, hb⟩ : (G.neighborFinset a).Nonempty := card_pos.mp (by rw [deg]; omega)
  obtain ⟨y, hy, hya⟩ := Finset.exists_mem_ne (by rw [deg]; omega : 1 < (G.neighborFinset b).card) a
  exact ⟨a, b, y, by simpa using hb, by simpa using hy, hya⟩

theorem upper {k : ℕ} (hk : 3 ≤ k) (h : IsMoore G k) :
    ∃ S : Finset V, S.card = 2 * k - 3 ∧ Resolves G S := by
  obtain ⟨a, b, y, hab, hby, hya⟩ := h.edge hk
  exact ⟨_, edgeSet_resolves hk h hab hby hya⟩

/-- **Theorem.** The smallest resolving set of a Moore graph of diameter two and degree `k ≥ 3`
has exactly `2k - 3` vertices. -/
theorem metric_dimension {k : ℕ} (hk : 3 ≤ k) (h : IsMoore G k) :
    IsLeast {s | ∃ S : Finset V, S.card = s ∧ Resolves G S} (2 * k - 3) := by
  refine ⟨upper hk h, ?_⟩
  rintro s ⟨S, rfl, hS⟩
  have := lower (by omega) h S hS
  omega

/-- At degree 57 the value is 111. -/
theorem metric_dimension_57 (h : IsMoore G 57) :
    IsLeast {s | ∃ S : Finset V, S.card = s ∧ Resolves G S} 111 :=
  metric_dimension (by norm_num) h

end MetricDimension
