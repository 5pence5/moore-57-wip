import Mathlib

/-!
# Antipodal distance-regular graphs of diameter 3, by distances

The definitions through Mathlib's distance, and the proof that such a graph is a cover.  They repeat
those in `Covers/Basic.lean` and `Covers/Main.lean`, so that the two libraries build separately.

# Covers

`Cover G rel k a μ`: the relation `rel` splits the vertices into fibres, `G` is `k`-regular, adjacent
vertices have `a` common neighbours, vertices that are neither adjacent nor in one fibre have `μ`,
and every vertex has exactly one neighbour in each fibre other than its own.
-/

open Finset

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The set of neighbours. -/
def nb (x : V) : Finset V := univ.filter (G.Adj x)

omit [DecidableEq V] in
@[simp] lemma mem_nb {x y : V} : y ∈ nb G x ↔ G.Adj x y := by simp [nb]

structure Cover (rel : V → V → Prop) (k a μ : ℕ) : Prop where
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  reg : ∀ x, (nb G x).card = k
  adj : ∀ x y, G.Adj x y → (nb G x ∩ nb G y).card = a
  two : ∀ x y, ¬ rel x y → ¬ G.Adj x y → (nb G x ∩ nb G y).card = μ
  na : ∀ {x y}, rel x y → ¬ G.Adj x y
  /-- two neighbours of one vertex are never in one fibre -/
  uniq : ∀ {x y z}, G.Adj x y → G.Adj x z → rel y z → y = z
  ex : ∀ x y, ¬ rel x y → ∃ w, rel y w ∧ G.Adj x w
  pos : 0 < μ

variable {G} {rel : V → V → Prop} [DecidableRel rel] {k a μ : ℕ}

/-- The fibre of `x`. -/
def fib (rel : V → V → Prop) [DecidableRel rel] (x : V) : Finset V := univ.filter (rel x)

omit [DecidableEq V] in
@[simp] lemma mem_fib {x y : V} : y ∈ fib rel x ↔ rel x y := by simp [fib]

namespace Cover

variable (h : Cover G rel k a μ)
include h

/-- All fibres have the same size. -/
lemma fib_card_le (x y : V) : (fib rel x).card ≤ (fib rel y).card := by
  by_cases q : rel x y
  · apply card_le_card
    intro z hz
    simp only [mem_fib] at *
    exact h.trans (h.symm q) hz
  · have hf : ∀ z ∈ fib rel x, ∃ w, rel y w ∧ G.Adj z w := by
      intro z hz
      simp only [mem_fib] at hz
      exact h.ex z y (fun t => q (h.trans hz t))
    choose! f h1 h2 using hf
    refine card_le_card_of_injOn f (fun z hz => by simpa using h1 z hz) ?_
    intro z hz w hw e
    have hz' := hz; have hw' := hw
    simp only [coe_filter, fib, mem_univ, true_and, Set.mem_ofPred_eq] at hz' hw'
    refine h.uniq (x := f z) (h2 z hz).symm ?_ (h.trans (h.symm hz') hw')
    rw [e]; exact (h2 w hw).symm

lemma fib_card_eq (x y : V) : (fib rel x).card = (fib rel y).card :=
  le_antisymm (h.fib_card_le x y) (h.fib_card_le y x)

/-- The number of vertices is fibre size times `k + 1`. -/
lemma card_eq (x : V) : Fintype.card V = (k + 1) * (fib rel x).card := by
  have hx : x ∉ nb G x := by simp
  have e : (univ : Finset V) = (insert x (nb G x)).biUnion (fib rel) := by
    ext z
    simp only [mem_univ, mem_biUnion, mem_insert, mem_nb, mem_fib, true_iff]
    by_cases q : rel x z
    · exact ⟨x, Or.inl rfl, q⟩
    · obtain ⟨w, h1, h2⟩ := h.ex x z q
      exact ⟨w, Or.inr h2, h.symm h1⟩
  have hd : Set.PairwiseDisjoint (↑(insert x (nb G x)) : Set V) (fib rel) := by
    intro y hy z hz hyz
    rw [Function.onFun, disjoint_left]
    intro t h1 h2
    simp only [mem_fib] at h1 h2
    have r : rel y z := h.trans h1 (h.symm h2)
    simp only [coe_insert, Set.mem_insert_iff, mem_coe, mem_nb] at hy hz
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · exact hyz rfl
    · exact h.na r hz
    · exact h.na (h.symm r) hy
    · exact hyz (h.uniq hy hz r)
  rw [← card_univ, e, card_biUnion hd, sum_congr rfl (fun z _ => h.fib_card_eq z x), sum_const,
    card_insert_of_notMem hx, h.reg, smul_eq_mul]

/-- `k - 1 - a = (r - 1) μ`. -/
lemma count {x y : V} (e : G.Adj x y) : k = 1 + a + ((fib rel y).card - 1) * μ := by
  have hn : ∀ z, G.Adj x z → ¬ rel z y ∨ z = y := fun z hz => by
    by_cases q : rel z y
    · exact Or.inr (h.uniq hz e q)
    · exact Or.inl q
  have eq : (nb G x).erase y = (fib rel y).biUnion (fun t => nb G x ∩ nb G t) := by
    ext z
    simp only [mem_erase, mem_nb, mem_biUnion, mem_fib, mem_inter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨w, h3, h4⟩ := h.ex z y ((hn z h2).resolve_right h1)
      exact ⟨w, h3, h2, h4.symm⟩
    · rintro ⟨t, h1, h2, h3⟩
      exact ⟨fun q => h.na (h.symm h1) (q ▸ h3), h2⟩
  have hd : Set.PairwiseDisjoint (↑(fib rel y) : Set V) (fun t => nb G x ∩ nb G t) := by
    intro s hs t ht hst
    rw [Function.onFun, disjoint_left]
    intro z h1 h2
    simp only [mem_inter, mem_nb] at h1 h2
    have hs' : rel y s := by simpa using hs
    have ht' : rel y t := by simpa using ht
    exact hst (h.uniq h1.2.symm h2.2.symm (h.trans (h.symm hs') ht'))
  have hy : y ∈ fib rel y := by simpa using h.refl y
  have c := card_erase_of_mem (s := nb G x) (a := y) (by simpa using e)
  rw [eq, card_biUnion hd, ← add_sum_erase _ _ hy, h.adj x y e, h.reg] at c
  rw [sum_congr rfl (g := fun _ => μ), sum_const, card_erase_of_mem hy, smul_eq_mul] at c
  · have : 0 < k := by rw [← h.reg x, card_pos]; exact ⟨y, by simpa using e⟩
    omega
  · intro t ht
    simp only [mem_erase, mem_fib] at ht
    have hxy : ¬ rel x y := fun q => h.na q e
    exact h.two x t (fun q => hxy (h.trans q (h.symm ht.2)))
      (fun q => ht.1 (h.uniq q e (h.symm ht.2)))

end Cover

set_option linter.unusedSectionVars false

variable (G)

/-- `G` is distance-regular: it is connected, and the number of neighbours of `x` at distance `i`
from `y` depends only on `i` and on the distance from `x` to `y`. -/
def IsDistanceRegular : Prop :=
  G.Connected ∧ ∃ p : ℕ → ℕ → ℕ, ∀ x y i,
    (univ.filter (fun z => G.Adj x z ∧ G.dist z y = i)).card = p (G.dist x y) i

/-- `G` has diameter 3, and being equal or at distance 3 is transitive. -/
def IsAntipodalThree : Prop :=
  (∀ x y, G.dist x y ≤ 3) ∧ (∃ x y, G.dist x y = 3) ∧
    ∀ x y z, G.dist x y = 3 → G.dist y z = 3 → x = z ∨ G.dist x z = 3

/-- Equal or at distance 3. -/
def far (x y : V) : Prop := x = y ∨ G.dist x y = 3

noncomputable instance : DecidableRel (far G) := fun _ _ => instDecidableOr

variable {G}

lemma dist_cases (hc : G.Connected) (ha : IsAntipodalThree G) {x y : V} (h1 : ¬ far G x y)
    (h2 : ¬ G.Adj x y) : G.dist x y = 2 := by
  have h3 := ha.1 x y
  have h4 : G.dist x y ≠ 0 := fun q => h1 (Or.inl (hc.dist_eq_zero_iff.mp q))
  have h5 : G.dist x y ≠ 1 := fun q => h2 (SimpleGraph.dist_eq_one_iff_adj.mp q)
  have h6 : G.dist x y ≠ 3 := fun q => h1 (Or.inr q)
  omega

lemma dist_le_two {x y z : V} (h1 : G.Adj x y) (h2 : G.Adj x z) : G.dist y z ≤ 2 :=
  G.dist_le (SimpleGraph.Walk.cons h1.symm (SimpleGraph.Walk.cons h2 .nil))

/-- A distance-regular antipodal graph of diameter 3 is a cover in the sense of `Covers.Cover`. -/
theorem exists_cover (hd : IsDistanceRegular G) (ha : IsAntipodalThree G) :
    ∃ k a μ, Cover G (far G) k a μ := by
  obtain ⟨hc, p, hp⟩ := hd
  have far_symm : ∀ {x y}, far G x y → far G y x := by
    rintro x y (rfl | q)
    · exact Or.inl rfl
    · exact Or.inr (by rw [SimpleGraph.dist_comm]; exact q)
  have common : ∀ x y, (nb G x ∩ nb G y).card = p (G.dist x y) 1 := by
    intro x y
    rw [← hp]
    congr 1; ext z
    simp only [mem_inter, mem_nb, mem_filter, mem_univ, true_and, SimpleGraph.dist_eq_one_iff_adj,
      G.adj_comm z y]
  -- a path between two vertices at distance 3
  obtain ⟨u, v, huv⟩ := ha.2.1
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist u v
  rw [huv] at hw
  cases w with
  | nil => simp at hw
  | @cons _ s _ e w =>
  have hsv : G.dist s v = 2 := by
    have h1 : G.dist s v ≤ 2 := (G.dist_le w).trans (by simp at hw; omega)
    have h2 := hc.dist_triangle (u := u) (v := s) (w := v)
    rw [huv, SimpleGraph.dist_eq_one_iff_adj.mpr e] at h2
    omega
  have hp23 : 0 < p 2 3 := by
    rw [← hsv, ← hp s v 3, card_pos]
    exact ⟨u, by simpa using ⟨e.symm, huv⟩⟩
  have hp21 : 0 < p 2 1 := by
    cases w with
    | nil => simp at hsv
    | @cons _ t _ e2 w2 =>
      have h1 : w2.length = 1 := by simp at hw; omega
      have e3 : G.Adj t v := SimpleGraph.Walk.adj_of_length_eq_one h1
      rw [← hsv, ← common, card_pos]
      exact ⟨t, by simpa using ⟨e2, e3.symm⟩⟩
  refine ⟨p 0 1, p 1 1, p 2 1, ?_⟩
  constructor
  · exact fun x => Or.inl rfl
  · exact far_symm
  · rintro x y z (rfl | h1) h2
    · exact h2
    · rcases h2 with rfl | h2
      · exact Or.inr h1
      · exact ha.2.2 x y z h1 h2
  · intro x
    have := common x x
    rwa [inter_self, SimpleGraph.dist_self] at this
  · intro x y h1
    rw [common, SimpleGraph.dist_eq_one_iff_adj.mpr h1]
  · intro x y h1 h2
    rw [common, dist_cases hc ha h1 h2]
  · rintro x y (rfl | h1) h2
    · exact G.loopless.irrefl _ h2
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr h2] at h1; omega
  · rintro x y z h1 h2 (rfl | h3)
    · rfl
    · have := dist_le_two h1 h2; omega
  · intro x y h1
    by_cases h2 : G.Adj x y
    · exact ⟨y, Or.inl rfl, h2⟩
    · have h3 := dist_cases hc ha h1 h2
      rw [← h3, ← hp x y 3, card_pos] at hp23
      obtain ⟨z, hz⟩ := hp23
      simp only [mem_filter, mem_univ, true_and] at hz
      exact ⟨z, far_symm (Or.inr hz.2), hz.1⟩
  · exact hp21

/-- If fibres have two vertices and adjacent vertices have no common neighbour, `G` is bipartite. -/
lemma bipartite {rel : V → V → Prop} [DecidableRel rel] {k μ : ℕ} (h : Cover G rel k 0 μ) {x : V}
    (hr : (fib rel x).card = 2) : G.Colorable 2 := by
  have none : ∀ {y z t}, G.Adj y z → G.Adj y t → G.Adj z t → False := by
    intro y z t h1 h2 h3
    have := h.adj y z h1
    rw [card_eq_zero] at this
    have ht : t ∈ nb G y ∩ nb G z := by simp [h2, h3]
    rw [this] at ht; simp at ht
  have two : ∀ {y s t}, rel y s → rel y t → y ≠ s → y ≠ t → s = t := by
    intro y s t h1 h2 h3 h4
    by_contra hst
    have : ({y, s, t} : Finset V) ⊆ fib rel y := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using h.refl _
      · simpa using h1
      · simpa using h2
    have c := card_le_card this
    rw [card_eq_three.mpr ⟨y, s, t, h3, h4, hst, rfl⟩, h.fib_card_eq y x, hr] at c
    omega
  let c : V → Bool := fun z => decide (z = x ∨ (¬ G.Adj x z ∧ ¬ rel x z))
  suffices hv : ∀ {y z}, G.Adj y z → c y ≠ c z by
    simpa using (SimpleGraph.Coloring.mk (G := G) c hv).colorable
  intro y z hyz hcc
  by_cases hy : (y = x ∨ (¬ G.Adj x y ∧ ¬ rel x y))
  · have hz : (z = x ∨ (¬ G.Adj x z ∧ ¬ rel x z)) := by
      have : c y = true := by simpa [c] using hy
      rw [hcc] at this; simpa [c] using this
    rcases hy with rfl | ⟨h1, h2⟩
    · rcases hz with rfl | ⟨h3, _⟩
      · exact G.loopless.irrefl _ hyz
      · exact h3 hyz
    · rcases hz with rfl | ⟨h3, h4⟩
      · exact h1 hyz.symm
      · obtain ⟨s, h5, h6⟩ := h.ex x y h2
        obtain ⟨t, h7, h8⟩ := h.ex x z h4
        have hys : y ≠ s := fun q => h1 (q ▸ h6)
        have hzt : z ≠ t := fun q => h3 (q ▸ h8)
        have nty : ¬ rel t y := fun q => h.na (h.trans h7 q) hyz.symm
        obtain ⟨w, h9, h10⟩ := h.ex t y nty
        have hyw : y ≠ w := fun q => hzt (h.uniq hyz (q ▸ h10.symm) h7)
        have : s = w := two h5 h9 hys hyw
        subst this
        exact none h6 h8 h10.symm
  · have hz : ¬ (z = x ∨ (¬ G.Adj x z ∧ ¬ rel x z)) := by
      have : c y = false := by simpa [c] using hy
      rw [hcc] at this; simpa [c] using this
    have hy' : G.Adj x y ∨ rel x y := by tauto
    have hz' : G.Adj x z ∨ rel x z := by tauto
    rcases hy' with h1 | h1 <;> rcases hz' with h2 | h2
    · exact none h1 h2 hyz
    · exact (fun q => hz (Or.inl q.symm)) (h.uniq h1.symm hyz h2)
    · exact (fun q => hy (Or.inl q.symm)) (h.uniq h2.symm hyz.symm h1)
    · exact h.na (h.trans (h.symm h1) h2) hyz


end Covers
