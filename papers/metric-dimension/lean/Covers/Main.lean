import Covers.Basic
import Covers.Hit

/-!
# Metric dimension of antipodal distance-regular graphs of diameter 3

The definitions use only Mathlib's graph distance.  The final theorem is `metric_dimension_lt`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` is distance-regular: it is connected, and the number of neighbours of `x` at distance `i`
from `y` depends only on `i` and on the distance from `x` to `y`. -/
def IsDistanceRegular : Prop :=
  G.Connected ∧ ∃ p : ℕ → ℕ → ℕ, ∀ x y i,
    (univ.filter (fun z => G.Adj x z ∧ G.dist z y = i)).card = p (G.dist x y) i

/-- `G` has diameter 3, and being equal or at distance 3 is transitive. -/
def IsAntipodalThree : Prop :=
  (∀ x y, G.dist x y ≤ 3) ∧ (∃ x y, G.dist x y = 3) ∧
    ∀ x y z, G.dist x y = 3 → G.dist y z = 3 → x = z ∨ G.dist x z = 3

/-- The distances to `S` determine every vertex. -/
def Resolves (S : Finset V) : Prop :=
  ∀ u v, (∀ s ∈ S, G.dist u s = G.dist v s) → u = v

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

/-- **Metric dimension of covers.**  Every distance-regular antipodal graph of diameter 3 that is
not bipartite, with `v` vertices, has a resolving set with fewer than `3 √v log v + 1` vertices. -/
theorem metric_dimension_lt (hd : IsDistanceRegular G) (ha : IsAntipodalThree G)
    (hb : ¬ G.Colorable 2) :
    ∃ S : Finset V, Resolves G S ∧
      (S.card : ℝ) < 3 * √(Fintype.card V) * Real.log (Fintype.card V) + 1 := by
  obtain ⟨k, a, μ, h⟩ := exists_cover hd ha
  obtain ⟨x, x', hx⟩ := ha.2.1
  have hne : x ≠ x' := by rintro rfl; simp at hx
  have hr : 2 ≤ (fib (far G) x).card := by
    rw [← card_pair hne]
    apply card_le_card
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · simpa using h.refl _
    · exact mem_fib.mpr (Or.inr hx)
  have hk : 0 < k := by
    obtain ⟨w, hw⟩ := hd.1.exists_walk_length_eq_dist x x'
    cases w with
    | nil => exact absurd rfl hne
    | @cons _ s _ e w => rw [← h.reg x, card_pos]; exact ⟨s, by simpa using e⟩
  have hb' : 3 ≤ (fib (far G) x).card ∨ 0 < a := by
    by_contra q
    push Not at q
    obtain rfl : a = 0 := by omega
    exact hb (bipartite h (x := x) (by omega))
  have hv := h.card_eq x
  set r := (fib (far G) x).card with hrd
  -- fibres have at most `k` vertices
  have hrk : r ≤ k := by
    obtain ⟨y, hy⟩ : (nb G x).Nonempty := by rw [← card_pos, h.reg]; exact hk
    have hc := h.count (by simpa using hy : G.Adj x y)
    rw [h.fib_card_eq y x, ← hrd] at hc
    have : r - 1 ≤ (r - 1) * μ := Nat.le_mul_of_pos_right _ h.pos
    omega
  have : Nonempty V := ⟨x⟩
  obtain ⟨S, h1, h2⟩ := exists_hitting_log
    (fun u v => univ.filter (fun z => ¬ (G.Adj u z ↔ G.Adj v z))) r (by omega) (by
      intro u v huv
      have := h.apart hr hk hb' huv
      rw [hv]
      calc 2 * ((k + 1) * r) = 2 * (k + 1) * r := by ring
        _ ≤ 3 * (univ.filter (fun z => ¬ (G.Adj u z ↔ G.Adj v z))).card * r :=
            Nat.mul_le_mul_right _ this
        _ = _ := by ring)
  refine ⟨S, ?_, h1.trans_le ?_⟩
  · intro u v huv
    by_contra hne
    obtain ⟨s, hs, hsp⟩ := h2 u v hne
    simp only [mem_filter, mem_univ, true_and] at hsp
    apply hsp
    rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, huv s hs]
  · have hs : (r : ℝ) ≤ √(Fintype.card V) := by
      apply Real.le_sqrt_of_sq_le
      have : r ^ 2 ≤ Fintype.card V := by rw [hv]; nlinarith
      exact_mod_cast this
    have hl : 0 ≤ Real.log (Fintype.card V) := Real.log_natCast_nonneg _
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3)) hl
    linarith

end Covers
