import VT.Cut
import VT.Reserve

/-!
# The weights from orbits

The orbits of edges of the double cover give a symmetric weight on the edges of `G`. With a small
extra weight on the edges of `H` it has all properties in `Weights`.
-/

open Finset Classical

namespace VT

open UniformPaths

variable {V ι : Type} [Fintype V] [Fintype ι] {G H : SimpleGraph V}

/-- **Stage weights.** -/
theorem stage_weights [Nonempty V] (trans : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y) (u : ℕ)
    (hu : ∀ x, #{y | H.Reachable x y} = u) :
    ∃ (s : ℕ) (st : V → V → ℝ), 2 ^ s ≤ 2 * Fintype.card V ∧ (∀ x y, 0 ≤ st x y) ∧
      (∀ x y, st x y = st y x) ∧ (∀ x y, st x y ≠ 0 → G.Adj x y) ∧ (∀ x, ∑ y, st x y = 2 * s) ∧
      ∀ Z, Closed (dbl H) Z → ¬ Closed (dbl G) Z → (u : ℝ) ≤ fc st Z := by
  obtain ⟨s, O, v, hs, hO, hcut⟩ := stages' (G := dbl G) (H := dbl H) (dbl_trans trans) u
    (dbl_large fun x => (hu x).ge)
  have hlev : ∀ i < s, ∀ a b, (O i).Adj a b → a.2 ≠ b.2 := fun i hi a b hab => ((hO i hi).1 hab).2
  have hv : ∀ i < s, (0 : ℝ) < v i := fun i hi => by exact_mod_cast (hO i hi).2.2.1
  let t : V → V → ℝ := fun x y => ∑ i ∈ range s, if (O i).Adj (x, false) (y, true) then 1 / (v i : ℝ) else 0
  have t0 : ∀ x y, 0 ≤ t x y := fun x y => sum_nonneg fun i _ => by split_ifs <;> positivity
  have tadj : ∀ x y, t x y ≠ 0 → G.Adj x y := by
    intro x y h
    obtain ⟨i, hi, h2⟩ := exists_ne_zero_of_sum_ne_zero h
    have : (O i).Adj (x, false) (y, true) := by by_contra h3; simp [h3] at h2
    exact ((hO i (mem_range.1 hi)).1 this).1
  have tx : ∀ x, ∑ y, t x y = s := by
    intro x
    simp only [t]; rw [sum_comm]
    have : ∀ i ∈ range s, ∑ y, (if (O i).Adj (x, false) (y, true) then 1 / (v i : ℝ) else 0) = 1 := by
      intro i hi
      have hi := mem_range.1 hi
      have c : #{y | (O i).Adj (x, false) (y, true)} = v i := by
        rw [← (hO i hi).2.1 (x, false)]
        refine card_bij (fun z _ => (z, true)) (fun z hz => by simpa using hz)
          (fun _ _ _ _ h => congrArg Prod.fst h) ?_
        rintro ⟨z, j⟩ hz
        have hz' := (mem_filter.1 hz).2
        have := hlev i hi _ _ hz'
        cases j
        · simp at this
        · exact ⟨z, by simpa using hz', rfl⟩
      rw [← sum_filter, sum_const, c, nsmul_eq_mul]
      have := (hv i hi).ne'; field_simp
    rw [sum_congr rfl this]; simp
  have ty : ∀ x, ∑ y, t y x = s := by
    intro x
    simp only [t]; rw [sum_comm]
    have : ∀ i ∈ range s, ∑ y, (if (O i).Adj (y, false) (x, true) then 1 / (v i : ℝ) else 0) = 1 := by
      intro i hi
      have hi := mem_range.1 hi
      have c : #{y | (O i).Adj (y, false) (x, true)} = v i := by
        rw [← (hO i hi).2.1 (x, true)]
        refine card_bij (fun z _ => (z, false)) (fun z hz => by simpa using ((mem_filter.1 hz).2).symm)
          (fun _ _ _ _ h => congrArg Prod.fst h) ?_
        rintro ⟨z, j⟩ hz
        have hz' := (mem_filter.1 hz).2
        have := hlev i hi _ _ hz'
        cases j
        · exact ⟨z, by simpa using hz'.symm, rfl⟩
        · simp at this
      rw [← sum_filter, sum_const, c, nsmul_eq_mul]
      have := (hv i hi).ne'; field_simp
    rw [sum_congr rfl this]; simp
  refine ⟨s, fun x y => t x y + t y x, ?_, fun x y => add_nonneg (t0 _ _) (t0 _ _),
    fun x y => add_comm _ _, ?_, ?_, ?_⟩
  · refine hs.trans (le_of_eq ?_); rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  · intro x y h
    change t x y + t y x ≠ 0 at h
    by_cases h1 : t x y = 0
    · exact (tadj y x (by rw [h1, zero_add] at h; exact h)).symm
    · exact tadj x y h1
  · intro x; rw [sum_add_distrib, tx, ty]; ring
  · intro Z h1 h2
    obtain ⟨i, hi, hb⟩ := hcut Z h1 h2
    have h3 := hb.trans (bd_arcs i (hlev i hi) Z)
    set N := #{e : V × V | (O i).Adj (e.1, false) (e.2, true) ∧
      ¬((e.1, false) ∈ Z ↔ (e.2, true) ∈ Z)} with hN
    have h4 : u * v i ≤ N := by nlinarith
    have h5 : (u : ℝ) ≤ N / v i := by
      rw [le_div_iff₀ (hv i hi)]; exact_mod_cast h4
    refine h5.trans ?_
    rw [hN, card_filter, Nat.cast_sum, sum_div]
    unfold fc
    refine sum_le_sum fun e _ => ?_
    by_cases k2 : ((e.1, false) ∈ Z ↔ (e.2, true) ∈ Z)
    · simp [k2]
    · by_cases k1 : (O i).Adj (e.1, false) (e.2, true)
      · simp only [k1, k2, not_false_iff, and_self, if_true, if_false, Nat.cast_one]
        refine le_trans ?_ (le_add_of_nonneg_right (t0 _ _))
        have := single_le_sum (f := fun i => if (O i).Adj (e.1, false) (e.2, true) then
          1 / (v i : ℝ) else 0) (fun i _ => by split_ifs <;> positivity) (mem_range.2 hi)
        simp only [k1, if_true] at this
        exact this
      · simp only [k1, false_and, if_false, k2]
        simpa using add_nonneg (t0 e.1 e.2) (t0 e.2 e.1)

/-- Exchange of the levels. -/
lemma dbl_flip {a b : V × Bool} (h : (dbl H).Reachable a b) :
    (dbl H).Reachable (a.1, !a.2) (b.1, !b.2) := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => rfl
  | @cons u v w e _ ih =>
    have h : (dbl H).Adj (u.1, !u.2) (v.1, !v.2) :=
      ⟨e.1, by have := e.2; revert this; cases u.2 <;> cases v.2 <;> simp⟩
    exact h.reachable.trans ih

/-- A regular connected graph with an odd number of vertices is not bipartite. -/
lemma odd_block {d u : ℕ} (hd : 0 < d) (hreg : ∀ x, #{y | H.Adj x y} = d)
    (hu : ∀ x, #{y | H.Reachable x y} = u) (ho : Odd u) (x : V) :
    (dbl H).Reachable (x, false) (x, true) := by
  by_contra hc
  have lev := levels hd hreg ((dbl H).connectedComponentMk (x, false))
  have e : ∀ j, ({v | (dbl H).connectedComponentMk (v, j) = (dbl H).connectedComponentMk (x, false)} :
      Finset V) = ({v | (dbl H).Reachable (x, false) (v, j)} : Finset V) := by
    intro j; ext v; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => (SimpleGraph.ConnectedComponent.eq.1 h).symm,
      fun h => SimpleGraph.ConnectedComponent.eq.2 h.symm⟩
  rw [e, e] at lev
  have dis : Disjoint ({v | (dbl H).Reachable (x, false) (v, false)} : Finset V)
      ({v | (dbl H).Reachable (x, false) (v, true)} : Finset V) := by
    rw [disjoint_left]
    intro v h1 h2
    have h1 := (mem_filter.1 h1).2
    have h2 := (mem_filter.1 h2).2
    have h3 := dbl_flip h1
    exact hc (h2.trans h3.symm)
  have un : ({y | H.Reachable x y} : Finset V) = ({v | (dbl H).Reachable (x, false) (v, false)} : Finset V) ∪
      ({v | (dbl H).Reachable (x, false) (v, true)} : Finset V) := by
    ext v
    simp only [mem_union, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := dbl_lift' h false
      cases j
      · exact Or.inl hj
      · exact Or.inr hj
    · rintro (h | h) <;> exact dbl_down h
  have := hu x
  rw [un, card_union_of_disjoint dis, lev] at this
  rw [← this] at ho
  exact (Nat.not_odd_iff_even.2 ⟨_, rfl⟩) ho

/-- **The weights.** The removed vertices are either none, or a good transversal of odd blocks. -/
theorem weights_of {p : V → Option ι} {d u : ℕ} (hd : 0 < d) (hreg : ∀ x, #{y | H.Adj x y} = d)
    (hu : ∀ x, #{y | H.Reachable x y} = u) (hHG : H ≤ G) {st : V → V → ℝ} {s θ B : ℝ} (hθ : 0 ≤ θ)
    (hB : 0 ≤ B) (st0 : ∀ x y, 0 ≤ st x y) (symm : ∀ x y, st x y = st y x)
    (adj : ∀ x y, st x y ≠ 0 → G.Adj x y) (deg : ∀ x, ∑ y, st x y = s)
    (stage : ∀ Z, Closed (dbl H) Z → ¬ Closed (dbl G) Z → (u : ℝ) ≤ fc st Z)
    (hp : (∀ v, p v ≠ none) ∨ Odd u ∧ ∃ W, (∀ v, v ∈ W ↔ p v = none) ∧ Transversal H W ∧
      GoodW G H st (fun x y => st x y + if H.Adj x y then θ else 0) u B W) :
    Weights G H p (fun x y => st x y + if H.Adj x y then θ else 0) st θ (s + θ * d) (u / 2) B := by
  have base : ∀ x, ∑ y, (st x y + if H.Adj x y then θ else 0) = s + θ * d := by
    intro x; rw [sum_add_distrib, deg, ← sum_filter, sum_const, hreg, nsmul_eq_mul, mul_comm]
  have sy : ∀ x y, (st x y + if H.Adj x y then θ else 0) = st y x + if H.Adj y x then θ else 0 := by
    intro x y; rw [symm]; simp only [H.adj_comm]
  rcases hp with hp | ⟨ho, W, hW, hT, hG1, hG2⟩
  · refine ⟨st0, adj, hHG, fun _ _ => rfl, hθ, sy, base, ?_, fun v _ h => absurd h (hp v),
      fun v _ h => absurd h (hp v), fun v _ h => absurd h (hp v), fun v h => absurd h (hp v)⟩
    intro Z h1 h2
    have h3 := stage Z h1 h2
    have : ct p st Z = fc st Z := by
      unfold ct fc
      refine sum_congr rfl fun e _ => ?_
      by_cases k : ((e.1, false) ∈ Z ↔ (e.2, true) ∈ Z) <;> simp [k, hp]
    rw [this]; have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    linarith
  · refine ⟨st0, adj, hHG, fun _ _ => rfl, hθ, sy, base, ?_, ?_, ?_,
      fun v x _ _ => odd_block hd hreg hu ho x, ?_⟩
    · intro Z h1 h2
      refine (hG1 Z h1 h2).trans (le_of_eq ?_)
      unfold fcW ct
      refine sum_congr rfl fun e _ => ?_
      refine if_congr ?_ rfl rfl
      rw [hW, hW]
    · intro v v' h1 h2 h3
      have := (card_eq_one.1 (hT (H.connectedComponentMk v)))
      obtain ⟨z, hz⟩ := this
      have k1 : v ∈ ({z} : Finset V) := by rw [← hz]; exact mem_filter.2 ⟨(hW v).2 h1, rfl⟩
      have k2 : v' ∈ ({z} : Finset V) := by
        rw [← hz]
        exact mem_filter.2 ⟨(hW v').2 h2, SimpleGraph.ConnectedComponent.eq.2 h3.symm⟩
      rw [mem_singleton.1 k1, mem_singleton.1 k2]
    · intro v x _
      obtain ⟨z, hz⟩ := card_eq_one.1 (hT (H.connectedComponentMk x))
      have k1 : z ∈ ({v ∈ W | H.connectedComponentMk v = H.connectedComponentMk x} : Finset V) := by
        rw [hz]; simp
      obtain ⟨k2, k3⟩ := mem_filter.1 k1
      exact ⟨z, (hW z).1 k2, SimpleGraph.ConnectedComponent.eq.1 k3⟩
    · intro v _
      refine le_trans (le_of_eq ?_) (hG2 v)
      refine sum_congr rfl fun x _ => sum_congr ?_ fun _ _ => rfl
      ext y; simp [hW]

end VT
