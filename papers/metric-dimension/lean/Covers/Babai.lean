import Covers.Scheme

/-!
# Babai's bound for primitive distance-regular graphs

If every distance class has at most `M < v` vertices and the diameter is at most `d`, then fewer
than `2 d v / (v - M) log v + 1` vertices determine every vertex by distances.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The graph joining vertices at distance `i`. -/
def DG (i : ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ G.dist x y = i
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [G.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every distance graph that has an edge is connected. -/
def IsPrimitive : Prop := ∀ x y, x ≠ y → (DG G (G.dist x y)).Connected

/-- The vertices that tell `x` from `y`. -/
noncomputable def DS (x y : V) : Finset V := univ.filter (fun z => G.dist x z ≠ G.dist y z)

variable {G}

/-- A positive count gives a vertex in the corresponding place. -/
lemma transport (hd : IsDistanceRegular G) {x y x' y' z : V} (h : G.dist x y = G.dist x' y') :
    ∃ z', G.dist x' z' = G.dist x z ∧ G.dist z' y' = G.dist z y := by
  have h1 : 0 < N G (G.dist x z) (G.dist z y) x y := card_pos.mpr ⟨z, by simp⟩
  rw [N_const hd _ _ h] at h1
  obtain ⟨t, ht⟩ := card_pos.mp h1
  exact ⟨t, by simpa using ht⟩

lemma dist_lt_card (hc : G.Connected) (x y : V) : G.dist x y < Fintype.card V := by
  obtain ⟨w, hw, hw'⟩ := hc.exists_path_of_dist x y
  rw [← hw']; exact hw.length_lt

lemma DS_const (hd : IsDistanceRegular G) {x y x' y' : V} (h : G.dist x y = G.dist x' y') :
    (DS G x y).card = (DS G x' y').card := by
  have key : ∀ x y : V, (DS G x y).card + ∑ i ∈ range (Fintype.card V), N G i i x y
      = Fintype.card V := by
    intro x y
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset V))
      (fun z => G.dist x z = G.dist y z)
    have h2 : (univ.filter (fun z => G.dist x z = G.dist y z)).card =
        ∑ i ∈ range (Fintype.card V), N G i i x y := by
      rw [card_eq_sum_card_fiberwise (f := fun z => G.dist x z) (t := range (Fintype.card V))
        (fun z _ => by simpa using dist_lt_card hd.1 x z)]
      refine sum_congr rfl fun i _ => ?_
      rw [N, filter_filter]; congr 1; ext z
      simp only [mem_filter, mem_univ, true_and]
      rw [G.dist_comm (u := z) (v := y)]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> omega
    rw [← h2, add_comm]; exact h1
  have h1 := key x y
  have h2 := key x' y'
  rw [sum_congr rfl (fun i _ => N_const hd i i h)] at h1
  omega

lemma DS_triangle (x y z : V) : (DS G x z).card ≤ (DS G x y).card + (DS G y z).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro t
  simp only [DS, mem_filter, mem_univ, true_and, mem_union]
  intro h; by_contra q; push Not at q; exact h (q.1.trans q.2)

lemma walk_transport (hd : IsDistanceRegular G) (j : ℕ) (n : ℕ) :
    ∀ {x y x' y' : V}, G.dist x y = G.dist x' y' → ∀ w : (DG G j).Walk x y, w.length = n →
      ∃ w' : (DG G j).Walk x' y', w'.length = n := by
  induction n with
  | zero =>
    intro x y x' y' h w hw
    obtain rfl := SimpleGraph.Walk.eq_of_length_eq_zero hw
    rw [SimpleGraph.dist_self] at h
    obtain rfl := hd.1.dist_eq_zero_iff.mp h.symm
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro x y x' y' h w hw
    cases w with
    | nil => simp at hw
    | @cons _ s _ e w =>
      obtain ⟨s', h1, h2⟩ := transport hd (z := s) h
      obtain ⟨w', hw'⟩ := ih h2.symm w (by rw [SimpleGraph.Walk.length_cons] at hw; omega)
      have hne : x' ≠ s' := by
        rintro rfl
        rw [SimpleGraph.dist_self] at h1
        exact e.1 (hd.1.dist_eq_zero_iff.mp h1.symm)
      have e' : (DG G j).Adj x' s' := ⟨hne, h1.trans e.2⟩
      exact ⟨SimpleGraph.Walk.cons e' w', by rw [SimpleGraph.Walk.length_cons, hw']⟩

lemma DG_dist_const (hd : IsDistanceRegular G) {j : ℕ} (hj : (DG G j).Connected) {x y x' y' : V}
    (h : G.dist x y = G.dist x' y') : (DG G j).dist x y = (DG G j).dist x' y' := by
  have key : ∀ {x y x' y' : V}, G.dist x y = G.dist x' y' →
      (DG G j).dist x' y' ≤ (DG G j).dist x y := by
    intro x y x' y' h
    obtain ⟨w, hw⟩ := hj.exists_walk_length_eq_dist x y
    obtain ⟨w', hw'⟩ := walk_transport hd j _ h w rfl
    rw [← hw, ← hw']; exact SimpleGraph.dist_le w'
  exact le_antisymm (key h.symm) (key h)

/-- A connected distance graph has diameter at most that of `G`. -/
lemma DG_dist_le (hd : IsDistanceRegular G) {j d : ℕ} (hD : ∀ x y, G.dist x y ≤ d)
    (hj : (DG G j).Connected) (x y : V) : (DG G j).dist x y ≤ d := by
  set L := (DG G j).dist x y with hL
  obtain ⟨w, hw⟩ := hj.exists_walk_length_eq_dist x y
  have h1 : ∀ m ∈ range (L + 1), (DG G j).dist x (w.getVert m) = m := by
    intro m hm
    have hm' : m ≤ L := by simpa [Nat.lt_succ_iff] using hm
    have a1 : (DG G j).dist x (w.getVert m) ≤ m :=
      (SimpleGraph.dist_le (w.take m)).trans (by simp)
    have a2 : (DG G j).dist (w.getVert m) y ≤ L - m :=
      (SimpleGraph.dist_le (w.drop m)).trans (by simp [hw, hL])
    have a3 := hj.dist_triangle (u := x) (v := w.getVert m) (w := y)
    omega
  have h2 : (range (L + 1)).card ≤ (range (d + 1)).card := by
    refine card_le_card_of_injOn (fun m => G.dist x (w.getVert m)) ?_ ?_
    · intro m _; simpa [Nat.lt_succ_iff] using hD _ _
    · intro m hm m' hm' e
      rw [← h1 m hm, ← h1 m' hm']
      exact DG_dist_const hd hj e
  simpa using h2

lemma DS_walk (hd : IsDistanceRegular G) {u w : V} {x y : V}
    (q : (DG G (G.dist u w)).Walk x y) : (DS G x y).card ≤ q.length * (DS G u w).card := by
  induction q with
  | nil => simp [DS]
  | @cons a s b e q ih =>
    have h1 := DS_triangle (G := G) a s b
    have h2 := DS_const hd e.2
    rw [SimpleGraph.Walk.length_cons, add_mul]; omega

/-- Babai: any two vertices are told apart by at least `(v - M) / d` vertices. -/
theorem DS_lower (hd : IsDistanceRegular G) (hp : IsPrimitive G) {d M : ℕ}
    (hD : ∀ x y, G.dist x y ≤ d) (hM : ∀ i x, (sph G i x).card ≤ M) {u w : V} (huw : u ≠ w) :
    Fintype.card V ≤ M + d * (DS G u w).card := by
  have h1 : ∃ y, Fintype.card V ≤ M + (DS G u y).card := by
    by_contra q
    push Not at q
    have h2 : ∑ y, (DS G u y).card + ∑ z, (sph G (G.dist u z) z).card
        = Fintype.card V * Fintype.card V := by
      have e : ∑ y, (DS G u y).card = ∑ z, (univ.filter (fun y => G.dist u z ≠ G.dist y z)).card := by
        simp only [DS, card_filter]; exact sum_comm
      rw [e, ← sum_add_distrib, sum_congr rfl (g := fun _ => Fintype.card V)]
      · simp
      · intro z _
        have := card_filter_add_card_filter_not (s := (univ : Finset V))
          (fun y => G.dist u z = G.dist y z)
        rw [add_comm] at this
        rw [← card_univ, ← this]; congr 2
        ext y; simp only [mem_sph, mem_filter, mem_univ, true_and]; rw [G.dist_comm]; exact eq_comm
    have h3 : ∑ y, (DS G u y).card + ∑ z, (sph G (G.dist u z) z).card
        < ∑ _y : V, Fintype.card V := by
      rw [← sum_add_distrib]
      refine sum_lt_sum_of_nonempty ⟨u, mem_univ u⟩ fun y _ => ?_
      have := q y; have := hM (G.dist u y) y; omega
    rw [h2] at h3; simp at h3
  obtain ⟨y, hy⟩ := h1
  have hj := hp u w huw
  obtain ⟨q, hq⟩ := hj.exists_walk_length_eq_dist u y
  have h2 := DS_walk hd q
  have h3 := DG_dist_le hd hD hj u y
  rw [hq] at h2
  have := Nat.mul_le_mul_right (DS G u w).card h3
  omega

/-- The number of random choices needed when each set has share at least `1 / ρ`. -/
lemma exists_hitting_share [Nonempty V] (P : V → V → Finset V) (ρ : ℝ) (hr : 1 ≤ ρ)
    (hP : ∀ u v, u ≠ v → (Fintype.card V : ℝ) ≤ ρ * (P u v).card) :
    ∃ S : Finset V, (S.card : ℝ) < 2 * ρ * Real.log (Fintype.card V) + 1 ∧
      ∀ u v, u ≠ v → ∃ s ∈ S, s ∈ P u v := by
  set n := Fintype.card V with hn
  have hn0 : 0 < n := Fintype.card_pos
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnr
  set m := ⌈2 * ρ * Real.log n⌉₊ with hmd
  have hm : 2 * ρ * Real.log n ≤ m := Nat.le_ceil _
  have hq : 1 / ρ ≤ 1 := by rw [div_le_one (by positivity)]; exact hr
  obtain ⟨S, h1, h2⟩ := exists_hitting P (1 / ρ) m hq (by
      intro u v huv
      have := hP u v huv
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith) (by
      have h3 : 1 - 1 / ρ ≤ Real.exp (-(1 / ρ)) := by
        have := Real.add_one_le_exp (-(1 / ρ)); linarith
      have h4 : (1 - 1 / ρ) ^ m ≤ Real.exp (-(2 * Real.log n)) := by
        refine (pow_le_pow_left₀ (by linarith) h3 m).trans ?_
        rw [← Real.exp_natCast_mul, Real.exp_le_exp]
        have : 1 / ρ * (2 * ρ * Real.log n) ≤ 1 / ρ * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
        have e : 1 / ρ * (2 * ρ * Real.log n) = 2 * Real.log n := by field_simp
        linarith
      have h5 : Real.exp (-(2 * Real.log n)) = ((n : ℝ) ^ 2)⁻¹ := by
        rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by linarith), sq]
      rw [h5] at h4
      calc (n : ℝ) ^ 2 * (1 - 1 / ρ) ^ m ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity))
  refine ⟨S, ?_, h2⟩
  have : (S.card : ℝ) ≤ m := by exact_mod_cast h1
  exact this.trans_lt (Nat.ceil_lt_add_one (by positivity))

/-- **Babai's bound**, in terms of the largest distance class. -/
theorem babai (hd : IsDistanceRegular G) (hp : IsPrimitive G) {d M : ℕ} (hd1 : 1 ≤ d)
    (hD : ∀ x y, G.dist x y ≤ d) (hM : ∀ i x, (sph G i x).card ≤ M) (hv : M < Fintype.card V) :
    ∃ S : Finset V, Resolves G S ∧ (S.card : ℝ) <
      2 * d * (Fintype.card V / (Fintype.card V - M)) * Real.log (Fintype.card V) + 1 := by
  have : Nonempty V := hd.1.nonempty
  have hpos : (0 : ℝ) < Fintype.card V - M := by
    have : (M : ℝ) < Fintype.card V := by exact_mod_cast hv
    linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have h1 : (1 : ℝ) ≤ Fintype.card V / (Fintype.card V - M) := by
    rw [le_div_iff₀ hpos]; linarith
  obtain ⟨S, h2, h3⟩ := exists_hitting_share (DS G) (d * (Fintype.card V / (Fintype.card V - M)))
    (by nlinarith) (by
      intro u w huw
      have h4 : (Fintype.card V : ℝ) ≤ M + d * (DS G u w).card := by
        exact_mod_cast DS_lower hd hp hD hM huw
      rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)])
  refine ⟨S, ?_, by rw [← mul_assoc] at h2; exact h2⟩
  intro u v h
  by_contra huv
  obtain ⟨s, hs, hs'⟩ := h3 u v huv
  exact (mem_filter.mp hs').2 (h s hs)

/-- No resolving set is smaller than `(v - 1) / (v - M)` when all vertices see a class of size `M`. -/
theorem lower {i M : ℕ} (hM : ∀ x, (sph G i x).card = M) {S : Finset V}
    (hS : Resolves G S) : Fintype.card V ≤ S.card * (Fintype.card V - M) + 1 := by
  classical
  have h1 : (univ : Finset V) ⊆ S.biUnion (fun s => (sph G i s)ᶜ) ∪
      univ.filter (fun z => ∀ s ∈ S, G.dist s z = i) := by
    intro z _
    by_cases q : ∀ s ∈ S, G.dist s z = i
    · exact mem_union_right _ (by simpa using q)
    · push Not at q; obtain ⟨s, h2, h3⟩ := q
      exact mem_union_left _ (mem_biUnion.mpr ⟨s, h2, by simpa using h3⟩)
  have h2 : (univ.filter (fun z => ∀ s ∈ S, G.dist s z = i)).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact hS a b fun s hs => by rw [G.dist_comm, ha s hs, G.dist_comm, hb s hs]
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  have h4 : (S.biUnion (fun s => (sph G i s)ᶜ)).card ≤ S.card * (Fintype.card V - M) := by
    refine card_biUnion_le.trans ?_
    rw [sum_congr rfl (g := fun _ => Fintype.card V - M), sum_const, smul_eq_mul]
    intro s _; rw [card_compl, hM]
  rw [card_univ] at h3
  omega

end Covers
