import MetricDimension.Probe

/-! A lower bound for the localization number of a graph in which all degrees are at least `δ`, any two
vertices have at most `l` common neighbours, and for every vertex all but at most `D` vertices are at
distance exactly two from it. In diameter two with largest degree `Δ` one may take `D = Δ + 1`. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {δ Δ D l m : ℕ}

/-- The vertices with a neighbour in `A`. -/
def nbrs (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  univ.filter fun v => ∃ x ∈ A, G.Adj v x

lemma sum_deg (A : Finset V) : ∑ v, (code G A v).card = ∑ x ∈ A, G.degree x := by
  have e : ∀ v, (code G A v).card = ∑ x ∈ A, if G.Adj v x then 1 else 0 := fun v => by
    simp [code, Finset.sum_boole]
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_boole, Nat.cast_id, ← G.card_neighborFinset_eq_degree]
  congr 1; ext v; simp [G.adj_comm]

lemma sum_sq_le (hl : ∀ u v, u ≠ v → (univ.filter fun w => G.Adj w u ∧ G.Adj w v).card ≤ l)
    (A : Finset V) :
    ∑ v, (code G A v).card ^ 2 ≤ ∑ x ∈ A, G.degree x + l * (A.card * (A.card - 1)) := by
  have e : ∀ v, (code G A v).card ^ 2
      = ∑ x ∈ A, ∑ y ∈ A, if G.Adj v x ∧ G.Adj v y then 1 else 0 := fun v => by
    have : (code G A v).card = ∑ x ∈ A, if G.Adj v x then 1 else 0 := by
      simp [code, Finset.sum_boole]
    rw [pow_two, this, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases a : G.Adj v x <;> by_cases b : G.Adj v y <;> simp [a, b]
  simp_rw [e]
  rw [Finset.sum_comm]
  have inner : ∀ x ∈ A, (∑ v, ∑ y ∈ A, if G.Adj v x ∧ G.Adj v y then 1 else 0)
      ≤ G.degree x + l * (A.card - 1) := by
    intro x hx
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hx]
    refine Nat.add_le_add ?_ ?_
    · rw [Finset.sum_boole, Nat.cast_id, ← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun v hv => by
        simp only [mem_filter] at hv; simpa using hv.2.1.symm
    · rw [← Finset.card_erase_of_mem hx, mul_comm]
      refine (Finset.sum_le_card_nsmul _ _ l fun y hy => ?_).trans (by simp)
      rw [Finset.sum_boole, Nat.cast_id]
      exact hl x y (Finset.ne_of_mem_erase hy).symm
  refine (Finset.sum_le_sum inner).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  exact le_of_eq (by ring)

/-- `a` vertices have at least `δ² a / (δ + l (a - 1))` neighbours. -/
lemma spread_general (hδ : ∀ v, δ ≤ G.degree v)
    (hl : ∀ u v, u ≠ v → (univ.filter fun w => G.Adj w u ∧ G.Adj w v).card ≤ l) (d0 : 0 < δ)
    (A : Finset V) : δ ^ 2 * A.card ≤ (nbrs G A).card * (δ + l * (A.card - 1)) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have pos : 0 < A.card := Finset.card_pos.mpr hA
  have off : ∀ v ∈ univ, v ∉ nbrs G A → (code G A v).card = 0 := fun v _ hv => by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    exact hv (mem_filter.mpr ⟨mem_univ _, x, h1, h2⟩)
  have s1 : ∑ v ∈ nbrs G A, (code G A v).card = ∑ x ∈ A, G.degree x := by
    rw [← sum_deg A]; exact Finset.sum_subset (Finset.subset_univ _) off
  have s2 := (Finset.sum_le_sum_of_subset (Finset.subset_univ (nbrs G A))
    (f := fun v => (code G A v).card ^ 2)).trans (sum_sq_le hl A)
  have cs := sq_sum_le_card_mul_sum_sq (s := nbrs G A) (f := fun v => (code G A v).card)
  rw [s1, Nat.cast_id] at cs
  have cs := cs.trans (Nat.mul_le_mul_left _ s2)
  have hD : δ * A.card ≤ ∑ x ∈ A, G.degree x := by
    have := Finset.card_nsmul_le_sum A (fun x => G.degree x) δ fun x _ => hδ x
    rwa [smul_eq_mul, mul_comm] at this
  generalize ∑ x ∈ A, G.degree x = D at *
  generalize (nbrs G A).card = N at *
  generalize A.card - 1 = b at *
  generalize A.card = a at *
  have dp : 0 < δ * a := Nat.mul_pos d0 pos
  have key : δ * a * (δ * a) * (D + l * (a * b)) ≤ N * (δ * a + l * (a * b)) * (D + l * (a * b)) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hD
    generalize δ * a = p at *
    generalize l * (a * b) = c at *
    calc p * p * (p + t + c) ≤ (p + t) ^ 2 * (p + c) := by
          have : (p + t) ^ 2 * (p + c) = p * p * (p + t + c) + t * (p * p + 2 * p * c + t * p + t * c) := by
            ring
          rw [this]; exact Nat.le_add_right _ _
      _ ≤ N * (p + t + c) * (p + c) := Nat.mul_le_mul_right _ cs
      _ = _ := by ring
  have k2 := Nat.le_of_mul_le_mul_right key (by omega)
  refine Nat.le_of_mul_le_mul_right (k2.trans' ?_ |>.trans ?_) pos
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

/-- If `a` places always leave `a` places unseen, the robber is never found. -/
theorem evade_general (hδ : ∀ v, δ ≤ G.degree v)
    (hD : ∀ p, (univ.filter fun v => G.dist v p ≠ 2).card ≤ D)
    (hl : ∀ u v, u ≠ v → (univ.filter fun w => G.Adj w u ∧ G.Adj w v).card ≤ l) (d0 : 0 < δ)
    {a : ℕ} (ha : 2 ≤ a) (hm : (m * D + a) * (δ + l * (a - 1)) ≤ δ ^ 2 * a)
    {Y : Finset V} (hw : Win G m Y) :
    ∀ A : Finset V, A.card = a → nbrs G A ⊆ Y → False := by
  induction hw with
  | probe Y P hP _ ih =>
    intro A cA hA
    let K := P.biUnion fun p => univ.filter fun v => G.dist v p ≠ 2
    have cK : K.card ≤ m * D := by
      exact (Finset.card_biUnion_le_card_mul _ _ D fun p _ => hD p).trans (Nat.mul_le_mul_right _ hP)
    have sp := spread_general hδ hl d0 A
    rw [cA] at sp
    have cN : m * D + a ≤ (nbrs G A).card :=
      Nat.le_of_mul_le_mul_right (hm.trans sp) (by omega)
    have big : a ≤ (nbrs G A \ K).card := by
      have := Finset.le_card_sdiff K (nbrs G A); omega
    obtain ⟨B, hB, cB⟩ := Finset.exists_subset_card_eq big
    have val : ∀ z ∈ B, ∀ p ∈ P, G.dist z p = 2 := fun z hz p hp => by
      have hz := (mem_sdiff.mp (hB hz)).2
      by_contra e
      exact hz (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, e⟩⟩)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have inY : ∀ z ∈ B, z ∈ Y := fun z hz => hA (mem_sdiff.mp (hB hz)).1
    have sub : B ⊆ cls G Y P v := fun z hz =>
      mem_filter.mpr ⟨inY z hz, fun p hp => by rw [val z hz p hp, val v hv p hp]⟩
    refine ih v (inY v hv) (lt_of_lt_of_le (by omega) (Finset.card_le_card sub)) B cB fun z hz => ?_
    obtain ⟨x, hx, zx⟩ := (mem_filter.mp hz).2
    exact mem_cl.mpr ⟨x, sub hx, .inr zx⟩

/-- **Theorem.** Let all degrees of `G` be at least `δ`, let any two vertices have at most `l` common
neighbours, `1 ≤ l ≤ δ`, and let all but at most `D` vertices be at distance exactly two from any given
vertex. If `m` probes in each round are enough to find the robber, then
`δ (w - 1) (δ - w) < l w m D` for every `w` with `2 ≤ w ≤ δ`. -/
theorem probes_general (hδ : ∀ v, δ ≤ G.degree v)
    (hD : ∀ p, (univ.filter fun v => G.dist v p ≠ 2).card ≤ D)
    (hl : ∀ u v, u ≠ v → (univ.filter fun w => G.Adj w u ∧ G.Adj w v).card ≤ l)
    (l1 : 1 ≤ l) (ld : l ≤ δ) [Nonempty V] {w : ℕ} (w2 : 2 ≤ w) (wd : w ≤ δ)
    (hw : m ∈ probeNumbers G) : δ * (w - 1) * (δ - w) < l * w * m * D := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ w by omega)
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le wd
  rw [Nat.add_sub_cancel, show δ - (v + 1) = g by omega] at hcon
  -- `a - 1` is the whole part of `δ v / l`
  let b := δ * v / l
  have b1 : l * b ≤ δ * v := Nat.mul_div_le _ _
  have b2 : δ * v ≤ l * (b + 1) := (Nat.lt_mul_div_succ (δ * v) l1).le
  have b3 : 1 ≤ b := by
    rw [Nat.one_le_div_iff l1]; nlinarith
  have d0 : 0 < δ := by omega
  have key : (m * D + (b + 1)) * (δ + l * (b + 1 - 1)) ≤ δ ^ 2 * (b + 1) := by
    rw [Nat.add_sub_cancel]
    have e1 : δ + l * b ≤ δ * (v + 1) := by rw [mul_add, mul_one]; omega
    have e2 : l * ((v + 1) * (m * D)) ≤ l * ((b + 1) * g) := by
      calc _ = l * (v + 1) * m * D := by ring
        _ ≤ δ * v * g := hcon
        _ ≤ l * (b + 1) * g := Nat.mul_le_mul_right _ b2
        _ = _ := by ring
    have e3 := Nat.le_of_mul_le_mul_left e2 l1
    calc _ ≤ (m * D + (b + 1)) * (δ * (v + 1)) := Nat.mul_le_mul_left _ e1
      _ = δ * ((v + 1) * (m * D) + (b + 1) * (v + 1)) := by ring
      _ ≤ δ * ((b + 1) * g + (b + 1) * (v + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = δ * (b + 1) * (v + 1 + g) := by ring
      _ = _ := by rw [← hg]; ring
  have bd : δ + l * b ≤ δ ^ 2 := by
    have : (b + 1) * (δ + l * b) ≤ δ ^ 2 * (b + 1) := le_trans (by
      rw [Nat.add_sub_cancel]; exact Nat.mul_le_mul_right _ (by omega)) key
    exact Nat.le_of_mul_le_mul_left (this.trans_eq (mul_comm _ _)) (by omega)
  have size : b + 1 ≤ (univ : Finset V).card := by
    have n0 : 0 < (univ : Finset V).card := by
      rw [Finset.card_univ]; exact Fintype.card_pos
    have sp := (spread_general hδ hl d0 (univ : Finset V)).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.subset_univ _)))
    rw [mul_comm] at sp
    have sp := Nat.le_of_mul_le_mul_left sp n0
    have : l * b ≤ l * ((univ : Finset V).card - 1) := by omega
    have := Nat.le_of_mul_le_mul_left this l1
    omega
  obtain ⟨A, _, cA⟩ := Finset.exists_subset_card_eq size
  exact evade_general hδ hD hl d0 (by omega) key hw A cA (Finset.subset_univ _)

/-- In a graph of diameter at most two, all but at most `Δ + 1` vertices are at distance two. -/
lemma not_two_le (hd : DiamTwo G) (hΔ : ∀ v, G.degree v ≤ Δ) (p : V) :
    (univ.filter fun v => G.dist v p ≠ 2).card ≤ Δ + 1 := by
  refine (Finset.card_le_card (t := insert p (G.neighborFinset p)) fun v hv => ?_).trans ?_
  · by_contra h
    simp only [mem_insert, SimpleGraph.mem_neighborFinset, not_or] at h
    exact (mem_filter.mp hv).2 (dist_eq_two hd h.1 fun e => h.2 e.symm)
  · refine (Finset.card_insert_le _ _).trans ?_
    rw [G.card_neighborFinset_eq_degree]; exact Nat.add_le_add_right (hΔ p) 1

/-- **Diameter two.** With degrees between `δ` and `Δ`: `δ (w - 1) (δ - w) < l w m (Δ + 1)`. -/
theorem probes_diam_two (hd : DiamTwo G) (hδ : ∀ v, δ ≤ G.degree v) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hl : ∀ u v, u ≠ v → (univ.filter fun w => G.Adj w u ∧ G.Adj w v).card ≤ l)
    (l1 : 1 ≤ l) (ld : l ≤ δ) [Nonempty V] {w : ℕ} (w2 : 2 ≤ w) (wd : w ≤ δ)
    (hw : m ∈ probeNumbers G) : δ * (w - 1) * (δ - w) < l * w * m * (Δ + 1) :=
  probes_general hδ (not_two_le hd hΔ) hl l1 ld w2 wd hw

/-- **Regular graphs of diameter two.** If the degree is `k ≤ w ^ 2`, then `k < l m + 2 w + 1`: at
least `(k - 2 w) / l` probes are needed in every round. -/
theorem probes_regular (hd : DiamTwo G) {k : ℕ} (hk : ∀ v, G.degree v = k)
    (hl : ∀ u v, u ≠ v → (univ.filter fun w => G.Adj w u ∧ G.Adj w v).card ≤ l)
    (l1 : 1 ≤ l) (ld : l ≤ k) [Nonempty V] {w : ℕ} (w2 : 2 ≤ w) (wd : w ≤ k) (kw : k ≤ w ^ 2)
    (hw : m ∈ probeNumbers G) : k ≤ l * m + 2 * w := by
  have h := probes_diam_two hd (fun v => (hk v).ge) (fun v => (hk v).le) hl l1 ld w2 wd hw
  by_contra hcon
  push Not at hcon
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ w by omega)
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le (show v + 1 ≤ k from wd)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at h
  have e : l * (v + 1) * m * (v + 1 + g + 1) = (l * m) * ((v + 1) * (v + 1 + g + 1)) := by ring
  rw [e] at h
  have : l * m + (v + 1) + 1 ≤ g := by omega
  generalize l * m = c at *
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le this
  nlinarith [Nat.zero_le (s * v), Nat.zero_le (c * v), Nat.zero_le (s * s), Nat.zero_le (c * s)]

end MetricDimension
