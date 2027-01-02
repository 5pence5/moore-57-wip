import HamiltonSRG.CommonNbrs

/-! # Many Hamilton cycles, by keeping each edge at random

Keep each edge with probability `p`. Degrees shrink by `p` and common neighbours by `p²`, so the
condition of `isHamiltonian_of_common_le` can survive. Each Hamilton cycle is kept with probability
`pⁿ`, so there are at least about `p⁻ⁿ`. The probabilities are written as finite sums. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

/-! ### Random subsets -/

section rand
variable {E : Type*} [DecidableEq E]

/-- the probability that `F` is the kept part of `S` -/
noncomputable def pro (p : ℝ) (S F : Finset E) : ℝ := p ^ #F * (1 - p) ^ #(S \ F)

theorem pro_nonneg {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (S F : Finset E) : 0 ≤ pro p S F := by
  have : 0 ≤ 1 - p := by linarith
  unfold pro; positivity

/-- A given set is kept with probability `p` to its size. -/
theorem sum_sup (p : ℝ) {S T : Finset E} (h : T ⊆ S) :
    ∑ F ∈ S.powerset, pro p S F * (if T ⊆ F then 1 else 0) = p ^ #T := by
  have e := prod_add (fun _ : E => p) (fun e => if e ∈ T then 0 else 1 - p) S
  have l : ∏ i ∈ S, (p + if i ∈ T then 0 else 1 - p) = p ^ #T := by
    have : ∀ i ∈ S, (p + if i ∈ T then 0 else 1 - p) = if i ∈ T then p else 1 := fun i _ => by
      split_ifs <;> ring
    rw [prod_congr rfl this, prod_ite_mem, inter_eq_right.2 h, prod_const]
  rw [← l, e]
  refine sum_congr rfl fun F hF => ?_
  rw [prod_const, pro, mul_assoc]
  congr 1
  split_ifs with q
  · rw [mul_one, ← prod_const]
    refine prod_congr rfl fun i hi => ?_
    rw [ite_eq_right fun x => (mem_sdiff.1 hi).2 (q x)]
  · obtain ⟨i, hi, hi'⟩ := not_subset.1 q
    rw [mul_zero, prod_eq_zero (mem_sdiff.2 ⟨h hi, hi'⟩) (by simp [hi])]

/-- The generating function for the number of kept sets among disjoint sets of equal size. -/
theorem sum_pow {ι : Type*} [DecidableEq ι] (p z : ℝ) {S : Finset E} {k : ℕ} (C : Finset ι)
    (T : ι → Finset E) (hT : ∀ i ∈ C, T i ⊆ S) (hk : ∀ i ∈ C, #(T i) = k)
    (dis : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (T i) (T j)) :
    ∑ F ∈ S.powerset, pro p S F * z ^ #{i ∈ C | T i ⊆ F} = (1 + (z - 1) * p ^ k) ^ #C := by
  have e : ∀ F, z ^ #{i ∈ C | T i ⊆ F} = ∑ M ∈ C.powerset, (z - 1) ^ #M *
      (if M.biUnion T ⊆ F then 1 else 0) := fun F => by
    have : z ^ #{i ∈ C | T i ⊆ F} = ∏ i ∈ C, (1 + if T i ⊆ F then z - 1 else 0) := by
      rw [← prod_const, prod_filter]
      refine prod_congr rfl fun i _ => by split_ifs <;> ring
    rw [this, prod_one_add]
    refine sum_congr rfl fun M _ => ?_
    split_ifs with q
    · rw [mul_one, ← prod_const]
      refine prod_congr rfl fun i hi => ?_
      rw [ite_eq_left ((subset_biUnion_of_mem T hi).trans q)]
    · rw [biUnion_subset] at q; push Not at q
      obtain ⟨i, hi, q⟩ := q
      rw [mul_zero, prod_eq_zero hi (by simp [q])]
  simp only [e, mul_sum]
  rw [sum_comm, ← prod_const, prod_one_add]
  refine sum_congr rfl fun M hM => ?_
  have hM := mem_powerset.1 hM
  rw [prod_const, mul_pow, ← pow_mul, ← mul_comm #M k]
  have c : #(M.biUnion T) = #M * k := by
    rw [card_biUnion fun i hi j hj ij => dis i (hM hi) j (hM hj) ij,
      sum_congr rfl fun i hi => hk i (hM hi), sum_const, smul_eq_mul]
  rw [← c, ← sum_sup p (biUnion_subset.2 fun i hi => hT i (hM hi)), mul_sum]
  exact sum_congr rfl fun F _ => by ring

/-- Markov's inequality in the form used here. -/
theorem sum_bad {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (S : Finset E) (B : Finset E → Prop)
    [DecidablePred B] (f : Finset E → ℝ) (f0 : ∀ F, 0 ≤ f F) (a : ℝ) (a0 : 0 < a)
    (h : ∀ F ∈ S.powerset, B F → a ≤ f F) :
    ∑ F ∈ S.powerset, pro p S F * (if B F then 1 else 0) ≤
      (∑ F ∈ S.powerset, pro p S F * f F) / a := by
  rw [le_div_iff₀ a0, sum_mul]
  refine sum_le_sum fun F hF => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pro_nonneg p0 p1 S F)
  split_ifs with q
  · rw [one_mul]; exact h F hF q
  · rw [zero_mul]; exact f0 F

end rand

/-! ### Hamilton cycles as sets of edges -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {d μ d' μ' : ℕ}

/-- The Hamilton cycles of `G`, each as its set of edges. -/
noncomputable def cycles (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  @Finset.filter _ (fun T => ∃ v, ∃ c : G.Walk v v, c.IsHamiltonianCycle ∧ c.edges.toFinset = T)
    (Classical.decPred _) G.edgeFinset.powerset

theorem mem_cycles {T : Finset (Sym2 V)} : T ∈ cycles G ↔ T ⊆ G.edgeFinset ∧
    ∃ v, ∃ c : G.Walk v v, c.IsHamiltonianCycle ∧ c.edges.toFinset = T := by
  unfold cycles
  rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_powerset]

theorem card_of_mem_cycles {T : Finset (Sym2 V)} (h : T ∈ cycles G) : #T = Fintype.card V := by
  obtain ⟨_, v, c, hc, rfl⟩ := mem_cycles.1 h
  rw [List.toFinset_card_of_nodup hc.isCycle.edges_nodup, Walk.length_edges, hc.length_eq]

theorem exists_cycle_sub (hv : 3 ≤ Fintype.card V) {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset)
    (h : (fromEdgeSet (F : Set (Sym2 V))).IsHamiltonian) : ∃ T ∈ cycles G, T ⊆ F := by
  classical
  obtain ⟨v, c, hc⟩ := h (by omega)
  have le : fromEdgeSet (F : Set (Sym2 V)) ≤ G := fun x y e => by
    have := hF (mem_coe.1 ((fromEdgeSet_adj _).1 e).1)
    simpa using this
  have sub : (c.mapLe le).edges.toFinset ⊆ F := fun e he => by
    rw [List.mem_toFinset, Walk.edges_mapLe_eq_edges] at he
    have := c.edges_subset_edgeSet he
    rw [edgeSet_fromEdgeSet] at this
    exact mem_coe.1 this.1
  exact ⟨_, mem_cycles.2 ⟨sub.trans hF, v, c.mapLe le,
    hc.map (f := Hom.ofLE le) Function.bijective_id, rfl⟩, sub⟩

/-- **Many Hamilton cycles.** Let every vertex have degree at least `d`, and any two vertices at most
`μ` common neighbours. If each edge is kept with probability `p`, the two terms of `small` bound the
probabilities that some degree falls below `d'` and that some pair keeps more than `μ'` common
neighbours. If they add to at most `1/2`, there are at least `p⁻ⁿ / 2` Hamilton cycles. -/
theorem many_cycles (hv : 3 ≤ Fintype.card V) (hd : ∀ x, d ≤ G.degree x)
    (hμ : ∀ x z, x ≠ z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ)
    (h : (2 * μ' + 3) * (Fintype.card V - 1) ≤ 3 * d' ^ 2)
    {p x z : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) (x0 : 0 < x) (x1 : x ≤ 1) (z1 : 1 ≤ z)
    (small : Fintype.card V * ((1 + (x - 1) * p) ^ d / x ^ d') +
      (Fintype.card V).choose 2 * ((1 + (z - 1) * p ^ 2) ^ μ / z ^ (μ' + 1)) ≤ 1 / 2) :
    1 / 2 ≤ #(cycles G) * p ^ Fintype.card V := by
  classical
  set S := G.edgeFinset with hS
  let D : V → Finset (Sym2 V) → ℕ := fun v F => #{y ∈ G.neighborFinset v | {s(v, y)} ⊆ F}
  let Cc : V → V → Finset (Sym2 V) → ℕ := fun v w F =>
    #{y ∈ G.neighborFinset v ∩ G.neighborFinset w | {s(v, y), s(w, y)} ⊆ F}
  have deg : ∀ v, ∑ F ∈ S.powerset, pro p S F * (if D v F < d' then 1 else 0) ≤
      (1 + (x - 1) * p) ^ d / x ^ d' := fun v => by
    refine (sum_bad p0.le p1 S (fun F => D v F < d') (fun F => x ^ D v F) (fun F => by positivity)
      (x ^ d') (by positivity) fun F _ q => pow_le_pow_of_le_one x0.le x1 q.le).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := sum_pow (E := Sym2 V) p x (S := S) (k := 1) (G.neighborFinset v) (fun y => {s(v, y)})
      (fun y hy => by simpa [hS] using hy) (fun _ _ => card_singleton _)
      (fun y hy y' _ ne => by
        have := ((G.mem_neighborFinset _ _).1 hy).ne
        rw [Finset.disjoint_singleton, Ne, Sym2.eq_iff]
        rintro (q | q)
        · exact ne q.2
        · exact this q.2.symm)
    rw [this, pow_one, G.card_neighborFinset_eq_degree]
    exact pow_le_pow_of_le_one (by nlinarith) (by nlinarith) (hd v)
  have cod : ∀ v w, v ≠ w → ∑ F ∈ S.powerset, pro p S F * (if μ' < Cc v w F then 1 else 0) ≤
      (1 + (z - 1) * p ^ 2) ^ μ / z ^ (μ' + 1) := fun v w vw => by
    refine (sum_bad p0.le p1 S (fun F => μ' < Cc v w F) (fun F => z ^ Cc v w F)
      (fun F => by positivity) (z ^ (μ' + 1)) (by positivity)
      fun F _ q => pow_le_pow_right₀ z1 q).trans ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := sum_pow (E := Sym2 V) p z (S := S) (k := 2) (G.neighborFinset v ∩ G.neighborFinset w)
      (fun y => {s(v, y), s(w, y)})
      (fun y hy => by
        rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hy
        simp [insert_subset_iff, hS, hy.1, hy.2])
      (fun y _ => card_pair fun e => by
        rw [Sym2.eq_iff] at e
        rcases e with e | e
        · exact vw e.1
        · exact vw (e.1.trans e.2))
      (fun y hy y' hy' ne => by
        rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hy hy'
        have n1 := hy.1.ne; have n2 := hy.2.ne; have n3 := hy'.1.ne; have n4 := hy'.2.ne
        rw [Finset.disjoint_left]
        intro e he he'
        simp only [mem_insert, mem_singleton] at he he'
        rcases he with rfl | rfl <;> rcases he' with q | q <;> rw [Sym2.eq_iff] at q <;>
          rcases q with q | q <;> aesop)
    rw [this]
    have : (1 : ℝ) ≤ 1 + (z - 1) * p ^ 2 := by
      have := mul_nonneg (sub_nonneg.2 z1) (sq_nonneg p); linarith
    exact pow_le_pow_right₀ this (hμ v w vw)
  -- one of three things happens
  have pt : ∀ F ∈ S.powerset, (1 : ℝ) ≤ ∑ v, (if D v F < d' then 1 else 0) +
      ∑ P ∈ (univ : Finset V).powersetCard 2, (if ∃ v w, v ≠ w ∧ P = {v, w} ∧ μ' < Cc v w F
        then 1 else 0) + ∑ T ∈ cycles G, (if T ⊆ F then 1 else 0) := by
    intro F hF
    have hF := mem_powerset.1 hF
    have s1 : (0 : ℝ) ≤ ∑ v, (if D v F < d' then 1 else 0) :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have s2 : (0 : ℝ) ≤ ∑ P ∈ (univ : Finset V).powersetCard 2,
        (if ∃ v w, v ≠ w ∧ P = {v, w} ∧ μ' < Cc v w F then 1 else 0) :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have s3 : (0 : ℝ) ≤ ∑ T ∈ cycles G, (if T ⊆ F then 1 else 0) :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases a : ∃ v, D v F < d'
    · obtain ⟨v, hv⟩ := a
      have := single_le_sum (f := fun v => if D v F < d' then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (mem_univ v)
      simp only [hv, ite_true] at this
      linarith
    by_cases b : ∃ v w, v ≠ w ∧ μ' < Cc v w F
    · obtain ⟨v, w, vw, hw⟩ := b
      have := single_le_sum (s := (univ : Finset V).powersetCard 2)
        (f := fun P => if ∃ v w, v ≠ w ∧ P = {v, w} ∧ μ' < Cc v w F then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num)
        (mem_powersetCard.2 ⟨subset_univ {v, w}, card_pair vw⟩)
      rw [ite_eq_left ⟨v, w, vw, rfl, hw⟩] at this
      linarith
    push Not at a b
    have nb : ∀ v, (fromEdgeSet (F : Set (Sym2 V))).neighborFinset v =
        {y ∈ G.neighborFinset v | {s(v, y)} ⊆ F} := fun v => by
      ext y
      simp only [mem_neighborFinset, fromEdgeSet_adj, mem_filter, singleton_subset_iff, mem_coe]
      constructor
      · rintro ⟨e, _⟩
        have := hF e
        rw [hS, mem_edgeFinset, mem_edgeSet] at this
        exact ⟨this, e⟩
      · rintro ⟨e, q⟩; exact ⟨q, e.ne⟩
    have ham := isHamiltonian_of_common_le (G := fromEdgeSet (F : Set (Sym2 V))) (d := d') (μ := μ')
      hv (fun v => by rw [← card_neighborFinset_eq_degree, nb]; exact a v)
      (fun v w vw => by
        rw [nb, nb]
        refine (card_le_card fun y hy => ?_).trans (b v w vw)
        simp only [mem_inter, mem_filter, singleton_subset_iff, insert_subset_iff] at hy ⊢
        tauto) h
    obtain ⟨T, hT, TF⟩ := exists_cycle_sub hv hF ham
    have := single_le_sum (f := fun T => if T ⊆ F then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) hT
    simp only [TF, ite_true] at this
    linarith
  have tot : ∑ F ∈ S.powerset, pro p S F = 1 := by
    have := sum_sup p (S := S) (T := ∅) (empty_subset _)
    simpa using this
  have all := sum_le_sum fun F hF => mul_le_mul_of_nonneg_left (pt F hF) (pro_nonneg p0.le p1 S F)
  simp only [mul_one, mul_add, sum_add_distrib, mul_sum] at all
  rw [tot, sum_comm, sum_comm (t := powersetCard 2 _), sum_comm (t := cycles G)] at all
  have a1 := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => deg v
  have a2 : ∑ P ∈ (univ : Finset V).powersetCard 2, ∑ F ∈ S.powerset,
      pro p S F * (if ∃ v w, v ≠ w ∧ P = {v, w} ∧ μ' < Cc v w F then 1 else 0) ≤
      ∑ P ∈ (univ : Finset V).powersetCard 2, (1 + (z - 1) * p ^ 2) ^ μ / z ^ (μ' + 1) := by
    refine sum_le_sum fun P hP => ?_
    obtain ⟨v, w, vw, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hP).2
    refine le_trans (sum_le_sum fun F _ => mul_le_mul_of_nonneg_left ?_ (pro_nonneg p0.le p1 S F))
      (cod v w vw)
    have sy : ∀ v w, Cc v w F = Cc w v F := fun v w => by
      simp only [Cc]; rw [inter_comm]; congr 1; ext y; rw [mem_filter, mem_filter, pair_comm]
    by_cases q : ∃ v' w', v' ≠ w' ∧ ({v, w} : Finset V) = {v', w'} ∧ μ' < Cc v' w' F
    · have : μ' < Cc v w F := by
        obtain ⟨v', w', _, e, q⟩ := q
        have e' : s(v, w) = s(v', w') := by
          rw [Sym2.eq_iff]
          have h1 : v ∈ ({v', w'} : Finset V) := by rw [← e]; simp
          have h2 : w ∈ ({v', w'} : Finset V) := by rw [← e]; simp
          simp only [mem_insert, mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) vw
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
          · exact absurd (h1.trans h2.symm) vw
        rcases Sym2.eq_iff.1 e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact q
        · rw [sy]; exact q
      rw [ite_eq_left q, ite_eq_left this]
    · rw [ite_eq_right q]; split_ifs <;> norm_num
  have a3 : ∑ T ∈ cycles G, ∑ F ∈ S.powerset, pro p S F * (if T ⊆ F then 1 else 0) =
      #(cycles G) * p ^ Fintype.card V := by
    rw [sum_congr rfl fun T hT => by
      rw [sum_sup p (mem_cycles.1 hT).1, card_of_mem_cycles hT]]
    rw [sum_const, nsmul_eq_mul]
  rw [sum_const, card_univ, nsmul_eq_mul] at a1
  rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul] at a2
  rw [a3] at all
  linarith

/-! ### An explicit bound -/

theorem log_low {y : ℝ} (y0 : 0 < y) (y1 : y ≤ 1) : -(1 - y) + (1 - y) ^ 2 / 2 ≤ y * Real.log y := by
  have h : -Real.log y ≤ Real.sinh (-Real.log y) :=
    Real.self_le_sinh_iff.2 (by have := Real.log_nonpos y0.le y1; linarith)
  rw [Real.sinh_eq, neg_neg, Real.exp_neg, Real.exp_log y0] at h
  have := mul_le_mul_of_nonneg_left h y0.le
  have e : y * ((y⁻¹ - y) / 2) = (1 - y ^ 2) / 2 := by field_simp
  rw [e] at this
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **An explicit number of Hamilton cycles.** With a little more room, `2(1+ε)μn ≤ 3d²`, and `μ`
large compared with `log n`, there are at least `(ε²μ / (400 log n))^(n/2) / 2` Hamilton cycles. -/
theorem many_cycles_explicit (hv : 3 ≤ Fintype.card V) (hd : ∀ x, d ≤ G.degree x)
    (hμ : ∀ x z, x ≠ z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ)
    {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (h : 2 * (1 + ε) * μ * Fintype.card V ≤ 3 * (d : ℝ) ^ 2)
    (hl : 400 * Real.log (Fintype.card V) ≤ ε ^ 2 * μ) :
    √(ε ^ 2 * μ / (400 * Real.log (Fintype.card V))) ^ Fintype.card V / 2 ≤ #(cycles G) := by
  have hdn : d < Fintype.card V := by
    have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    exact (hd (Classical.arbitrary V)).trans_lt (G.degree_lt_card_verts _)
  set n := Fintype.card V with hn
  have n3 : (3 : ℝ) ≤ n := by exact_mod_cast hv
  set l := Real.log n with hl'
  have l1 : 1 ≤ l := by
    rw [hl', Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have μ0 : (0 : ℝ) < μ := by
    have : 0 < ε ^ 2 * μ := by linarith
    exact pos_of_mul_pos_right this (by positivity)
  set q := ε ^ 2 * μ / (400 * l) with hq
  have q1 : 1 ≤ q := by rw [hq, one_le_div (by positivity)]; exact hl
  have r1 : 1 ≤ √q := Real.one_le_sqrt.2 q1
  set p := (√q)⁻¹ with hp
  have p0 : 0 < p := by positivity
  have p1 : p ≤ 1 := inv_le_one_of_one_le₀ r1
  have p2 : p ^ 2 * (ε ^ 2 * μ) = 400 * l := by
    rw [hp, inv_pow, Real.sq_sqrt (by linarith), hq]; field_simp
  set M := p ^ 2 * μ with hM
  set A := p * d with hA
  have M0 : ε ^ 2 * M = 400 * l := by rw [hM]; linarith
  have Mp : 0 < M := by positivity
  have AM : 2 * M ≤ 3 * A := by
    have dn : (d : ℝ) ≤ n := by exact_mod_cast hdn.le
    have a : 2 * (μ : ℝ) * n ≤ 3 * d * n := by
      have : 0 ≤ ε * μ * n := by positivity
      have : (d : ℝ) * d ≤ d * n := mul_le_mul_of_nonneg_left dn (by positivity)
      nlinarith
    have b : 2 * (μ : ℝ) ≤ 3 * d := le_of_mul_le_mul_right a (by linarith)
    have c : p ^ 2 * (2 * μ) ≤ p * (3 * d) := by
      have : p ^ 2 ≤ p := by nlinarith
      exact mul_le_mul this b (by positivity) p0.le
    rw [hM, hA]; linarith
  have Ap : 0 < A := by linarith
  have A2 : 2 * (1 + ε) * M * n ≤ 3 * A ^ 2 := by
    have := mul_le_mul_of_nonneg_left h (sq_nonneg p)
    rw [hM, hA]; linarith
  have ee : ε ^ 2 ≤ ε := by nlinarith
  have eM : 400 ≤ ε * M := by
    have := mul_le_mul_of_nonneg_right ee Mp.le; linarith
  have eA : 266 ≤ ε * A := by
    have := mul_le_mul_of_nonneg_left AM ε0.le; linarith
  have key := many_cycles (d := d) (μ := μ) (d' := ⌊(1 - ε / 8) * A⌋₊) (μ' := ⌊(1 + ε / 4) * M⌋₊)
    hv hd hμ ?_ p0 p1 (x := 1 - ε / 8) (z := 1 + ε / 4) (by linarith) (by linarith) (by linarith) ?_
  · have e : p ^ n * √q ^ n = 1 := by rw [← mul_pow, hp, inv_mul_cancel₀ (by linarith), one_pow]
    have := mul_le_mul_of_nonneg_right key (by positivity : 0 ≤ √q ^ n)
    rw [mul_assoc, e] at this
    linarith
  · have f1 : (⌊(1 + ε / 4) * M⌋₊ : ℝ) ≤ (1 + ε / 4) * M := Nat.floor_le (by positivity)
    have f2 : (1 - ε / 8) * A - 1 ≤ ⌊(1 - ε / 8) * A⌋₊ := (Nat.sub_one_lt_floor _).le
    have g1 : 0 ≤ (1 - 13 / 100 * ε) * A := mul_nonneg (by linarith) Ap.le
    have g2 : (1 - 13 / 100 * ε) * A ≤ ⌊(1 - ε / 8) * A⌋₊ := by linarith
    have g3 := pow_le_pow_left₀ g1 g2 2
    have g4 : 2 * (1 + ε) * M * n * (1 - 26 / 100 * ε) ≤ 3 * ((1 - 13 / 100 * ε) * A) ^ 2 := by
      have a := mul_le_mul_of_nonneg_right A2 (by linarith : 0 ≤ 1 - 26 / 100 * ε)
      have : 0 ≤ ε ^ 2 * A ^ 2 := by positivity
      linarith
    have g5 : (2 * ((1 + ε / 4) * M) + 3) ≤ 2 * (1 + ε) * M * (1 - 26 / 100 * ε) := by
      have := mul_le_mul_of_nonneg_right ee Mp.le
      linarith
    have g6 := mul_le_mul_of_nonneg_right g5 (by linarith : (0 : ℝ) ≤ n)
    have g7 : (2 * (⌊(1 + ε / 4) * M⌋₊ : ℝ) + 3) * (n - 1) ≤ (2 * ((1 + ε / 4) * M) + 3) * n :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have : ((2 * ⌊(1 + ε / 4) * M⌋₊ + 3 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) ≤
        3 * (⌊(1 - ε / 8) * A⌋₊ : ℝ) ^ 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    exact_mod_cast this
  · have n0 : (0 : ℝ) < n := by linarith
    have nl : Real.exp l = n := Real.exp_log n0
    have b1 : (1 + (1 - ε / 8 - 1) * p) ^ d / (1 - ε / 8) ^ ⌊(1 - ε / 8) * A⌋₊ ≤
        Real.exp (-(2 * l)) := by
      have y0 : 0 < 1 - ε / 8 := by linarith
      rw [div_le_iff₀ (by positivity)]
      have u1 : (1 + (1 - ε / 8 - 1) * p) ^ d ≤ Real.exp (-(ε / 8) * A) := by
        have a := Real.add_one_le_exp (-(ε / 8) * p)
        have a' : 1 + (1 - ε / 8 - 1) * p ≤ Real.exp (-(ε / 8) * p) := by linarith
        have a0 : 0 ≤ 1 + (1 - ε / 8 - 1) * p := by
          have := mul_le_mul ε1 p1 p0.le (by norm_num); linarith
        have := pow_le_pow_left₀ a0 a' d
        rwa [← Real.exp_natCast_mul, show (d : ℝ) * (-(ε / 8) * p) = -(ε / 8) * A by rw [hA]; ring] at this
      have u2 : Real.exp ((1 - ε / 8) * A * Real.log (1 - ε / 8)) ≤
          (1 - ε / 8) ^ ⌊(1 - ε / 8) * A⌋₊ := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos y0, Real.exp_le_exp, mul_comm]
        exact mul_le_mul_of_nonpos_left (Nat.floor_le (by positivity))
          (Real.log_nonpos y0.le (by linarith))
      refine u1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left u2 (Real.exp_pos _).le))
      rw [← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right (log_low y0 (by linarith)) Ap.le
      have := mul_le_mul_of_nonneg_left AM (sq_nonneg ε)
      nlinarith
    have b2 : (1 + (1 + ε / 4 - 1) * p ^ 2) ^ μ / (1 + ε / 4) ^ (⌊(1 + ε / 4) * M⌋₊ + 1) ≤
        Real.exp (-(4 * l)) := by
      have y0 : 0 < 1 + ε / 4 := by linarith
      rw [div_le_iff₀ (by positivity)]
      have u1 : (1 + (1 + ε / 4 - 1) * p ^ 2) ^ μ ≤ Real.exp (ε / 4 * M) := by
        have a := Real.add_one_le_exp (ε / 4 * p ^ 2)
        have a' : 1 + (1 + ε / 4 - 1) * p ^ 2 ≤ Real.exp (ε / 4 * p ^ 2) := by linarith
        have a0 : 0 ≤ 1 + (1 + ε / 4 - 1) * p ^ 2 := by
          rw [add_sub_cancel_left]; positivity
        have := pow_le_pow_left₀ a0 a' μ
        rwa [← Real.exp_natCast_mul, show (μ : ℝ) * (ε / 4 * p ^ 2) = ε / 4 * M by rw [hM]; ring] at this
      have lg := Real.le_log_one_add_of_nonneg (by positivity : 0 ≤ ε / 4)
      have lg' : ε / 4 + 4 / 9 * (ε / 4) ^ 2 ≤ (1 + ε / 4) * Real.log (1 + ε / 4) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left lg y0.le)
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        have : 0 ≤ ε ^ 2 * (1 - ε) := mul_nonneg (by positivity) (by linarith)
        nlinarith
      have u2 : Real.exp ((1 + ε / 4) * M * Real.log (1 + ε / 4)) ≤
          (1 + ε / 4) ^ (⌊(1 + ε / 4) * M⌋₊ + 1) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos y0, Real.exp_le_exp, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by linarith))
        push_cast; exact (Nat.lt_floor_add_one _).le
      refine u1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left u2 (Real.exp_pos _).le))
      rw [← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right lg' Mp.le
      nlinarith
    have c1 : (n : ℝ) * Real.exp (-(2 * l)) = 1 / n := by
      rw [show -(2 * l) = -l + -l by ring, Real.exp_add, Real.exp_neg, nl]; field_simp
    have c2 : (n.choose 2 : ℝ) * Real.exp (-(4 * l)) ≤ 1 / (2 * n ^ 2) := by
      rw [show -(4 * l) = (-l + -l) + (-l + -l) by ring, Real.exp_add, Real.exp_add, Real.exp_neg, nl,
        Nat.cast_choose_two]
      have : (n : ℝ) * (n - 1) / 2 ≤ n ^ 2 / 2 := by nlinarith
      refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
      field_simp
    have c3 : 1 / (n : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) n3
    have c4 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have d1 := mul_le_mul_of_nonneg_left b1 n0.le
    have d2 := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ n.choose 2)
    linarith

/-- **After deleting edges.** Every subgraph `H` of `G` that keeps degree at least `d` at every vertex
has that many Hamilton cycles. Only `G` needs few common neighbours. -/
theorem many_cycles_sub {H : SimpleGraph V} [DecidableRel H.Adj] (HG : H ≤ G)
    (hv : 3 ≤ Fintype.card V) (hd : ∀ x, d ≤ H.degree x)
    (hμ : ∀ x z, x ≠ z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ)
    {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1) (h : 2 * (1 + ε) * μ * Fintype.card V ≤ 3 * (d : ℝ) ^ 2)
    (hl : 400 * Real.log (Fintype.card V) ≤ ε ^ 2 * μ) :
    √(ε ^ 2 * μ / (400 * Real.log (Fintype.card V))) ^ Fintype.card V / 2 ≤ #(cycles H) :=
  many_cycles_explicit hv hd (fun x z ne => (card_le_card fun y hy => by
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset] at hy ⊢
    exact ⟨HG hy.1, HG hy.2⟩).trans (hμ x z ne)) ε0 ε1 h hl

end HamSRG

#print axioms HamSRG.many_cycles
#print axioms HamSRG.many_cycles_sub
