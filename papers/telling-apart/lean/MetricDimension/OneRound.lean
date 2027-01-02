import MetricDimension.Moore

/-! One round of probes: how many probes are needed so that every answer leaves at most `r` places.
For `r = 1` this is the metric dimension. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every answer to the probes `S` leaves at most `r` unprobed places of `T`. -/
def Leaves (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (r : ℕ) : Prop :=
  ∀ c : Finset V, ((T \ S).filter fun v => code G S v = c).card ≤ r

/-- **One count for both questions.** Diameter at most two, all degrees at most `k`. If every answer to
`s` probes leaves at most `r` places of `T`, then `s² + 2k(|T| - r) ≤ (k² + 3k + 1 + r(k-1)) s`. -/
theorem round_bound {k r : ℕ} (hk1 : 1 ≤ k) (hk : ∀ v, G.degree v ≤ k) (h : DiamTwo G)
    (S T : Finset V) (hr : Leaves G S T r) :
    (S.card : ℤ) ^ 2 + 2 * k * (T.card - r) ≤ (k ^ 2 + 3 * k + 1 + r * (k - 1)) * S.card := by
  have a1 := sum_cnt_le hk S
  have a2 := sum_pairs_ge h S
  have a3 : (((T \ S).filter fun v => cnt G S v = 0).card : ℤ) ≤ r := by
    have := hr ∅
    exact_mod_cast (by simpa [cnt, Finset.card_eq_zero] using this)
  have a4 : (((T \ S).filter fun v => cnt G S v = 1).card : ℤ) ≤ r * S.card := by
    have : ((T \ S).filter fun v => cnt G S v = 1)
        ⊆ S.biUnion fun s => (T \ S).filter fun v => code G S v = {s} := fun v hv => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hv
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h2
      have : x ∈ code G S v := by rw [hx]; simp
      exact mem_biUnion.mpr ⟨x, (mem_filter.mp this).1, mem_filter.mpr ⟨h1, hx⟩⟩
    have := (Finset.card_le_card this).trans
      (Finset.card_biUnion_le_card_mul _ _ r fun s _ => hr {s})
    rw [mul_comm]; exact_mod_cast this
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
  have hc : ∀ v, (cnt G S v : ℤ) ≤ k := fun v => by
    exact_mod_cast (cnt_le_degree S v).trans (hk v)
  have h0 : ∀ v, (0 : ℤ) ≤ cnt G S v := fun v => by positivity
  have inside : ∑ v ∈ S, (cnt G S v : ℤ) * (cnt G S v - 1) ≤ (k - 1) * ∑ v ∈ S, (cnt G S v : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => by nlinarith [hc v, h0 v]
  have outside : ∑ v ∈ univ \ S, (cnt G S v : ℤ) * (cnt G S v - 1)
      ≤ (k + 1) * ∑ v ∈ univ \ S, (cnt G S v : ℤ) - 2 * k * (T \ S).card
        + 2 * k * ((T \ S).filter fun v => cnt G S v = 0).card
        + (k - 1) * ((T \ S).filter fun v => cnt G S v = 1).card := by
    have sub : T \ S ⊆ univ \ S := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
    have rest : ∑ v ∈ (univ \ S) \ (T \ S), (cnt G S v : ℤ) * (cnt G S v - 1)
        ≤ (k + 1) * ∑ v ∈ (univ \ S) \ (T \ S), (cnt G S v : ℤ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => by nlinarith [hc v, h0 v]
    have main : ∑ v ∈ T \ S, (cnt G S v : ℤ) * (cnt G S v - 1)
        ≤ (k + 1) * ∑ v ∈ T \ S, (cnt G S v : ℤ) - 2 * k * (T \ S).card
          + 2 * k * ((T \ S).filter fun v => cnt G S v = 0).card
          + (k - 1) * ((T \ S).filter fun v => cnt G S v = 1).card := by
      have e : ∀ m : ℕ, (((T \ S).filter fun v => cnt G S v = m).card : ℤ)
          = ∑ v ∈ T \ S, if cnt G S v = m then 1 else 0 := fun m => by simp
      have e' : ((T \ S).card : ℤ) = ∑ v ∈ T \ S, 1 := by simp
      rw [e 0, e 1, e', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have h1 := hc v
      rcases Nat.lt_or_ge (cnt G S v) 2 with h2 | h2
      · interval_cases hh : cnt G S v <;> simp <;> linarith
      · have h3 : (2 : ℤ) ≤ cnt G S v := by exact_mod_cast h2
        have h4 : cnt G S v ≠ 0 := by omega
        have h5 : cnt G S v ≠ 1 := by omega
        simp only [h4, h5, ite_false]
        nlinarith
    rw [← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub (f := fun v => (cnt G S v : ℤ))]
    linarith
  have split : ∀ f : V → ℤ, ∑ v, f v = ∑ v ∈ univ \ S, f v + ∑ v ∈ S, f v := fun f =>
    (Finset.sum_sdiff (Finset.subset_univ S)).symm
  rw [split] at a1 a2
  have hcard : (T.card : ℤ) - S.card ≤ (T \ S).card := by
    have := Finset.le_card_sdiff S T
    omega
  have e0 : (0 : ℤ) ≤ ∑ v ∈ S, (cnt G S v : ℤ) := Finset.sum_nonneg fun v _ => h0 v
  nlinarith [mul_le_mul_of_nonneg_left a3 (by linarith : (0 : ℤ) ≤ 2 * k),
    mul_le_mul_of_nonneg_left a4 (by linarith : (0 : ℤ) ≤ k - 1),
    mul_le_mul_of_nonneg_left a1 (by linarith : (0 : ℤ) ≤ k + 1),
    mul_le_mul_of_nonneg_left hcard (by linarith : (0 : ℤ) ≤ 2 * k)]

/-- In a Moore graph, `s` probes after which every answer leaves at most `r` unprobed places. -/
theorem IsMoore.round_lower {k r : ℕ} (hk : 1 ≤ k) (h : IsMoore G k) (S : Finset V)
    (hr : Leaves G S univ r) :
    (S.card : ℤ) ^ 2 + 2 * k * (k ^ 2 + 1 - r) ≤ (k ^ 2 + 3 * k + 1 + r * (k - 1)) * S.card := by
  have := round_bound hk (fun v => (h.regular v).le) h.diamTwo S univ hr
  rw [Finset.card_univ, h.card] at this
  exact_mod_cast this

/-- If every answer leaves at most `k - 1` places, there are at least `k` probes. -/
theorem IsMoore.round_end {k r : ℕ} (hk : 2 ≤ k) (h : IsMoore G k) (S : Finset V) (rk : r + 1 ≤ k)
    (hr : Leaves G S univ r) : k ≤ S.card := by
  have b := h.round_lower (by omega) S hr
  by_contra hcon
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hcon)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le rk
  have e : (r : ℤ) = S.card + t - u := by
    have : ((S.card + t + 1 : ℕ) : ℤ) = ((r + 1 + u : ℕ) : ℤ) := by rw [hu]
    push_cast at this; linarith
  rw [e] at b
  generalize S.card = s at *
  push_cast at b
  have s0 : (0 : ℤ) ≤ s := by positivity
  have t0 : (0 : ℤ) ≤ t := by positivity
  have u0 : (0 : ℤ) ≤ u := by positivity
  nlinarith [mul_nonneg s0 t0, mul_nonneg s0 u0, mul_nonneg t0 u0, mul_nonneg (mul_nonneg s0 t0) u0,
    mul_nonneg (mul_nonneg s0 s0) u0, mul_nonneg (mul_nonneg s0 s0) t0, mul_nonneg (mul_nonneg s0 t0) t0,
    mul_nonneg (mul_nonneg t0 t0) t0, mul_nonneg s0 s0, mul_nonneg t0 t0]

/-- If every answer leaves at most `k` places, there are at least `k - 1` probes. -/
theorem IsMoore.round_hub {k r : ℕ} (hk : 2 ≤ k) (h : IsMoore G k) (S : Finset V) (rk : r ≤ k)
    (hr : Leaves G S univ r) : k ≤ S.card + 1 := by
  have b := h.round_lower (by omega) S fun c => (hr c).trans rk
  by_contra hcon
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hcon)
  generalize S.card = s at *
  push_cast at b
  have s0 : (0 : ℤ) ≤ s := by positivity
  have t0 : (0 : ℤ) ≤ t := by positivity
  nlinarith [mul_nonneg s0 t0, mul_nonneg (mul_nonneg s0 s0) t0, mul_nonneg (mul_nonneg s0 t0) t0,
    mul_nonneg (mul_nonneg t0 t0) t0, mul_nonneg s0 s0, mul_nonneg t0 t0]

/-- For `1 ≤ r ≤ k - 2` there are `2k - 2 - r` probes for which every answer leaves at most `r`
places: the neighbours of `a` except `b`, and all but `r` of the neighbours of `b` except `a`. -/
theorem IsMoore.round_upper {k r : ℕ} (h : IsMoore G k) (r1 : 1 ≤ r) (rk : r + 2 ≤ k) :
    ∃ S : Finset V, S.card = 2 * k - 2 - r ∧ Leaves G S univ r := by
  obtain ⟨a, b, -, hab, -, -⟩ := h.edge (by omega)
  have deg : ∀ v, (G.neighborFinset v).card = k := fun v => by
    rw [G.card_neighborFinset_eq_degree]; exact h.regular v
  have hd := h.diamTwo
  let A := (G.neighborFinset a).erase b
  let B := (G.neighborFinset b).erase a
  have hA : ∀ v, v ∈ A ↔ v ≠ b ∧ G.Adj a v := fun v => by simp [A]
  have hB : ∀ v, v ∈ B ↔ v ≠ a ∧ G.Adj b v := fun v => by simp [B]
  have cA : A.card = k - 1 := by rw [Finset.card_erase_of_mem (by simpa using hab), deg]
  have cB : B.card = k - 1 := by rw [Finset.card_erase_of_mem (by simpa using hab.symm), deg]
  obtain ⟨C, hC, cC⟩ := Finset.exists_subset_card_eq (s := B) (n := k - 1 - r) (by omega)
  have hdis : Disjoint A C := Finset.disjoint_left.mpr fun v h1 h2 =>
    h.tri hab ((hA v).mp h1).2 ((hB v).mp (hC h2)).2
  refine ⟨A ∪ C, by rw [Finset.card_union_of_disjoint hdis, cA, cC]; omega, fun c => ?_⟩
  by_contra hbig
  push Not at hbig
  let K := (univ \ (A ∪ C)).filter fun v => code G (A ∪ C) v = c
  change r < K.card at hbig
  have hK : ∀ v, v ∈ K ↔ (v ∉ A ∧ v ∉ C) ∧ code G (A ∪ C) v = c := fun v => by simp [K]
  have mc : ∀ v s, s ∈ code G (A ∪ C) v ↔ (s ∈ A ∨ s ∈ C) ∧ G.Adj v s := fun v s => by simp [code]
  -- no member of `K` sees two probes
  have two : ∀ v ∈ K, ∀ s t, (s ∈ A ∨ s ∈ C) → (t ∈ A ∨ t ∈ C) → G.Adj v s → G.Adj v t → s = t := by
    intro v hv s t hs ht vs vt
    obtain ⟨w, hw, wv⟩ := Finset.exists_mem_ne (by omega : 1 < K.card) v
    have e := ((hK v).mp hv).2.trans ((hK w).mp hw).2.symm
    have ws := ((mc w s).mp (e ▸ (mc v s).mpr ⟨hs, vs⟩)).2
    have wt := ((mc w t).mp (e ▸ (mc v t).mpr ⟨ht, vt⟩)).2
    exact h.uniq wv ws vs wt vt
  have na : ∀ v ∈ K, v ≠ a := fun v hv e => by
    obtain ⟨s, hs, t, ht, st⟩ := Finset.one_lt_card.mp (by rw [cA]; omega : 1 < A.card)
    exact st (two v hv s t (.inl hs) (.inl ht) (e ▸ ((hA s).mp hs).2) (e ▸ ((hA t).mp ht).2))
  have row : ∀ v ∈ K, ¬ G.Adj v b → v ≠ b → ∃ i ∈ A, G.Adj v i := fun v hv vb nb => by
    have nva : ¬ G.Adj v a := fun e => ((hK v).mp hv).1.1 ((hA v).mpr ⟨nb, e.symm⟩)
    obtain ⟨i, i1, i2⟩ := hd v a (na v hv) nva
    exact ⟨i, (hA i).mpr ⟨fun e => vb (e ▸ i1), i2⟩, i1⟩
  have sh : ∀ v ∈ K, ∀ w ∈ K, ∀ s, (s ∈ A ∨ s ∈ C) → G.Adj v s → G.Adj w s := fun v hv w hw s hs vs =>
    ((mc w s).mp ((((hK v).mp hv).2.trans ((hK w).mp hw).2.symm) ▸ (mc v s).mpr ⟨hs, vs⟩)).2
  have nb : ∀ v ∈ K, v ≠ b := by
    rintro v hv rfl
    obtain ⟨j, hj⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw, wv⟩ := Finset.exists_mem_ne (by omega : 1 < K.card) v
    have bj := ((hB j).mp (hC hj)).2
    have wj := sh v hv w hw j (.inr hj) bj
    obtain ⟨i, hi, wi⟩ := row w hw (fun e => h.tri e.symm bj wj) wv
    exact h.tri hab ((hA i).mp hi).2 (sh w hw v hv i (.inl hi) wi)
  have col : ∀ v ∈ K, ∃ j ∈ B \ C, (v = j ∧ G.Adj v b) ∨ (¬ G.Adj v b ∧ G.Adj v j) := fun v hv => by
    by_cases vb : G.Adj v b
    · exact ⟨v, mem_sdiff.mpr ⟨(hB v).mpr ⟨na v hv, vb.symm⟩, ((hK v).mp hv).1.2⟩, .inl ⟨rfl, vb⟩⟩
    · obtain ⟨i, hi, vi⟩ := row v hv vb (nb v hv)
      obtain ⟨j, j1, j2⟩ := hd v b (nb v hv) vb
      have ja : j ≠ a := fun e => ((hK v).mp hv).1.1 ((hA v).mpr ⟨nb v hv, (e ▸ j1).symm⟩)
      refine ⟨j, mem_sdiff.mpr ⟨(hB j).mpr ⟨ja, j2⟩, fun hj => ?_⟩, .inr ⟨vb, j1⟩⟩
      have := two v hv i j (.inl hi) (.inr hj) vi j1
      exact h.tri hab ((hA i).mp hi).2 (this ▸ j2)
  choose! g g1 g2 using col
  have : K.card ≤ (B \ C).card := by
    refine Finset.card_le_card_of_injOn g g1 fun v hv w hw e => ?_
    have mix : ∀ x ∈ K, ∀ y ∈ K, G.Adj x b → ¬ G.Adj y b → False := fun x hx y hy xb yb => by
      obtain ⟨i, hi, yi⟩ := row y hy yb (nb y hy)
      have := h.uniq (na x hx) (sh y hy x hx i (.inl hi) yi) ((hA i).mp hi).2 xb hab
      exact ((hA i).mp hi).1 this
    rcases g2 v hv with ⟨v1, v2⟩ | ⟨v1, v2⟩ <;> rcases g2 w hw with ⟨w1, w2⟩ | ⟨w1, w2⟩
    · rw [v1, w1, e]
    · exact (mix v hv w hw v2 w1).elim
    · exact (mix w hw v hv w2 v1).elim
    · by_contra vw
      obtain ⟨i, hi, vi⟩ := row v hv v1 (nb v hv)
      have := h.uniq vw vi (sh v hv w hw i (.inl hi) vi) v2 (e ▸ w2)
      have bj := ((hB _).mp (mem_sdiff.mp (g1 v hv)).1).2
      exact h.tri hab ((hA i).mp hi).2 (this ▸ bj)
  rw [Finset.card_sdiff_of_subset hC, cB, cC] at this
  omega

end MetricDimension
