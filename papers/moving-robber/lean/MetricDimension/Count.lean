import Mathlib

/-!
A bound for resolving sets in graphs of diameter at most two.
`cnt G S v` is the number of neighbours of `v` in `S`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The distances to `S` determine every vertex. -/
def Resolves (S : Finset V) : Prop :=
  ∀ u v, (∀ s ∈ S, G.dist u s = G.dist v s) → u = v

/-- Any two different vertices that are not adjacent have a common neighbour. -/
def DiamTwo : Prop := ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w

def code (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)

def cnt (S : Finset V) (v : V) : ℕ := (code G S v).card

variable {G}

lemma dist_eq_two (h : DiamTwo G) {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) : G.dist u v = 2 := by
  obtain ⟨w, h1, h2⟩ := h u v huv hn
  have hle : G.dist u v ≤ 2 := G.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2.symm .nil))
  have h0 : G.dist u v ≠ 0 := by
    intro h0
    have hr : G.Reachable u v := ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2.symm .nil)⟩
    exact huv (hr.dist_eq_zero_iff.mp h0)
  have h3 : G.dist u v ≠ 1 := fun h3 => hn (SimpleGraph.dist_eq_one_iff_adj.mp h3)
  omega

/-- Outside a resolving set, different vertices have different codes. -/
lemma code_inj (h : DiamTwo G) {S : Finset V} (hS : Resolves G S) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) (he : code G S u = code G S v) : u = v := by
  refine hS u v fun s hs => ?_
  have hus : u ≠ s := fun h => hu (h ▸ hs)
  have hvs : v ≠ s := fun h => hv (h ▸ hs)
  have hiff : G.Adj u s ↔ G.Adj v s := by
    have := congrArg (s ∈ ·) he
    simpa [code, hs] using this
  by_cases ha : G.Adj u s
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha, SimpleGraph.dist_eq_one_iff_adj.mpr (hiff.mp ha)]
  · rw [dist_eq_two h hus ha, dist_eq_two h hvs (fun h => ha (hiff.mpr h))]

lemma cnt_eq_sum (S : Finset V) (v : V) :
    (cnt G S v : ℤ) = ∑ s ∈ S, if G.Adj v s then 1 else 0 := by
  simp [cnt, code, Finset.sum_boole]

lemma sum_cnt_le {k : ℕ} (hk : ∀ v, G.degree v ≤ k) (S : Finset V) :
    ∑ v, (cnt G S v : ℤ) ≤ k * S.card := by
  simp_rw [cnt_eq_sum]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ s ∈ S, (k : ℤ) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have h1 := hk s
        have h2 : (∑ v, if G.Adj v s then (1 : ℤ) else 0) = G.degree s := by
          rw [Finset.sum_boole, ← G.card_neighborFinset_eq_degree]
          congr 2; ext v; simp [G.adj_comm]
        rw [h2]; exact_mod_cast h1
    _ = _ := by simp [mul_comm]

/-- Pairs in `S` that are not adjacent have a common neighbour. -/
lemma sum_pairs_ge (h : DiamTwo G) (S : Finset V) :
    (S.card : ℤ) * (S.card - 1) - ∑ v ∈ S, (cnt G S v : ℤ)
      ≤ ∑ v, (cnt G S v : ℤ) * (cnt G S v - 1) := by
  have h1 : ∀ v, (cnt G S v : ℤ) * (cnt G S v - 1)
      = ∑ s ∈ S, ∑ t ∈ S, if s ≠ t ∧ G.Adj v s ∧ G.Adj v t then 1 else 0 := by
    intro v
    have h2 : (cnt G S v : ℤ) * (cnt G S v - 1)
        = ∑ s ∈ S, ∑ t ∈ S, (if G.Adj v s then (1 : ℤ) else 0) * (if G.Adj v t then 1 else 0)
          - ∑ s ∈ S, if G.Adj v s then (1 : ℤ) else 0 := by
      rw [← Finset.sum_mul_sum, ← cnt_eq_sum]; ring
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have h3 : (if G.Adj v s then (1 : ℤ) else 0)
        = ∑ t ∈ S, if s = t then (if G.Adj v s then (1 : ℤ) else 0) else 0 := by
      simp [hs]
    refine (congrArg₂ (· - ·) rfl h3).trans ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases e : s = t
    · subst e; by_cases a : G.Adj v s <;> simp [a]
    · by_cases a : G.Adj v s <;> by_cases b : G.Adj v t <;> simp [a, b, e]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h4 : (S.card : ℤ) * (S.card - 1) - ∑ v ∈ S, (cnt G S v : ℤ)
      = ∑ s ∈ S, ∑ t ∈ S, ((1 : ℤ) - (if s = t then 1 else 0) - if G.Adj s t then 1 else 0) := by
    simp_rw [Finset.sum_sub_distrib, cnt_eq_sum]
    simp
    ring
  rw [h4]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  have hnn : (0 : ℤ) ≤ ∑ v, if s ≠ t ∧ G.Adj v s ∧ G.Adj v t then 1 else 0 :=
    Finset.sum_nonneg fun v _ => by split_ifs <;> simp
  by_cases e : s = t
  · subst e; simp
  by_cases a : G.Adj s t
  · simp [e, a]
  obtain ⟨w, hw1, hw2⟩ := h s t e a
  have : (1 : ℤ) ≤ ∑ v, if s ≠ t ∧ G.Adj v s ∧ G.Adj v t then 1 else 0 := by
    calc (1 : ℤ) = if s ≠ t ∧ G.Adj w s ∧ G.Adj w t then 1 else 0 := by
          simp [e, hw1.symm, hw2.symm]
      _ ≤ _ := Finset.single_le_sum (f := fun v => if s ≠ t ∧ G.Adj v s ∧ G.Adj v t then (1:ℤ) else 0)
          (fun v _ => by split_ifs <;> simp) (Finset.mem_univ w)
  simpa [e, a] using this

lemma cnt_le_degree (S : Finset V) (v : V) : cnt G S v ≤ G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun x hx => by simpa [code] using (Finset.mem_filter.mp hx).2

lemma card_zero_le (S : Finset V) (hi : ∀ u ∉ S, ∀ v ∉ S, code G S u = code G S v → u = v) :
    ((univ \ S).filter fun v => cnt G S v = 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv => ?_
  simp only [mem_filter, mem_sdiff, mem_univ, true_and, cnt, Finset.card_eq_zero] at hu hv
  exact hi u hu.1 v hv.1 (hu.2.trans hv.2.symm)

lemma card_one_le (S : Finset V) (hi : ∀ u ∉ S, ∀ v ∉ S, code G S u = code G S v → u = v) :
    ((univ \ S).filter fun v => cnt G S v = 1).card ≤ S.card := by
  calc _ ≤ (S.image fun s => ({s} : Finset V)).card := by
        refine Finset.card_le_card_of_injOn (code G S) ?_ ?_
        · intro v hv
          simp only [coe_filter, Set.mem_ofPred_eq, mem_sdiff, mem_univ, true_and, cnt,
            Finset.card_eq_one] at hv
          obtain ⟨_, x, hx⟩ := hv
          have : x ∈ code G S v := by rw [hx]; simp
          simp only [coe_image, Set.mem_image, mem_coe]
          exact ⟨x, (Finset.mem_filter.mp this).1, hx.symm⟩
        · intro u hu v hv he
          simp only [coe_filter, Set.mem_ofPred_eq, mem_sdiff, mem_univ, true_and] at hu hv
          exact hi u hu.1 v hv.1 he
    _ ≤ _ := Finset.card_image_le

/-- **Main count.** In a graph of diameter at most two with all degrees at most `k ≥ 1`, a set of
`s` vertices for which the vertices outside have different codes satisfies
`s² + 2k(|V| - 1) + 2e ≤ k(k+4)s`, where `2e` is the sum of the inside degrees. -/
theorem count_bound {k : ℕ} (hk1 : 1 ≤ k) (hk : ∀ v, G.degree v ≤ k) (h : DiamTwo G)
    (S : Finset V) (hi : ∀ u ∉ S, ∀ v ∉ S, code G S u = code G S v → u = v) :
    (S.card : ℤ) ^ 2 + 2 * k * (Fintype.card V - 1) + ∑ v ∈ S, (cnt G S v : ℤ)
      ≤ k * (k + 4) * S.card := by
  have a1 := sum_cnt_le hk S
  have a2 := sum_pairs_ge h S
  have a3 : (((univ \ S).filter fun v => cnt G S v = 0).card : ℤ) ≤ 1 := by
    exact_mod_cast card_zero_le S hi
  have a4 : (((univ \ S).filter fun v => cnt G S v = 1).card : ℤ) ≤ S.card := by
    exact_mod_cast card_one_le S hi
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
  have hc : ∀ v, (cnt G S v : ℤ) ≤ k := fun v => by
    exact_mod_cast (cnt_le_degree S v).trans (hk v)
  have inside : ∑ v ∈ S, (cnt G S v : ℤ) * (cnt G S v - 1) ≤ (k - 1) * ∑ v ∈ S, (cnt G S v : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hc v
    have h0 : (0 : ℤ) ≤ cnt G S v := by positivity
    nlinarith
  have outside : ∑ v ∈ univ \ S, (cnt G S v : ℤ) * (cnt G S v - 1)
      ≤ (k + 1) * ∑ v ∈ univ \ S, (cnt G S v : ℤ) - 2 * k * (univ \ S).card
        + 2 * k * ((univ \ S).filter fun v => cnt G S v = 0).card
        + (k - 1) * ((univ \ S).filter fun v => cnt G S v = 1).card := by
    have e : ∀ m : ℕ, (((univ \ S).filter fun v => cnt G S v = m).card : ℤ)
        = ∑ v ∈ univ \ S, if cnt G S v = m then 1 else 0 := fun m => by simp
    have e' : ((univ \ S).card : ℤ) = ∑ v ∈ univ \ S, 1 := by simp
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
  have split : ∀ f : V → ℤ, ∑ v, f v = ∑ v ∈ univ \ S, f v + ∑ v ∈ S, f v := fun f =>
    (Finset.sum_sdiff (Finset.subset_univ S)).symm
  rw [split] at a1 a2
  have hcard : ((univ \ S).card : ℤ) = Fintype.card V - S.card := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at this
    linarith [(by exact_mod_cast this : ((univ \ S).card : ℤ) + S.card = Fintype.card V)]
  rw [hcard] at outside
  nlinarith [mul_le_mul_of_nonneg_left a3 (by linarith : (0 : ℤ) ≤ 2 * k),
    mul_le_mul_of_nonneg_left a4 (by linarith : (0 : ℤ) ≤ k - 1),
    mul_le_mul_of_nonneg_left a1 (by linarith : (0 : ℤ) ≤ k + 1)]

theorem resolving_bound {k : ℕ} (hk1 : 1 ≤ k) (hk : ∀ v, G.degree v ≤ k) (h : DiamTwo G)
    (S : Finset V) (hS : Resolves G S) :
    (S.card : ℤ) ^ 2 + 2 * k * (Fintype.card V - 1) ≤ k * (k + 4) * S.card := by
  have := count_bound hk1 hk h S fun u hu v hv => code_inj h hS hu hv
  have h0 : (0 : ℤ) ≤ ∑ v ∈ S, (cnt G S v : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
  linarith

end MetricDimension
