import Mathlib

/-!
Caps on the number of edges of a graph without 4-cycles that has a large independent set
or few colours. `∑ v, G.degree v` is twice the number of edges.
"No 4-cycle" is the hypothesis that two distinct vertices have at most one common neighbour.
-/

open Finset

namespace GirthCap

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbours of `z` in `T`. -/
def dT (T : Finset V) (z : V) : ℕ := #(T.filter (G.Adj z))

/-- Counting pairs in `T` by their common neighbour. -/
theorem pairs (hC : ∀ u v, u ≠ v → #(univ.filter fun z => G.Adj z u ∧ G.Adj z v) ≤ 1)
    (T : Finset V) : ∑ z, (dT G T z : ℝ) ^ 2 ≤ (#T : ℝ) ^ 2 + ∑ z, (dT G T z : ℝ) := by
  have h1 : ∑ z, #((T.filter (G.Adj z)).offDiag) ≤ #T.offDiag := by
    have h : ∑ z, #((T.filter (G.Adj z)).offDiag)
        = ∑ p ∈ T.offDiag, #(univ.filter fun z => G.Adj z p.1 ∧ G.Adj z p.2) := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V))
        (t := T.offDiag) (fun z (p : V × V) => G.Adj z p.1 ∧ G.Adj z p.2)
      refine Eq.trans (sum_congr rfl fun z _ => ?_) this
      congr 1
      ext p
      simp only [mem_offDiag, mem_filter, bipartiteAbove]
      tauto
    rw [h]
    calc _ ≤ ∑ p ∈ T.offDiag, 1 := sum_le_sum fun p hp => hC _ _ (mem_offDiag.1 hp).2.2
      _ = _ := by simp
  have h2 : ∀ A : Finset V, (#A.offDiag : ℝ) = (#A : ℝ) ^ 2 - #A := by
    intro A
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  have h3 : ∑ z, ((dT G T z : ℝ) ^ 2 - dT G T z) ≤ (#T : ℝ) ^ 2 - #T := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    rw [Nat.cast_sum, h2] at this
    simpa only [h2, dT] using this
  rw [sum_sub_distrib] at h3
  have : (0 : ℝ) ≤ #T := Nat.cast_nonneg _
  linarith

omit [Fintype V] [DecidableEq V] in
/-- Edges between `S` and `T` counted from either side. -/
theorem swap (S T : Finset V) : ∑ z ∈ S, dT G T z = ∑ z ∈ T, dT G S z := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T) G.Adj
  simpa [bipartiteAbove, bipartiteBelow, dT, G.adj_comm] using this

theorem degree_eq (z : V) (S : Finset V) : G.degree z = dT G S z + dT G Sᶜ z := by
  rw [← G.card_neighborFinset_eq_degree, dT, dT, ← card_union_of_disjoint]
  · congr 1; ext w; by_cases h : w ∈ S <;> simp [h]
  · exact disjoint_filter_filter (disjoint_compl_right)

/-- **Independent-set cap.** If `S` is independent, then
`(2e)² ≤ (n + 3s)((n - s)² + 2e)`. -/
theorem cap_indep (hC : ∀ u v, u ≠ v → #(univ.filter fun z => G.Adj z u ∧ G.Adj z v) ≤ 1)
    (S : Finset V) (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    (∑ v, (G.degree v : ℝ)) ^ 2 ≤
      (Fintype.card V + 3 * #S) * ((Fintype.card V - #S : ℝ) ^ 2 + ∑ v, (G.degree v : ℝ)) := by
  have hT : (#Sᶜ : ℝ) = Fintype.card V - #S := by
    rw [card_compl, Nat.cast_sub (card_le_univ S)]
  have h0 : ∀ z ∈ S, dT G S z = 0 := fun z hz => by
    simp only [dT, card_eq_zero, filter_eq_empty_iff]; exact fun v hv => hS z hz v hv
  let w : V → ℝ := fun z => if z ∈ S then 2 else 1
  have hdeg : ∑ v, (G.degree v : ℝ) = ∑ z, w z * dT G Sᶜ z := by
    have e1 : ∑ v, (G.degree v : ℝ) = ∑ z, (dT G S z : ℝ) + ∑ z, (dT G Sᶜ z : ℝ) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun z _ => by rw [degree_eq G z S]; push_cast; rfl
    have e2 : ∑ z, (dT G S z : ℝ) = ∑ z ∈ S, (dT G Sᶜ z : ℝ) := by
      rw [← sum_add_sum_compl S, sum_eq_zero (fun z hz => by rw [h0 z hz]; simp), zero_add]
      exact_mod_cast (swap G S Sᶜ).symm
    rw [e1, e2, ← sum_add_sum_compl S, ← sum_add_sum_compl S (fun z => w z * _), ← add_assoc,
      ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun z hz => by simp only [w, hz, ite_true]; ring
    · exact sum_congr rfl fun z hz => by simp only [w, mem_compl.1 hz, ite_false]; ring
  have hw : ∑ z, w z ^ 2 = Fintype.card V + 3 * #S := by
    rw [← sum_add_sum_compl S, sum_congr rfl (g := fun _ => (4 : ℝ))
      (fun z hz => by simp only [w, hz, ite_true]; norm_num),
      sum_congr (s₁ := Sᶜ) rfl (g := fun _ => (1 : ℝ))
      (fun z hz => by simp only [w, mem_compl.1 hz, ite_false]; norm_num)]
    simp only [sum_const, nsmul_eq_mul, hT]; ring
  have hle : ∑ z, (dT G Sᶜ z : ℝ) ≤ ∑ v, (G.degree v : ℝ) :=
    sum_le_sum fun z _ => by rw [degree_eq G z S]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (dT G S z)]
  calc (∑ v, (G.degree v : ℝ)) ^ 2 = (∑ z, w z * dT G Sᶜ z) ^ 2 := by rw [hdeg]
    _ ≤ (∑ z, w z ^ 2) * ∑ z, (dT G Sᶜ z : ℝ) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      rw [hw]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← hT]; linarith [pairs G hC Sᶜ]

/-- With an independent set on at least 3/7 of the vertices, `(2e)² ≤ (256/343)n³ + 4n·2e`.
So `2e ≤ (16/(7√7) + o(1)) n^{3/2}`. -/
theorem cap_three_sevenths
    (hC : ∀ u v, u ≠ v → #(univ.filter fun z => G.Adj z u ∧ G.Adj z v) ≤ 1)
    (S : Finset V) (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) (h37 : 3 * Fintype.card V ≤ 7 * #S) :
    (∑ v, (G.degree v : ℝ)) ^ 2 ≤
      256 / 343 * (Fintype.card V : ℝ) ^ 3 + 4 * Fintype.card V * ∑ v, (G.degree v : ℝ) := by
  have h := cap_indep G hC S hS
  have hs : (#S : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  have h3 : 3 * (Fintype.card V : ℝ) ≤ 7 * #S := by exact_mod_cast h37
  have hD : (0 : ℝ) ≤ ∑ v, (G.degree v : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  set n : ℝ := (Fintype.card V : ℝ)
  set s : ℝ := (#S : ℝ)
  set D : ℝ := ∑ v, (G.degree v : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have k1 : (n + 3 * s) * (n - s) ^ 2 ≤ 256 / 343 * n ^ 3 := by
    have hu : 0 ≤ s - 3 / 7 * n := by linarith
    have hv : 0 ≤ n - s := by linarith
    nlinarith [mul_nonneg hu (mul_nonneg hn hn), mul_nonneg (mul_nonneg hu hu) hv,
      mul_nonneg (mul_nonneg hu hn) hv, mul_nonneg (mul_nonneg hu hu) hn]
  have k2 : (n + 3 * s) * D ≤ 4 * n * D := mul_le_mul_of_nonneg_right (by linarith) hD
  calc D ^ 2 ≤ (n + 3 * s) * ((n - s) ^ 2 + D) := h
    _ = (n + 3 * s) * (n - s) ^ 2 + (n + 3 * s) * D := by ring
    _ ≤ _ := add_le_add k1 k2

/-- **Colour cap** (known: Tait and Timmons). A graph without 4-cycles and with `r` colours has
`2e ≤ √n · √(n² - n²/r) + (r-1) n`. -/
theorem cap_colour (hC : ∀ u v, u ≠ v → #(univ.filter fun z => G.Adj z u ∧ G.Adj z v) ≤ 1)
    {r : ℕ} (hr : 0 < r) (c : V → Fin r) (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    ∑ v, (G.degree v : ℝ) ≤
      √(Fintype.card V) * √((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 2 / r)
        + (r - 1) * Fintype.card V := by
  let A : Fin r → Finset V := fun i => univ.filter (c · = i)
  have hsum : ∀ f : V → ℝ, ∑ i, ∑ v ∈ A i, f v = ∑ v, f v := fun f => sum_fiberwise _ _ _
  have hA : ∑ i, (#(A i) : ℝ) = Fintype.card V := by
    have := hsum fun _ => 1; simpa using this
  have hi : ∀ i, ∑ v ∈ A i, (G.degree v : ℝ) ≤
      #(A i) * √(Fintype.card V - #(A i)) + (Fintype.card V - #(A i)) := by
    intro i
    have hz : ∀ z ∈ A i, dT G (A i) z = 0 := fun z hz => by
      simp only [dT, card_eq_zero, filter_eq_empty_iff]
      intro v hv hadj
      exact hc _ _ hadj (by simp only [A, mem_filter] at hz hv; rw [hz.2, hv.2])
    have e : ∑ v ∈ A i, (G.degree v : ℝ) = ∑ z ∈ (A i)ᶜ, (dT G (A i) z : ℝ) := by
      have h1 : ∑ v ∈ A i, G.degree v = ∑ v ∈ A i, dT G (A i)ᶜ v :=
        sum_congr rfl fun v hv => by rw [degree_eq G v (A i), hz v hv, zero_add]
      rw [swap] at h1; exact_mod_cast h1
    have hT : (#(A i)ᶜ : ℝ) = Fintype.card V - #(A i) := by
      rw [card_compl, Nat.cast_sub (card_le_univ _)]
    have p := pairs G hC (A i)
    have f0 : ∑ z ∈ A i, (dT G (A i) z : ℝ) = 0 := sum_eq_zero fun z h => by rw [hz z h]; simp
    have f1 : ∑ z, (dT G (A i) z : ℝ) = ∑ z ∈ (A i)ᶜ, (dT G (A i) z : ℝ) := by
      rw [← sum_add_sum_compl (A i), f0, zero_add]
    have f2 : ∑ z ∈ (A i)ᶜ, (dT G (A i) z : ℝ) ^ 2 ≤ ∑ z, (dT G (A i) z : ℝ) ^ 2 :=
      sum_le_univ_sum_of_nonneg fun _ => by positivity
    have cs := sq_sum_le_card_mul_sum_sq (s := (A i)ᶜ) (f := fun z => (dT G (A i) z : ℝ))
    rw [hT] at cs
    rw [e]
    rw [f1] at p
    set x := ∑ z ∈ (A i)ᶜ, (dT G (A i) z : ℝ)
    set t : ℝ := Fintype.card V - #(A i)
    have ht : 0 ≤ t := by rw [← hT]; positivity
    have hq : x ^ 2 ≤ t * (#(A i) ^ 2 + x) := cs.trans (mul_le_mul_of_nonneg_left (f2.trans p) ht)
    by_contra hcon
    push Not at hcon
    have hs := Real.sq_sqrt ht
    have hs0 := Real.sqrt_nonneg t
    have ha : (0 : ℝ) ≤ #(A i) := Nat.cast_nonneg _
    nlinarith [mul_nonneg ha hs0, mul_nonneg ht (mul_nonneg ha hs0)]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have cs1 : ∑ i, (#(A i) : ℝ) * √(Fintype.card V - #(A i)) ≤
      √(Fintype.card V) * √((Fintype.card V : ℝ) ^ 2 - (Fintype.card V : ℝ) ^ 2 / r) := by
    have nn : ∀ i, (0 : ℝ) ≤ Fintype.card V - #(A i) := fun i =>
      sub_nonneg.2 (by exact_mod_cast card_le_univ _)
    have q : (∑ i, (#(A i) : ℝ)) ^ 2 ≤ r * ∑ i, (#(A i) : ℝ) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin r))) (f := fun i => (#(A i) : ℝ))
    rw [hA] at q
    rw [← Real.sqrt_mul hn]
    refine Real.le_sqrt_of_sq_le ?_
    calc (∑ i, (#(A i) : ℝ) * √(Fintype.card V - #(A i))) ^ 2
        = (∑ i, √(#(A i)) * (√(#(A i)) * √(Fintype.card V - #(A i)))) ^ 2 := by
          congr 1; exact sum_congr rfl fun i _ => by
            rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ ≤ (∑ i, √(#(A i)) ^ 2) * ∑ i, (√(#(A i)) * √(Fintype.card V - #(A i))) ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ = Fintype.card V * ∑ i, ((#(A i) : ℝ) * Fintype.card V - (#(A i) : ℝ) ^ 2) := by
          congr 1
          · rw [← hA]; exact sum_congr rfl fun i _ => Real.sq_sqrt (Nat.cast_nonneg _)
          · exact sum_congr rfl fun i _ => by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (nn i)]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hn
          rw [sum_sub_distrib, ← sum_mul, hA]
          have : (Fintype.card V : ℝ) ^ 2 / r ≤ ∑ i, (#(A i) : ℝ) ^ 2 := by
            rw [div_le_iff₀ hr']; linarith
          nlinarith
  calc ∑ v, (G.degree v : ℝ) = ∑ i, ∑ v ∈ A i, (G.degree v : ℝ) := (hsum _).symm
    _ ≤ ∑ i, (#(A i) * √(Fintype.card V - #(A i)) + (Fintype.card V - #(A i) : ℝ)) :=
        sum_le_sum fun i _ => hi i
    _ = ∑ i, (#(A i) : ℝ) * √(Fintype.card V - #(A i)) + (r - 1) * Fintype.card V := by
        rw [sum_add_distrib, sum_sub_distrib, hA]; simp; ring
    _ ≤ _ := by linarith

end GirthCap

