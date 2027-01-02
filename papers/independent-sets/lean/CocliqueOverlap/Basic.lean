/-
Two largest independent sets in a strongly regular graph
(working paper 15, Section 5, `../independent-sets.tex`).

Parameters `(v, k, l, u)`; eigenvalues `k`, `r`, `-m`, given by `k - u = r m` and `l - u = r - m`.
An independent set meets the Hoffman bound when its size `c` satisfies `u c = m (k - r)`.
`sum_nbr` and `sum_nbr_card` are also in `IndependentSets.lean`.
-/
import Mathlib

open Finset

namespace CocliqueOverlap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Number of neighbours of `x` in `S`, as an integer. -/
def dg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℤ :=
  #(G.neighborFinset x ∩ S)

theorem dg_nonneg (S : Finset V) (x : V) : 0 ≤ dg G S x := Int.natCast_nonneg _

theorem dg_union {S T : Finset V} (h : Disjoint S T) (x : V) :
    dg G (S ∪ T) x = dg G S x + dg G T x := by
  unfold dg
  rw [inter_union_distrib_left, card_union_of_disjoint
    (h.mono inter_subset_right inter_subset_right)]
  push_cast; rfl

theorem dg_eq_zero {S : Finset V} {x : V} : dg G S x = 0 ↔ ∀ y ∈ S, ¬ G.Adj x y := by
  unfold dg
  rw [Nat.cast_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  simp only [mem_inter, SimpleGraph.mem_neighborFinset, not_and']

theorem dg_indep {S T : Finset V} (hS : G.IsIndepSet S) (hT : T ⊆ S) {x : V} (hx : x ∈ S) :
    dg G T x = 0 :=
  dg_eq_zero.2 fun _ hy ha => hS (mem_coe.2 hx) (mem_coe.2 (hT hy)) ha.ne ha

theorem sum_nbr (C : Finset V) (f : V → ℤ) :
    ∑ x, f x * dg G C x = ∑ z ∈ C, ∑ x ∈ G.neighborFinset z, f x := by
  have h : ∀ x, f x * dg G C x = ∑ z ∈ C, if G.Adj z x then f x else 0 := fun x => by
    unfold dg
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    ext z
    simp [G.adj_comm, and_comm]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter]
  congr 1
  ext x
  simp

theorem sum_nbr_card {v k l u : ℕ} (hG : G.IsSRGWith v k l u) (C : Finset V) (x : V) :
    ∑ y ∈ G.neighborFinset x, dg G C y =
      u * #C + ((l : ℤ) - u) * dg G C x + if x ∈ C then (k : ℤ) - u else 0 := by
  have h1 : ∑ y ∈ G.neighborFinset x, dg G C y =
      ∑ z ∈ C, (#(G.neighborFinset x ∩ G.neighborFinset z) : ℤ) := by
    have := sum_nbr (G := G) C (fun y => if y ∈ G.neighborFinset x then 1 else 0)
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter] at this
    rw [this]
    refine sum_congr rfl fun z _ => ?_
    rw [inter_comm]
    simp
  have h2 : ∀ z, (#(G.neighborFinset x ∩ G.neighborFinset z) : ℤ) =
      u + ((l : ℤ) - u) * (if G.Adj x z then 1 else 0) + if x = z then (k : ℤ) - u else 0 := by
    intro z
    by_cases hxz : x = z
    · subst hxz
      simp [hG.regular.degree_eq]
    · by_cases ha : G.Adj x z
      · have := hG.of_adj x z ha
        rw [← Set.toFinset_card] at this
        simp only [hxz, ha, ite_true, ite_false]
        have h'' : #(G.neighborFinset x ∩ G.neighborFinset z) = l := by
          rw [← this]; congr 1; ext; simp [SimpleGraph.mem_commonNeighbors]
        rw [h'']; ring
      · have := hG.of_not_adj hxz ha
        rw [← Set.toFinset_card] at this
        simp only [hxz, ha, ite_false]
        have h'' : #(G.neighborFinset x ∩ G.neighborFinset z) = u := by
          rw [← this]; congr 1; ext; simp [SimpleGraph.mem_commonNeighbors]
        rw [h'']; ring
  rw [h1, sum_congr rfl fun z _ => h2 z, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole]
  have h3 : C.filter (fun z => G.Adj x z) = G.neighborFinset x ∩ C := by
    ext z; simp [and_comm]
  rw [h3]
  simp [mul_comm, dg]

/-- Double count of edges: the sum of the neighbour numbers in `S`. -/
theorem sum_dg {v k l u : ℕ} (hG : G.IsSRGWith v k l u) (S : Finset V) :
    ∑ x, dg G S x = k * #S := by
  have h := sum_nbr (G := G) S (fun _ => 1)
  simp only [one_mul, sum_const, G.card_neighborFinset_eq_degree, hG.regular.degree_eq,
    nsmul_eq_mul, mul_one] at h
  rw [h]; ring

/-- Sum of the squares of the neighbour numbers of an independent set. -/
theorem sum_dg_sq {v k l u : ℕ} (hG : G.IsSRGWith v k l u) {S : Finset V}
    (hS : G.IsIndepSet S) : ∑ x, dg G S x * dg G S x = #S * (k + (#S - 1) * u) := by
  rw [sum_nbr, sum_congr rfl fun z hz => by
    rw [sum_nbr_card hG, dg_indep hS subset_rfl hz, ite_eq_left hz], sum_const, nsmul_eq_mul]
  ring

section
variable {v k l u : ℕ} (hG : G.IsSRGWith v k l u) (r m : ℤ)
  (h1 : (k : ℤ) - u = r * m) (h2 : (l : ℤ) - u = r - m)
include hG h1 h2

/-- The number of vertices in terms of the eigenvalues. -/
theorem card_eq [Nonempty V] : (u : ℤ) * v = (k - r) * (k + m) := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have h := sum_nbr_card hG univ x
  have h3 : ∀ y, dg G univ y = k := fun y => by simp [dg, hG.regular.degree_eq]
  simp only [h3, sum_const, G.card_neighborFinset_eq_degree, hG.regular.degree_eq, nsmul_eq_mul,
    card_univ, hG.card, mem_univ, ite_true] at h
  rw [h1, h2] at h
  linear_combination -h

/-- Every vertex outside an independent set that meets the Hoffman bound has exactly `m`
neighbours in it. -/
theorem outside (hu : 0 < u) {C : Finset V} (hC : G.IsIndepSet C)
    (hc : (u : ℤ) * #C = m * (k - r)) {x : V} (hx : x ∉ C) : dg G C x = m := by
  have : Nonempty V := ⟨x⟩
  have hv := card_eq hG r m h1 h2
  have hs : ∑ y ∈ Cᶜ, (dg G C y - m) ^ 2 = 0 := by
    have e1 : ∑ y ∈ Cᶜ, dg G C y = k * #C := by
      rw [← sum_dg hG, ← sum_add_sum_compl C, sum_eq_zero fun y hy => dg_indep hC subset_rfl hy,
        zero_add]
    have e2 : ∑ y ∈ Cᶜ, dg G C y * dg G C y = #C * (k + (#C - 1) * u) := by
      rw [← sum_dg_sq hG hC, ← sum_add_sum_compl C (fun y => dg G C y * dg G C y), sum_eq_zero (s := C)
        fun y hy => by rw [dg_indep hC subset_rfl hy, zero_mul], zero_add]
    have e3 : (#(Cᶜ) : ℤ) = v - #C := by
      rw [card_compl, hG.card, Nat.cast_sub (hG.card ▸ card_le_univ C)]
    have e4 : ∑ y ∈ Cᶜ, (dg G C y - m) ^ 2 =
        #C * (k + (#C - 1) * u) - 2 * m * (k * #C) + (v - #C) * m ^ 2 := by
      rw [← e1, ← e2, ← e3, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by ring
    have hu' : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne'
    refine (mul_eq_zero.1 (?_ : (u : ℤ) * _ = 0)).resolve_left hu'
    rw [e4]
    linear_combination (k + (#C - 1) * u - 2 * m * k - m ^ 2 + m * (k - r)) * hc + m ^ 2 * hv
      + m * (k - r) * h1
  have := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).1 hs x (mem_compl.2 hx)
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]

section two
variable {C D : Finset V} (hC : G.IsIndepSet C) (hD : G.IsIndepSet D)
  (hc : (u : ℤ) * #C = m * (k - r)) (hd : (u : ℤ) * #D = m * (k - r))
include hC hD

omit h1 h2 in
/-- The three sums over the vertices outside `C ∪ D`. -/
theorem sums : (#((C ∪ D)ᶜ) : ℤ) = v - #C - #D + #(C ∩ D) ∧
    ∑ y ∈ (C ∪ D)ᶜ, dg G (C ∩ D) y = k * #(C ∩ D) ∧
    ∑ y ∈ (C ∪ D)ᶜ, dg G (C ∩ D) y * dg G (C ∩ D) y =
      #(C ∩ D) * (k + (#(C ∩ D) - 1) * u) := by
  have h0 : ∀ y ∈ C ∪ D, dg G (C ∩ D) y = 0 := fun y hy => by
    rcases mem_union.1 hy with h | h
    · exact dg_indep hC inter_subset_left h
    · exact dg_indep hD inter_subset_right h
  refine ⟨?_, ?_, ?_⟩
  · have := card_union_add_card_inter C D
    rw [card_compl, hG.card, Nat.cast_sub (hG.card ▸ card_le_univ _)]
    have : (#(C ∪ D) : ℤ) + #(C ∩ D) = #C + #D := by exact_mod_cast this
    linarith
  · rw [← sum_dg hG, ← sum_add_sum_compl (C ∪ D), sum_eq_zero h0, zero_add]
  · rw [← sum_dg_sq hG (hC.mono (coe_subset.2 inter_subset_left)),
      ← sum_add_sum_compl (C ∪ D) (fun y => dg G (C ∩ D) y * dg G (C ∩ D) y),
      sum_eq_zero (s := C ∪ D) fun y hy => by rw [h0 y hy, zero_mul], zero_add]

include hc hd

/-- **Two different independent sets that meet the Hoffman bound share at most
`r (k - m) / u` vertices.** -/
theorem overlap_le (hu : 0 < u) (hr : 0 ≤ r) (hne : C ≠ D) : (u : ℤ) * #(C ∩ D) ≤ r * (k - m) := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hcd : #C = #D := by
    have : (#C : ℤ) = #D := mul_left_cancel₀ hu'.ne' (hc.trans hd.symm)
    exact_mod_cast this
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hne (Subsingleton.elim _ _)
  have hv := card_eq hG r m h1 h2
  obtain ⟨e1, e2, e3⟩ := sums hG hC hD
  have hlt : (#(C ∩ D) : ℤ) < #C := by
    have : #(C ∩ D) < #C := card_lt_card <| (Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h =>
      hne (eq_of_subset_of_card_le (inter_eq_left.1 h) hcd.ge)⟩)
    exact_mod_cast this
  have hcs := sq_sum_le_card_mul_sum_sq (s := (C ∪ D)ᶜ) (f := fun y => dg G (C ∩ D) y)
  simp only [pow_two] at hcs
  rw [e2, e3, e1, ← hcd] at hcs
  set i : ℤ := (#(C ∩ D) : ℤ) with hidef
  have hi : 0 ≤ i := Int.natCast_nonneg _
  rcases hi.eq_or_lt with h0 | h0
  · -- disjoint sets: the bound is still nonnegative
    rw [← h0, mul_zero]
    obtain ⟨x, hx⟩ : (C : Finset V).Nonempty := card_pos.1 (by
      have : (0 : ℤ) < #C := by omega
      exact_mod_cast this)
    have hxD : x ∉ D := fun h => by
      have : x ∈ C ∩ D := mem_inter.2 ⟨hx, h⟩
      have : 0 < #(C ∩ D) := card_pos.2 ⟨x, this⟩
      omega
    have hm := outside hG r m h1 h2 hu hD hd hxD
    have hmk : m ≤ k := by
      rw [← hm, dg]
      exact_mod_cast (card_le_card inter_subset_left).trans (by simp [hG.regular.degree_eq])
    exact mul_nonneg hr (by linarith)
  · have h3 : k * k * i ≤ (v - 2 * #C + i) * (k + (i - 1) * u) := by
      refine le_of_mul_le_mul_left ?_ h0
      nlinarith
    have h4 : (u : ℤ) * ((v - 2 * #C + i) * (k + (i - 1) * u) - k * k * i) =
        u * (i - #C) * (u * i - r * (k - m)) := by
      linear_combination (k + (i - 1) * u) * hv - 2 * (k + (i - 1) * u) * hc
        + (u * i - r * (k - m)) * hc + ((k - r) * (k - m) + u * i) * h1
    have h5 : 0 ≤ u * ((i - #C) * (u * i - r * (k - m))) := by
      rw [← mul_assoc, ← h4]; exact mul_nonneg hu'.le (by linarith)
    have h6 := nonneg_of_mul_nonneg_right h5 hu'
    by_contra hlt2
    nlinarith

/-- The same bound for the vertices that are in one set only. -/
theorem diff_ge (hu : 0 < u) (hr : 0 ≤ r) (hne : C ≠ D) : k * (m - r) ≤ (u : ℤ) * #(C \ D) := by
  have h := overlap_le hG r m h1 h2 hC hD hc hd hu hr hne
  have h3 : (#(C \ D) : ℤ) + #(C ∩ D) = #C := by exact_mod_cast card_sdiff_add_card_inter C D
  have h4 : (u : ℤ) * #(C \ D) = m * (k - r) - u * #(C ∩ D) := by
    rw [← hc, ← h3]; ring
  rw [h4]; linarith

/-- **Equality**: the bound is attained exactly when every vertex outside both sets has the same
number `r` of neighbours in the common part. -/
theorem overlap_eq_iff (hu : 0 < u) (hkr : (k : ℤ) ≠ r) (hV : Nonempty V) :
    (u : ℤ) * #(C ∩ D) = r * (k - m) ↔ ∀ x ∉ C ∪ D, dg G (C ∩ D) x = r := by
  have hu' : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne'
  have hv := card_eq hG r m h1 h2
  obtain ⟨e1, e2, e3⟩ := sums hG hC hD
  constructor
  · intro he x hx
    have hs : ∑ y ∈ (C ∪ D)ᶜ, (dg G (C ∩ D) y - r) ^ 2 = 0 := by
      have e4 : ∑ y ∈ (C ∪ D)ᶜ, (dg G (C ∩ D) y - r) ^ 2 =
          #(C ∩ D) * (k + (#(C ∩ D) - 1) * u) - 2 * r * (k * #(C ∩ D))
            + (v - #C - #D + #(C ∩ D)) * r ^ 2 := by
        rw [← e1, ← e2, ← e3, mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib,
          ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by ring
      refine (mul_eq_zero.1 (?_ : (u : ℤ) * _ = 0)).resolve_left hu'
      rw [e4]
      linear_combination (k + (#(C ∩ D) - 1) * u - 2 * r * k + r ^ 2 + r * (k - m)) * he
        + r ^ 2 * hv - r ^ 2 * hc - r ^ 2 * hd + r * (k - m) * h1
    have := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).1 hs x (mem_compl.2 hx)
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  · intro h
    rw [sum_congr rfl fun y hy => h y (mem_compl.1 hy), sum_const, nsmul_eq_mul, e1] at e2
    refine mul_left_cancel₀ (sub_ne_zero.2 hkr) ?_
    linear_combination (-(u : ℤ)) * e2 + r * hv - r * hc - r * hd

/-- At equality every outside vertex has `m - r` neighbours in each of the two differences. -/
theorem outside_diff (hu : 0 < u) (hkr : (k : ℤ) ≠ r)
    (he : (u : ℤ) * #(C ∩ D) = r * (k - m)) {x : V} (hx : x ∉ C ∪ D) :
    dg G (C \ D) x = m - r ∧ dg G (D \ C) x = m - r := by
  have h3 := (overlap_eq_iff hG r m h1 h2 hC hD hc hd hu hkr ⟨x⟩).1 he x hx
  rw [mem_union, not_or] at hx
  have h4 := outside hG r m h1 h2 hu hC hc hx.1
  have h5 := outside hG r m h1 h2 hu hD hd hx.2
  have h6 := dg_union (G := G) (disjoint_sdiff_inter C D) x
  have h7 := dg_union (G := G) (disjoint_sdiff_inter D C) x
  rw [sdiff_union_inter] at h6 h7
  rw [inter_comm D C] at h7
  constructor <;> linarith

end two
end

/-- No triangles: two different independent sets that meet the Hoffman bound differ in at least
`k` vertices on each side. -/
theorem diff_ge_of_triangle_free {v k u : ℕ} (hG : G.IsSRGWith v k 0 u) (r m : ℤ)
    (h1 : (k : ℤ) - u = r * m) (h2 : -(u : ℤ) = r - m) (hu : 0 < u) (hr : 0 ≤ r)
    {C D : Finset V} (hC : G.IsIndepSet C) (hD : G.IsIndepSet D)
    (hc : (u : ℤ) * #C = m * (k - r)) (hd : (u : ℤ) * #D = m * (k - r)) (hne : C ≠ D) :
    k ≤ #(C \ D) := by
  have h := diff_ge hG r m h1 (by push_cast; linarith) hC hD hc hd hu hr hne
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  rw [show m - r = u by linarith, mul_comm] at h
  exact_mod_cast le_of_mul_le_mul_left h hu'

end CocliqueOverlap
