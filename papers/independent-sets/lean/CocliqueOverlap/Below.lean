/-
Further forms of the overlap bound: the easy bound, sets a little below the Hoffman bound, and
cliques (working paper 15, Section 5, `../independent-sets.tex`).
-/
import CocliqueOverlap.Basic

open Finset

namespace CocliqueOverlap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {v k l u : ℕ} (hG : G.IsSRGWith v k l u) (r m : ℤ)
  (h1 : (k : ℤ) - u = r * m) (h2 : (l : ℤ) - u = r - m)
include hG h1 h2

/-- The easy bound: a vertex of `D` outside `C` has `m` neighbours in `C`, none of them in `D`. -/
theorem easy_diff (hu : 0 < u) {C D : Finset V} (hC : G.IsIndepSet C) (hD : G.IsIndepSet D)
    (hc : (u : ℤ) * #C = m * (k - r)) (hd : (u : ℤ) * #D = m * (k - r)) (hne : C ≠ D) :
    m ≤ #(C \ D) := by
  have hcd : #C = #D := by
    have hu' : (u : ℤ) ≠ 0 := by exact_mod_cast hu.ne'
    have : (#C : ℤ) = #D := mul_left_cancel₀ hu' (hc.trans hd.symm)
    exact_mod_cast this
  obtain ⟨x, hx⟩ : (D \ C).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h => hne (eq_of_subset_of_card_le h hcd.le).symm
  obtain ⟨hxD, hxC⟩ := mem_sdiff.1 hx
  have h3 := outside hG r m h1 h2 hu hC hc hxC
  have h4 := dg_union (G := G) (disjoint_sdiff_inter C D) x
  rw [sdiff_union_inter, dg_indep hD inter_subset_right hxD, add_zero, h3] at h4
  rw [h4, dg]
  exact_mod_cast card_le_card inter_subset_right

omit h1 h2 in
/-- Independent sets `C`, `D` of any sizes, `s` the total by which they fall short of twice the
Hoffman size (here `u s = 2 m (k - r) - u |C| - u |D|`). For every integer `t`, counting the values
`(z - t) (z - t - 1)` outside both sets gives this inequality. -/
theorem below_step {C D : Finset V} (hC : G.IsIndepSet C) (hD : G.IsIndepSet D) (t : ℤ) :
    0 ≤ (#(C ∩ D) : ℤ) * (k + (#(C ∩ D) - 1) * u) - (2 * t + 1) * (k * #(C ∩ D))
      + t * (t + 1) * (v - #C - #D + #(C ∩ D)) := by
  obtain ⟨e1, e2, e3⟩ := sums hG hC hD
  have e4 : ∑ y ∈ (C ∪ D)ᶜ, (dg G (C ∩ D) y - t) * (dg G (C ∩ D) y - t - 1) =
      (#(C ∩ D) : ℤ) * (k + (#(C ∩ D) - 1) * u) - (2 * t + 1) * (k * #(C ∩ D))
      + t * (t + 1) * (v - #C - #D + #(C ∩ D)) := by
    rw [← e1, ← e2, ← e3, mul_sum, mul_comm (t * (t + 1)), ← nsmul_eq_mul, ← sum_const,
      ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [← e4]
  refine sum_nonneg fun y _ => ?_
  rcases le_or_gt (dg G (C ∩ D) y) t with h | h
  · nlinarith
  · have : t + 1 ≤ dg G (C ∩ D) y := h
    nlinarith

/-- **Below the Hoffman bound, real form.** -/
theorem below_real [Nonempty V] {C D : Finset V} (hC : G.IsIndepSet C) (hD : G.IsIndepSet D)
    (s : ℤ) (hs : (u : ℤ) * (#C + #D + s) = 2 * (m * (k - r))) (hne : (C ∩ D).Nonempty) :
    (m * (k - r) - u * #(C ∩ D)) * (u * #(C ∩ D) - r * (k - m)) ≤
      u * s * (k + (#(C ∩ D) - 1) * u) := by
  have hpos : (0 : ℤ) < #(C ∩ D) := by exact_mod_cast card_pos.2 hne
  refine le_of_mul_le_mul_right ?_ hpos
  have hv := card_eq hG r m h1 h2
  obtain ⟨e1, e2, e3⟩ := sums hG hC hD
  have hcs := sq_sum_le_card_mul_sum_sq (s := (C ∪ D)ᶜ) (f := fun y => dg G (C ∩ D) y)
  simp only [pow_two] at hcs
  rw [e2, e3, e1] at hcs
  set i : ℤ := (#(C ∩ D) : ℤ) with hi
  have h3 := mul_le_mul_of_nonneg_left hcs (Int.natCast_nonneg (n := u))
  have h4 : (u : ℤ) * ((v - #C - #D + i) * (i * (k + (i - 1) * u))) - u * (k * i * (k * i)) =
      (u * s * (k + (i - 1) * u) - (m * (k - r) - u * i) * (u * i - r * (k - m))) * i := by
    linear_combination i * (k + (i - 1) * u) * hv - i * (k + (i - 1) * u) * hs
      + i * ((k - r) * (k - m) + u * i) * h1
  linarith

/-- **Below the Hoffman bound when `m = r + 1`** (that is, `u = l + 1`, which includes all Moore
graphs): the overlap avoids the range where `(m (k-r) - u i) (u i - r (k-m)) > r m u s`. -/
theorem below_one [Nonempty V] (hm : m = r + 1) {C D : Finset V} (hC : G.IsIndepSet C)
    (hD : G.IsIndepSet D) (s : ℤ) (hs : (u : ℤ) * (#C + #D + s) = 2 * (m * (k - r))) :
    (m * (k - r) - u * #(C ∩ D)) * (u * #(C ∩ D) - r * (k - m)) ≤ r * m * (u * s) := by
  have hv := card_eq hG r m h1 h2
  have h3 := mul_le_mul_of_nonneg_left (below_step hG hC hD r)
    (Int.natCast_nonneg (n := u))
  subst hm
  set i : ℤ := (#(C ∩ D) : ℤ)
  have h4 : (u : ℤ) * (i * (k + (i - 1) * u) - (2 * r + 1) * (k * i)
      + r * (r + 1) * (v - #C - #D + i)) = r * (r + 1) * (u * s)
      - ((r + 1) * (k - r) - u * i) * (u * i - r * (k - (r + 1))) := by
    linear_combination r * (r + 1) * hv - r * (r + 1) * hs + u * i * h1
  rw [h4] at h3
  linarith

/-- **Cliques.** Two different cliques that meet the Delsarte bound `1 + k / m` share at most
`(m - 1) (v - k - r - 2) / (v - 2 k + l)` vertices, and at most `u / m`. -/
theorem clique_overlap (hm : 1 ≤ m) (hr : 0 ≤ r) {C D : Finset V} (hC : G.IsClique C)
    (hD : G.IsClique D) (hc : m * #C = k + m) (hd : m * #D = k + m) (hne : C ≠ D)
    (hpos : 2 * k < v + l) :
    ((v : ℤ) - 2 * k + l) * #(C ∩ D) ≤ (m - 1) * (v - k - r - 2) ∧ m * #(C ∩ D) ≤ u := by
  have hrm : 0 ≤ r * (m - 1) := mul_nonneg hr (by linarith)
  have hlk : l < k := by
    have : (l : ℤ) < k := by nlinarith
    exact_mod_cast this
  have huk : u ≤ k := by
    have : (u : ℤ) ≤ k := by nlinarith [mul_nonneg hr (by linarith : (0 : ℤ) ≤ m)]
    exact_mod_cast this
  have hkv : k + 2 ≤ v := by omega
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 (by rw [hG.card]; omega)
  -- two vertices that are not adjacent
  obtain ⟨y, hyx, hxy⟩ : ∃ y, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra h
    push Not at h
    have h3 : (univ : Finset V) ⊆ insert x (G.neighborFinset x) := fun y _ => by
      by_cases hy : x = y
      · simp [hy]
      · simp [h y hy]
    have h4 := (card_le_card h3).trans (card_insert_le _ _)
    rw [card_univ, hG.card, G.card_neighborFinset_eq_degree, hG.regular.degree_eq] at h4
    omega
  have hun : 2 * k - u + 2 ≤ v := by
    rw [← hG.card_neighborFinset_union_of_not_adj hyx hxy, ← hG.card]
    have h3 : Disjoint (G.neighborFinset x ∪ G.neighborFinset y) {x, y} := by
      rw [disjoint_right]
      intro z hz
      rcases mem_insert.1 hz with rfl | hz
      · simp only [mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.irrefl, false_or]
        exact fun h => hxy h.symm
      · rw [mem_singleton.1 hz]; simp [hxy]
    have h4 : #({x, y} : Finset V) = 2 := card_pair hyx
    rw [← h4, ← card_union_of_disjoint h3]
    exact card_le_univ _
  have : Nonempty V := ⟨x⟩
  have hv := card_eq hG r m h1 h2
  have hcomp := hG.compl
  have a1 : ((v - k - 1 : ℕ) : ℤ) = v - k - 1 := by omega
  have a2 : ((v - (2 * k - u) - 2 : ℕ) : ℤ) = v - 2 * k + u - 2 := by omega
  have a3 : ((v - (2 * k - l) : ℕ) : ℤ) = v - 2 * k + l := by omega
  have b1 : ((v - k - 1 : ℕ) : ℤ) - ((v - (2 * k - l) : ℕ) : ℤ) = (m - 1) * (r + 1) := by
    rw [a1, a3]; linear_combination h1 - h2
  have b2 : ((v - (2 * k - u) - 2 : ℕ) : ℤ) - ((v - (2 * k - l) : ℕ) : ℤ) = (m - 1) - (r + 1) := by
    rw [a2, a3]; linear_combination -h2
  have hu' : 0 < v - (2 * k - l) := by omega
  have size : ∀ {E : Finset V}, m * #E = k + m →
      ((v - (2 * k - l) : ℕ) : ℤ) * #E = (r + 1) * (((v - k - 1 : ℕ) : ℤ) - (m - 1)) := by
    intro E hE
    rw [a1, a3]
    have hm0 : m ≠ 0 := by omega
    refine mul_left_cancel₀ hm0 ?_
    linear_combination ((v : ℤ) - 2 * k + l) * hE + v * h1 + hv + (k + m) * (h2 - h1)
  have hC' : Gᶜ.IsIndepSet C := by simpa using hC
  have hD' : Gᶜ.IsIndepSet D := by simpa using hD
  have h3 := overlap_le hcomp (m - 1) (r + 1) b1 b2 hC' hD' (size hc) (size hd) hu'
    (by linarith) hne
  have h4 := easy_diff hcomp (m - 1) (r + 1) b1 b2 hu' hC' hD' (size hc) (size hd) hne
  rw [a1, a3] at h3
  refine ⟨by linarith, ?_⟩
  have h5 : (#(C \ D) : ℤ) + #(C ∩ D) = #C := by exact_mod_cast card_sdiff_add_card_inter C D
  nlinarith

omit hG h1 h2 in
/-- Degree 57: if `C` and `D` are independent with `800 - s` vertices in total, then their overlap
`i` satisfies `(400 - i) (i - 343) ≤ 56 s`. -/
theorem below_57 (hG' : G.IsSRGWith 3250 57 0 1)
    {C D : Finset V} (hC : G.IsIndepSet C) (hD : G.IsIndepSet D) (s : ℤ)
    (hs : (#C : ℤ) + #D + s = 800) :
    (400 - (#(C ∩ D) : ℤ)) * (#(C ∩ D) - 343) ≤ 56 * s := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by rw [hG'.card]; norm_num)
  have := below_one hG' 7 8 (by norm_num) (by norm_num) (by norm_num) hC hD s
    (by push_cast; linarith)
  norm_num at this
  linarith

end CocliqueOverlap
