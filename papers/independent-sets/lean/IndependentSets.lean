/-
Independent sets just below the Hoffman bound (working paper 15, `../independent-sets.tex`),
in a slightly more general form.

The argument is about a whole-number function `g` on the vertices of any finite graph whose sum
over the neighbours of `x` is `r * g x + b` at every vertex `x`.
-/
import Mathlib

open Finset

namespace Coclique

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- No negative values: if `∑ g (g - 1) < 2 (r - b + 1)` then `g ≥ 0`. -/
theorem nonneg_of_small (g : V → ℤ) (r b : ℤ) (hb : 0 ≤ b)
    (hg : ∀ x, ∑ y ∈ G.neighborFinset x, g y = r * g x + b)
    (hQ : ∑ x, g x * (g x - 1) < 2 * (r - b + 1)) (x : V) : 0 ≤ g x := by
  by_contra hx
  obtain ⟨z, -, hz⟩ := exists_min_image univ g ⟨x, mem_univ x⟩
  have hz0 : g z < 0 := lt_of_le_of_lt (hz x (mem_univ x)) (not_le.1 hx)
  set N := (G.neighborFinset z).filter (fun y => g y < 0) with hN
  have h1 : ∑ y ∈ N, g y ≤ r * g z + b := by
    rw [← hg z, ← sum_filter_add_sum_filter_not (G.neighborFinset z) (fun y => g y < 0)]
    have : 0 ≤ ∑ y ∈ (G.neighborFinset z).filter (fun y => ¬ g y < 0), g y :=
      sum_nonneg fun y hy => not_lt.1 (mem_filter.1 hy).2
    rw [← hN]; linarith
  have h2 : (#N : ℤ) * g z ≤ ∑ y ∈ N, g y := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun y _ => hz y (mem_univ y)
  have h3 : r - b ≤ #N := by
    by_contra h
    have : (#N : ℤ) + 1 ≤ r - b := by omega
    nlinarith
  have hzN : z ∉ N := by simp [hN]
  have h4 : ∑ y ∈ insert z N, (2 : ℤ) ≤ ∑ y ∈ insert z N, g y * (g y - 1) := by
    refine sum_le_sum fun y hy => ?_
    have : g y < 0 := by
      rcases mem_insert.1 hy with rfl | hy
      · exact hz0
      · exact (mem_filter.1 hy).2
    nlinarith
  have h5 : ∑ y ∈ insert z N, g y * (g y - 1) ≤ ∑ y, g y * (g y - 1) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => by
      rcases le_or_gt (g y) 0 with h | h <;> nlinarith
  rw [sum_const, card_insert_of_notMem hzN, nsmul_eq_mul] at h4
  push_cast at h4
  linarith

/-- No large values: if `g ≥ 0` and `∑ g < (n + 1) (r + 1) + b` then `g ≤ n`. -/
theorem le_of_sum (g : V → ℤ) (r b n : ℤ) (hr : 0 ≤ r)
    (hg : ∀ x, ∑ y ∈ G.neighborFinset x, g y = r * g x + b)
    (h0 : ∀ x, 0 ≤ g x) (hS : ∑ x, g x < (n + 1) * (r + 1) + b) (x : V) : g x ≤ n := by
  by_contra h
  have h1 : ∑ y ∈ insert x (G.neighborFinset x), g y ≤ ∑ y, g y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => h0 y
  rw [sum_insert (by simp), hg] at h1
  have : n + 1 ≤ g x := by omega
  nlinarith

/-- The general statement. With `n = 1` the conclusion is `∑ g (g - 1) ≤ 0`. -/
theorem main (g : V → ℤ) (r b n : ℤ) (hb : 0 ≤ b)
    (hg : ∀ x, ∑ y ∈ G.neighborFinset x, g y = r * g x + b)
    (hr : 0 ≤ r) (hQ : ∑ x, g x * (g x - 1) < 2 * (r - b + 1))
    (hS : ∑ x, g x < (n + 1) * (r + 1) + b) :
    ∑ x, g x * (g x - 1) ≤ (n - 1) * ∑ x, g x := by
  have h0 := nonneg_of_small G g r b hb hg hQ
  have h1 := le_of_sum G g r b n hr hg h0 hS
  rw [mul_sum]
  exact sum_le_sum fun x _ => by nlinarith [h0 x, h1 x]

/-! ### Strongly regular graphs -/

/-- The function attached to a set `C`: `m` minus the number of neighbours in `C`, and a further
`m` less on `C` itself. On an independent set it is 0. -/
def gap (m : ℤ) (C : Finset V) (x : V) : ℤ :=
  m - #(G.neighborFinset x ∩ C) - if x ∈ C then m else 0

variable {G}

theorem sum_nbr (C : Finset V) (f : V → ℤ) :
    ∑ x, f x * #(G.neighborFinset x ∩ C) = ∑ z ∈ C, ∑ x ∈ G.neighborFinset z, f x := by
  have h : ∀ x, f x * (#(G.neighborFinset x ∩ C) : ℤ) =
      ∑ z ∈ C, if G.Adj z x then f x else 0 := fun x => by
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
    ∑ y ∈ G.neighborFinset x, (#(G.neighborFinset y ∩ C) : ℤ) =
      u * #C + ((l : ℤ) - u) * #(G.neighborFinset x ∩ C) + if x ∈ C then (k : ℤ) - u else 0 := by
  have h1 : ∑ y ∈ G.neighborFinset x, (#(G.neighborFinset y ∩ C) : ℤ) =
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
  simp [mul_comm]

section
variable {v k l u : ℕ} (hG : G.IsSRGWith v k l u) (C : Finset V) (r m : ℤ)
include hG

/-- The neighbour sum. -/
theorem gap_nbr (h1 : (k : ℤ) - u = r * m) (h2 : (l : ℤ) - u = r - m) (x : V) :
    ∑ y ∈ G.neighborFinset x, gap G m C y = r * gap G m C x + (m * (k - r) - u * #C) := by
  simp only [gap, sum_sub_distrib]
  rw [sum_nbr_card hG, sum_ite_mem, sum_const, sum_const, G.card_neighborFinset_eq_degree,
    hG.regular.degree_eq, h2]
  split_ifs
  · rw [h1]; simp only [nsmul_eq_mul]; ring
  · simp only [nsmul_eq_mul]; ring

theorem gap_sum : ∑ x, gap G m C x = m * v - (k + m) * #C := by
  have h := sum_nbr (G := G) C (fun _ => 1)
  simp only [one_mul, sum_const, G.card_neighborFinset_eq_degree, hG.regular.degree_eq,
    nsmul_eq_mul, mul_one] at h
  simp only [gap, sum_sub_distrib]
  rw [h, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, hG.card]
  simp only [nsmul_eq_mul]; ring

/-- The sum of squares; `∑ z ∈ C, #(N(z) ∩ C)` is twice the number of edges inside `C`. -/
theorem gap_sq (h1 : (k : ℤ) - u = r * m) (h2 : (l : ℤ) - u = r - m) :
    ∑ x, gap G m C x * gap G m C x = m * (m * v - (k + m) * #C)
      - (m * (k - r) - u * #C) * #C + (r + m) * ∑ z ∈ C, (#(G.neighborFinset z ∩ C) : ℤ) := by
  have h3 : ∀ x, gap G m C x * gap G m C x = m * gap G m C x
      - gap G m C x * #(G.neighborFinset x ∩ C) - if x ∈ C then m * gap G m C x else 0 := by
    intro x
    conv_lhs => rw [gap]
    rw [gap]; split_ifs <;> ring
  have h4 : ∑ z ∈ C, gap G m C z = -∑ z ∈ C, (#(G.neighborFinset z ∩ C) : ℤ) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun z hz => by simp [gap, hz]
  rw [sum_congr rfl fun x _ => h3 x, sum_sub_distrib, sum_sub_distrib, ← mul_sum, gap_sum hG,
    sum_nbr, sum_congr rfl fun z _ => gap_nbr hG C r m h1 h2 z, sum_add_distrib, ← mul_sum, h4,
    sum_ite_mem, univ_inter, ← mul_sum, h4, sum_const, nsmul_eq_mul]
  ring

/-- Any set `C` of size `c`, with `e` edges inside: the number
`2Q = (m - 1) δ - b c + 2 (r + m) e` cannot lie strictly between `0` and `2 (r - b + 1)`. -/
theorem edges_inside (h1 : (k : ℤ) - u = r * m) (h2 : (l : ℤ) - u = r - m) (c d b : ℤ)
    (hc : (#C : ℤ) = c) (hd : d = m * v - (k + m) * c) (hb : b = m * (k - r) - u * c)
    (hb0 : 0 ≤ b) (hS : d < 2 * (r + 1) + b)
    (h0 : 0 < (m - 1) * d - b * c + (r + m) * ∑ z ∈ C, (#(G.neighborFinset z ∩ C) : ℤ)) :
    2 * (r - b + 1) ≤ (m - 1) * d - b * c
      + (r + m) * ∑ z ∈ C, (#(G.neighborFinset z ∩ C) : ℤ) := by
  have hs := gap_sum hG C m
  have hq := gap_sq hG C r m h1 h2
  rw [hc, ← hd] at hs
  rw [hc, ← hd, ← hb] at hq
  have hQ : ∑ x, gap G m C x * (gap G m C x - 1) = (m - 1) * d - b * c
      + (r + m) * ∑ z ∈ C, (#(G.neighborFinset z ∩ C) : ℤ) := by
    simp only [mul_sub, mul_one, sum_sub_distrib]
    rw [hq, hs]; ring
  have heven : Even (∑ x, gap G m C x * (gap G m C x - 1)) :=
    even_sum _ fun x _ => Int.even_mul_pred_self _
  rw [← hQ] at h0 ⊢
  by_contra hlt
  have hbr : b < r := by
    obtain ⟨t, ht⟩ := heven
    omega
  have hg := gap_nbr hG C r m h1 h2
  rw [hc, ← hb] at hg
  have := main G (gap G m C) r b 1 hb0 hg (by omega) (not_le.1 hlt) (by rw [hs]; linarith)
  linarith

/-- The theorem on independent sets. -/
theorem no_indep (h1 : (k : ℤ) - u = r * m) (h2 : (l : ℤ) - u = r - m) (c d b : ℤ)
    (hd : d = m * v - (k + m) * c) (hb : b = m * (k - r) - u * c)
    (hb0 : 0 ≤ b) (hS : d < 2 * (r + 1) + b)
    (h0 : 0 < (m - 1) * d - b * c) (hQ : (m - 1) * d - b * c < 2 * (r - b + 1))
    (hI : G.IsIndepSet C) : (#C : ℤ) ≠ c := by
  intro hc
  have hz : ∑ z ∈ C, (#(G.neighborFinset z ∩ C) : ℤ) = 0 := by
    refine sum_eq_zero fun z hz => ?_
    rw [Nat.cast_eq_zero, card_eq_zero, ← disjoint_iff_inter_eq_empty, disjoint_left]
    intro y hy hyC
    have ha : G.Adj z y := by simpa using hy
    exact hI (mem_coe.2 hz) (mem_coe.2 hyC) ha.ne ha
  have := edges_inside hG C r m h1 h2 c d b hc hd hb hb0 hS (by rw [hz]; linarith)
  rw [hz] at this
  linarith

end

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- No independent set of size `c` means every independent set is smaller. -/
theorem lt_of_ne {c : ℕ} (h : ∀ C : Finset V, G.IsIndepSet C → #C ≠ c) (C : Finset V)
    (hC : G.IsIndepSet C) : #C < c := by
  by_contra hlt
  obtain ⟨D, hD, hDc⟩ := exists_subset_card_eq (not_lt.1 hlt)
  exact h D (hC.mono (coe_subset.2 hD)) hDc

theorem indep_126 (hG : G.IsSRGWith 126 25 8 4) (C : Finset V) (hC : G.IsIndepSet C) :
    #C ≤ 12 := Nat.lt_succ_iff.1 <| lt_of_ne (fun D hD => by
  exact_mod_cast no_indep hG D 7 3 (by norm_num) (by norm_num) 13 14 2 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD) C hC

/-- The other five cases up to 1,300 vertices. -/
theorem indep_209 (hG : G.IsSRGWith 209 52 15 12) (C : Finset V) (hC : G.IsIndepSet C) :
    #C ≤ 17 := Nat.lt_succ_iff.1 <| lt_of_ne (fun D hD => by
  exact_mod_cast no_indep hG D 8 5 (by norm_num) (by norm_num) 18 _ _ rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD) C hC

theorem indep_540 (hG : G.IsSRGWith 540 147 42 39) (C : Finset V) (hC : G.IsIndepSet C) :
    #C ≤ 30 := Nat.lt_succ_iff.1 <| lt_of_ne (fun D hD => by
  exact_mod_cast no_indep hG D 12 9 (by norm_num) (by norm_num) 31 _ _ rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD) C hC

theorem indep_649 (hG : G.IsSRGWith 649 72 15 7) (C : Finset V) (hC : G.IsIndepSet C) :
    #C ≤ 41 := Nat.lt_succ_iff.1 <| lt_of_ne (fun D hD => by
  exact_mod_cast no_indep hG D 13 5 (by norm_num) (by norm_num) 42 _ _ rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD) C hC

theorem indep_826 (hG : G.IsSRGWith 826 132 26 20) (C : Finset V) (hC : G.IsIndepSet C) :
    #C ≤ 46 := Nat.lt_succ_iff.1 <| lt_of_ne (fun D hD => by
  exact_mod_cast no_indep hG D 14 8 (by norm_num) (by norm_num) 47 _ _ rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD) C hC

theorem indep_1296 (hG : G.IsSRGWith 1296 185 40 24) (C : Finset V) (hC : G.IsIndepSet C) :
    #C ≤ 46 := Nat.lt_succ_iff.1 <| lt_of_ne (fun D hD => by
  exact_mod_cast no_indep hG D 23 7 (by norm_num) (by norm_num) 47 _ _ rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hD) C hC

/-- First infinite family of parameters (`m = 4t + 3`); `t = 0` is `(126, 25, 8, 4)`. -/
theorem indep_family_one (t : ℕ)
    (hG : G.IsSRGWith ((64*t^3 + 128*t^2 + 83*t + 18) * (8*t + 7))
      (64*t^3 + 144*t^2 + 105*t + 25) (24*t^2 + 29*t + 8) (8*t^2 + 11*t + 4))
    (C : Finset V) (hC : G.IsIndepSet C) : #C < 32*t^2 + 44*t + 13 :=
  lt_of_ne (fun D hD => by
    have ht : (0 : ℤ) ≤ t := Nat.cast_nonneg t
    intro h
    refine no_indep hG D (16*(t:ℤ)^2 + 22*t + 7) (4*(t:ℤ) + 3) (by push_cast; ring)
      (by push_cast; ring) (32*(t:ℤ)^2 + 44*t + 13) _ _ rfl rfl
      (by push_cast; ring_nf; positivity) (by rw [← sub_pos]; push_cast; ring_nf; positivity)
      (by push_cast; ring_nf; positivity) (by rw [← sub_pos]; push_cast; ring_nf; positivity)
      hD (by rw [h]; push_cast; ring)) C hC

/-- Second infinite family of parameters (`m = 3t + 5`); `t = 0` is `(649, 72, 15, 7)`. -/
theorem indep_family_two (t : ℕ)
    (hG : G.IsSRGWith ((18*(t+1)^3 + 27*(t+1)^2 + 12*(t+1) + 2) * (6*(t+1) + 5))
      (18*(t+1)^3 + 33*(t+1)^2 + 18*(t+1) + 3) (9*(t+1)^2 + 6*(t+1)) (3*(t+1)^2 + 3*(t+1) + 1))
    (C : Finset V) (hC : G.IsIndepSet C) : #C < 18*(t+1)^2 + 21*(t+1) + 3 :=
  lt_of_ne (fun D hD => by
    have ht : (0 : ℤ) ≤ t := Nat.cast_nonneg t
    intro h
    refine no_indep hG D (6*((t:ℤ)+1)^2 + 6*(t+1) + 1) (3*((t:ℤ)+1) + 2) (by push_cast; ring)
      (by push_cast; ring) (18*((t:ℤ)+1)^2 + 21*(t+1) + 3) _ _ rfl rfl
      (by push_cast; ring_nf; positivity) (by rw [← sub_pos]; push_cast; ring_nf; positivity)
      (by push_cast; ring_nf; positivity) (by rw [← sub_pos]; push_cast; ring_nf; positivity)
      hD (by rw [h]; push_cast; ring)) C hC

end Coclique
