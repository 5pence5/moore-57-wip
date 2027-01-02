import DiameterTwo.Plane
/-! The general bound. `HasGraph D n`: some graph with degrees at most `D`, diameter at most two and
`n` vertices exists. -/
open Finset Projectivization Real
open scoped Classical
namespace Copies

def HasGraph (D n : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
    DiamTwo H ∧ Fintype.card W = n ∧ ∀ x, H.degree x ≤ D

/-- A choice of `m` parabolas with at most `d` points on every line gives the graph. -/
theorem hasGraph_of_choice (K : Type) [Field K] [Fintype K] (m d : ℕ) (f : Fin m → K)
    (hf : ∀ l : Pt K, ∑ i, meet K l (f i) ≤ d) :
    HasGraph (Fintype.card K + 1 + d) (Fintype.card K ^ 2 + Fintype.card K + 1 + Fintype.card K * m) := by
  let T : Fin m → Finset (Pt K) := fun i => univ.image (par K (f i))
  let w : Pt K → ℕ := fun v => 1 + ∑ i, if v ∈ T i then 1 else 0
  refine ⟨Σ v, Fin (w v), inferInstance, copy (brown K) w, Classical.decRel _,
    diamTwo_copy _ w (diamTwo_brown K) (brown_no_isolated K) (fun v => by simp only [w]; omega), ?_, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, w, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    rw [card_pt, sum_comm]
    congr 1
    have : ∀ i ∈ (univ : Finset (Fin m)), (∑ v : Pt K, if v ∈ T i then 1 else 0) = Fintype.card K := by
      intro i _
      rw [← card_filter, filter_mem_eq_inter, univ_inter, card_image_of_injective _ (par_inj K _), card_univ]
    rw [sum_congr rfl this]
    simp [mul_comm]
  · intro x
    have e := degree_copy (brown K) w x
    have a : ∑ u ∈ (brown K).neighborFinset x.1, w u ≤ Fintype.card K + 1 + d := by
      simp only [w, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
        SimpleGraph.card_neighborFinset_eq_degree]
      refine Nat.add_le_add (degree_brown K x.1) (le_trans ?_ (hf x.1))
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← card_filter]
      unfold meet
      rw [← card_image_of_injective _ (par_inj K (f i))]
      apply card_le_card
      intro u hu
      simp only [mem_filter, SimpleGraph.mem_neighborFinset, T, mem_image, mem_univ, true_and] at hu ⊢
      obtain ⟨h1, y, rfl⟩ := hu
      exact ⟨y, h1.2, rfl⟩
    exact e.trans_le a

/-- The random choice, for `m = ⌊d - 2 √(d log (q + 1))⌋` parabolas. -/
theorem choice_field (K : Type) [Field K] [Fintype K] (d : ℕ) :
    ∃ f : Fin ⌊(d : ℝ) - 2 * √((d : ℝ) * log (Fintype.card K + 1))⌋₊ → K,
      ∀ l : Pt K, ∑ i, meet K l (f i) ≤ d := by
  set q := Fintype.card K with hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  have hlog : 0 < log ((q : ℝ) + 1) := log_pos (by linarith)
  set s := 2 * √((d : ℝ) * log (q + 1)) with hs
  have hs0 : 0 ≤ s := by positivity
  set m := ⌊(d : ℝ) - s⌋₊ with hm
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0]; exact ⟨fun _ => 0, fun l => by simp⟩
  have hmr : (m : ℝ) ≤ d - s := Nat.floor_le (by
    by_contra h
    have := Nat.floor_of_nonpos (not_le.1 h).le
    omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h0
  have ht : s < (d : ℝ) + 1 - m := by linarith
  have hsq : 4 * (m : ℝ) * log (q + 1) < ((d : ℝ) + 1 - m) ^ 2 := by
    have h1 : s ^ 2 = 4 * (d * log (q + 1)) := by
      rw [hs, mul_pow, sq_sqrt (by positivity)]; ring
    have h2 : s ^ 2 < ((d : ℝ) + 1 - m) ^ 2 := by gcongr
    have h3 : (m : ℝ) * log (q + 1) ≤ d * log (q + 1) := by
      apply mul_le_mul_of_nonneg_right _ hlog.le; linarith
    linarith
  obtain ⟨f, hf⟩ := exists_choice (A := K) (L := Pt K) (meet K) (meet_le_two K) (sum_meet_le K) m h0
    ((d : ℝ) + 1 - m) (by linarith) (by
      have h4 : exp (-(((d : ℝ) + 1 - m) ^ 2 / (2 * m))) ≤ exp (-(2 * log (q + 1))) := by
        apply exp_le_exp.2
        apply neg_le_neg
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h5 : exp (-(2 * log ((q : ℝ) + 1))) = (((q : ℝ) + 1) ^ 2)⁻¹ := by
        rw [exp_neg, two_mul, exp_add, exp_log (by linarith)]; ring
      rw [h5] at h4
      have h6 : (Fintype.card (Pt K) : ℝ) = (q : ℝ) ^ 2 + q + 1 := by rw [card_pt]; push_cast; rfl
      rw [h6]
      calc _ ≤ ((q : ℝ) ^ 2 + q + 1) * (((q : ℝ) + 1) ^ 2)⁻¹ := by gcongr
        _ < 1 := by
          rw [← div_eq_mul_inv, div_lt_one (by positivity)]
          nlinarith)
  refine ⟨f, fun l => ?_⟩
  have := hf l
  have h7 : ((∑ i, meet K l (f i) : ℕ) : ℝ) < ((d + 1 : ℕ) : ℝ) := by push_cast at this ⊢; linarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast h7)

theorem hasGraph_field (K : Type) [Field K] [Fintype K] (D : ℕ) (hD : Fintype.card K + 1 ≤ D) :
    ∃ n, HasGraph D n ∧ (Fintype.card K : ℝ) *
      (D - 1 - 2 * √((D - 1 - Fintype.card K) * log (Fintype.card K + 1))) + 1 ≤ n := by
  set q := Fintype.card K with hq
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hD
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  have hlog : 0 < log ((q : ℝ) + 1) := log_pos (by linarith)
  have ed : (((q + 1 + d : ℕ) : ℝ) - 1 - q) = d := by push_cast; ring
  rw [ed]
  set s := 2 * √((d : ℝ) * log (q + 1)) with hs
  have hs0 : 0 ≤ s := by positivity
  set m := ⌊(d : ℝ) - s⌋₊ with hm
  have key := choice_field K d
  rw [← hq, ← hs, ← hm] at key
  obtain ⟨f, hf⟩ := key
  refine ⟨_, hasGraph_of_choice K m d f hf, ?_⟩
  have h8 : (d : ℝ) - s < m + 1 := Nat.lt_floor_add_one _
  push_cast
  rw [← hq]
  nlinarith [mul_lt_mul_of_pos_left h8 hq0]

/-- **Theorem 6.1(a).** For every prime power `q` and every `D ≥ q + 1` there is a graph with degrees at
most `D`, diameter at most two and at least `q (D - 1 - 2 √((D - 1 - q) log (q + 1))) + 1` vertices. -/
theorem primePow_bound (q D : ℕ) (hq : IsPrimePow q) (hD : q + 1 ≤ D) :
    ∃ n, HasGraph D n ∧ (q : ℝ) * (D - 1 - 2 * √((D - 1 - q) * log (q + 1))) + 1 ≤ n := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).1 hq
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype (GaloisField p k) := Fintype.ofFinite _
  have c : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega)]
  have := hasGraph_field (GaloisField p k) D (by rw [c]; exact hD)
  rw [c] at this
  exact this

/-- The assumption: for large `x` there is a prime between `x - x ^ θ` and `x`. For `θ = 0.525` this
is the theorem of Baker, Harman and Pintz, which is not proved here. -/
def PrimeGap (θ : ℝ) : Prop :=
  ∃ x₀ : ℝ, ∀ x ≥ x₀, ∃ p : ℕ, p.Prime ∧ x - x ^ θ ≤ p ∧ (p : ℝ) ≤ x

/-- **All large degrees, from prime gaps.** -/
theorem general_bound (θ : ℝ) (hθ : 0 < θ) (gap : PrimeGap θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ n, HasGraph D n ∧ (D : ℝ) ^ 2 - (1 + ε) * (D : ℝ) ^ (1 + θ) ≤ n := by
  obtain ⟨x₀, hx⟩ := gap
  have l1 := (isLittleO_log_rpow_atTop hθ).bound (show (0 : ℝ) < (ε / 4) ^ 2 by positivity)
  have l2 := (tendsto_rpow_atTop hθ).eventually_ge_atTop (4 / ε)
  have l3 := (l1.and l2).and (Filter.eventually_ge_atTop (max (x₀ + 1) 2))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 l3
  refine ⟨⌈R⌉₊, fun D hD => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hR D ((Nat.le_ceil R).trans (by exact_mod_cast hD))
  have D1 : (x₀ : ℝ) + 1 ≤ D := (le_max_left _ _).trans h3
  have D2 : (2 : ℝ) ≤ D := (le_max_right _ _).trans h3
  obtain ⟨p, pp, p1, p2⟩ := hx (D - 1) (by linarith)
  obtain ⟨n, hn, hb⟩ := primePow_bound p D pp.isPrimePow (by
    have : (p : ℝ) + 1 ≤ D := by linarith
    exact_mod_cast this)
  refine ⟨n, hn, le_trans ?_ hb⟩
  set G : ℝ := (D : ℝ) ^ θ with hG
  have hG0 : 0 < G := rpow_pos_of_pos (by linarith) _
  have logD : 0 ≤ log (D : ℝ) := log_nonneg (by linarith)
  rw [norm_of_nonneg logD, norm_of_nonneg hG0.le] at h1
  have g1 : ((D : ℝ) - 1) ^ θ ≤ G := rpow_le_rpow (by linarith) (by linarith) hθ.le
  have gap1 : (D : ℝ) - 1 - p ≤ G := by linarith
  have gap0 : 0 ≤ (D : ℝ) - 1 - p := by linarith
  have pow : (D : ℝ) ^ (1 + θ) = D * G := by rw [rpow_add (by linarith), rpow_one]
  have root : 2 * √(((D : ℝ) - 1 - p) * log (p + 1)) ≤ ε / 2 * G := by
    have a : √(((D : ℝ) - 1 - p) * log (p + 1)) ≤ ε / 4 * G := by
      apply sqrt_le_iff.2
      refine ⟨by positivity, ?_⟩
      have b : log ((p : ℝ) + 1) ≤ log D := log_le_log (by positivity) (by linarith)
      have b0 : 0 ≤ log ((p : ℝ) + 1) := log_nonneg (by linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)])
      calc _ ≤ G * ((ε / 4) ^ 2 * G) := mul_le_mul gap1 (b.trans h1) b0 hG0.le
        _ = _ := by ring
    linarith
  have two : 2 ≤ ε / 2 * G := by
    have := (div_le_iff₀ hε).1 h2
    linarith
  rw [pow]
  have p0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  set r := 2 * √(((D : ℝ) - 1 - p) * log (p + 1)) with hr
  have r0 : 0 ≤ r := by positivity
  have s1 : (p : ℝ) * r ≤ D * (ε / 2 * G) := mul_le_mul (by linarith) root r0 (by linarith)
  have s2 : ((D : ℝ) - 1 - G) * (D - 1) ≤ p * (D - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have s3 : (D : ℝ) * 2 ≤ D * (ε / 2 * G) := mul_le_mul_of_nonneg_left two (by linarith)
  nlinarith

end Copies
