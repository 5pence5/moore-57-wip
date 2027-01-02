import DiameterTwo.Main
import DiameterTwo.Regular
/-! The regular version of the general bound. `HasRegular D n`: a `D`-regular graph with diameter at most
two and `n` vertices exists. -/
open Finset Projectivization Real
open scoped Classical
namespace Copies

def HasRegular (D n : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
    DiamTwo H ∧ Fintype.card W = n ∧ ∀ x, H.degree x = D

theorem DiamTwo.mono {W : Type*} {G H : SimpleGraph W} (h : G ≤ H) (hG : DiamTwo G) : DiamTwo H := by
  intro u v huv
  rcases hG u v huv with a | ⟨z, a, b⟩
  · exact Or.inl (h a)
  · exact Or.inr ⟨z, h a, h b⟩

theorem le_degree_brown (K : Type) [Field K] [Fintype K] (v : Pt K) :
    Fintype.card K ≤ (brown K).degree v := by
  have h := card_line K v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (univ.filter fun u => orthogonal v u) ⊆ insert v ((brown K).neighborFinset v) := by
    intro u hu
    rw [mem_insert, SimpleGraph.mem_neighborFinset]
    by_cases e : u = v
    · exact Or.inl e
    · exact Or.inr ⟨Ne.symm e, (mem_filter.1 hu).2⟩
  have := (card_le_card this).trans (card_insert_le _ _)
  omega

/-- `c v` extra copies of every point `v`, at most `d` of them on every line. -/
theorem regular_of_extra (K : Type) [Field K] [Fintype K] (d : ℕ) (c : Pt K → ℕ)
    (hc : ∀ l : Pt K, ∑ u ∈ univ.filter (fun u => orthogonal l u), c u ≤ d)
    (hev : Even ((Fintype.card K ^ 2 + Fintype.card K + 1 + ∑ v, c v) * (Fintype.card K + 1 + d)))
    (big : 3 * (Fintype.card K + 1 + d) * (d + 1) + (∑ v, c v) * (Fintype.card K + 1)
      < (Fintype.card K ^ 2 + Fintype.card K + 1) * d) :
    HasRegular (Fintype.card K + 1 + d) (Fintype.card K ^ 2 + Fintype.card K + 1 + ∑ v, c v) := by
  set q := Fintype.card K with hq
  let w : Pt K → ℕ := fun v => 1 + c v
  let H := copy (brown K) w
  have : DecidableRel H.Adj := Classical.decRel _
  have cardW : Fintype.card (Σ v, Fin (w v)) = q ^ 2 + q + 1 + ∑ v, c v := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, w, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    rw [card_pt]
  have degH : ∀ x : Σ v, Fin (w v), dg H x = (brown K).degree x.1 + ∑ u ∈ (brown K).neighborFinset x.1, c u := by
    intro x
    rw [dg_eq, degree_copy]
    simp only [w, sum_add_distrib, sum_const, smul_eq_mul, mul_one,
      SimpleGraph.card_neighborFinset_eq_degree]
  have load : ∀ v, ∑ u ∈ (brown K).neighborFinset v, c u ≤ ∑ u ∈ univ.filter (fun u => orthogonal v u), c u := by
    intro v
    apply sum_le_sum_of_subset
    intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    exact mem_filter.2 ⟨mem_univ _, hu.2⟩
  have total : ∑ v, ∑ u ∈ univ.filter (fun u => orthogonal v u), c u = (∑ v, c v) * (q + 1) := by
    simp_rw [sum_filter]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, ← card_line K u]
    congr 2; ext v; simp only [mem_filter, mem_univ, true_and]; exact orthogonal_comm
  have spare : (q ^ 2 + q + 1) * d ≤ (∑ v, c v) * (q + 1) + ∑ x, (q + 1 + d - dg H x) := by
    have h1 : ∑ v : Pt K, d ≤ ∑ v : Pt K, (∑ u ∈ univ.filter (fun u => orthogonal v u), c u
        + ∑ i : Fin (w v), (q + 1 + d - dg H ⟨v, i⟩)) := by
      refine sum_le_sum fun v _ => ?_
      have h2 : q + 1 + d - dg H ⟨v, ⟨0, by simp only [w]; omega⟩⟩ ≤ ∑ i : Fin (w v), (q + 1 + d - dg H ⟨v, i⟩) :=
        single_le_sum (f := fun i : Fin (w v) => q + 1 + d - dg H ⟨v, i⟩) (fun _ _ => Nat.zero_le _) (mem_univ _)
      rw [degH] at h2
      have h3 := load v
      have h4 := degree_brown K v
      simp only at h2
      omega
    rw [sum_const, card_univ, smul_eq_mul, card_pt, sum_add_distrib, total, ← hq] at h1
    rw [Fintype.sum_sigma]
    exact h1
  obtain ⟨G, hG, hr⟩ := exists_regular H (q + 1 + d) (d + 1)
    (fun x => by rw [degH]; exact Nat.add_le_add (degree_brown K x.1) ((load x.1).trans (hc x.1)))
    (fun x => by rw [degH]; have := le_degree_brown K x.1; omega)
    (by rw [cardW]; exact hev) (by omega)
  refine ⟨_, inferInstance, G, Classical.decRel _, DiamTwo.mono hG ?_, cardW, fun x => by rw [← dg_eq]; exact hr x⟩
  exact diamTwo_copy _ w (diamTwo_brown K) (brown_no_isolated K) (fun v => by simp only [w]; omega)

/-- Parity is arranged by leaving out one copy, or by adding one when there are none. -/
theorem regular_of_extra' (K : Type) [Field K] [Fintype K] (d : ℕ) (hd : 1 ≤ d) (c : Pt K → ℕ)
    (hc : ∀ l : Pt K, ∑ u ∈ univ.filter (fun u => orthogonal l u), c u ≤ d)
    (big : 3 * (Fintype.card K + 1 + d) * (d + 1) + (∑ v, c v + 1) * (Fintype.card K + 1)
      < (Fintype.card K ^ 2 + Fintype.card K + 1) * d) :
    ∃ n, Fintype.card K ^ 2 + Fintype.card K + ∑ v, c v ≤ n ∧ HasRegular (Fintype.card K + 1 + d) n := by
  set q := Fintype.card K with hq
  by_cases hev : Even ((q ^ 2 + q + 1 + ∑ v, c v) * (q + 1 + d))
  · exact ⟨_, by rw [← hq]; omega, regular_of_extra K d c hc hev (by rw [← hq]; nlinarith)⟩
  have hod : ∀ a b, ¬ Even ((a + 1) * b) → Even (a * b) ∧ Even ((a + 2) * b) := by
    intro a b h
    rw [Nat.even_mul, not_or, Nat.even_add_one, not_not] at h
    exact ⟨h.1.mul_right _, (h.1.add even_two).mul_right _⟩
  by_cases h0 : ∃ v, c v ≠ 0
  · obtain ⟨v, hv⟩ := h0
    let c' := Function.update c v (c v - 1)
    have le : ∀ u, c' u ≤ c u := by
      intro u; by_cases h : u = v
      · subst h; simp [c']
      · simp [c', h]
    have s : ∑ u, c' u + 1 = ∑ u, c u := by
      rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ c (mem_univ v)]
      have : ∑ u ∈ univ.erase v, c' u = ∑ u ∈ univ.erase v, c u :=
        sum_congr rfl fun u hu => by simp [c', ne_of_mem_erase hu]
      rw [this]; simp only [c', Function.update_self]; omega
    rw [← s] at hev big ⊢
    refine ⟨_, ?_, regular_of_extra K d c' (fun l => (sum_le_sum fun u _ => le u).trans (hc l)) ?_ ?_⟩
    · rw [← hq]; omega
    · have := (hod (q ^ 2 + q + 1 + ∑ u, c' u) (q + 1 + d) (by convert hev using 2)).1
      rw [← hq]; exact this
    · rw [← hq]; nlinarith
  · push Not at h0
    have z : ∑ u, c u = 0 := sum_eq_zero fun u _ => h0 u
    rw [z] at hev big ⊢
    obtain ⟨v⟩ : Nonempty (Pt K) := Fintype.card_pos_iff.1 (by rw [card_pt]; omega)
    let c' : Pt K → ℕ := fun u => if u = v then 1 else 0
    have s : ∑ u, c' u = 1 := by simp [c']
    refine ⟨_, ?_, regular_of_extra K d c' (fun l => ?_) ?_ ?_⟩
    · rw [← hq]; omega
    · exact (sum_le_sum_of_subset (subset_univ _)).trans (s.le.trans hd)
    · rw [s, ← hq]
      exact (hod (q ^ 2 + q) (q + 1 + d) (by convert hev using 2)).2
    · rw [s, ← hq]; linarith

/-- The parabolas as extra copies. -/
theorem regular_of_choice (K : Type) [Field K] [Fintype K] (m d : ℕ) (hd : 1 ≤ d) (f : Fin m → K)
    (hf : ∀ l : Pt K, ∑ i, meet K l (f i) ≤ d)
    (big : 3 * (Fintype.card K + 1 + d) * (d + 1) + (Fintype.card K * m + 1) * (Fintype.card K + 1)
      < (Fintype.card K ^ 2 + Fintype.card K + 1) * d) :
    ∃ n, Fintype.card K ^ 2 + Fintype.card K + Fintype.card K * m ≤ n ∧
      HasRegular (Fintype.card K + 1 + d) n := by
  let T : Fin m → Finset (Pt K) := fun i => univ.image (par K (f i))
  let c : Pt K → ℕ := fun v => ∑ i, if v ∈ T i then 1 else 0
  have s : ∑ v, c v = Fintype.card K * m := by
    simp only [c]
    rw [sum_comm]
    have : ∀ i ∈ (univ : Finset (Fin m)), (∑ v : Pt K, if v ∈ T i then 1 else 0) = Fintype.card K := by
      intro i _
      rw [← card_filter, filter_mem_eq_inter, univ_inter, card_image_of_injective _ (par_inj K _), card_univ]
    rw [sum_congr rfl this]
    simp [mul_comm]
  have := regular_of_extra' K d hd c (fun l => by
    refine le_trans ?_ (hf l)
    simp only [c]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← card_filter]
    unfold meet
    rw [← card_image_of_injective _ (par_inj K (f i))]
    apply card_le_card
    intro u hu
    simp only [mem_filter, T, mem_image, mem_univ, true_and] at hu ⊢
    obtain ⟨h1, y, rfl⟩ := hu
    exact ⟨y, h1, rfl⟩) (by rw [s]; exact big)
  rw [s] at this
  exact this

theorem log_bound (x : ℝ) (hx : 16 ≤ x) : 2.77 ≤ log (x + 1) := by
  have h1 : log 16 ≤ log (x + 1) := log_le_log (by norm_num) (by linarith)
  have h2 : log (16 : ℝ) = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  have := log_two_gt_d9
  linarith

/-- The number of spare links is large enough as soon as `16 ≤ q` and `1 ≤ d ≤ q`. -/
theorem numerics (q d m : ℕ) (hq : 16 ≤ q) (h1 : 1 ≤ d) (h2 : d ≤ q)
    (hm : m = ⌊(d : ℝ) - 2 * √((d : ℝ) * log (q + 1))⌋₊) :
    3 * (q + 1 + d) * (d + 1) + (q * m + 1) * (q + 1) < (q ^ 2 + q + 1) * d := by
  have hq' : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have h1' : (1 : ℝ) ≤ d := by exact_mod_cast h1
  have h2' : (d : ℝ) ≤ q := by exact_mod_cast h2
  have L := log_bound q hq'
  have key : (13 : ℝ) * d < q * (d - m) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]; push_cast; nlinarith
    have hmr : (m : ℝ) ≤ d - 2 * √((d : ℝ) * log (q + 1)) := by
      rw [hm]; apply Nat.floor_le
      by_contra h
      have := Nat.floor_of_nonpos (not_le.1 h).le
      omega
    have h3 : 13 * (d : ℝ) < q * (2 * √((d : ℝ) * log (q + 1))) := by
      have h4 : (13 * (d : ℝ) / (2 * q)) < √((d : ℝ) * log (q + 1)) := by
        apply lt_sqrt_of_sq_lt
        rw [div_pow, div_lt_iff₀ (by positivity)]
        have h5 : (169 : ℝ) < 4 * q * log (q + 1) := by nlinarith
        have h6 : 169 * (d : ℝ) ≤ 169 * q := by linarith
        have h7 : 169 * (q : ℝ) < 4 * q ^ 2 * log (q + 1) := by nlinarith
        nlinarith
      rw [div_lt_iff₀ (by positivity)] at h4
      linarith
    have h8 : q * (2 * √((d : ℝ) * log (q + 1))) ≤ q * (d - m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have goal : 3 * ((q : ℝ) + 1 + d) * (d + 1) + (q * m + 1) * (q + 1) < (q ^ 2 + q + 1) * d := by
    have a1 : 3 * ((q : ℝ) + 1 + d) * (d + 1) ≤ 6 * (q + 1) * (d + 1) := by nlinarith
    have a2 : (13 * (d : ℝ)) * (q + 1) ≤ q * (d - m) * (q + 1) :=
      mul_le_mul_of_nonneg_right key.le (by linarith)
    have a3 : 6 * ((q : ℝ) + 1) * (d + 1) + (q + 1) ≤ 13 * d * (q + 1) := by nlinarith
    nlinarith
  exact_mod_cast goal

/-- **Theorem 6.1(b).** For every prime power `q ≥ 16` and every `D` with
`q + 2 ≤ D ≤ 2 q + 1` there is a `D`-regular graph with diameter at most two and more than
`q (D - 1 - 2 √((D - 1 - q) log (q + 1)))` vertices. -/
theorem primePow_regular (q D : ℕ) (hq : IsPrimePow q) (h16 : 16 ≤ q) (hD : q + 2 ≤ D) (hD' : D ≤ 2 * q + 1) :
    ∃ n, HasRegular D n ∧ (q : ℝ) * (D - 1 - 2 * √((D - 1 - q) * log (q + 1))) < n := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).1 hq
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype (GaloisField p k) := Fintype.ofFinite _
  have c : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show p ^ k + 1 ≤ D by omega)
  generalize p ^ k = q at *
  have key := choice_field (GaloisField p k) d
  rw [c] at key
  obtain ⟨f, hf⟩ := key
  have num := numerics q d _ h16 (by omega) (by omega) rfl
  obtain ⟨n, hn, hr⟩ := regular_of_choice (GaloisField p k) _ d (by omega) f hf (by rw [c]; exact num)
  rw [c] at hn hr
  refine ⟨n, hr, ?_⟩
  have h8 := Nat.lt_floor_add_one ((d : ℝ) - 2 * √((d : ℝ) * log (q + 1)))
  have ed : (((q + 1 + d : ℕ) : ℝ) - 1 - q) = d := by push_cast; ring
  rw [ed]
  have hn' : ((q ^ 2 + q + q * ⌊(d : ℝ) - 2 * √((d : ℝ) * log (q + 1))⌋₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hn' ⊢
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  nlinarith [mul_lt_mul_of_pos_left h8 hq0]

/-- **All large degrees, regular graphs, from prime gaps.** -/
theorem general_regular (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (gap : PrimeGap θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∃ n, HasRegular D n ∧ (D : ℝ) ^ 2 - (1 + ε) * (D : ℝ) ^ (1 + θ) ≤ n := by
  obtain ⟨x₀, hx⟩ := gap
  have l1 := (isLittleO_log_rpow_atTop hθ).bound (show (0 : ℝ) < (ε / 4) ^ 2 / 2 by positivity)
  have l2 := (tendsto_rpow_atTop hθ).eventually_ge_atTop (6 / ε + 1)
  have l4 := (tendsto_rpow_neg_atTop (show 0 < 1 - θ by linarith)).eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)
  have l3 := ((l1.and l2).and l4).and (Filter.eventually_ge_atTop (max (x₀ + 2) 100))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 l3
  refine ⟨⌈R⌉₊, fun D hD => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ := hR D ((Nat.le_ceil R).trans (by exact_mod_cast hD))
  have D1 : (x₀ : ℝ) + 2 ≤ D := (le_max_left _ _).trans h3
  have D2 : (100 : ℝ) ≤ D := (le_max_right _ _).trans h3
  obtain ⟨p, pp, p1, p2⟩ := hx (D - 2) (by linarith)
  set G : ℝ := (D : ℝ) ^ θ with hG
  have hG0 : 0 < G := rpow_pos_of_pos (by linarith) _
  have logD : 0 ≤ log (D : ℝ) := log_nonneg (by linarith)
  rw [norm_of_nonneg logD, norm_of_nonneg hG0.le] at h1
  have h4 : G ≤ 1 / 4 * D := by
    have h6 : G = (D : ℝ) ^ (-(1 - θ)) * D := by
      rw [hG, ← rpow_add_one (by linarith)]; congr 1; ring
    rw [h6]; exact mul_le_mul_of_nonneg_right h4 (by linarith)
  have g1 : ((D : ℝ) - 2) ^ θ ≤ G := rpow_le_rpow (by linarith) (by linarith) hθ.le
  have hG1 : 1 ≤ G := by have : 0 < 6 / ε := by positivity
                         linarith
  have b1 : (p : ℝ) + 2 ≤ D := by linarith
  have b2 : (D : ℝ) ≤ 2 * p + 1 := by linarith
  have b3 : (16 : ℝ) ≤ p := by linarith
  obtain ⟨n, hn, hb⟩ := primePow_regular p D pp.isPrimePow (by exact_mod_cast b3) (by exact_mod_cast b1)
    (by exact_mod_cast b2)
  refine ⟨n, hn, le_trans ?_ hb.le⟩
  have gap1 : (D : ℝ) - 1 - p ≤ 2 * G := by linarith
  have gap0 : 0 ≤ (D : ℝ) - 1 - p := by linarith
  have pow : (D : ℝ) ^ (1 + θ) = D * G := by rw [rpow_add (by linarith), rpow_one]
  have root : 2 * √(((D : ℝ) - 1 - p) * log (p + 1)) ≤ ε / 2 * G := by
    have a : √(((D : ℝ) - 1 - p) * log (p + 1)) ≤ ε / 4 * G := by
      apply sqrt_le_iff.2
      refine ⟨by positivity, ?_⟩
      have b : log ((p : ℝ) + 1) ≤ log D := log_le_log (by positivity) (by linarith)
      have b0 : 0 ≤ log ((p : ℝ) + 1) := log_nonneg (by linarith)
      calc _ ≤ (2 * G) * ((ε / 4) ^ 2 / 2 * G) := mul_le_mul gap1 (b.trans h1) b0 (by linarith)
        _ = _ := by ring
    linarith
  have three : 3 ≤ ε / 2 * G := by
    have h5 : 6 / ε ≤ G := by linarith
    have := (div_le_iff₀ hε).1 h5
    linarith
  rw [pow]
  set r := 2 * √(((D : ℝ) - 1 - p) * log (p + 1)) with hr
  have r0 : 0 ≤ r := by positivity
  have s1 : (p : ℝ) * r ≤ D * (ε / 2 * G) := mul_le_mul (by linarith) root r0 (by linarith)
  have s2 : ((D : ℝ) - 2 - G) * (D - 1) ≤ p * (D - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have s3 : (D : ℝ) * 3 ≤ D * (ε / 2 * G) := mul_le_mul_of_nonneg_left three (by linarith)
  nlinarith

/-- **Limit of copying.** With `w v ≥ 1` copies of each point and degrees at most `D`, the graph has
at most `D (q² + q + 1) / q` vertices. -/
theorem copying_limit (K : Type) [Field K] [Fintype K] (w : Pt K → ℕ) (hw : ∀ v, 0 < w v) (D : ℕ)
    (hD : ∀ x, dg (copy (brown K) w) x ≤ D) :
    Fintype.card K * Fintype.card (Σ v, Fin (w v)) ≤ D * (Fintype.card K ^ 2 + Fintype.card K + 1) := by
  have h1 : ∀ v, ∑ u ∈ (brown K).neighborFinset v, w u ≤ D := by
    intro v
    have : DecidableRel (copy (brown K) w).Adj := Classical.decRel _
    have h := hD ⟨v, ⟨0, hw v⟩⟩
    rw [dg_eq, degree_copy] at h
    exact h
  have h2 : ∑ v, ∑ u ∈ (brown K).neighborFinset v, w u = ∑ u, w u * (brown K).degree u := by
    have h3 : ∀ v, ∑ u ∈ (brown K).neighborFinset v, w u = ∑ u, if (brown K).Adj v u then w u else 0 := by
      intro v
      rw [← sum_filter]
      congr 1; ext u; simp
    simp_rw [h3]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 2; ext v; simp [(brown K).adj_comm]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc _ = ∑ u, w u * Fintype.card K := by rw [← sum_mul, mul_comm]
    _ ≤ ∑ u, w u * (brown K).degree u := sum_le_sum fun u _ => Nat.mul_le_mul_left _ (le_degree_brown K u)
    _ ≤ ∑ _v : Pt K, D := by rw [← h2]; exact sum_le_sum fun v _ => h1 v
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, card_pt, mul_comm]

end Copies
