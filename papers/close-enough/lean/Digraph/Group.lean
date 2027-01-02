import Digraph.Vectors

/-!
# Destinations for one group of cops

Sections 6 and 7 of Siebertz and Wesolek, for the general moves of `Vectors.lean`.
-/

open Finset

namespace Chase

/-- First-order condition at a minimum of a sum of exponentials over a convex set. -/
lemma first_order {J : Type*} [Fintype J] {K : Set (J → ℝ)} (hK : Convex ℝ K) (c α β : J → ℝ)
    {z y : J → ℝ} (hz : z ∈ K) (hy : y ∈ K)
    (hmin : ∀ f ∈ K, ∑ j, c j * Real.exp (α j - β j * z j) ≤ ∑ j, c j * Real.exp (α j - β j * f j)) :
    ∑ j, c j * β j * Real.exp (α j - β j * z j) * y j ≤
      ∑ j, c j * β j * Real.exp (α j - β j * z j) * z j := by
  set φ : ℝ → ℝ := fun t => ∑ j, c j * Real.exp (α j - β j * (z j + t * (y j - z j))) with hφ
  have hd : HasDerivAt φ (∑ j, c j * (Real.exp (α j - β j * z j) * -(β j * (y j - z j)))) 0 := by
    have : ∀ j ∈ (univ : Finset J), HasDerivAt
        (fun t : ℝ => c j * Real.exp (α j - β j * (z j + t * (y j - z j))))
        (c j * (Real.exp (α j - β j * z j) * -(β j * (y j - z j)))) 0 := by
      intro j _
      have h1 : HasDerivAt (fun t : ℝ => α j - β j * (z j + t * (y j - z j)))
          (-(β j * (1 * (y j - z j)))) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).mul_const (y j - z j)).const_add (z j)).const_mul (β j)).const_sub _
      have h2 := (h1.exp).const_mul (c j)
      simpa using h2
    exact HasDerivAt.fun_sum this
  have hnn : 0 ≤ ∑ j, c j * (Real.exp (α j - β j * z j) * -(β j * (y j - z j))) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => (ne_of_gt ht : t ≠ 0)))
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hmem : (fun j => z j + t * (y j - z j)) ∈ K := by
      have := hK hz hy (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
      convert this using 1
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have h2 := hmin _ hmem
    rw [slope_def_field]
    refine div_nonneg ?_ (by linarith [ht.1])
    simp only [hφ, zero_mul, add_zero]
    linarith
  have e : ∑ j, c j * (Real.exp (α j - β j * z j) * -(β j * (y j - z j))) =
      ∑ j, c j * β j * Real.exp (α j - β j * z j) * z j -
      ∑ j, c j * β j * Real.exp (α j - β j * z j) * y j := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  linarith

/-- How much to leave to the next group. -/
lemma exists_split {J : Type*} [Fintype J] [Nonempty J] (W u : J → ℝ) (hW : ∀ j, 0 < W j)
    (hu : ∀ j, 0 < u j) : ∃ (p : J → ℝ) (a : ℝ), 0 < a ∧ (∀ j, 0 < p j) ∧ ∑ j, p j ^ 2 = 1 ∧
      ∀ j, W j * Real.exp (2 * (u j - p j) / u j) = 4 * u j * a * p j := by
  set K : Set (J → ℝ) := {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j ^ 2 ≤ 1}
  have hKc : IsCompact K := by
    refine (isCompact_univ_pi fun _ : J => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ fun p hp j _ => ⟨hp.1 j, ?_⟩
    · have e : K = (⋂ j, {p : J → ℝ | 0 ≤ p j}) ∩ {p : J → ℝ | ∑ j, p j ^ 2 ≤ 1} := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_iInter]
        exact Iff.rfl
      rw [e]
      exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
        (isClosed_le (by fun_prop) continuous_const)
    · have h1 : p j ^ 2 ≤ 1 := (single_le_sum (f := fun j => p j ^ 2) (fun i _ => sq_nonneg _)
        (mem_univ j)).trans hp.2
      nlinarith [hp.1 j]
  have hKv : Convex ℝ K := by
    intro p hp q hq s t hs ht h
    refine ⟨fun j => ?_, ?_⟩
    · have := hp.1 j; have := hq.1 j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
    · calc ∑ j, (s • p + t • q) j ^ 2 ≤ ∑ j, (s * p j ^ 2 + t * q j ^ 2) := by
            refine sum_le_sum fun j _ => ?_
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have : t = 1 - s := by linarith
            subst this
            nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (p j - q j))]
        _ = s * ∑ j, p j ^ 2 + t * ∑ j, q j ^ 2 := by rw [sum_add_distrib, mul_sum, mul_sum]
        _ ≤ 1 := by nlinarith [hp.2, hq.2]
  obtain ⟨p, hp, hmin⟩ := hKc.exists_isMinOn
    (f := fun p : J → ℝ => ∑ j, W j * Real.exp (2 - 2 / u j * p j))
    ⟨0, fun j => le_rfl, by simp⟩ (by fun_prop)
  set s : J → ℝ := fun j => W j * (2 / u j) * Real.exp (2 - 2 / u j * p j) with hs
  have hspos : ∀ j, 0 < s j := fun j => by have := hW j; have := hu j; simp only [hs]; positivity
  set l : ℝ := √(∑ j, s j ^ 2) with hl
  have hS : 0 < ∑ j, s j ^ 2 := sum_pos (fun j _ => pow_pos (hspos j) 2) univ_nonempty
  have hlpos : 0 < l := Real.sqrt_pos.2 hS
  have hl2 : l ^ 2 = ∑ j, s j ^ 2 := Real.sq_sqrt hS.le
  have hunit : ∑ j, (s j / l) ^ 2 = 1 := by
    simp only [div_pow]; rw [← sum_div, ← hl2, div_self (by positivity)]
  have hfo := first_order hKv W (fun _ => 2) (fun j => 2 / u j) hp (y := fun j => s j / l)
    ⟨fun j => (div_pos (hspos j) hlpos).le, hunit.le⟩ fun f hf => hmin hf
  have h1 : ∑ j, W j * (2 / u j) * Real.exp (2 - 2 / u j * p j) * (s j / l) = l := by
    have : ∀ j, W j * (2 / u j) * Real.exp (2 - 2 / u j * p j) * (s j / l) = s j ^ 2 / l := fun j => by
      simp only [hs]; ring
    simp only [this]
    rw [← sum_div, ← hl2]; field_simp
  have hpe : ∀ j, p j = s j / l := by
    have h2 : ∑ j, (p j - s j / l) ^ 2 ≤ 0 := by
      have e : ∑ j, (p j - s j / l) ^ 2 = ∑ j, p j ^ 2 - 2 / l * ∑ j, s j * p j + ∑ j, (s j / l) ^ 2 := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
      have h3 : l ≤ ∑ j, s j * p j := by rw [h1] at hfo; exact hfo
      have h4 : 2 ≤ 2 / l * ∑ j, s j * p j := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlpos]; linarith
      rw [e, hunit]; linarith [hp.2]
    intro j
    have h3 := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (p j - s j / l)).1
      (le_antisymm h2 (sum_nonneg fun j _ => sq_nonneg _)) j (mem_univ j)
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h3)
  refine ⟨p, l / 8, by positivity, fun j => by rw [hpe j]; exact div_pos (hspos j) hlpos, ?_, fun j => ?_⟩
  · rw [← hunit]; exact sum_congr rfl fun j _ => by rw [hpe j]
  · have h5 : p j * l = s j := by rw [hpe j]; field_simp
    have hu' := (hu j).ne'
    have h6 : 2 * (u j - p j) / u j = 2 - 2 / u j * p j := by field_simp
    rw [h6]
    calc W j * Real.exp (2 - 2 / u j * p j) = s j * u j / 2 := by simp only [hs]; field_simp
      _ = 4 * u j * (l / 8) * p j := by rw [← h5]; ring

/-- Decrease of one entry of the table. -/
lemma entry {W u p a g w : ℝ} (hu : 0 < u) (hp : 0 < p) (ha : 0 < a)
    (h1 : W * Real.exp (2 * (u - p) / u) = 4 * u * a * p)
    (hw : w = p * Real.exp ((u - g) / (4 * u))) :
    a * (4 * (p ^ 2 - u ^ 2) + w * (g - u) + 2 * u * (√u - √w) ^ 2) ≤
      W - W * Real.exp ((8 * (u - p) + (u - g)) / (4 * u)) := by
  have hwpos : 0 < w := by rw [hw]; positivity
  have e1 : W * Real.exp ((8 * (u - p) + (u - g)) / (4 * u)) = 4 * u * a * w := by
    have : (8 * (u - p) + (u - g)) / (4 * u) = 2 * (u - p) / u + (u - g) / (4 * u) := by
      field_simp; ring
    rw [this, Real.exp_add, ← mul_assoc, h1, hw]; ring
  have e2 : 4 * u * a * p + 8 * a * p * (p - u) ≤ W := by
    have h2 : W = 4 * u * a * p * Real.exp (2 * (p - u) / u) := by
      rw [← h1, mul_assoc, ← Real.exp_add]
      have : 2 * (u - p) / u + 2 * (p - u) / u = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    rw [h2]
    have h3 := Real.add_one_le_exp (2 * (p - u) / u)
    have h4 : 4 * u * a * p * (2 * (p - u) / u + 1) ≤ 4 * u * a * p * Real.exp (2 * (p - u) / u) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 4 * u * a * p * (2 * (p - u) / u + 1) = 4 * u * a * p + 8 * a * p * (p - u) := by
      field_simp; ring
    linarith
  set U := √u
  set P := √p
  set Q := √w
  have hU : U ^ 2 = u := Real.sq_sqrt hu.le
  have hP : P ^ 2 = p := Real.sq_sqrt hp.le
  have hQ : Q ^ 2 = w := Real.sq_sqrt hwpos.le
  have hU0 : 0 < U := Real.sqrt_pos.2 hu
  have hP0 : 0 < P := Real.sqrt_pos.2 hp
  have hQ0 : 0 < Q := Real.sqrt_pos.2 hwpos
  -- second change, with the square
  have e3 : w * (g - u) + 4 * u * (P - Q) ^ 2 ≤ 4 * u * (p - w) := by
    set ρ := Real.exp ((g - u) / (8 * u)) with hρ
    have hPQ : P = Q * ρ := by
      have h6 : P ^ 2 = (Q * ρ) ^ 2 := by
        rw [hP, mul_pow, hQ, hw, hρ, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        have : (u - g) / (4 * u) + ((2 : ℕ) : ℝ) * ((g - u) / (8 * u)) = 0 := by
          push_cast; field_simp; ring
        rw [this, Real.exp_zero, mul_one]
      exact (pow_left_inj₀ hP0.le (by positivity) two_ne_zero).1 h6
    have h7 : (g - u) / (8 * u) ≤ ρ - 1 := by
      have := Real.add_one_le_exp ((g - u) / (8 * u)); linarith
    have h8 : g - u ≤ 8 * u * (ρ - 1) := by rw [div_le_iff₀ (by positivity)] at h7; linarith
    rw [← hP, ← hQ, hPQ]
    nlinarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg Q)]
  have e4 : 2 * u * (U - Q) ^ 2 ≤ 4 * (p - u) ^ 2 + 4 * u * (P - Q) ^ 2 := by
    have h9 : u * (P - U) ^ 2 ≤ (p - u) ^ 2 := by
      have : (p - u) ^ 2 = (P + U) ^ 2 * (P - U) ^ 2 := by rw [← hP, ← hU]; ring
      rw [this, ← hU]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have h10 : (U - Q) ^ 2 ≤ 2 * (P - U) ^ 2 + 2 * (P - Q) ^ 2 := by nlinarith [sq_nonneg (2 * P - U - Q)]
    nlinarith [mul_le_mul_of_nonneg_left h10 hu.le]
  rw [e1]
  have e5 : 4 * (p ^ 2 - u ^ 2) + w * (g - u) + 2 * u * (U - Q) ^ 2 ≤ 8 * p * (p - u) + 4 * u * (p - w) := by
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left e5 ha.le]

variable {V : ℕ → Type} [∀ m, Fintype (V m)] {E : ∀ m, V (m + 1) → V m → Prop}

/-- One destination that works for all positions of the robber. -/
lemma step [Nonempty (V 0)] {m : ℕ} [Nonempty (V m)] (hlast : ∀ (x : V m) j, Last E m x j)
    {u : V 0 → ℝ} (hu : ∀ j, 0 < u j) (hu1 : ∑ j, u j ^ 2 ≤ 1) (W : V m → V 0 → ℝ)
    (hW : ∀ x j, 0 < W x j) : ∃ (b : V m) (p g : V m → V 0 → ℝ), (∀ x j, 0 < p x j) ∧
      (∀ x, ∑ j, p x j ^ 2 = 1) ∧ (∀ x, g x ∈ H E m x b) ∧
      ∑ x, ∑ j, W x j * Real.exp ((8 * (u j - p x j) + (u j - g x j)) / (4 * u j)) ≤
        ∑ x, ∑ j, W x j := by
  choose p a ha hp hp1 hpa using fun x => exists_split (W x) u (hW x) hu
  have hbest : ∀ x b : V m, ∃ g ∈ H E m x b, ∀ f ∈ H E m x b,
      dot (fun j => p x j * Real.exp ((u j - g j) / (4 * u j))) f ≤
        dot (fun j => p x j * Real.exp ((u j - g j) / (4 * u j))) g := by
    intro x b
    obtain ⟨g, hg, hmin⟩ := (H_compact (E := E) m x b).exists_isMinOn
      (f := fun g : V 0 → ℝ => ∑ j, p x j * (4 * u j) * Real.exp (1 / 4 - 1 / (4 * u j) * g j))
      ⟨0, H_zero m x b⟩ (by fun_prop)
    refine ⟨g, hg, fun f hf => ?_⟩
    have := first_order (H_convex m x b) (fun j => p x j * (4 * u j)) (fun _ => 1 / 4)
      (fun j => 1 / (4 * u j)) hg hf fun f hf => hmin hf
    have e : ∀ j, p x j * (4 * u j) * (1 / (4 * u j)) * Real.exp (1 / 4 - 1 / (4 * u j) * g j) =
        p x j * Real.exp ((u j - g j) / (4 * u j)) := fun j => by
      have := (hu j).ne'
      have h : 1 / 4 - 1 / (4 * u j) * g j = (u j - g j) / (4 * u j) := by field_simp
      rw [h]; field_simp
    simp only [e] at this
    exact this
  choose g hg hopt using hbest
  set w : V m → V m → V 0 → ℝ := fun x b j => p x j * Real.exp ((u j - g x b j) / (4 * u j)) with hw
  have hwpos : ∀ x b j, 0 < w x b j := fun x b j => mul_pos (hp x j) (Real.exp_pos _)
  set D : V m → V m → ℝ := fun x b => ∑ j, W x j -
    ∑ j, W x j * Real.exp ((8 * (u j - p x j) + (u j - g x b j)) / (4 * u j)) with hD
  -- one row
  have row : ∀ x b, a x * (dot (w x b) (g x b) - ∑ j, u j * w x b j +
      ∑ j, 2 * u j * (√(u j) - √(w x b j)) ^ 2) ≤ D x b := by
    intro x b
    have h1 : ∑ j, a x * (4 * (p x j ^ 2 - u j ^ 2) + w x b j * (g x b j - u j) +
        2 * u j * (√(u j) - √(w x b j)) ^ 2) ≤ D x b := by
      simp only [hD]; rw [← sum_sub_distrib]
      exact sum_le_sum fun j _ => entry (hu j) (hp x j) (ha x) (hpa x j) rfl
    refine le_trans ?_ h1
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (ha x).le
    have h2 : ∑ j, (4 * (p x j ^ 2 - u j ^ 2) + w x b j * (g x b j - u j) +
        2 * u j * (√(u j) - √(w x b j)) ^ 2) = 4 * (∑ j, p x j ^ 2 - ∑ j, u j ^ 2) +
        (dot (w x b) (g x b) - ∑ j, u j * w x b j) + ∑ j, 2 * u j * (√(u j) - √(w x b j)) ^ 2 := by
      rw [dot, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h2, hp1 x]; linarith
  -- both orders together
  have both : ∀ x b, 0 ≤ a b * D x b + a x * D b x := by
    intro x b
    set s := w x b
    set t := w b x
    have hs : ∀ j, 0 < s j := hwpos x b
    have ht : ∀ j, 0 < t j := hwpos b x
    have h1 := product x b (hlast b) (hlast x) hs ht (hopt x b) (hopt b x)
    set M := dot s (g x b)
    set M' := dot t (g b x)
    have hM : 0 ≤ M := sum_nonneg fun j _ => mul_nonneg (hs j).le (H_box (hg x b) j).1
    have hM' : 0 ≤ M' := sum_nonneg fun j _ => mul_nonneg (ht j).le (H_box (hg b x) j).1
    set q : ℝ := ∑ j, u j * (√(s j) * √(t j)) with hq
    have hq0 : 0 ≤ q := sum_nonneg fun j _ => mul_nonneg (hu j).le (by positivity)
    have h2 : q ^ 2 ≤ dot s t := by
      calc q ^ 2 ≤ (∑ j, u j ^ 2) * ∑ j, (√(s j) * √(t j)) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ 1 * ∑ j, (√(s j) * √(t j)) ^ 2 :=
            mul_le_mul_of_nonneg_right hu1 (sum_nonneg fun j _ => sq_nonneg _)
        _ = dot s t := by
            rw [one_mul, dot]
            refine sum_congr rfl fun j _ => ?_
            rw [mul_pow, Real.sq_sqrt (hs j).le, Real.sq_sqrt (ht j).le]
    have h3 : 2 * q ≤ M + M' := by
      nlinarith [sq_nonneg (M - M'), abs_nonneg (M + M')]
    have h4 : 0 ≤ (M - ∑ j, u j * s j + ∑ j, 2 * u j * (√(u j) - √(s j)) ^ 2) +
        (M' - ∑ j, u j * t j + ∑ j, 2 * u j * (√(u j) - √(t j)) ^ 2) := by
      have h5 : 0 ≤ ∑ j, u j * (√(s j) + √(t j) - 2 * √(u j)) ^ 2 :=
        sum_nonneg fun j _ => mul_nonneg (hu j).le (sq_nonneg _)
      have h6 : ∑ j, u j * (√(s j) + √(t j) - 2 * √(u j)) ^ 2 = 2 * q - ∑ j, u j * s j - ∑ j, u j * t j +
          ∑ j, 2 * u j * (√(u j) - √(s j)) ^ 2 + ∑ j, 2 * u j * (√(u j) - √(t j)) ^ 2 := by
        rw [hq, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        have a1 := Real.sq_sqrt (hs j).le
        have a2 := Real.sq_sqrt (ht j).le
        linear_combination (-(u j)) * a1 - u j * a2
      linarith
    have r1 := mul_le_mul_of_nonneg_left (row x b) (ha b).le
    have r2 := mul_le_mul_of_nonneg_left (row b x) (ha x).le
    have r3 := mul_nonneg (mul_nonneg (ha x).le (ha b).le) h4
    linarith
  obtain ⟨b, hb⟩ : ∃ b, 0 ≤ ∑ x, D x b := by
    by_contra hno
    push Not at hno
    have h1 : ∑ b, a b * ∑ x, D x b < 0 := by
      have : ∑ b : V m, a b * ∑ x, D x b < ∑ _b : V m, (0 : ℝ) :=
        sum_lt_sum_of_nonempty univ_nonempty fun b _ => mul_neg_of_pos_of_neg (ha b) (hno b)
      simpa using this
    have h2 : 0 ≤ ∑ b, ∑ x, (a b * D x b + a x * D b x) :=
      sum_nonneg fun b _ => sum_nonneg fun x _ => both x b
    have h3 : ∑ b, ∑ x, (a b * D x b + a x * D b x) = 2 * ∑ b, a b * ∑ x, D x b := by
      simp only [sum_add_distrib, ← mul_sum]
      rw [sum_comm (f := fun b x => a x * D b x)]
      simp only [← mul_sum]
      ring
    linarith
  refine ⟨b, p, fun x => g x b, hp, hp1, fun x => hg x b, ?_⟩
  simp only [hD, sum_sub_distrib] at hb
  linarith

/-- Destinations for `k` cops. -/
lemma batch [Nonempty (V 0)] {m : ℕ} [Nonempty (V m)] (hlast : ∀ (x : V m) j, Last E m x j)
    {u : V 0 → ℝ} (hu : ∀ j, 0 < u j) (hu1 : ∑ j, u j ^ 2 ≤ 1) {L : ℝ}
    (hL : (Fintype.card (V m) : ℝ) * Fintype.card (V 0) ≤ Real.exp (2 * L)) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ → V m) (g : ℕ → V m → V 0 → ℝ) (v : V m → V 0 → ℝ),
      (∀ i < k, ∀ x, g i x ∈ H E m x (b i)) ∧ (∀ x j, 0 < v x j) ∧ (∀ x, ∑ j, v x j ^ 2 ≤ 1) ∧
      ∀ x j, (9 * k - 8 * L) * u j ≤ ∑ i ∈ range k, g i x j + 8 * k * v x j := by
  have key : ∀ k : ℕ, ∃ (b : ℕ → V m) (p g : ℕ → V m → V 0 → ℝ),
      (∀ i < k, ∀ x, g i x ∈ H E m x (b i)) ∧ (∀ i < k, ∀ x j, 0 < p i x j) ∧
      (∀ i < k, ∀ x, ∑ j, p i x j ^ 2 = 1) ∧
      ∑ x, ∑ j, Real.exp (∑ i ∈ range k, (8 * (u j - p i x j) + (u j - g i x j)) / (4 * u j)) ≤
        Real.exp (2 * L) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨b⟩ := ‹Nonempty (V m)›
      refine ⟨fun _ => b, fun _ _ _ => 0, fun _ _ _ => 0, by simp, by simp, by simp, ?_⟩
      simpa using hL
    | succ k ih =>
      obtain ⟨b, p, g, h1, h2, h3, h4⟩ := ih
      obtain ⟨b', p', g', h5, h6, h7, h8⟩ := step hlast hu hu1 _ fun x j => Real.exp_pos
        (∑ i ∈ range k, (8 * (u j - p i x j) + (u j - g i x j)) / (4 * u j))
      refine ⟨Function.update b k b', Function.update p k p', Function.update g k g', ?_, ?_, ?_, ?_⟩
      · intro i hi x
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [Function.update_of_ne h.ne, Function.update_of_ne h.ne]; exact h1 i h x
        · simpa using h7 x
      · intro i hi x
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [Function.update_of_ne h.ne]; exact h2 i h x
        · simpa using h5 x
      · intro i hi x
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [Function.update_of_ne h.ne]; exact h3 i h x
        · simpa using h6 x
      · refine le_trans (le_of_eq ?_) (h8.trans h4)
        refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
        rw [sum_range_succ, Real.exp_add, Function.update_self, Function.update_self]
        congr 2
        refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (mem_range.1 hi).ne, Function.update_of_ne (mem_range.1 hi).ne]
  obtain ⟨b, p, g, h1, h2, h3, h4⟩ := key k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨b, g, fun x j => (∑ i ∈ range k, p i x j) / k, h1, fun x j => ?_, fun x => ?_, fun x j => ?_⟩
  · exact div_pos (sum_pos (fun i hi => h2 i (mem_range.1 hi) x j) (by simpa using hk.ne')) hk'
  · have h5 : ∑ j, (∑ i ∈ range k, p i x j) ^ 2 ≤ k * k := by
      calc ∑ j, (∑ i ∈ range k, p i x j) ^ 2 ≤ ∑ j, (k : ℝ) * ∑ i ∈ range k, p i x j ^ 2 := by
            refine sum_le_sum fun j _ => ?_
            simpa using sq_sum_le_card_mul_sum_sq (s := range k) (f := fun i => p i x j)
        _ = k * ∑ i ∈ range k, ∑ j, p i x j ^ 2 := by rw [← mul_sum, sum_comm]
        _ = k * k := by rw [sum_congr rfl fun i hi => h3 i (mem_range.1 hi) x]; simp
    simp only [div_pow]
    rw [← sum_div, div_le_one (by positivity)]
    linarith [sq (k : ℝ)]
  · have h5 : Real.exp (∑ i ∈ range k, (8 * (u j - p i x j) + (u j - g i x j)) / (4 * u j)) ≤
        Real.exp (2 * L) :=
      ((single_le_sum (f := fun j => Real.exp (∑ i ∈ range k, (8 * (u j - p i x j) + (u j - g i x j)) /
        (4 * u j))) (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans
        (single_le_sum (f := fun x => ∑ j, Real.exp (∑ i ∈ range k, (8 * (u j - p i x j) +
          (u j - g i x j)) / (4 * u j))) (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
          (mem_univ x))).trans h4
    rw [Real.exp_le_exp, ← sum_div, div_le_iff₀ (by linarith [hu j])] at h5
    have h6 : ∑ i ∈ range k, (8 * (u j - p i x j) + (u j - g i x j)) =
        9 * k * u j - 8 * ∑ i ∈ range k, p i x j - ∑ i ∈ range k, g i x j := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      ring
    rw [h6] at h5
    have h7 : 8 * (k : ℝ) * ((∑ i ∈ range k, p i x j) / k) = 8 * ∑ i ∈ range k, p i x j := by
      field_simp
    rw [h7]; linarith

end Chase
