import UniformPaths.Main

/-!
# Large diameter: integral eigenvalues with a three-term recurrence

In a Q-polynomial distance-regular graph the eigenvalues, in the right order, satisfy
`θ (i-1) + θ (i+1) = p θ i + r` (Leonard). If they are integers and `p` is not `2` or `-2`, the
diameter is at most `2 log₂ (2k) + 3`, so all but finitely many of these graphs have a Hamilton
cycle.
-/

open Finset Classical

namespace UniformPaths

/-- Growth: a sequence of integers with `|e t + e (t+2)| ≥ 3 |e (t+1)|` that does not fall in its
first step at least doubles in each later step. -/
lemma growth (e : ℕ → ℤ) (L : ℕ) (h0 : e 0 ≠ 0) (h1 : |e 0| ≤ |e 1|)
    (h : ∀ t, t + 2 ≤ L → 3 * |e (t + 1)| ≤ |e t + e (t + 2)|) :
    ∀ t, t + 1 ≤ L → |e t| ≤ |e (t + 1)| ∧ (2 : ℤ) ^ t ≤ |e (t + 1)| := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨h1, by simpa using (Int.one_le_abs h0).trans h1⟩
  | succ t ih =>
    intro ht
    obtain ⟨i1, i2⟩ := ih (by omega)
    have h3 := h t (by omega)
    have h4 := abs_add_le (e t) (e (t + 2))
    have h5 : 2 * |e (t + 1)| ≤ |e (t + 1 + 1)| := by
      show 2 * |e (t + 1)| ≤ |e (t + 2)|; linarith
    refine ⟨by linarith [abs_nonneg (e (t + 1))], ?_⟩
    rw [pow_succ]; linarith

/-- **Lemma 4.** -/
theorem diameter_bound {D k : ℕ} (hD : 6 ≤ D) (θ : ℕ → ℤ) (p r : ℚ)
    (hinj : ∀ i j, i ≤ D → j ≤ D → θ i = θ j → i = j) (hk : ∀ i, i ≤ D → |θ i| ≤ k)
    (hrec : ∀ i, i + 2 ≤ D → (θ i : ℚ) + θ (i + 2) = p * θ (i + 1) + r)
    (hp : p ≠ 2) (hp' : p ≠ -2) : 2 ^ ((D - 3) / 2) ≤ 2 * k := by
  set d : ℕ → ℤ := fun i => θ i - θ (i + 1) with hd
  have d0 : ∀ i, i + 1 ≤ D → d i ≠ 0 := by
    intro i hi h
    have := hinj i (i + 1) (by omega) hi (sub_eq_zero.1 h)
    omega
  have dk : ∀ i, i + 1 ≤ D → |d i| ≤ 2 * k := by
    intro i hi
    have h1 := hk i (by omega)
    have h2 := hk (i + 1) hi
    have h3 := abs_sub (θ i) (θ (i + 1))
    simp only [hd]; linarith
  have drec : ∀ i, i + 3 ≤ D → (d i : ℚ) + d (i + 2) = p * d (i + 1) := by
    intro i hi
    have h1 := hrec i (by omega)
    have h2 := hrec (i + 1) (by omega)
    simp only [hd]; push_cast
    have e1 : i + 1 + 2 = i + 2 + 1 := by ring
    have e2 : i + 1 + 1 = i + 2 := by ring
    rw [e1, e2] at h2
    rw [e2]; linarith
  suffices h : (2 : ℤ) ^ ((D - 3) / 2) ≤ 2 * k by exact_mod_cast h
  by_cases hden : p.den = 1
  · -- `p` is an integer
    obtain ⟨q, rfl⟩ : ∃ q : ℤ, p = q := ⟨p.num, (Rat.intCast_num_of_den_eq_one hden).symm⟩
    have drec' : ∀ i, i + 3 ≤ D → d i + d (i + 2) = q * d (i + 1) := by
      intro i hi; exact_mod_cast drec i hi
    have hq2 : q ≠ 2 := by rintro rfl; exact hp (by norm_num)
    have hq2' : q ≠ -2 := by rintro rfl; exact hp' (by norm_num)
    have tel : ∀ i j, θ i - θ (i + j) = ∑ t ∈ range j, d (i + t) := by
      intro i j
      induction j with
      | zero => simp
      | succ j ih => rw [sum_range_succ, ← ih]; simp only [hd]; ring_nf
    have r0 := drec' 0 (by omega)
    have r1 := drec' 1 (by omega)
    have r2 := drec' 2 (by omega)
    have r3 := drec' 3 (by omega)
    norm_num at r0 r1 r2 r3
    by_cases hbig : 3 ≤ |q|
    · -- growth away from the smallest difference
      have gr : ∀ i, i + 3 ≤ D → 3 * |d (i + 1)| ≤ |d i + d (i + 2)| := by
        intro i hi
        rw [drec' i hi, abs_mul]
        exact mul_le_mul_of_nonneg_right hbig (abs_nonneg _)
      obtain ⟨m, hm, hmin⟩ := exists_min_image (range D) (fun i => |d i|) ⟨0, by simp; omega⟩
      rw [mem_range] at hm
      have hmin' : ∀ i, i < D → |d m| ≤ |d i| := fun i hi => hmin i (mem_range.2 hi)
      rcases Nat.lt_or_ge (D - 1 - m) ((D - 3) / 2 + 1) with hc | hc
      · -- go down
        have h := growth (fun t => d (m - t)) m (d0 _ (by omega)) (hmin' _ (by omega)) (by
          intro t ht
          have := gr (m - (t + 2)) (by omega)
          have e1 : m - (t + 2) + 1 = m - (t + 1) := by omega
          have e2 : m - (t + 2) + 2 = m - t := by omega
          rw [e1, e2, add_comm (d _) (d _)] at this
          exact this) ((D - 3) / 2) (by omega)
        exact h.2.trans (dk _ (by omega))
      · have h := growth (fun t => d (m + t)) (D - 1 - m) (d0 _ (by omega)) (hmin' _ (by omega)) (by
          intro t ht
          exact gr (m + t) (by omega)) ((D - 3) / 2) (by omega)
        exact h.2.trans (dk _ (by omega))
    · exfalso
      have hq : q = -1 ∨ q = 0 ∨ q = 1 := by
        push Not at hbig
        have := abs_lt.1 hbig
        omega
      rcases hq with rfl | rfl | rfl
      · have := tel 0 3
        simp only [sum_range_succ, sum_range_zero, zero_add] at this
        have := hinj 0 3 (by omega) (by omega) (by linarith)
        omega
      · have := tel 0 4
        simp only [sum_range_succ, sum_range_zero, zero_add] at this
        have := hinj 0 4 (by omega) (by omega) (by linarith)
        omega
      · have := tel 0 6
        simp only [sum_range_succ, sum_range_zero, zero_add] at this
        have := hinj 0 6 (by omega) (by omega) (by linarith)
        omega
  · -- powers of the denominator divide the middle difference
    have hs2 : 2 ≤ p.den := by have := p.den_pos; omega
    have cop : IsCoprime (p.den : ℤ) p.num := by
      rw [Int.isCoprime_iff_nat_coprime]; simpa using p.reduced.symm
    have drec' : ∀ i, i + 3 ≤ D → (p.den : ℤ) * (d i + d (i + 2)) = p.num * d (i + 1) := by
      intro i hi
      have h := drec i hi
      have hpd : (p.den : ℚ) * p = p.num := by rw [mul_comm]; exact Rat.mul_den_eq_num p
      have : (p.den : ℚ) * (d i + d (i + 2)) = p.num * d (i + 1) := by rw [h, ← hpd]; ring
      exact_mod_cast this
    have dv : ∀ j i, j ≤ i → i + j + 1 ≤ D → (p.den : ℤ) ^ j ∣ d i := by
      intro j
      induction j with
      | zero => intro i _ _; simp
      | succ j ih =>
        intro i h1 h2
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        have a1 := ih i' (by omega) (by omega)
        have a2 := ih (i' + 2) (by omega) (by omega)
        have h3 : (p.den : ℤ) ^ (j + 1) ∣ p.num * d (i' + 1) := by
          rw [← drec' i' (by omega), pow_succ, mul_comm]
          exact mul_dvd_mul_left _ (dvd_add a1 a2)
        exact (cop.pow_left).dvd_of_dvd_mul_left h3
    have h1 := dv ((D - 3) / 2) ((D - 3) / 2) le_rfl (by omega)
    have h2 := Int.le_of_dvd (abs_pos.2 (d0 ((D - 3) / 2) (by omega))) ((dvd_abs _ _).2 h1)
    calc (2 : ℤ) ^ ((D - 3) / 2) ≤ (p.den : ℤ) ^ ((D - 3) / 2) :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hs2) _
      _ ≤ _ := h2.trans (dk _ (by omega))

/-- `θ` is an eigenvalue of `G`. -/
def IsEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V) (θ : ℝ) : Prop :=
  ∃ f : V → ℝ, f ≠ 0 ∧ ∀ x, (∑ y, if G.Adj x y then f y else 0) = θ * f x

lemma eigenvalue_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hk : G.IsRegularOfDegree k) {θ : ℝ} (h : IsEigenvalue G θ) : |θ| ≤ k := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hf
  obtain ⟨x, -, hx⟩ := exists_max_image univ (fun x => |f x|) ⟨z, mem_univ z⟩
  have hpos : 0 < |f x| := (abs_pos.2 hz).trans_le (hx z (mem_univ z))
  have h1 : |θ| * |f x| ≤ k * |f x| := by
    rw [← abs_mul, ← he x, ← sum_row hk _ x]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    split_ifs
    · exact hx y (mem_univ y)
    · simp
  exact le_of_mul_le_mul_right h1 hpos

/-- The eigenvalues `θ 0, …, θ D` of `G` are distinct integers with a three-term recurrence whose
constant `p` is not `2` or `-2`. -/
def IntegralRecurrence {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∃ (θ : ℕ → ℤ) (p r : ℚ), (∀ i, i ≤ D → IsEigenvalue G (θ i)) ∧
    (∀ i j, i ≤ D → j ≤ D → θ i = θ j → i = j) ∧
    (∀ i, i + 2 ≤ D → (θ i : ℚ) + θ (i + 2) = p * θ (i + 1) + r) ∧ p ≠ 2 ∧ p ≠ -2

lemma pow_le_of_two_pow (m : ℕ) :
    ∃ D₀ : ℕ, ∀ D k : ℕ, D₀ ≤ D → 2 ^ ((D - 3) / 2) ≤ 2 * k → D ^ m ≤ k := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt m (show (1 : ℝ) < 2 by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * 6 ^ m) by positivity))
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨2 * u₀ + 5, fun D k hD hk => ?_⟩
  set u := (D - 3) / 2 with hu
  have hu1 : u₀ ≤ u := by omega
  have hu2 : 1 ≤ u := by omega
  have hDu : D ≤ 6 * u := by omega
  have h1 := hu₀ u hu1
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  have h2 : 4 * (6 * u) ^ m ≤ 2 ^ u := by
    have : (4 : ℝ) * (6 * u) ^ m ≤ 2 ^ u := by rw [mul_pow]; linarith
    exact_mod_cast this
  have h3 : D ^ m ≤ (6 * u) ^ m := Nat.pow_le_pow_left hDu m
  omega

/-- **Large diameter.** All but finitely many distance-regular graphs, of any diameter, whose
eigenvalues are integers with a three-term recurrence and `p ≠ ±2` have a Hamilton cycle. -/
theorem distanceRegular_hamiltonian_of_recurrence {a b : ℕ} (h1 : SpectralHam a b)
    (h2 : SpectralHamBip a b) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (D : ℕ),
      DistanceRegular G → (∀ x y, G.dist x y ≤ D) → IntegralRecurrence G D →
      N ≤ Fintype.card V → G.IsHamiltonian := by
  obtain ⟨m, N₁, -, H₁⟩ := distanceRegular_hamiltonian h1 h2
  obtain ⟨D₀, hD₀⟩ := pow_le_of_two_pow m
  obtain ⟨N₂, H₂⟩ := distanceRegular_hamiltonian_fixed_diameter h1 h2 (max D₀ 6)
  refine ⟨max N₁ N₂, fun V _ _ G D hdr hD hrec hN => ?_⟩
  by_cases hsmall : D ≤ max D₀ 6
  · exact H₂ V G hdr (fun x y => (hD x y).trans hsmall) ((le_max_right _ _).trans hN)
  · push Not at hsmall
    obtain ⟨k, hk⟩ := hdr.regular
    obtain ⟨θ, p, r, he, hinj, hr, hp, hp'⟩ := hrec
    have hb := diameter_bound (k := k) ((le_max_right D₀ 6).trans hsmall.le) θ p r hinj
      (fun i hi => by
        have := eigenvalue_le hk (he i hi)
        exact_mod_cast this) hr hp hp'
    exact H₁ V G k D hdr hk hD (hD₀ D k ((le_max_left D₀ 6).trans hsmall.le) hb)
      ((le_max_left _ _).trans hN)

end UniformPaths
