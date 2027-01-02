import Mathlib

/-! Random colours on the parts of a partition with bounded parts of an abelian group are balanced. -/

open Finset

namespace MetricDimension

/-- The centred indicator of a colour. -/
noncomputable def ctr (c a : Fin 3) : ℝ := (if a = c then 1 else 0) - 1 / 3

lemma ctr_sum (c a : Fin 3) : ctr c a + ctr c (a + 1) + ctr c (a + 2) = 0 := by
  fin_cases c <;> fin_cases a <;> simp [ctr, Fin.ext_iff] <;> norm_num

lemma ctr_abs (c a : Fin 3) : |ctr c a| ≤ 1 := by
  unfold ctr; split_ifs <;> rw [abs_le] <;> constructor <;> norm_num

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A factor at a point that the rest does not see averages out. -/
lemma avg_zero (v : V) (c : Fin 3) (R : (V → Fin 3) → ℝ) (hR : ∀ g a, R (Function.update g v a) = R g) :
    ∑ g : V → Fin 3, ctr c (g v) * R g = 0 := by
  have sh : ∀ k : Fin 3, ∑ g : V → Fin 3, ctr c (g v) * R g = ∑ g : V → Fin 3, ctr c (g v + k) * R g := fun k => by
    symm
    refine Fintype.sum_equiv ⟨fun g => Function.update g v (g v + k), fun g => Function.update g v (g v - k),
      fun g => by simp, fun g => by simp⟩ _ _ fun g => ?_
    simp [hR]
  have h1 := sh 1
  have h2 := sh 2
  have h3 : ∑ g : V → Fin 3, (ctr c (g v) + ctr c (g v + 1) + ctr c (g v + 2)) * R g = 0 :=
    sum_eq_zero fun g _ => by rw [ctr_sum, zero_mul]
  simp only [add_mul, sum_add_distrib] at h3
  linarith

lemma avg_two (c : Fin 3) {v w : V} (h : v ≠ w) : ∑ g : V → Fin 3, ctr c (g v) * ctr c (g w) = 0 :=
  avg_zero v c (fun g => ctr c (g w)) fun g a => by simp [Function.update_of_ne h.symm]

lemma avg_four (c d : Fin 3) {v w v' w' : V} (h1 : v ≠ w) (h2 : v ≠ v') (h3 : v ≠ w') :
    ∑ g : V → Fin 3, ctr c (g v) * (ctr d (g w) * ctr c (g v') * ctr d (g w')) = 0 :=
  avg_zero v c (fun g => ctr d (g w) * ctr c (g v') * ctr d (g w')) fun g a => by
    simp [Function.update_of_ne h1.symm, Function.update_of_ne h2.symm, Function.update_of_ne h3.symm]

end

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The number of `y` with colour `c` such that `a - y` has colour `d`. -/
def pairs (f : G → Fin 3) (c d : Fin 3) (a : G) : ℕ := (univ.filter fun y => f y = c ∧ f (a - y) = d).card

theorem balance (N : ℕ) (part : G → G) (hN : ∀ v, (univ.filter fun x => part x = v).card ≤ N) :
    ∃ g : G → Fin 3, (∀ c, (((univ.filter fun x => g (part x) = c).card : ℝ) - Fintype.card G / 3) ^ 2 ≤
        100 * N * Fintype.card G) ∧
      ∀ c d, ∑ a, ((pairs (fun x => g (part x)) c d a : ℝ) - Fintype.card G / 9) ^ 2 ≤ 100 * N * (Fintype.card G : ℝ) ^ 2 := by
  set n := Fintype.card G with hn
  have n0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  let Ω := G → Fin 3
  let T : ℝ := (Fintype.card Ω : ℝ)
  have T0 : 0 < T := by
    have : 0 < Fintype.card Ω := Fintype.card_pos
    exact Nat.cast_pos.mpr this
  let u : Fin 3 → Ω → ℝ := fun c g => ∑ x, ctr c (g (part x))
  let w : Fin 3 → Fin 3 → Ω → G → ℝ := fun c d g a => ∑ y, ctr c (g (part y)) * ctr d (g (part (a - y)))
  have fib : ∀ v, ((univ.filter fun x => part x = v).card : ℝ) ≤ N := fun v => by exact_mod_cast hN v
  have U1 : ∀ c, ∑ g, u c g ^ 2 ≤ T * (N * n) := fun c => by
    have e : ∀ g, u c g ^ 2 = ∑ x, ∑ y, ctr c (g (part x)) * ctr c (g (part y)) := fun g => by
      rw [sq, sum_mul_sum]
    rw [sum_congr rfl fun g _ => e g, sum_comm]
    have b : ∀ x, ∑ g : Ω, ∑ y, ctr c (g (part x)) * ctr c (g (part y)) ≤ T * N := fun x => by
      rw [sum_comm]
      have : ∀ y, ∑ g : Ω, ctr c (g (part x)) * ctr c (g (part y)) ≤ if part y = part x then T else 0 := fun y => by
        split_ifs with h
        · refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun g _ => ?_).trans (by simp [T])
          refine (le_abs_self _).trans ?_
          rw [abs_mul]; exact mul_le_one₀ (ctr_abs _ _) (abs_nonneg _) (ctr_abs _ _)
        · exact (avg_two c fun q => h q.symm).le
      refine (sum_le_sum fun y _ => this y).trans ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (fib _) T0.le
    refine (sum_le_sum fun x _ => b x).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, ← hn]; exact (by ring : _ = T * (N * n)).le
  have W1 : ∀ c d, ∑ g, ∑ a, w c d g a ^ 2 ≤ T * (3 * N * n ^ 2) := fun c d => by
    have e : ∀ g a, w c d g a ^ 2 = ∑ y, ∑ y', ctr c (g (part y)) *
        (ctr d (g (part (a - y))) * ctr c (g (part y')) * ctr d (g (part (a - y')))) := fun g a => by
      rw [sq, sum_mul_sum]
      exact sum_congr rfl fun y _ => sum_congr rfl fun y' _ => by ring
    have b : ∀ a y y', ∑ g : Ω, ctr c (g (part y)) *
        (ctr d (g (part (a - y))) * ctr c (g (part y')) * ctr d (g (part (a - y')))) ≤
        (if part (a - y) = part y then T else 0) + (if part y' = part y then T else 0) +
          (if part (a - y') = part y then T else 0) := fun a y y' => by
      by_cases h : part (a - y) = part y ∨ part y' = part y ∨ part (a - y') = part y
      · have l : ∑ g : Ω, ctr c (g (part y)) *
            (ctr d (g (part (a - y))) * ctr c (g (part y')) * ctr d (g (part (a - y')))) ≤ T := by
          refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun g _ => ?_).trans (by simp [T])
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_mul]
          exact mul_le_one₀ (ctr_abs _ _) (by positivity) (mul_le_one₀ (mul_le_one₀ (ctr_abs _ _) (abs_nonneg _)
            (ctr_abs _ _)) (abs_nonneg _) (ctr_abs _ _))
        refine l.trans ?_
        rcases h with h | h | h <;> rw [if_pos h] <;> split_ifs <;> linarith
      · push Not at h
        obtain ⟨h1, h2, h3⟩ := h
        rw [avg_four c d h1.symm h2.symm h3.symm]
        positivity
    have s : ∑ g : Ω, ∑ a, w c d g a ^ 2 = ∑ a, ∑ y, ∑ y', ∑ g : Ω, ctr c (g (part y)) *
        (ctr d (g (part (a - y))) * ctr c (g (part y')) * ctr d (g (part (a - y')))) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_congr rfl fun g _ => e g a, sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_comm]
    rw [s]
    refine (sum_le_sum fun a _ => sum_le_sum fun y _ => sum_le_sum fun y' _ => b a y y').trans ?_
    simp only [sum_add_distrib]
    have cnt : ∀ (φ : G → G), Function.Bijective φ → ∀ v, ∑ a, (if part (φ a) = v then T else 0) ≤ N * T := fun φ hφ v => by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ T0.le
      refine le_trans ?_ (fib v)
      exact_mod_cast card_le_card_of_injOn φ (fun a ha => by simpa using ha) fun a _ b _ q => hφ.1 q
    have t1 : ∑ a, ∑ y, ∑ _y' : G, (if part (a - y) = part y then T else 0) ≤ n * (n * (N * T)) := by
      rw [sum_comm]
      refine (sum_le_sum (g := fun _ => n * (N * T)) fun y _ => ?_).trans (by simp [hn])
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (cnt (fun a => a - y) (Equiv.subRight y).bijective _) n0.le
    have t2 : ∑ _a : G, ∑ y, ∑ y', (if part y' = part y then T else 0) ≤ n * (n * (N * T)) := by
      refine (sum_le_sum (g := fun _ => n * (N * T)) fun a _ => ?_).trans (by simp [hn])
      refine (sum_le_sum (g := fun _ => N * T) fun y _ => ?_).trans (by simp [hn])
      exact cnt id Function.bijective_id _
    have t3 : ∑ a, ∑ y, ∑ y', (if part (a - y') = part y then T else 0) ≤ n * (n * (N * T)) := by
      refine (sum_le_sum (g := fun _ => n * (N * T)) fun a _ => ?_).trans (by simp [hn])
      refine (sum_le_sum (g := fun _ => N * T) fun y _ => ?_).trans (by simp [hn])
      exact cnt (fun y' => a - y') (Equiv.subLeft a).bijective _
    nlinarith
  -- one colouring that is good for everything
  let Φ : Ω → ℝ := fun g => ∑ c, u c g ^ 2 * n + ∑ c, ∑ d, ∑ a, w c d g a ^ 2
  have tot : ∑ g, Φ g ≤ ∑ _g : Ω, 30 * N * (n : ℝ) ^ 2 := by
    have l : ∑ g, Φ g ≤ 3 * (T * (N * n) * n) + 9 * (T * (3 * N * n ^ 2)) := by
      simp only [Φ, sum_add_distrib]
      refine add_le_add ?_ ?_
      · rw [sum_comm]
        refine (sum_le_sum (g := fun _ => T * (N * n) * n) fun c _ => ?_).trans (by simp)
        rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (U1 c) n0.le
      · rw [sum_comm]
        refine (sum_le_sum (g := fun _ => 3 * (T * (3 * N * n ^ 2))) fun c _ => ?_).trans (by simp; linarith)
        rw [sum_comm]
        exact (sum_le_sum (g := fun _ => T * (3 * N * n ^ 2)) fun d _ => W1 c d).trans (by simp)
    refine l.trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    show _ = T * _
    ring
  obtain ⟨g, -, hg⟩ := exists_le_of_sum_le univ_nonempty tot
  have g1 : ∀ c, u c g ^ 2 ≤ 30 * N * n := fun c => by
    have a := single_le_sum (f := fun c => u c g ^ 2 * n) (fun c _ => by positivity) (mem_univ c)
    have b : 0 ≤ ∑ c, ∑ d, ∑ a, w c d g a ^ 2 := by positivity
    have : u c g ^ 2 * n ≤ 30 * N * n * n := by simp only [Φ] at hg; nlinarith
    exact le_of_mul_le_mul_right this n0
  have g2 : ∀ c d, ∑ a, w c d g a ^ 2 ≤ 30 * N * n ^ 2 := fun c d => by
    have a := single_le_sum (f := fun c => ∑ d, ∑ a, w c d g a ^ 2) (fun c _ => by positivity) (mem_univ c)
    have a' := single_le_sum (f := fun d => ∑ a, w c d g a ^ 2) (fun c _ => by positivity) (mem_univ d)
    have b : 0 ≤ ∑ c, u c g ^ 2 * n := by positivity
    simp only [Φ] at hg a a'; linarith
  have cu : ∀ c, ((univ.filter fun x => g (part x) = c).card : ℝ) - n / 3 = u c g := fun c => by
    simp only [u, ctr, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Finset.sum_boole]; rw [← hn]; ring
  have NN : (0 : ℝ) ≤ N * n := by positivity
  refine ⟨g, fun c => ?_, fun c d => ?_⟩
  · rw [cu]; nlinarith [g1 c]
  · have cw : ∀ a, (pairs (fun x => g (part x)) c d a : ℝ) - n / 9 = w c d g a + (u c g + u d g) / 3 := fun a => by
      have h1 : ∀ y, (if g (part y) = c ∧ g (part (a - y)) = d then (1 : ℝ) else 0) = ctr c (g (part y)) * ctr d (g (part (a - y))) +
          ctr c (g (part y)) / 3 + ctr d (g (part (a - y))) / 3 + 1 / 9 := fun y => by
        unfold ctr
        by_cases h : g (part y) = c <;> by_cases h' : g (part (a - y)) = d <;> simp [h, h'] <;> norm_num
      have h2 : ∑ y, ctr d (g (part (a - y))) = u d g :=
        Fintype.sum_equiv (Equiv.subLeft a) _ _ fun _ => rfl
      have h3 : (pairs (fun x => g (part x)) c d a : ℝ) = ∑ y, (if g (part y) = c ∧ g (part (a - y)) = d then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole]; rfl
      rw [h3, sum_congr rfl fun y _ => h1 y]
      simp only [sum_add_distrib, ← sum_div, h2, sum_const, card_univ, nsmul_eq_mul]
      rw [← hn]; simp only [w, u]; ring
    have h4 : ∀ a, ((pairs (fun x => g (part x)) c d a : ℝ) - n / 9) ^ 2 ≤ 2 * w c d g a ^ 2 + 40 * N * n := fun a => by
      rw [cw]
      have := g1 c
      have := g1 d
      nlinarith [sq_nonneg (w c d g a - (u c g + u d g) / 3), sq_nonneg (u c g - u d g)]
    refine (sum_le_sum fun a _ => h4 a).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← hn]
    nlinarith [g2 c d, mul_nonneg NN n0.le]

end MetricDimension
