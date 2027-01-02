import UniformPaths.Random

/-!
# The random choice (Lemma 3)

A version of `UniformPaths.choose_random` in which the weights out of a set and into it need not be
equal, with an extra number `q Y` of arcs to balance, and with bounds for the number of chosen arcs
at each of a family `N` of sets of vertices.
-/

open Finset Classical

namespace VT

open UniformPaths

variable {V A : Type*} [Fintype V] [Fintype A]

theorem choose_random' {P T : Type*} [Fintype P] [Fintype T] (x y : A → V) (hxy : ∀ a, x a ≠ y a)
    (N : P → V → Prop) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (σ : ℝ) (hσ0 : 0 ≤ σ) (hx : ∀ v, ∑ a with x a = v, w a ≤ σ)
    (hy : ∀ v, ∑ a with y a = v, w a ≤ σ) (Out In : T → Finset A) (c : T → ℝ)
    (ho : ∀ Y, c Y ≤ ∑ a ∈ Out Y, w a) (hi : ∀ Y, ∑ a ∈ In Y, w a ≤ 2 * c Y)
    (l : ℕ) (hl : 1 ≤ l) (β : ℝ) (hβ : 0 ≤ β) (q : T → ℕ) (hq : ∀ Y, q Y ≤ β * c Y) (hσ : 8192 * l * β * σ ≤ 1 / 8)
    (ha : Fintype.card V * Real.exp (1 - l) ≤ 1 / 8) 
    (K : P → ℕ) (hK : ∑ p, Real.exp (65536 * l * β * σ * #{v | N p v} - K p) ≤ 1 / 8)
    (hc : ∀ Y, 8 * l ≤ β * c Y / 1024) (hsum : ∑ Y, Real.exp (-(β * c Y / 1024)) ≤ 1 / 4) :
    ∃ (S₁ S₂ : Finset A) (r : V → Fin 4),
      (∀ v, #{a ∈ S₁ | x a = v ∨ y a = v} + #{a ∈ S₂ | x a = v ∨ y a = v} ≤ l) ∧
      (∀ p, #{a ∈ S₁ | N p (x a) ∨ N p (y a)} + #{a ∈ S₂ | N p (x a) ∨ N p (y a)} ≤ K p) ∧
      (∀ Y, 8 * l < #{a ∈ S₁ | a ∈ Out Y ∧ r (x a) = 0 ∧ r (y a) = 1}) ∧
      (∀ Y, l * (#{a ∈ S₁ | a ∈ In Y} + q Y) ≤ #{a ∈ S₂ | a ∈ Out Y ∧ r (x a) = 2 ∧ r (y a) = 3}) := by
  have hl0 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set β' : ℝ := 8192 * l * β with hβ'
  have hββ : β ≤ β' := by rw [hβ']; nlinarith
  have hβ'0 : 0 ≤ β' := hβ.trans hββ
  have wσ : ∀ a, w a ≤ σ := fun a => (single_le_sum (f := w) (fun a _ => hw a)
    (by simp : a ∈ ({b | x b = x a} : Finset A))).trans (hx (x a))
  let b₁ : A → ℝ := fun a => β * w a
  let b₂ : A → ℝ := fun a => β' * w a
  have b10 : ∀ a, 0 ≤ b₁ a := fun a => mul_nonneg hβ (hw a)
  have b20 : ∀ a, 0 ≤ b₂ a := fun a => mul_nonneg hβ'0 (hw a)
  have b12 : ∀ a, b₁ a ≤ b₂ a := fun a => mul_le_mul_of_nonneg_right hββ (hw a)
  have b21 : ∀ a, b₂ a ≤ 1 := fun a => by
    have := mul_le_mul_of_nonneg_left (wσ a) hβ'0
    simp only [b₂]; linarith
  have b11 : ∀ a, b₁ a ≤ 1 := fun a => (b12 a).trans (b21 a)
  have sx : ∀ v, ∑ a with x a = v, b₂ a ≤ β' * σ := fun v => by
    simp only [b₂]; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hx v) hβ'0
  have sy : ∀ v, ∑ a with y a = v, b₂ a ≤ β' * σ := fun v => by
    simp only [b₂]; rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hy v) hβ'0
  let EE : ((V → Fin 4) → (A → Bool) → (A → Bool) → ℝ) → ℝ := fun f =>
    Ex die fun r => Ex (coin b₁) fun ω₁ => Ex (coin b₂) fun ω₂ => f r ω₁ ω₂
  have n1 := coin_nonneg b10 b11
  have n2 := coin_nonneg b20 b21
  -- a set of arcs, both choices
  have both : ∀ (C : Finset A) (k : ℝ), EE (fun _ ω₁ ω₂ => Real.exp (cnt C ω₁ + cnt C ω₂ - k)) ≤
      Real.exp (4 * ∑ a ∈ C, b₂ a - k) := by
    intro C k
    have e : EE (fun _ ω₁ ω₂ => Real.exp (cnt C ω₁ + cnt C ω₂ - k)) =
        Ex (coin b₁) (fun ω => Real.exp (cnt C ω)) * Ex (coin b₂) (fun ω => Real.exp (cnt C ω)) *
          Real.exp (-k) := by
      have e1 : ∀ ω₁ ω₂, Real.exp (cnt C ω₁ + cnt C ω₂ - k) =
          Real.exp (-k) * Real.exp (cnt C ω₁) * Real.exp (cnt C ω₂) := fun ω₁ ω₂ => by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e2 : ∀ ω₁ : A → Bool, Real.exp (-k) * Real.exp (cnt C ω₁) *
          Ex (coin b₂) (fun ω => Real.exp (cnt C ω)) =
          (Real.exp (-k) * Ex (coin b₂) (fun ω => Real.exp (cnt C ω))) * Real.exp (cnt C ω₁) :=
        fun _ => by ring
      simp only [EE, e1, Ex_mul, e2, Ex_const die_sum]; ring
    rw [e]
    have u1 := upper b10 C
    have u2 := upper b20 C
    have u3 : Real.exp (2 * ∑ a ∈ C, b₁ a) ≤ Real.exp (2 * ∑ a ∈ C, b₂ a) :=
      Real.exp_le_exp.2 (by have := sum_le_sum fun a (_ : a ∈ C) => b12 a; linarith)
    calc _ ≤ Real.exp (2 * ∑ a ∈ C, b₂ a) * Real.exp (2 * ∑ a ∈ C, b₂ a) * Real.exp (-k) := by
          gcongr
          · exact Ex_nonneg n2 fun _ => (Real.exp_pos _).le
          · exact u1.trans u3
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  let CV : V → Finset A := fun v => {a | x a = v ∨ y a = v}
  let CP : P → Finset A := fun p => {a | N p (x a) ∨ N p (y a)}
  let F₁ : T → (V → Fin 4) → Finset A := fun Y r => {a ∈ Out Y | r (x a) = 0 ∧ r (y a) = 1}
  let F₂ : T → (V → Fin 4) → Finset A := fun Y r => {a ∈ Out Y | r (x a) = 2 ∧ r (y a) = 3}
  let Φ : (V → Fin 4) → (A → Bool) → (A → Bool) → ℝ := fun r ω₁ ω₂ =>
    ((∑ v, Real.exp (cnt (CV v) ω₁ + cnt (CV v) ω₂ - l)) +
    ∑ p, Real.exp (cnt (CP p) ω₁ + cnt (CP p) ω₂ - K p)) +
    ((∑ Y, Real.exp (8 * l - cnt (F₁ Y r) ω₁)) +
    ∑ Y, Real.exp (cnt (In Y) ω₁ + q Y - cnt (F₂ Y r) ω₂ / l))
  have hΦ : EE Φ < 1 := by
    have t1 : ∑ v, EE (fun _ ω₁ ω₂ => Real.exp (cnt (CV v) ω₁ + cnt (CV v) ω₂ - l)) ≤ 1 / 8 := by
      refine le_trans (sum_le_sum (g := fun _ => Real.exp (1 - l)) fun v _ => (both _ _).trans ?_)
        (by simpa using ha)
      rw [Real.exp_le_exp]
      have : ∑ a ∈ CV v, b₂ a ≤ ∑ a with x a = v, b₂ a + ∑ a with y a = v, b₂ a := by
        exact sum_or_le b20 _ _
      linarith [sx v, sy v]
    have t2 : ∑ p, EE (fun _ ω₁ ω₂ => Real.exp (cnt (CP p) ω₁ + cnt (CP p) ω₂ - K p)) ≤ 1 / 8 := by
      refine le_trans (sum_le_sum (g := fun p => Real.exp (65536 * l * β * σ * #{v | N p v} - K p))
        fun p _ => (both _ _).trans ?_) hK
      rw [Real.exp_le_exp]
      have fib : ∀ z : A → V, (∀ v, ∑ a with z a = v, b₂ a ≤ β' * σ) →
          ∑ a with N p (z a), b₂ a ≤ #{v | N p v} * (β' * σ) := by
        intro z hz
        have e : ∑ a with N p (z a), b₂ a = ∑ v with N p v, ∑ a with z a = v, b₂ a := by
          rw [← sum_fiberwise_of_maps_to (s := ({a | N p (z a)} : Finset A))
            (t := ({v | N p v} : Finset V)) (g := z) (by intro a ha; simpa using ha)]
          refine sum_congr rfl fun v hv => ?_
          rw [filter_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext a
          simp only [mem_filter, mem_univ, true_and] at hv ⊢
          exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact hv, h⟩⟩
        rw [e]
        refine (sum_le_card_nsmul _ _ _ fun v _ => hz v).trans ?_
        rw [nsmul_eq_mul]
      have : ∑ a ∈ CP p, b₂ a ≤ ∑ a with N p (x a), b₂ a + ∑ a with N p (y a), b₂ a := by
        exact sum_or_le b20 _ _
      have f1 := fib x sx
      have f2 := fib y sy
      have : (65536 : ℝ) * l * β * σ * #{v | N p v} = 8 * (#{v | N p v} * (β' * σ)) := by rw [hβ']; ring
      linarith
    have t3 : ∑ Y, EE (fun r ω₁ _ => Real.exp (8 * l - cnt (F₁ Y r) ω₁)) ≤ 1 / 4 := by
      refine le_trans (sum_le_sum fun Y _ => ?_) hsum
      have e1 : ∀ r ω₁, Real.exp (8 * l - cnt (F₁ Y r) ω₁) =
          Real.exp (8 * l) * Real.exp (-(1 * cnt (F₁ Y r) ω₁)) := fun r ω₁ => by
        rw [← Real.exp_add]; congr 1; ring
      simp only [EE, e1, Ex_const coin_sum, Ex_mul]
      have := lower_roles x y hxy b10 b11 (fun v => (sum_le_sum fun a _ => b12 a).trans
        ((sx v).trans (by linarith))) (fun v => (sum_le_sum fun a _ => b12 a).trans
        ((sy v).trans (by linarith))) 0 1 (Out Y) zero_le_one le_rfl
      refine (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      simp only [b₁]; rw [← mul_sum]
      have := mul_le_mul_of_nonneg_left (ho Y) hβ
      linarith [hc Y]
    have t4 : ∑ Y, EE (fun r ω₁ ω₂ => Real.exp (cnt (In Y) ω₁ + q Y - cnt (F₂ Y r) ω₂ / l)) ≤ 1 / 4 := by
      refine le_trans (sum_le_sum fun Y _ => ?_) hsum
      have e1 : ∀ r ω₁ ω₂, Real.exp (cnt (In Y) ω₁ + q Y - cnt (F₂ Y r) ω₂ / l) =
          Real.exp (cnt (In Y) ω₁ + q Y) * Real.exp (-(1 / l * cnt (F₂ Y r) ω₂)) := fun r ω₁ ω₂ => by
        rw [← Real.exp_add]; congr 1; ring
      have e2 : ∀ r, Ex (coin b₁) (fun ω₁ => Real.exp (cnt (In Y) ω₁ + q Y) *
          Ex (coin b₂) fun ω₂ => Real.exp (-(1 / l * cnt (F₂ Y r) ω₂))) =
          (Real.exp (q Y) * Ex (coin b₁) (fun ω₁ => Real.exp (cnt (In Y) ω₁))) *
          Ex (coin b₂) fun ω₂ => Real.exp (-(1 / l * cnt (F₂ Y r) ω₂)) := fun r => by
        rw [mul_comm, ← Ex_mul, ← Ex_mul]; congr 1; ext ω; rw [Real.exp_add]; ring
      simp only [EE, e1, Ex_mul, e2]
      have h3 := lower_roles x y hxy b20 b21 (fun v => (sx v).trans (by linarith))
        (fun v => (sy v).trans (by linarith)) 2 3 (Out Y) (l := 1 / l) (by positivity)
        (by rw [div_le_one (by linarith)]; exact hl0)
      have h4 := mul_le_mul_of_nonneg_left (upper b10 (In Y)) (Real.exp_pos (q Y)).le
      refine (mul_le_mul h4 h3 (Ex_nonneg (fun _ _ => die_nonneg _ _) fun _ =>
        Ex_nonneg n2 fun _ => (Real.exp_pos _).le) (by positivity)).trans ?_
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      simp only [b₁, b₂]; rw [← mul_sum, ← mul_sum, hβ']
      have : 1 / (l : ℝ) / 512 * (8192 * l * β * ∑ a ∈ Out Y, w a) = 16 * (β * ∑ a ∈ Out Y, w a) := by
        field_simp; ring
      have h5 := mul_le_mul_of_nonneg_left (ho Y) hβ
      have h6 := mul_le_mul_of_nonneg_left (hi Y) hβ
      have := hc Y
      have := hq Y
      linarith
    have : EE Φ = ((∑ v, EE (fun _ ω₁ ω₂ => Real.exp (cnt (CV v) ω₁ + cnt (CV v) ω₂ - l))) +
        ∑ p, EE (fun _ ω₁ ω₂ => Real.exp (cnt (CP p) ω₁ + cnt (CP p) ω₂ - K p))) +
        ((∑ Y, EE (fun r ω₁ _ => Real.exp (8 * l - cnt (F₁ Y r) ω₁))) +
        ∑ Y, EE (fun r ω₁ ω₂ => Real.exp (cnt (In Y) ω₁ + q Y - cnt (F₂ Y r) ω₂ / l))) := by
      simp only [EE, Φ, Ex_add, Ex_sum]
    rw [this]; linarith
  obtain ⟨r, hr⟩ := Ex_exists (fun _ _ => die_nonneg _ _) die_sum hΦ
  obtain ⟨ω₁, h1⟩ := Ex_exists n1 coin_sum hr
  obtain ⟨ω₂, h2⟩ := Ex_exists n2 coin_sum h1
  have p1 : 0 ≤ ∑ v, Real.exp (cnt (CV v) ω₁ + cnt (CV v) ω₂ - l) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  have p2 : 0 ≤ ∑ p, Real.exp (cnt (CP p) ω₁ + cnt (CP p) ω₂ - K p) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  have p3 : 0 ≤ ∑ Y, Real.exp (8 * l - cnt (F₁ Y r) ω₁) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  have p4 : 0 ≤ ∑ Y, Real.exp (cnt (In Y) ω₁ + q Y - cnt (F₂ Y r) ω₂ / l) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  simp only [Φ] at h2
  have q1 := small _ (show ∑ v, Real.exp (cnt (CV v) ω₁ + cnt (CV v) ω₂ - l) < 1 by linarith)
  have q2 := small _ (show ∑ p, Real.exp (cnt (CP p) ω₁ + cnt (CP p) ω₂ - K p) < 1 by linarith)
  have q3 := small _ (show ∑ Y, Real.exp (8 * l - cnt (F₁ Y r) ω₁) < 1 by linarith)
  have q4 := small _ (show ∑ Y, Real.exp (cnt (In Y) ω₁ + q Y - cnt (F₂ Y r) ω₂ / l) < 1 by linarith)
  have tr : ∀ (ω : A → Bool) (C : Finset A) (p : A → Prop) [DecidablePred p], (∀ a, a ∈ C ↔ p a) →
      #{a ∈ ({a | ω a = true} : Finset A) | p a} = cnt C ω := by
    intro ω C p _ hp
    unfold cnt; congr 1; ext a; simp [hp, and_comm]
  refine ⟨({a | ω₁ a = true} : Finset A), ({a | ω₂ a = true} : Finset A), r, fun v => ?_,
    fun p => ?_, fun Y => ?_, fun Y => ?_⟩
  · rw [tr ω₁ (CV v) _ (by simp [CV]), tr ω₂ (CV v) _ (by simp [CV])]
    have := q1 v
    have : (cnt (CV v) ω₁ : ℝ) + cnt (CV v) ω₂ ≤ l := by linarith
    exact_mod_cast this
  · rw [tr ω₁ (CP p) _ (by simp [CP]), tr ω₂ (CP p) _ (by simp [CP])]
    have := q2 p
    have : (cnt (CP p) ω₁ : ℝ) + cnt (CP p) ω₂ ≤ K p := by linarith
    exact_mod_cast this
  · rw [tr ω₁ (F₁ Y r) _ (by simp [F₁])]
    have := q3 Y
    have : (8 : ℝ) * l < cnt (F₁ Y r) ω₁ := by linarith
    exact_mod_cast this
  · rw [tr ω₁ (In Y) _ (by simp), tr ω₂ (F₂ Y r) _ (by simp [F₂])]
    have h3 := q4 Y
    have h4 : (cnt (In Y) ω₁ : ℝ) + q Y < cnt (F₂ Y r) ω₂ / l := by linarith
    rw [lt_div_iff₀ (by linarith)] at h4
    have : (l : ℝ) * (cnt (In Y) ω₁ + q Y) ≤ cnt (F₂ Y r) ω₂ := by linarith
    exact_mod_cast this

end VT
