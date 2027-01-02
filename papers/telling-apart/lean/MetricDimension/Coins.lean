import Mathlib

/-! Finitely many independent coins with weights, and functions that depend on few of them. -/

open Finset

namespace MetricDimension

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]

/-- The average over all outcomes of the coins. -/
noncomputable def Ex (p : Ω → ℝ) (f : (V → Ω) → ℝ) : ℝ := ∑ ω, (∏ v, p (ω v)) * f ω

/-- `f` depends only on the coins in `S`. -/
def Dep {β : Type*} (f : (V → Ω) → β) (S : Finset V) : Prop := ∀ ω ω', (∀ v ∈ S, ω v = ω' v) → f ω = f ω'

variable {p : Ω → ℝ}

lemma Ex_const (hp : ∑ a, p a = 1) (c : ℝ) : Ex (V := V) p (fun _ => c) = c := by
  unfold Ex
  rw [← sum_mul, ← Fintype.prod_sum (fun _ : V => p)]
  simp [hp]

lemma Ex_add (f g : (V → Ω) → ℝ) : Ex p (fun ω => f ω + g ω) = Ex p f + Ex p g := by
  simp only [Ex, mul_add, sum_add_distrib]

lemma Ex_smul (c : ℝ) (f : (V → Ω) → ℝ) : Ex p (fun ω => c * f ω) = c * Ex p f := by
  simp only [Ex, mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma Ex_sub (f g : (V → Ω) → ℝ) : Ex p (fun ω => f ω - g ω) = Ex p f - Ex p g := by
  simp only [Ex, mul_sub, sum_sub_distrib]

lemma Ex_sum {ι : Type*} (s : Finset ι) (f : ι → (V → Ω) → ℝ) : Ex p (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, Ex p (f i) := by
  simp only [Ex, mul_sum]; exact sum_comm

lemma Ex_mono (p0 : ∀ a, 0 ≤ p a) {f g : (V → Ω) → ℝ} (h : ∀ ω, f ω ≤ g ω) : Ex p f ≤ Ex p g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun _ _ => p0 _)

lemma exists_Ex (p0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1) {f : (V → Ω) → ℝ} {c : ℝ} (h : Ex p f ≤ c) : ∃ ω, f ω ≤ c := by
  by_contra q
  push Not at q
  have one : ∑ ω : V → Ω, ∏ v, p (ω v) = 1 := by simpa [Ex] using Ex_const (V := V) hp 1
  have : ∃ ω : V → Ω, 0 < ∏ v, p (ω v) := by
    by_contra r
    push Not at r
    have := sum_nonpos fun ω (_ : ω ∈ (univ : Finset (V → Ω))) => r ω
    linarith
  obtain ⟨ω, hω⟩ := this
  have : Ex p (fun _ : V → Ω => c) < Ex p f := sum_lt_sum
    (fun ω _ => mul_le_mul_of_nonneg_left (q ω).le (prod_nonneg fun _ _ => p0 _))
    ⟨ω, mem_univ _, mul_lt_mul_of_pos_left (q ω) hω⟩
  rw [Ex_const hp] at this
  linarith

/-- Functions of disjoint sets of coins are independent. -/
lemma Ex_mul (hp : ∑ a, p a = 1) {f g : (V → Ω) → ℝ} {S T : Finset V} (hf : Dep f S) (hg : Dep g T)
    (d : Disjoint S T) : Ex p (fun ω => f ω * g ω) = Ex p f * Ex p g := by
  have one : ∑ ω : V → Ω, ∏ v, p (ω v) = 1 := by simpa [Ex] using Ex_const (V := V) hp 1
  let sw : (V → Ω) × (V → Ω) → (V → Ω) × (V → Ω) := fun q =>
    (fun v => if v ∈ T then q.2 v else q.1 v, fun v => if v ∈ T then q.1 v else q.2 v)
  have inv : Function.Involutive sw := fun q => by
    ext v <;> simp only [sw] <;> split_ifs <;> rfl
  have a : Ex p f * Ex p g = ∑ q : (V → Ω) × (V → Ω), ((∏ v, p (q.1 v)) * ∏ v, p (q.2 v)) * (f q.1 * g q.2) := by
    unfold Ex
    rw [sum_mul_sum, ← univ_product_univ, sum_product]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have b : ∑ q : (V → Ω) × (V → Ω), ((∏ v, p (q.1 v)) * ∏ v, p (q.2 v)) * (f q.1 * g q.2) =
      ∑ q : (V → Ω) × (V → Ω), ((∏ v, p (q.1 v)) * ∏ v, p (q.2 v)) * (f q.1 * g q.1) := by
    refine Fintype.sum_equiv inv.toPerm _ _ fun q => ?_
    have e1 : f (sw q).1 = f q.1 := hf _ _ fun v hv => if_neg (disjoint_left.mp d hv)
    have e2 : g (sw q).1 = g q.2 := hg _ _ fun v hv => if_pos hv
    have e3 : (∏ v, p ((sw q).1 v)) * ∏ v, p ((sw q).2 v) = (∏ v, p (q.1 v)) * ∏ v, p (q.2 v) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun v _ => ?_
      simp only [sw]; split_ifs
      · exact mul_comm _ _
      · rfl
    show _ = ((∏ v, p ((sw q).1 v)) * ∏ v, p ((sw q).2 v)) * (f (sw q).1 * g (sw q).1)
    rw [e1, e2, e3]
  rw [a, b, ← univ_product_univ, sum_product]
  unfold Ex
  refine sum_congr rfl fun ω _ => ?_
  simp only
  rw [← sum_mul, ← mul_sum, one, mul_one]

lemma Dep.mono {β : Type*} {f : (V → Ω) → β} {S T : Finset V} (h : Dep f S) (st : S ⊆ T) : Dep f T :=
  fun ω ω' e => h ω ω' fun v hv => e v (st hv)

end MetricDimension
