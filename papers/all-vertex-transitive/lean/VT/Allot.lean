import VT.Setup
import VT.Slots

/-!
# The random parts

Every vertex gets a label `(i, o)`: the part `i`, and possibly a slice `o = some j` of it. The probability of part `i`
is `x i v`. All the quantities we need stay close to their averages.
-/

open Finset Classical

namespace VT

open UniformPaths

lemma Nm.scale {V : Type*} [Fintype V] {M M' : V → V → ℝ} {P Q : Finset V} {μ : V → ℝ} {ν : ℝ} (h : Nm M P Q μ μ ν)
    {c s : ℝ} (hs : 0 ≤ s) (e : ∀ u v, M' u v = c * M u v) :
    Nm M' P Q (fun v => s * μ v) (fun v => s * μ v) (s * (c * ν)) := by
  intro g
  have e1 : ∀ u, ∑ v ∈ Q, s * μ v * M' u v * g v = s * c * ∑ v ∈ Q, μ v * M u v * g v := by
    intro u; rw [mul_sum]; exact sum_congr rfl fun v _ => by rw [e]; ring
  simp only [e1]
  calc _ = s ^ 3 * c ^ 2 * ∑ u ∈ P, μ u * (∑ v ∈ Q, μ v * M u v * g v) ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
    _ ≤ s ^ 3 * c ^ 2 * (ν ^ 2 * ∑ v ∈ Q, μ v * g v ^ 2) := mul_le_mul_of_nonneg_left (h g) (by positivity)
    _ = (s * (c * ν)) ^ 2 * ∑ v ∈ Q, s * μ v * g v ^ 2 := by
        rw [show ∑ v ∈ Q, s * μ v * g v ^ 2 = s * ∑ v ∈ Q, μ v * g v ^ 2 by
          rw [mul_sum]; exact sum_congr rfl fun u _ => by ring]
        ring

lemma sqrt_close {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ 1) : |√a - √b| ≤ 1 := by
  have h1 := abs_le.1 h
  have a1 := Real.sqrt_nonneg a; have b1 := Real.sqrt_nonneg b
  have a2 := Real.sq_sqrt ha; have b2 := Real.sq_sqrt hb
  rw [abs_le]; constructor <;> nlinarith

variable {V ι : Type} [Fintype V] [Fintype ι] {H : SimpleGraph V} {k J : ℕ} {P M : ι → Finset V}
  {F : ι → SimpleGraph V} {f : ι → V → V → ℝ} {x : ι → V → ℝ} {m : ι → ℝ} {x0 x1 f0 f1 ν : ℝ}

/-- The edge weights inside a part. -/
noncomputable def wt (α : ℝ) (f : ι → V → V → ℝ) (x : ι → V → ℝ) (i : ι) (u v : V) : ℝ :=
  α * (f i u v / (x i u * x i v))

/-- The size of a slice, compared with the part. -/
def ss (ρ : ℝ) : Option (Fin J) → ℝ | none => 1 | some _ => ρ

/-- The label is in part `a.1`, slice `a.2`. -/
def Sel (a l : ι × Option (Fin J)) : Prop := l.1 = a.1 ∧ (a.2 = none ∨ l.2 = a.2)

def ma (ρ : ℝ) : Option (Fin J) → ℝ | none => 1 - J * ρ | some _ => ρ

lemma ma_sum (ρ : ℝ) : ∑ o : Option (Fin J), ma ρ o = 1 := by
  rw [Fintype.sum_option]; simp [ma]

lemma sel_sum (ρ : ℝ) (y : ι → ℝ) (a : ι × Option (Fin J)) :
    ∑ l : ι × Option (Fin J), ma ρ l.2 * y l.1 * (if Sel a l then 1 else 0) = ss ρ a.2 * y a.1 := by
  obtain ⟨i, o⟩ := a
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · rcases o with _ | j
    · simp only [Sel, true_or, and_true, if_true, mul_one, ← sum_mul, ma_sum, ss]
    · rw [sum_eq_single (some j)]
      · simp [Sel, ss, ma]
      · intro o _ ho; simp [Sel, ho]
      · simp
  · intro i' _ hi; exact sum_eq_zero fun o _ => by simp [Sel, hi]
  · simp

variable (hS : Sys H k P M F f x m x0 x1 f0 f1 ν) {α : ℝ}

include hS in
lemma Sys.xpos (hx0 : 0 < x0) {i : ι} {v : V} (hv : v ∈ P i ∪ M i) : 0 < x i v := hx0.trans_le (hS.xlo i v hv)

include hS in
lemma Sys.xzero {i : ι} {v : V} (hv : v ∉ P i ∪ M i) : x i v = 0 := by
  rw [hS.hx]
  exact sum_eq_zero fun y _ => hS.fz i v y fun h => hv ((hS.sides i v y h).elim (fun h => mem_union_left _ h.1)
    fun h => mem_union_right _ h.1)

include hS in
lemma Sys.fnn (hf0 : 0 < f0) (i : ι) (u v : V) : 0 ≤ f i u v := by
  by_cases h : (F i).Adj u v
  · exact hf0.le.trans (hS.flo i u v h)
  · rw [hS.fz i u v h]

include hS in
lemma Sys.wsym (i : ι) (u v : V) : wt α f x i u v = wt α f x i v u := by
  unfold wt; rw [hS.fs, mul_comm (x i u)]

include hS in
lemma Sys.w01 (hx0 : 0 < x0) (hf0 : 0 < f0) (hα : 0 ≤ α) (h1 : α * f1 ≤ x0 ^ 2) (i : ι) (u v : V) :
    0 ≤ wt α f x i u v ∧ wt α f x i u v ≤ 1 := by
  unfold wt
  by_cases h : (F i).Adj u v
  · have hu : u ∈ P i ∪ M i := (hS.cop.ends i u v h).1
    have hv : v ∈ P i ∪ M i := (hS.cop.ends i u v h).2
    have a := hS.xlo i u hu; have b := hS.xlo i v hv
    have c := hS.fnn hf0 i u v
    have ab : x0 ^ 2 ≤ x i u * x i v := by rw [sq]; exact mul_le_mul a b hx0.le (hx0.le.trans a)
    have ab0 : 0 < x i u * x i v := by nlinarith [sq_nonneg x0, pow_pos hx0 2]
    refine ⟨by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_one ab0]
    exact (mul_le_mul_of_nonneg_left (hS.fhi i u v) hα).trans (h1.trans ab)
  · rw [hS.fz i u v h]; simp

include hS in
/-- The average degree is `α`. -/
lemma Sys.wdeg (hx0 : 0 < x0) (i : ι) (u : V) :
    ∑ v, x i v * wt α f x i u v = if u ∈ P i ∪ M i then α else 0 := by
  have e : ∀ v, x i v * wt α f x i u v = α / x i u * f i u v := by
    intro v; unfold wt
    by_cases h : (F i).Adj u v
    · have hv : v ∈ P i ∪ M i := (hS.cop.ends i u v h).2
      have := hS.xpos hx0 hv; field_simp
    · rw [hS.fz i u v h]; simp
  rw [sum_congr rfl fun v _ => e v, ← mul_sum, ← hS.hx]
  split_ifs with h
  · have := hS.xpos hx0 h; field_simp
  · rw [hS.xzero h]; simp

include hS in
lemma Sys.mbig (hx0 : 0 < x0) (hf0 : 0 < f0) (hα : 0 ≤ α) (h1 : α * f1 ≤ x0 ^ 2) (i : ι) : α ≤ m i := by
  obtain ⟨v, hv⟩ := hS.cop.ne i
  have h2 := hS.wdeg (α := α) hx0 i v
  rw [if_pos hv] at h2
  have xn : ∀ v, 0 ≤ x i v := fun v => by
    by_cases h : v ∈ P i ∪ M i
    · exact (hS.xpos hx0 h).le
    · rw [hS.xzero h]
  have key : ∀ A : Finset V, (∀ y, y ∉ A → ¬ (F i).Adj v y) → ∑ y ∈ A, x i y = m i → α ≤ m i := by
    intro A hA hm
    rw [← h2, ← hm, ← sum_subset (subset_univ A) fun y _ hy => by
      unfold wt; rw [hS.fz i v y (hA y hy)]; simp]
    refine sum_le_sum fun y _ => ?_
    exact mul_le_of_le_one_right (xn y) (hS.w01 hx0 hf0 hα h1 i v y).2
  rcases mem_union.1 hv with h | h
  · exact key (M i) (fun y hy h3 => (hS.sides i v y h3).elim (fun h4 => hy h4.2)
      fun h4 => Finset.disjoint_left.1 (hS.disj i) h h4.1) (hS.mM i)
  · exact key (P i) (fun y hy h3 => (hS.sides i v y h3).elim
      (fun h4 => Finset.disjoint_left.1 (hS.disj i) h4.1 h) fun h4 => hy h4.2) (hS.mP i)

include hS in
/-- **The labels.** -/
theorem allot (hx0 : 0 < x0) (hf0 : 0 < f0) (hν : 0 < ν) (hα : 0 < α) (h1 : α * f1 ≤ x0 ^ 2) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hJρ : J * ρ < 1)
    {p R : ℕ} (hp : p ≠ 0)
    (num : 2 * ((Fintype.card ι * (J + 1) : ℕ) : ℝ) * Fintype.card V / 4 ^ p +
      (2 * ((Fintype.card ι * (J + 1) : ℕ) : ℝ) * Fintype.card V +
        ((Fintype.card ι * (J + 1) * (Fintype.card V + 2) : ℕ) : ℝ)) * (2 * Real.exp (-(4 * p))) ≤ 1 / 2)
    {ε' ε1 τ : ℝ} {κ' c' : ℕ} (hR : Robust H κ') (hκ : 0 < κ') (size : ∀ i, κ' ≤ #(P i ∪ M i))
    (hc : 0 < c') (few : ∀ v, #{i | v ∈ P i ∪ M i} ≤ c') (hι : Fintype.card ι ≤ Fintype.card V)
    (hP : 2048 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-(ε' ^ 2 / 2 * (κ' / c' ^ 2 / 4))) ≤ 1) (hε' : 0 ≤ ε')
    (er : Fintype.card V * (2 * ((Fintype.card ι * (J + 1) : ℕ) : ℝ) / 2 ^ R) ≤ ε1) (er1 : ε1 ≤ 1)
    (hτ : 1 ≤ τ) (hτ2 : τ ≤ 2) (er2 : 2 * ((Fintype.card ι * (J + 1) : ℕ) : ℝ) / 2 ^ R ≤ (τ - 1) * (ρ * x0)) :
    ∃ ℓ : V → ι × Option (Fin J), (∀ v, v ∈ P (ℓ v).1 ∪ M (ℓ v).1) ∧
      (∀ a, Nm (fun u v => wt α f x a.1 u v - α / m a.1) (P a.1) (M a.1)
        (fun v => if Sel a (ℓ v) then 1 else 0) (fun v => if Sel a (ℓ v) then 1 else 0)
        (τ * (ss ρ a.2 * (α * ν)) + R * (4 * √(2 * p) * (2 * √(ss ρ a.2 * α) + R * √(8 * p))))) ∧
      (∀ (a : ι × Option (Fin J)), ∀ u ∈ P a.1 ∪ M a.1,
        |√(∑ v, (if Sel a (ℓ v) then 1 else 0) * wt α f x a.1 u v) - √(ss ρ a.2 * α)| ≤ R * √(8 * p) + 1) ∧
      (∀ a : ι × Option (Fin J), |√(#{v ∈ P a.1 | Sel a (ℓ v)} : ℝ) - √(ss ρ a.2 * m a.1)| ≤ R * √(8 * p) + 1) ∧
      (∀ a : ι × Option (Fin J), |√(#{v ∈ M a.1 | Sel a (ℓ v)} : ℝ) - √(ss ρ a.2 * m a.1)| ≤ R * √(8 * p) + 1) ∧
      ∀ Y, |∑ v, lv (fun i v => decide (v ∈ P i)) Y v (ℓ v).1| ≤
        (R * ε' + ε1) * #(disp (fun i v => v ∈ P i ∪ M i) (fun i v => decide (v ∈ P i)) Y) := by
  set n := Fintype.card V with hn
  let Λ := ι × Option (Fin J)
  have cΛ : Fintype.card Λ = Fintype.card ι * (J + 1) := by simp [Λ]
  let C : ι → V → Prop := fun i v => v ∈ P i ∪ M i
  let cc : ι → V → Bool := fun i v => decide (v ∈ P i)
  have hC : Copies H C cc F := hS.cop
  have xn : ∀ i v, 0 ≤ x i v := fun i v => by
    by_cases h : v ∈ P i ∪ M i
    · exact (hS.xpos hx0 h).le
    · rw [hS.xzero h]
  have m0 : ∀ i, 0 < m i := fun i => hα.trans_le (hS.mbig hx0 hf0 hα.le h1 i)
  have ss0 : ∀ o : Option (Fin J), 0 < ss ρ o := by rintro (_ | j) <;> simp [ss, hρ]
  have ssρ : ∀ o : Option (Fin J), ρ ≤ ss ρ o := by rintro (_ | j) <;> simp [ss, hρ1]
  let mass : V → Λ → ℝ := fun v l => ma ρ l.2 * x l.1 v
  have ma0 : ∀ o : Option (Fin J), 0 ≤ ma ρ o := by rintro (_ | j) <;> simp only [ma] <;> linarith
  have mass0 : ∀ v l, 0 ≤ mass v l := fun v l => mul_nonneg (ma0 _) (xn _ _)
  have mass1 : ∀ v, ∑ l, mass v l = 1 := fun v => by
    simp only [mass]; rw [Fintype.sum_prod_type]
    simp only [← sum_mul, ma_sum, one_mul]; exact hS.one v
  choose σ σ0 hσ using fun v => slots (mass v) (mass0 v) (mass1 v) R
  set e := 2 * ((Fintype.card ι * (J + 1) : ℕ) : ℝ) / 2 ^ R with he
  have e0 : 0 ≤ e := by positivity
  simp only [cΛ] at hσ
  have σC : ∀ v b, v ∈ P (σ v b).1 ∪ M (σ v b).1 := by
    intro v b; by_contra h
    apply σ0 v b; simp only [mass]; rw [hS.xzero h, mul_zero]
  have msc : ∀ (a : Λ) v, |ms (σ v) (Sel a) - ss ρ a.2 * x a.1 v| ≤ e := by
    intro a v
    have := hσ v (fun l => if Sel a l then 1 else 0) (fun l => by split_ifs <;> norm_num)
    rwa [sel_sum ρ (fun i => x i v) a] at this
  have msu : ∀ (a : Λ) v, v ∈ P a.1 ∪ M a.1 → ms (σ v) (Sel a) ≤ τ * (ss ρ a.2 * x a.1 v) := by
    intro a v hv
    have h2 := (abs_le.1 (msc a v)).2
    have h3 : ρ * x0 ≤ ss ρ a.2 * x a.1 v := mul_le_mul (ssρ _) (hS.xlo _ _ hv) hx0.le (ss0 _).le
    have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hτ)
    linarith
  have msn : ∀ (a : Λ) v, 0 ≤ ms (σ v) (Sel a) := fun a v => ms_nonneg _ _
  have W := fun i u v => hS.w01 hx0 hf0 hα.le h1 (i := i) (u := u) (v := v)
  have β01 : ∀ i, 0 ≤ α / m i ∧ α / m i ≤ 1 := fun i =>
    ⟨(div_pos hα (m0 i)).le, (div_le_one (m0 i)).2 (hS.mbig hx0 hf0 hα.le h1 i)⟩
  let MM : Λ → V → V → ℝ := fun a u v => wt α f x a.1 u v - α / m a.1
  have MMs : ∀ a u v, MM a u v = MM a v u := fun a u v => by simp only [MM]; rw [hS.wsym]
  have MM1 : ∀ a u v, MM a u v ^ 2 ≤ wt α f x a.1 u v + α / m a.1 := by
    intro a u v; simp only [MM]
    have h2 := W a.1 u v; have h3 := β01 a.1
    nlinarith [mul_nonneg h2.1 h3.1, mul_nonneg h2.1 (sub_nonneg.2 h2.2), mul_nonneg h3.1 (sub_nonneg.2 h3.2)]
  have MM2 : ∀ a u v, MM a u v ^ 2 ≤ 1 := by
    intro a u v; simp only [MM]
    have h2 := W a.1 u v; have h3 := β01 a.1
    rw [sq_le_one_iff_abs_le_one, abs_le]; constructor <;> linarith
  have Cb : ∀ (a : Λ) (A : Finset V), A ⊆ P a.1 ∪ M a.1 → ∑ v ∈ A, x a.1 v = m a.1 → ∀ u,
      √(∑ v, ms (σ v) (Sel a) * if v ∈ A then MM a u v ^ 2 else 0) ≤ 2 * √(ss ρ a.2 * α) := by
    intro a A hA hm u
    have h4 : ∑ v, ms (σ v) (Sel a) * (if v ∈ A then MM a u v ^ 2 else 0) ≤ 2 ^ 2 * (ss ρ a.2 * α) := by
      calc _ = ∑ v ∈ A, ms (σ v) (Sel a) * MM a u v ^ 2 := by
            simp only [mul_ite, mul_zero, sum_ite_mem, univ_inter]
        _ ≤ ∑ v ∈ A, 2 * (ss ρ a.2 * x a.1 v) * (wt α f x a.1 u v + α / m a.1) := by
            refine sum_le_sum fun v hv => mul_le_mul ((msu a v (hA hv)).trans ?_) (MM1 a u v) (sq_nonneg _) ?_
            · exact mul_le_mul_of_nonneg_right hτ2 (mul_nonneg (ss0 _).le (xn _ _))
            · exact mul_nonneg two_pos.le (mul_nonneg (ss0 _).le (xn _ _))
        _ = 2 * ss ρ a.2 * (∑ v ∈ A, x a.1 v * wt α f x a.1 u v + α / m a.1 * ∑ v ∈ A, x a.1 v) := by
            rw [mul_sum A, ← sum_add_distrib, mul_sum]; exact sum_congr rfl fun v _ => by ring
        _ ≤ 2 * ss ρ a.2 * (α + α) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ (le_of_eq ?_)) (by have := ss0 a.2; positivity)
            · refine (sum_le_univ_sum_of_nonneg fun v => mul_nonneg (xn _ _) (W _ _ _).1).trans ?_
              rw [hS.wdeg hx0]; split_ifs <;> linarith
            · rw [hm]; have := (m0 a.1).ne'; field_simp
        _ = _ := by ring
    refine (Real.sqrt_le_sqrt h4).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  let D : hC.Ix → ℝ := fun τ => #(disp C cc τ.1.2)
  have D1 : ∀ τ, 1 ≤ D τ := by
    intro τ
    have := hC.disp_min hR hκ (fun i => (size i).trans (le_of_eq (by congr 1; ext v; simp [C]))) τ.2.1 τ.2.2.1 τ.2.2.2
    simp only [D]; exact_mod_cast hκ.trans_le this
  have hsum := hC.disp_sum hR hκ (fun i => (size i).trans (le_of_eq (by congr 1; ext v; simp [C]))) hc (fun v => by convert few v) hι
    (t := ε' ^ 2 / 2) (by positivity) hP
  let φ : hC.Ix → V → Λ → ℝ := fun τ v l => lv cc τ.1.2 v l.1
  let ci : hC.Ix → V → ℝ := fun τ v => if (v, false) ∈ disp C cc τ.1.2 ∨ (v, true) ∈ disp C cc τ.1.2 then 1 else 0
  let wK : (Λ × V) ⊕ (Λ × Bool) → V → ℝ := Sum.elim (fun a v => wt α f x a.1.1 a.2 v)
    fun a v => if v ∈ (if a.2 then P a.1.1 else M a.1.1) then 1 else 0
  let sK : (Λ × V) ⊕ (Λ × Bool) → V → Λ → Prop := Sum.elim (fun a _ l => Sel a.1 l) fun a _ l => Sel a.1 l
  have wK01 : ∀ k v, 0 ≤ wK k v ∧ wK k v ≤ 1 := by
    rintro (a | a) v
    · exact W _ _ _
    · simp only [wK, Sum.elim_inr]; split_ifs <;> norm_num
  obtain ⟨ℓ, l1, l2, l3, l4⟩ := rounding (J := Λ) (K := (Λ × V) ⊕ (Λ × Bool)) (T := hC.Ix) (fun a _ l => Sel a l) MM
    (fun a => P a.1) (fun a => M a.1) (fun a => hS.disj a.1) MM2 sK wK (fun k v => (wK01 k v).1)
    (fun k v => (wK01 k v).2) φ ci D (fun τ => ε' * D τ) (fun τ => one_pos.trans_le (D1 τ))
    (fun τ => mul_nonneg hε' (zero_le_one.trans (D1 τ))) (fun τ => disp_sq τ.1.2) hp (by
      have c1 : Fintype.card ((Λ × V) ⊕ (Λ × Bool)) = Fintype.card ι * (J + 1) * (n + 2) := by
        have q1 : Fintype.card (Λ × V) = Fintype.card Λ * n := Fintype.card_prod _ _
        have q2 : Fintype.card (Λ × Bool) = Fintype.card Λ * 2 := by rw [Fintype.card_prod, Fintype.card_bool]
        rw [Fintype.card_sum, q1, q2, cΛ]; ring
      have c2 : ∑ τ, 2 * Real.exp (-((ε' * D τ) ^ 2 / (2 * D τ))) ≤ 2 * (1 / 16) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (sum_congr rfl fun τ _ => ?_)) hsum) two_pos.le
        congr 2
        have := (one_pos.trans_le (D1 τ)).ne'
        change (ε' * D τ) ^ 2 / (2 * D τ) = ε' ^ 2 / 2 * D τ
        field_simp
      rw [c1, cΛ]; linarith) R σ (fun a => τ * (ss ρ a.2 * (α * ν))) (fun a => 2 * √(ss ρ a.2 * α))
    (fun a => by have := ss0 a.2; positivity) (fun a => by have := ss0 a.2; positivity)
    (fun a => ((hS.gap a.1).scale (M' := MM a) (c := α) (ss0 a.2).le (fun u v => by
        simp only [MM, wt]; ring)).pert (by linarith) (fun v => mul_nonneg (ss0 _).le (xn _ _))
        (fun v => mul_nonneg (ss0 _).le (xn _ _)) (fun v => msn a v) (fun v hv => msu a v (mem_union_left _ hv))
        (fun v hv => msu a v (mem_union_right _ hv)))
    (fun a u => Cb a (M a.1) subset_union_right (hS.mM _) u)
    (fun a u => by
      have := Cb a (P a.1) subset_union_left (hS.mP _) u
      simpa only [MMs a u] using this)
    (fun τ v b b' => lv_sub (σC v b) (σC v b'))
  have near : ∀ (a : Λ) (w : V → ℝ), (∀ v, 0 ≤ w v ∧ w v ≤ 1) →
      |√(∑ v, ms (σ v) (Sel a) * w v) - √(ss ρ a.2 * ∑ v, x a.1 v * w v)| ≤ 1 := by
    intro a w hw
    refine sqrt_close (sum_nonneg fun v _ => mul_nonneg (msn a v) (hw v).1)
      (mul_nonneg (ss0 _).le (sum_nonneg fun v _ => mul_nonneg (xn _ _) (hw v).1)) ?_
    rw [mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ v : V, e := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
          rw [← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg (hw v).1]
          exact (mul_le_of_le_one_right (abs_nonneg _) (hw v).2).trans (msc a v)
      _ = n * e := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ 1 := er.trans er1
  have tri : ∀ {a b c r : ℝ}, |a - b| ≤ r → |b - c| ≤ 1 → |a - c| ≤ r + 1 := fun h h' =>
    (abs_sub_le _ _ _).trans (add_le_add h h')
  have side : ∀ (a : Λ) (b : Bool), |√(#{v ∈ (if b then P a.1 else M a.1) | Sel a (ℓ v)} : ℝ) -
      √(ss ρ a.2 * m a.1)| ≤ R * √(8 * p) + 1 := by
    intro a b
    have h2 := tri (l3 (Sum.inr (a, b))) (near a (wK (Sum.inr (a, b))) (wK01 _))
    have e1 : ∑ v, x a.1 v * wK (Sum.inr (a, b)) v = m a.1 := by
      simp only [wK, Sum.elim_inr, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      cases b
      · exact hS.mM _
      · exact hS.mP _
    have e2 : ∑ v, (if sK (Sum.inr (a, b)) v (ℓ v) then (1:ℝ) else 0) * wK (Sum.inr (a, b)) v =
        #{v ∈ (if b then P a.1 else M a.1) | Sel a (ℓ v)} := by
      simp only [wK, sK, Sum.elim_inr, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      exact sum_boole (fun v => Sel a (ℓ v)) _
    rw [e1, e2] at h2; exact h2
  refine ⟨ℓ, fun v => ?_, l2, fun a u hu => ?_, fun a => side a true, fun a => side a false, ?_⟩
  · obtain ⟨b, hb⟩ := l1 v; rw [hb]; exact σC v b
  · have h2 := tri (l3 (Sum.inl (a, u))) (near a (wK (Sum.inl (a, u))) (wK01 _))
    have e1 : ∑ v, x a.1 v * wK (Sum.inl (a, u)) v = α := by
      simp only [wK, Sum.elim_inl]; rw [hS.wdeg hx0, if_pos hu]
    rw [e1] at h2; exact h2
  · have xb : ∀ Y, ∑ v, ∑ i, x i v * lv cc Y v i = 0 := by
      intro Y
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      let d : ℝ := (if (i, true) ∈ Y then 1 else 0) - if (i, false) ∈ Y then 1 else 0
      rw [← sum_subset (subset_univ (P i ∪ M i)) fun v _ hv => by rw [hS.xzero hv]; ring, sum_union (hS.disj i)]
      have a1 : ∑ v ∈ P i, x i v * lv cc Y v i = m i * d := by
        rw [← hS.mP, sum_mul]
        refine sum_congr rfl fun v hv => ?_
        simp [lv, nod, cc, hv, d]
      have a2 : ∑ v ∈ M i, x i v * lv cc Y v i = m i * -d := by
        rw [← hS.mM, sum_mul]
        refine sum_congr rfl fun v hv => ?_
        have : v ∉ P i := fun h => Finset.disjoint_left.1 (hS.disj i) h hv
        simp [lv, nod, cc, this, d]
      rw [a1, a2]; ring
    refine hC.levels (ℓ := fun v => (ℓ v).1) (fun v => by obtain ⟨b, hb⟩ := l1 v; rw [hb]; exact σC v b)
      (fun v i => x i v) (fun v i h => hS.xzero h) hS.one xb fun τ => ?_
    have h2 := l4 τ
    have h3 : |∑ v, av (σ v) (φ τ v)| ≤ ε1 := by
      have a1 : ∑ v, ∑ l, mass v l * φ τ v l = 0 := by
        rw [← xb τ.1.2]
        refine sum_congr rfl fun v _ => ?_
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        have : ∀ o, mass v (i, o) * φ τ v (i, o) = ma ρ o * (x i v * lv cc τ.1.2 v i) := fun o => by
          simp only [mass, φ]; ring
        simp only [this]; rw [← sum_mul, ma_sum, one_mul]
      rw [← sub_zero (∑ v, av (σ v) (φ τ v)), ← a1, ← sum_sub_distrib]
      calc _ ≤ ∑ v : V, e := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => hσ v _ fun l => by
              simp only [φ, lv]; split_ifs <;> norm_num)
        _ = n * e := by rw [sum_const, card_univ, nsmul_eq_mul]
        _ ≤ ε1 := er
    have h4 : |∑ v, φ τ v (ℓ v)| ≤ R * (ε' * D τ) + ε1 := by
      have := abs_sub_abs_le_abs_sub (∑ v, φ τ v (ℓ v)) (∑ v, av (σ v) (φ τ v))
      linarith
    refine h4.trans ?_
    have h5 := D1 τ
    have h6 : 0 ≤ ε1 := (by positivity : 0 ≤ (n:ℝ) * e).trans er
    change _ ≤ (R * ε' + ε1) * D τ
    nlinarith

end VT
