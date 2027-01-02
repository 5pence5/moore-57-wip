import Completing.Cover2

/-!
# Filling in a few vertices, part 1: the rows that are forced

`Q` is a set of vertices of a graph on `k^2+1` vertices, and the Moore rule holds between any two
vertices outside `Q`. Nothing is assumed inside `Q`. If some combination `ℓ` of outside vertices has
neighbourhood exactly `h` in `Q`, the row of `h` in a completion is forced, and equals `row`.
-/

namespace Finished

open Finset SimpleGraph Classical Matrix

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (Q : Finset V)

/-- number of outside neighbours -/
noncomputable def o (h : V) : ℚ := ∑ x ∈ Qᶜ, (a G h x : ℚ)

/-- what is missing from degree `k` -/
noncomputable def e (h : V) : ℚ := k - o G Q h

/-- the graph without the edges inside `Q`, with the missing degrees on the diagonal -/
noncomputable def BB : Matrix V V ℚ := fun x y =>
  if x ∈ Q ∧ y ∈ Q then (if x = y then e G k Q x else 0) else (a G x y : ℚ)

noncomputable def JJ : Matrix V V ℚ := fun _ _ => 1

noncomputable def MM : Matrix V V ℚ :=
  BB G k Q * BB G k Q + BB G k Q - JJ - ((k : ℚ) - 1) • (1 : Matrix V V ℚ)

/-- the combination `ℓ` of outside vertices has neighbourhood exactly `h` inside `Q` -/
def Inv (h : V) (ℓ : V → ℚ) : Prop :=
  (∀ w ∈ Q, ℓ w = 0) ∧ ∀ z ∈ Q, ∑ w, (a G z w : ℚ) * ℓ w = if z = h then 1 else 0

noncomputable def rw' (h : V) (ℓ : V → ℚ) : V → ℚ := fun y => BB G k Q h y - (MM G k Q *ᵥ ℓ) y

theorem mv (A : Matrix V V ℚ) (v : V → ℚ) (x : V) : (A *ᵥ v) x = ∑ y, A x y * v y := rfl

variable {G k Q}

theorem BB_out {x y : V} (h : x ∉ Q ∨ y ∉ Q) : BB G k Q x y = a G x y := by
  unfold BB; rw [ite_eq_right (by tauto)]

theorem BB_symm : (BB G k Q)ᵀ = BB G k Q := by
  ext x y
  simp only [transpose_apply, BB, a_symm G y x]
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h, and_comm]

theorem BB_s (x y : V) : BB G k Q x y = BB G k Q y x := by
  conv_lhs => rw [← BB_symm]
  rfl

theorem MM_s (x y : V) : MM G k Q x y = MM G k Q y x := by
  have : (MM G k Q)ᵀ = MM G k Q := by
    unfold MM
    simp only [transpose_sub, transpose_add, transpose_mul, BB_symm, transpose_smul, transpose_one]
    rfl
  conv_lhs => rw [← this]
  rfl

theorem MM_apply (x y : V) : MM G k Q x y = ∑ z, BB G k Q x z * BB G k Q z y + BB G k Q x y - 1
    - if x = y then (k : ℚ) - 1 else 0 := by
  have : (JJ : Matrix V V ℚ) x y = 1 := rfl
  unfold MM
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, this]
  split_ifs <;> simp

variable (hM : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0)
include hM

theorem deg_out {x : V} (hx : x ∉ Q) : ∑ y, (a G x y : ℚ) = k := by
  have h := hM x hx x hx
  unfold M at h
  rw [a_self, sum_congr rfl fun z _ => by rw [a_symm G z x, a_sq]] at h
  simp only [ite_true] at h
  have : ∑ y, a G x y = k := by linarith
  exact_mod_cast this

theorem BB_row (x : V) : ∑ y, BB G k Q x y = k := by
  by_cases hx : x ∈ Q
  · rw [← sum_add_sum_compl Q]
    have h1 : ∑ y ∈ Q, BB G k Q x y = e G k Q x := by
      rw [sum_eq_single_of_mem x hx]
      · simp [BB, hx]
      · intro y hy hxy; simp [BB, hx, hy, Ne.symm hxy]
    have h2 : ∑ y ∈ Qᶜ, BB G k Q x y = o G Q x :=
      sum_congr rfl fun y hy => BB_out (Or.inr (mem_compl.1 hy))
    rw [h1, h2]; unfold e; ring
  · rw [← deg_out hM hx]; exact sum_congr rfl fun y _ => BB_out (Or.inl hx)

theorem MM_out {x y : V} (hx : x ∉ Q) (hy : y ∉ Q) : MM G k Q x y = 0 := by
  have h : ((M G k x y : ℤ) : ℚ) = 0 := by rw [hM x hx y hy]; rfl
  rw [← h]
  rw [MM_apply]
  unfold M
  simp only [BB_out (Or.inl hx)]
  rw [sum_congr rfl fun z _ => by rw [BB_out (G := G) (k := k) (x := z) (Or.inr hy)]]
  push_cast; split_ifs <;> simp

variable (hn : Fintype.card V = k ^ 2 + 1)

theorem BB_J : BB G k Q * JJ = JJ * BB G k Q := by
  ext x y
  simp only [Matrix.mul_apply, JJ, mul_one, one_mul]
  rw [BB_row hM, sum_congr rfl fun z _ => BB_s z y, BB_row hM]

theorem BM : BB G k Q * MM G k Q = MM G k Q * BB G k Q := by
  unfold MM
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, BB_J hM,
    Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

include hn in
theorem MM_row (x : V) : ∑ y, MM G k Q x y = 0 := by
  simp only [MM_apply, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm, BB_row hM]
  simp_rw [← mul_sum, BB_row hM, ← sum_mul, BB_row hM]
  simp [hn]; ring

section
variable {h : V} {ℓ : V → ℚ} (hh : h ∈ Q) (hl : Inv G Q h ℓ)
include hl

theorem Ml_out {x : V} (hx : x ∉ Q) : (MM G k Q *ᵥ ℓ) x = 0 := by
  rw [mv]
  refine sum_eq_zero fun w _ => ?_
  by_cases hw : w ∈ Q
  · rw [hl.1 w hw, mul_zero]
  · rw [MM_out hM hx hw, zero_mul]

omit hM in
theorem Bl_in {z : V} (hz : z ∈ Q) : (BB G k Q *ᵥ ℓ) z = if z = h then 1 else 0 := by
  rw [← hl.2 z hz, mv]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : w ∈ Q
  · rw [hl.1 w hw]; simp
  · rw [BB_out (Or.inr hw)]

theorem r1 {x : V} (hx : x ∉ Q) : rw' G k Q h ℓ x = a G h x := by
  unfold rw'; rw [Ml_out hM hl hx, sub_zero, BB_out (Or.inr hx)]

include hh in
theorem r2 {x : V} (hx : x ∉ Q) :
    ∑ y, rw' G k Q h ℓ y * BB G k Q y x + rw' G k Q h ℓ x = 1 := by
  have e1 : ∑ y, (MM G k Q *ᵥ ℓ) y * BB G k Q y x = MM G k Q x h := by
    have : ∑ y, (MM G k Q *ᵥ ℓ) y * BB G k Q y x = (BB G k Q *ᵥ (MM G k Q *ᵥ ℓ)) x := by
      rw [mv (BB G k Q)]
      exact sum_congr rfl fun y _ => by rw [BB_s x y, mul_comm]
    rw [this, mulVec_mulVec, BM hM, ← mulVec_mulVec, mv (MM G k Q)]
    refine (sum_eq_single h ?_ (by simp)).trans ?_
    · intro y _ hy
      by_cases hyQ : y ∈ Q
      · rw [Bl_in hl hyQ, ite_eq_right hy, mul_zero]
      · rw [MM_out hM hx hyQ, zero_mul]
    · rw [Bl_in hl hh, ite_eq_left rfl, mul_one]
  have hne : h ≠ x := fun c => hx (c ▸ hh)
  have e2 : ∑ y, BB G k Q h y * BB G k Q y x + BB G k Q h x = MM G k Q h x + 1 := by
    rw [MM_apply, ite_eq_right hne]; ring
  unfold rw'
  simp_rw [sub_mul]
  rw [sum_sub_distrib, e1, Ml_out hM hl hx, MM_s x h]; linarith

include hn in
theorem r3 : ∑ y, rw' G k Q h ℓ y = k := by
  unfold rw'
  rw [sum_sub_distrib, BB_row hM]
  have : ∑ y, (MM G k Q *ᵥ ℓ) y = 0 := by
    simp only [mulVec, dotProduct]
    rw [sum_comm]
    refine sum_eq_zero fun w _ => ?_
    rw [← sum_mul, sum_congr rfl fun y _ => MM_s y w, MM_row hM hn, zero_mul]
  rw [this, sub_zero]

include hh hn in
/-- two forced rows satisfy the Moore rule -/
theorem r4 {h' : V} {ℓ' : V → ℚ} (hl' : Inv G Q h' ℓ') (hh' : h' ∈ Q) :
    ∑ y, rw' G k Q h ℓ y * rw' G k Q h' ℓ' y + rw' G k Q h ℓ h'
      = 1 + if h = h' then (k : ℚ) - 1 else 0 := by
  set n := rw' G k Q h ℓ with hndef
  let m : V → ℚ := fun x => ∑ y, n y * BB G k Q y x
  have hm : ∀ v : V → ℚ, ∑ y, n y * (BB G k Q *ᵥ v) y = ∑ x, m x * v x := by
    intro v
    simp only [mulVec, dotProduct, m, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have hr : ∀ x, x ∉ Q → m x = 1 - n x := fun x hx => by
    have := r2 hM hh hl hx; simp only [m]; linarith
  -- against a vector known on `Q`
  have s1 : ∑ x, m x * ℓ' x = ∑ x, ℓ' x - ∑ x, n x * ℓ' x := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ Q
    · rw [hl'.1 x hx]; ring
    · rw [hr x hx]; ring
  have s2 : ∑ x, m x * (BB G k Q *ᵥ ℓ') x
      = ∑ x, (BB G k Q *ᵥ ℓ') x - ∑ x, n x * (BB G k Q *ᵥ ℓ') x + (m h' - 1 + n h') := by
    have : ∀ x, m x * (BB G k Q *ᵥ ℓ') x = (BB G k Q *ᵥ ℓ') x - n x * (BB G k Q *ᵥ ℓ') x
        + (if x = h' then m h' - 1 + n h' else 0) := by
      intro x
      by_cases hx : x ∈ Q
      · rw [Bl_in hl' hx]
        by_cases c : x = h'
        · subst c; simp
        · simp [c]
      · have : x ≠ h' := fun c => hx (c ▸ hh')
        rw [hr x hx]; simp only [this, ite_false]; ring
    rw [sum_congr rfl fun x _ => this x, sum_add_distrib, sum_sub_distrib]; simp
  have s3 : ∑ x, (BB G k Q *ᵥ ℓ') x = k * ∑ x, ℓ' x := by
    simp only [mulVec, dotProduct]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [← sum_mul, sum_congr rfl fun y _ => BB_s y w, BB_row hM]
  have s4 : ∑ x, n x * ℓ' x = if h = h' then 1 else 0 := by
    rw [← hl'.2 h hh]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w ∈ Q
    · rw [hl'.1 w hw]; simp
    · rw [hndef, r1 hM hl hw]
  have s5 : ∀ y, rw' G k Q h' ℓ' y = BB G k Q y h' - ((BB G k Q *ᵥ (BB G k Q *ᵥ ℓ')) y
      + (BB G k Q *ᵥ ℓ') y - ∑ x, ℓ' x - ((k : ℚ) - 1) * ℓ' y) := by
    intro y
    have : (JJ *ᵥ ℓ') y = ∑ x, ℓ' x := by simp [JJ, mulVec, dotProduct]
    unfold rw' MM
    rw [sub_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, BB_s h' y]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
  have s6 : ∑ y, n y * rw' G k Q h' ℓ' y = m h' - ∑ x, m x * (BB G k Q *ᵥ ℓ') x
      - ∑ x, m x * ℓ' x + (∑ y, n y) * ∑ x, ℓ' x + ((k : ℚ) - 1) * ∑ x, n x * ℓ' x := by
    rw [← hm, ← hm]
    simp only [m]
    rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by rw [s5]; ring
  rw [s6, s2, hm, s1, s3, s4, r3 hM hn hl]
  split_ifs <;> ring

include hh hn in
theorem r5 {h' : V} {ℓ' : V → ℚ} (hl' : Inv G Q h' ℓ') (hh' : h' ∈ Q) :
    rw' G k Q h ℓ h' = rw' G k Q h' ℓ' h := by
  have e1 := r4 hM hn hh hl hl' hh'
  have e2 := r4 hM hn hh' hl' hl hh
  rw [sum_congr rfl fun y _ => mul_comm _ _] at e2
  simp only [eq_comm (a := h') (b := h)] at e2; linarith

end

end Finished
