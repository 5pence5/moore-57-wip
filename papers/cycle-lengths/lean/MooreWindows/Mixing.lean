import MooreWindows.Base

/-! # A finite second moment on a graph without 4-cycles

Orders can collide at the same endpoint. The diagonal term below
means *equal endpoints*, even for distinct orders. -/
namespace MooreWindows.Laps
open Finset
variable {X Y V : Type}

noncomputable section
open Classical

def ind (P : Prop) : ℚ := if P then 1 else 0
theorem ind_nn (P) : 0 ≤ ind P := by unfold ind; split <;> norm_num
theorem ind_le (P) : ind P ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_card (s : Finset X) (P : X → Prop) [DecidablePred P] :
    ∑ i ∈ s, ind (P i) = ((s.filter P).card : ℚ) := by
  rw [← sum_boole P s]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [ind,h]

def Atoms (A : Finset X) (u : X → V) (a : ℚ) :=
  ∀ z, ∑ x ∈ A, ind (u x = z) ≤ a * A.card

def Unique (E : V → V → Prop) :=
  ∀ u u' v w, u ≠ u' → E u v → E u' v → E u w → E u' w → v = w

private theorem common {E : V → V → Prop} (he : Unique E)
    {B : Finset Y} {v : Y → V} {b : ℚ} (hb : Atoms B v b) (hb0 : 0 ≤ b)
    (u w : V) :
    ∑ y ∈ B, ind (E u (v y)) * ind (E w (v y)) ≤
      ind (w=u) * (∑ y ∈ B, ind (E u (v y))) + b * B.card := by
  by_cases hw : w = u
  · subst w
    rw [show ind (u = u) = 1 by simp [ind], one_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact sum_le_sum fun y _ => mul_le_of_le_one_right (ind_nn _) (ind_le _)
  rw [show ind (w = u) = 0 by simp [ind,hw], zero_mul, zero_add]
  by_cases hx : ∃ z, E u z ∧ E w z
  · obtain ⟨z,hz,hz'⟩ := hx
    apply le_trans _ (hb z)
    apply sum_le_sum
    intro y _
    by_cases hy : E u (v y) ∧ E w (v y)
    · have h := he u w (v y) z (Ne.symm hw) hy.1 hy.2 hz hz'
      simp [ind,h,hz,hz']
    · unfold ind
      split_ifs <;> norm_num
      tauto
  · apply le_trans _ (show (0:ℚ) ≤ b * B.card by positivity)
    rw [← sum_const_zero (s := B)]
    apply sum_le_sum
    intro y _
    have h : ¬ (E u (v y) ∧ E w (v y)) := fun h => hx ⟨v y,h⟩
    unfold ind
    split_ifs <;> norm_num
    tauto

private theorem quadratic {p a b c n : ℚ} (hn : 0 ≤ n)
    (h0 : 0 ≤ c) (ha : a ≤ c) (hc : a*c+b ≤ c^2)
    (hp : p^2 ≤ a*n*p + b*n^2) : p ≤ c*n := by
  by_contra! h
  have ht : 0 < p+c*n-a*n := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hn,mul_nonneg h0 hn]
  nlinarith only [mul_pos (sub_pos.mpr h) ht, mul_le_mul_of_nonneg_right hc (sq_nonneg n),hp]

/-- A block of independent choices with bounded point masses. -/
theorem mix {E : V → V → Prop} (he : Unique E)
    {A : Finset X} {B : Finset Y} {u : X → V} {v : Y → V}
    {a b c : ℚ} (hu : Atoms A u a) (hv : Atoms B v b) (hb : 0 ≤ b)
    (hc0 : 0 ≤ c) (ha : a ≤ c) (hc : a*c+b ≤ c^2) :
    ∑ x ∈ A, ∑ y ∈ B, ind (E (u x) (v y)) ≤ c * (A.card * (B.card:ℚ)) := by
  let e := fun x y => ind (E (u x) (v y))
  let f := fun x => ∑ y ∈ B, e x y
  let d := fun y => ∑ x ∈ A, e x y
  have hx (x : X) : (∑ y ∈ B, e x y * d y) ≤
      a*A.card*f x + A.card*(b*(B.card:ℚ)) := by
    unfold d
    simp only [mul_sum]
    rw [sum_comm]
    have hs := sum_le_sum (s := A)
      (fun x' _ => common he hv hb (u x) (u x'))
    rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at hs
    apply le_trans hs
    exact add_le_add_left (mul_le_mul_of_nonneg_right (hu (u x))
      (sum_nonneg fun _ _ => ind_nn _)) _
  have hh := sum_le_sum (s := A) (fun x _ => hx x)
  rw [sum_comm, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hh
  simp only [← sum_mul] at hh
  have h2 : (∑ y ∈ B, d y ^ 2) ≤
      a*A.card*(∑ x ∈ A, f x) + A.card*(A.card*(b*(B.card:ℚ))) := by
    simpa only [sq] using hh
  have cs := sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℚ)) d
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have heq : ∑ y ∈ B, d y = ∑ x ∈ A, f x := sum_comm
  rw [heq] at cs
  apply quadratic (by positivity) hc0 ha hc
  exact le_trans cs ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by
    change (B.card:ℚ) * _ = a * (A.card * (B.card:ℚ)) * (∑ x ∈ A, f x) + _
    ring))

end
end MooreWindows.Laps
