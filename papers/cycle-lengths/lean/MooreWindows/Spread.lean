import MooreWindows.ShortDegrees
import MooreWindows.Mixing

/-!
# Two spread-out families of vertices have few edges between them

If A is the adjacency matrix then (A + 1/2)^2 acts as 225/4 on vectors with sum
zero. So two such vectors f and g with disjoint supports satisfy
f^T A g ≤ (15/2) |f| |g|. No eigenvalues are needed, only the square of A.
-/
namespace MooreWindows.Short.Moore
open Finset
open MooreWindows.Laps (ind ind_card)
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V)

/-- Sum over the neighbours. -/
def nb (f : V → ℚ) (v : V) : ℚ := ∑ w, (G.a v w : ℚ) * f w

theorem nb_sq (f : V → ℚ) :
    ∑ v, G.nb f v ^ 2 = 56 * ∑ v, f v ^ 2 + (∑ v, f v)^2 - ∑ v, f v * G.nb f v := by
  have sat (x y : V) : ∑ z, (G.a z x : ℚ) * G.a z y = 1 + (if x = y then 56 else 0) - G.a x y := by
    have h := (G.common x y).trans (G.sat x y)
    have e : ∑ z, G.a z x * G.a z y = ∑ z, G.a x z * G.a y z :=
      sum_congr rfl fun z _ => by rw [G.a_symm z x,G.a_symm z y]
    rw [← e] at h
    exact_mod_cast h
  have e1 : ∑ v, G.nb f v ^ 2 = ∑ x, ∑ y, f x * f y * ∑ z, (G.a z x : ℚ) * G.a z y := by
    unfold nb
    simp_rw [sq,sum_mul_sum,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  rw [e1]
  simp_rw [sat]
  have e2 (x : V) : ∑ y, f x * f y * (1 + (if x = y then 56 else 0) - (G.a x y : ℚ)) =
      f x * (∑ y, f y) + 56 * f x ^ 2 - f x * G.nb f x := by
    unfold nb
    have : ∀ y, f x * f y * (1 + (if x = y then 56 else 0) - (G.a x y : ℚ)) =
        f x * f y + (if x = y then 56 * f x * f y else 0) - f x * (G.a x y * f y) := by
      intro y; split <;> ring
    simp_rw [this]
    rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq,← mul_sum,← mul_sum]
    simp only [mem_univ,ite_true]
    ring
  simp_rw [e2]
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum]
  ring

theorem spectral (f g : V → ℚ) (hg : ∑ v, g v = 0) (dis : ∀ v, f v * g v = 0) {t : ℚ} (ht : 0 < t) :
    ∑ v, f v * G.nb g v ≤ 15/4 * (t * ∑ v, f v ^ 2 + t⁻¹ * ∑ v, g v ^ 2) := by
  have n := G.nb_sq g
  rw [hg] at n
  have e : ∑ v, (G.nb g v + g v / 2)^2 = 225/4 * ∑ v, g v ^ 2 := by
    have : ∀ v, (G.nb g v + g v / 2)^2 = G.nb g v ^ 2 + g v * G.nb g v + 1/4 * g v ^ 2 := by
      intro v; ring
    simp_rw [this]
    rw [sum_add_distrib,sum_add_distrib,n,← mul_sum]
    ring
  have p (v : V) : f v * G.nb g v ≤
      15/4 * t * f v ^ 2 + 1/15 * t⁻¹ * (G.nb g v + g v / 2)^2 := by
    have h := sq_nonneg (15/2 * t * f v - (G.nb g v + g v / 2))
    have d := dis v
    have i : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1/15 * t⁻¹ by positivity)
    have : 1/15 * t⁻¹ * (15/2 * t * f v - (G.nb g v + g v / 2))^2 =
        15/4 * (t * t⁻¹) * t * f v ^ 2 - (t * t⁻¹) * (f v * G.nb g v + (f v * g v)/2) +
          1/15 * t⁻¹ * (G.nb g v + g v / 2)^2 := by ring
    rw [this,i,d] at h'
    linarith
  have := sum_le_sum (s := univ) fun v _ => p v
  rw [sum_add_distrib,← mul_sum,← mul_sum,e] at this
  linarith

section
variable {X Y : Type} (A : Finset X) (u : X → V)

/-- How often the value v is taken. -/
noncomputable def times (v : V) : ℚ := ∑ x ∈ A, ind (u x = v)

omit [DecidableEq V] in
theorem times_sum (F : V → ℚ) : ∑ v, times A u v * F v = ∑ x ∈ A, F (u x) := by
  unfold times
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (u x)]
  · simp [ind]
  · intro v _ h; simp [ind,Ne.symm h]
  · simp

/-- At most the expected number of adjacent pairs, plus an error for repeated values. -/
theorem pairs (B : Finset Y) (w : Y → V) {P Q : Finset V} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (cP : #P = 56 * p) (cQ : #Q = 56 * q) (dis : Disjoint P Q)
    (hu : ∀ x ∈ A, u x ∈ P) (hw : ∀ y ∈ B, w y ∈ Q)
    (dP : ∀ v ∈ Q, G.d P v = p) (dQ : ∀ v ∈ P, G.d Q v = q) (hA : 0 < #A) (hB : 0 < #B) :
    ∑ x ∈ A, ∑ y ∈ B, ind (w y ∈ G.N (u x)) ≤ (#A * #B : ℚ) * (1/56 + 15/4 *
      ((∑ x ∈ A, ∑ y ∈ A, ind (u x = u y)) / (#A:ℚ)^2 - 1/(56*p) +
       ((∑ x ∈ B, ∑ y ∈ B, ind (w x = w y)) / (#B:ℚ)^2 - 1/(56*q)))) := by
  have a0 : (0:ℚ) < #A := by exact_mod_cast hA
  have b0 : (0:ℚ) < #B := by exact_mod_cast hB
  have p0 : (0:ℚ) < p := by exact_mod_cast hp
  have q0 : (0:ℚ) < q := by exact_mod_cast hq
  let α : ℚ := #A / (56*p)
  let β : ℚ := #B / (56*q)
  let f := fun v => times A u v - α * (if v ∈ P then 1 else 0)
  let g := fun v => times B w v - β * (if v ∈ Q then 1 else 0)
  have zero {Z : Type} {A : Finset Z} {u : Z → V} {P : Finset V} (h : ∀ x ∈ A, u x ∈ P) {v : V} (hv : v ∉ P) :
      times A u v = 0 :=
    sum_eq_zero fun x hx => by
      have : u x ≠ v := fun e => hv (e ▸ h x hx)
      simp [ind,this]
  have mass {Z : Type} (A : Finset Z) (u : Z → V) : ∑ v, times A u v = #A := by
    have := times_sum A u (fun _ => 1)
    simpa using this
  have size (P : Finset V) : ∑ v, (if v ∈ P then (1:ℚ) else 0) = #P := by simp
  have self {Z : Type} {A : Finset Z} {u : Z → V} {P : Finset V} {p : ℕ} (hp : (0:ℚ) < p) (cP : #P = 56*p)
      (h : ∀ x ∈ A, u x ∈ P) :
      ∑ v, (times A u v - (#A / (56*p) : ℚ) * (if v ∈ P then 1 else 0))^2 =
        (∑ x ∈ A, ∑ y ∈ A, ind (u x = u y)) - (#A:ℚ)^2 / (56*p) := by
    have e : ∀ v, (times A u v - (#A / (56*p) : ℚ) * (if v ∈ P then 1 else 0))^2 =
        times A u v * times A u v - 2 * (#A / (56*p)) * (times A u v * (if v ∈ P then 1 else 0)) +
          (#A / (56*p))^2 * (if v ∈ P then 1 else 0) := by
      intro v; split <;> ring
    simp_rw [e]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,size,times_sum,times_sum,cP]
    have e1 : ∑ x ∈ A, (if u x ∈ P then (1:ℚ) else 0) = #A := by
      rw [sum_congr rfl fun x hx => ite_eq_left (h x hx)]; simp
    have e2 : ∑ x ∈ A, times A u (u x) = ∑ x ∈ A, ∑ y ∈ A, ind (u x = u y) := by
      unfold times; rw [sum_comm]
    rw [e1,e2]
    push_cast
    field_simp
    ring
  have hg : ∑ v, g v = 0 := by
    simp only [g]
    rw [sum_sub_distrib,← mul_sum,mass,size,cQ]
    simp only [β]; push_cast; field_simp; ring
  have hd (v) : f v * g v = 0 := by
    by_cases h : v ∈ P
    · have h' : v ∉ Q := fun h' => disjoint_left.mp dis h h'
      simp [g,zero hw h',h']
    · simp [f,zero hu h,h]
  have main := G.spectral f g hg hd (t := #B / #A) (by positivity)
  have sf : ∑ v, f v ^ 2 = _ := self p0 cP hu
  have sg : ∑ v, g v ^ 2 = _ := self q0 cQ hw
  rw [sf,sg] at main
  -- the left side
  have nbQ (v) : ∑ z, (G.a v z : ℚ) * (if z ∈ Q then 1 else 0) = (G.d Q v : ℚ) := by
    rw [← G.row]; push_cast; simp
  have nbg (v) : G.nb g v = (∑ y ∈ B, (G.a v (w y) : ℚ)) - β * (G.d Q v : ℚ) := by
    unfold nb
    simp only [g,mul_sub]
    rw [sum_sub_distrib]
    congr 1
    · rw [← times_sum B w (fun z => (G.a v z : ℚ))]
      exact sum_congr rfl fun z _ => mul_comm _ _
    · rw [← nbQ,mul_sum]
      exact sum_congr rfl fun z _ => by ring
  have left : ∑ v, f v * G.nb g v = (∑ x ∈ A, ∑ y ∈ B, ind (w y ∈ G.N (u x))) - #A * #B / 56 := by
    have e : ∀ v, f v * G.nb g v = times A u v * G.nb g v -
        α * ((if v ∈ P then 1 else 0) * G.nb g v) := by intro v; simp only [f]; ring
    simp_rw [e]
    rw [sum_sub_distrib,← mul_sum,times_sum]
    have e1 : ∑ x ∈ A, G.nb g (u x) = (∑ x ∈ A, ∑ y ∈ B, ind (w y ∈ G.N (u x))) - #A * (β * q) := by
      have : ∀ x ∈ A, G.nb g (u x) = (∑ y ∈ B, ind (w y ∈ G.N (u x))) - β * q := by
        intro x hx
        rw [nbg,dQ _ (hu x hx)]
        congr 1
        refine sum_congr rfl fun y _ => ?_
        unfold a ind; split <;> simp
      rw [sum_congr rfl this,sum_sub_distrib,sum_const,nsmul_eq_mul]
    have e2 : ∑ v, (if v ∈ P then (1:ℚ) else 0) * G.nb g v = 0 := by
      have s1 : ∑ v, (if v ∈ P then (1:ℚ) else 0) * G.nb g v = ∑ v ∈ P, G.nb g v := by simp
      have s2 : ∑ v ∈ P, ∑ y ∈ B, (G.a v (w y) : ℚ) = #B * p := by
        rw [sum_comm]
        have : ∀ y ∈ B, ∑ v ∈ P, (G.a v (w y) : ℚ) = p := by
          intro y hy
          have h := (G.row P (w y)).trans (dP _ (hw y hy))
          simp_rw [fun v => G.a_symm v (w y)]
          exact_mod_cast h
        rw [sum_congr rfl this,sum_const,nsmul_eq_mul]
      rw [s1]
      simp_rw [nbg]
      rw [sum_sub_distrib,s2,sum_congr rfl fun v hv => by rw [dQ v hv],sum_const,cP,nsmul_eq_mul]
      simp only [β]; push_cast; field_simp; ring
    rw [e1,e2]
    simp only [β]; field_simp; ring
  rw [left] at main
  have r : (#A * #B : ℚ) * (1/56 + 15/4 *
      ((∑ x ∈ A, ∑ y ∈ A, ind (u x = u y)) / (#A:ℚ)^2 - 1/(56*p) +
       ((∑ x ∈ B, ∑ y ∈ B, ind (w x = w y)) / (#B:ℚ)^2 - 1/(56*q)))) =
      #A * #B / 56 + 15/4 * ((#B / #A : ℚ) * ((∑ x ∈ A, ∑ y ∈ A, ind (u x = u y)) - (#A:ℚ)^2 / (56*p)) +
        (#B / #A : ℚ)⁻¹ * ((∑ x ∈ B, ∑ y ∈ B, ind (w x = w y)) - (#B:ℚ)^2 / (56*q))) := by
    field_simp
  rw [r]
  linarith
end

end MooreWindows.Short.Moore
