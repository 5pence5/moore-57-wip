import HamExp.CutStatement

/-! # The cutting theorem -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false

section nb
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma nb_mono_set {F : V → V → ℝ} {I J : Finset V} {v : ℝ} (h : NB F I v) (hJ : J ⊆ I) :
    NB F J v := fun g =>
  (sum_le_sum_of_subset_of_nonneg hJ fun _ _ _ => sq_nonneg _).trans (h g)

lemma nb_mono_v {F : V → V → ℝ} {I : Finset V} {v w : ℝ} (h : NB F I v) (hv : 0 ≤ v) (hw : v ≤ w) :
    NB F I w := fun g =>
  (h g).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hw 2) (by positivity))

/-- a Cauchy–Schwarz step: from `∑ a b ≤ C √∑a² √∑b²` with `a = b` get `∑ a² ≤ C² ⋯` -/
lemma sq_le_of_self {S T : ℝ} {C : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (_hC : 0 ≤ C)
    (h : S ≤ C * (√S * √T)) : S ≤ C ^ 2 * T := by
  have hs := Real.sq_sqrt hS; have ht := Real.sq_sqrt hT
  have a := Real.sqrt_nonneg S; have b := Real.sqrt_nonneg T
  rcases eq_or_lt_of_le a with h0 | h0
  · have S0 : S = 0 := by rw [← hs, ← h0]; ring
    rw [S0]; positivity
  have : √S ≤ C * √T := le_of_mul_le_mul_left (by nlinarith : √S * √S ≤ √S * (C * √T)) h0
  have := pow_le_pow_left₀ a this 2
  rw [hs, mul_pow, ht] at this; exact this

/-- The rows of the transpose have the same bound. -/
lemma nb_transpose (M : V → V → ℝ) (P Y : Finset V) {v : ℝ} (hv : 0 ≤ v)
    (h : NB (fun x z => if z ∈ Y then M x z else 0) P v) :
    NB (fun y x => if x ∈ P then M x y else 0) Y v := by
  intro g
  let hh : V → ℝ := fun y => if y ∈ Y then ∑ x ∈ P, M x y * g x else 0
  have row : ∀ y, (∑ z, (if z ∈ P then M z y else 0) * g z) = ∑ x ∈ P, M x y * g x := fun y => by
    simp only [ite_mul, zero_mul]; rw [sum_ite_mem, univ_inter]
  have col : ∀ x, (∑ z, (if z ∈ Y then M x z else 0) * hh z) = ∑ y ∈ Y, M x y * hh y := fun x => by
    simp only [ite_mul, zero_mul]; rw [sum_ite_mem, univ_inter]
  simp only [row]
  have e1 : ∑ y ∈ Y, (∑ x ∈ P, M x y * g x) ^ 2 = ∑ z, hh z ^ 2 := by
    have : ∀ z, hh z ^ 2 = if z ∈ Y then (∑ x ∈ P, M x z * g x) ^ 2 else 0 := by
      intro z; simp only [hh]; split_ifs <;> simp
    rw [sum_congr rfl fun z _ => this z, sum_ite_mem, univ_inter]
  have e2 : ∑ z, hh z ^ 2 = ∑ x ∈ P, g x * ∑ y ∈ Y, M x y * hh y := by
    have e3 : ∑ z, hh z ^ 2 = ∑ y ∈ Y, hh y * ∑ x ∈ P, M x y * g x := by
      rw [← e1]; exact sum_congr rfl fun y hy => by simp only [hh, if_pos hy]; ring
    rw [e3]; simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have cs : ∑ x ∈ P, g x * ∑ y ∈ Y, M x y * hh y ≤
      √(∑ x ∈ P, g x ^ 2) * √(∑ x ∈ P, (∑ y ∈ Y, M x y * hh y) ^ 2) :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  have b := h hh
  simp only [col] at b
  have gP : ∑ x ∈ P, g x ^ 2 ≤ ∑ z, g z ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  rw [e1]
  have c2 : √(∑ x ∈ P, (∑ y ∈ Y, M x y * hh y) ^ 2) ≤ v * √(∑ z, hh z ^ 2) := by
    rw [← Real.sqrt_sq hv, ← Real.sqrt_mul (sq_nonneg v)]; exact Real.sqrt_le_sqrt b
  have c3 : √(∑ x ∈ P, g x ^ 2) ≤ √(∑ z, g z ^ 2) := Real.sqrt_le_sqrt gP
  have H : ∑ z, hh z ^ 2 ≤ v * (√(∑ z, g z ^ 2) * √(∑ z, hh z ^ 2)) := by
    refine (e2.le.trans cs).trans ?_
    calc _ ≤ √(∑ z, g z ^ 2) * (v * √(∑ z, hh z ^ 2)) :=
          mul_le_mul c3 c2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have H2 : ∑ z, hh z ^ 2 ≤ v * (√(∑ z, hh z ^ 2) * √(∑ z, g z ^ 2)) := by
    rw [mul_comm (√(∑ z, hh z ^ 2))]; exact H
  exact sq_le_of_self (by positivity) (by positivity) hv H2

/-- From the row bound of the transpose to the two-sided form. -/
lemma bil_of_nb (M : V → V → ℝ) (P Q : Finset V) {v : ℝ} (hv : 0 ≤ v)
    (h : NB (fun y x => if x ∈ P then M x y else 0) Q v) (f g : V → ℝ) :
    |∑ x ∈ P, ∑ y ∈ Q, f x * M x y * g y| ≤ v * (√(∑ x ∈ P, f x ^ 2) * √(∑ y ∈ Q, g y ^ 2)) := by
  let f' : V → ℝ := fun x => if x ∈ P then f x else 0
  have b := h f'
  have row : ∀ y, (∑ z, (if z ∈ P then M z y else 0) * f' z) = ∑ x ∈ P, f x * M x y := fun y => by
    simp only [f', ite_mul, zero_mul, mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter]
    exact sum_congr rfl fun x hx => by rw [if_pos hx]; ring
  simp only [row] at b
  have ef : ∑ z, f' z ^ 2 = ∑ x ∈ P, f x ^ 2 := by
    have : ∀ z, f' z ^ 2 = if z ∈ P then f z ^ 2 else 0 := by
      intro z; simp only [f']; split_ifs <;> simp
    rw [sum_congr rfl fun z _ => this z, sum_ite_mem, univ_inter]
  rw [ef] at b
  have e : ∑ x ∈ P, ∑ y ∈ Q, f x * M x y * g y = ∑ y ∈ Q, g y * ∑ x ∈ P, f x * M x y := by
    rw [sum_comm]; refine sum_congr rfl fun y _ => ?_; rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∑ y ∈ Q, |g y * ∑ x ∈ P, f x * M x y| ≤
      √(∑ y ∈ Q, g y ^ 2) * √(∑ y ∈ Q, (∑ x ∈ P, f x * M x y) ^ 2) := by
    simp only [abs_mul]
    have := Real.sum_mul_le_sqrt_mul_sqrt Q (fun y => |g y|) (fun y => |∑ x ∈ P, f x * M x y|)
    simpa only [sq_abs] using this
  refine this.trans ?_
  have c : √(∑ y ∈ Q, (∑ x ∈ P, f x * M x y) ^ 2) ≤ v * √(∑ x ∈ P, f x ^ 2) := by
    rw [← Real.sqrt_sq hv, ← Real.sqrt_mul (sq_nonneg v)]; exact Real.sqrt_le_sqrt b
  calc _ ≤ √(∑ y ∈ Q, g y ^ 2) * (v * √(∑ x ∈ P, f x ^ 2)) :=
        mul_le_mul_of_nonneg_left c (Real.sqrt_nonneg _)
    _ = _ := by ring

end nb

section real

lemma sqrt_le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b ^ 2) : √a ≤ b := by
  calc √a ≤ √(b ^ 2) := Real.sqrt_le_sqrt h
    _ = b := Real.sqrt_sq hb

lemma sqrt_sub_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) : √a - √b ≤ √(a - b) := by
  have h1 := Real.sq_sqrt hb; have h2 := Real.sq_sqrt (show 0 ≤ a - b by linarith)
  have h3 := Real.sqrt_nonneg b; have h4 := Real.sqrt_nonneg (a - b)
  have : √a ≤ √b + √(a - b) := sqrt_le_of_sq (by positivity) (by nlinarith)
  linarith

lemma rho_pow_sq (r : ℕ) : (rho ^ r) ^ 2 * (2 : ℝ) ^ r = 1 := by
  rw [← pow_mul, mul_comm r 2, pow_mul, rho_sq, ← mul_pow]; norm_num

/-- the vertices left over move a scaled square root by at most `1` -/
lemma leftover (r : ℕ) {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) (hd : A - B ≤ 2 ^ r) :
    |rho ^ r * √A - rho ^ r * √B| ≤ 1 := by
  have hr : 0 ≤ rho ^ r := pow_nonneg rho_pos.le r
  have s1 : √B ≤ √A := Real.sqrt_le_sqrt hBA
  have s2 := sqrt_sub_le hB hBA
  have s3 : √(A - B) ≤ √((2 : ℝ) ^ r) := Real.sqrt_le_sqrt hd
  have s4 : rho ^ r * √((2 : ℝ) ^ r) = 1 := by
    rw [← Real.sqrt_sq hr, ← Real.sqrt_mul (sq_nonneg _), rho_pow_sq, Real.sqrt_one]
  rw [abs_le]; constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left (s2.trans s3) hr]

/-- degrees from square roots -/
lemma deg_close {β η d D m n p M ρ : ℝ} (hM : 0 < M) (hρ : 0 ≤ ρ) (hρM : ρ ^ 2 * M = 1)
    (hnm : n * M ≤ m) (hmn : m < (n + 1) * M) (hd : 0 ≤ d) (hD : 0 ≤ D)
    (h1 : |√d - ρ * √D| ≤ 10 * √p) (h2 : |D - β * m| ≤ η / 8 * (β * m)) (hβ : 0 < β)
    (hβ1 : β ≤ 8 / 7) (hη : 0 < η) (hη1 : η ≤ 1) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hK : 10 ^ 6 * p ≤ η ^ 2 * (β * n)) : |d - β * n| ≤ η * (β * n) := by
  have hm0 : 0 ≤ m := by nlinarith
  set u := ρ * √D with hu
  have hsD := Real.sq_sqrt hD
  have hu2 : u ^ 2 * M = D := by rw [hu, mul_pow, hsD]; linear_combination D * hρM
  have u0 : 0 ≤ u := by positivity
  obtain ⟨a1, a2⟩ := abs_le.1 h2
  have c1 : 0 ≤ β * (1 - η / 8) := by nlinarith
  have c2 : 0 ≤ β * (1 + η / 8) := by nlinarith
  have lo : β * n * (1 - η / 8) ≤ u ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hM
    rw [hu2]; nlinarith [mul_le_mul_of_nonneg_left hnm c1]
  have hi : u ^ 2 ≤ β * (n + 1) * (1 + η / 8) := by
    refine le_of_mul_le_mul_right ?_ hM
    rw [hu2]; nlinarith [mul_le_mul_of_nonneg_left hmn.le c2]
  set A := √(β * n) with hA
  have hA2 : A ^ 2 = β * n := Real.sq_sqrt (by positivity)
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  have uA : u ≤ 3 / 2 * A := by
    rw [← Real.sqrt_sq u0]
    refine sqrt_le_of_sq (by positivity) ?_
    nlinarith
  have p0 : 0 ≤ p := by linarith
  have hsp := Real.sq_sqrt p0
  have sp0 := Real.sqrt_nonneg p
  have spA : √p ≤ η * A / 1000 := sqrt_le_of_sq (by positivity) (by nlinarith)
  set s := √d with hs
  have hs2 : s ^ 2 = d := Real.sq_sqrt hd
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  obtain ⟨b1, b2⟩ := abs_le.1 h1
  have t2 : (s - u) ^ 2 ≤ (10 * √p) ^ 2 := sq_le_sq' b1 b2
  have tu1 : (s - u) * u ≤ 10 * √p * u := mul_le_mul_of_nonneg_right b2 u0
  have tu2 : -(10 * √p * u) ≤ (s - u) * u := by
    have := mul_le_mul_of_nonneg_right b1 u0; linarith
  have E1 : s ^ 2 - u ^ 2 ≤ 20 * (√p * u) + 100 * p := by
    have : s ^ 2 - u ^ 2 = (s - u) ^ 2 + 2 * ((s - u) * u) := by ring
    rw [this]; have : (10 * √p) ^ 2 = 100 * p := by rw [mul_pow, hsp]; norm_num
    linarith
  have E2 : -(20 * (√p * u)) ≤ s ^ 2 - u ^ 2 := by
    have : s ^ 2 - u ^ 2 = (s - u) ^ 2 + 2 * ((s - u) * u) := by ring
    rw [this]; have := sq_nonneg (s - u); linarith
  have bn0 : 0 ≤ β * n := by positivity
  have hηβ : η ^ 2 * (β * n) ≤ η * (β * n) := by
    have : η ^ 2 ≤ η := by nlinarith
    exact mul_le_mul_of_nonneg_right this bn0
  have h12 : β * (η * n) ≤ 8 / 7 * (η * n) :=
    mul_le_mul_of_nonneg_right hβ1 (by positivity)
  have ηn : 16 ≤ η * n := by linarith
  have hb : 2 * β ≤ η * (β * n) / 8 := by
    have := mul_le_mul_of_nonneg_left ηn hβ.le; linarith
  have F1 : √p * u ≤ 3 / 2 * (√p * A) := by
    have := mul_le_mul_of_nonneg_left uA sp0; linarith
  have F2 : √p * A ≤ η * (β * n) / 1000 := by
    have h := mul_le_mul_of_nonneg_right spA A0
    have : η * A / 1000 * A = η * (β * n) / 1000 := by rw [← hA2]; ring
    linarith
  have F3 : 100 * p ≤ η * (β * n) / 10000 := by linarith
  have hi' : u ^ 2 ≤ β * n + β + η * (β * n) / 8 + η * β / 8 := by
    have : β * (n + 1) * (1 + η / 8) = β * n + β + η * (β * n) / 8 + η * β / 8 := by ring
    linarith
  have lo' : β * n - η * (β * n) / 8 ≤ u ^ 2 := by
    have : β * n * (1 - η / 8) = β * n - η * (β * n) / 8 := by ring
    linarith
  have hηb : η * β ≤ β := by
    have := mul_le_mul_of_nonneg_right hη1 hβ.le; linarith
  rw [← hs2, abs_le]
  constructor <;> linarith

/-- the gap after both rounds -/
lemma gap_ok {β δ m n p M ρ c1 c2 : ℝ} (hM : 0 < M) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hρM : ρ ^ 2 * M = 1) (hm0 : 0 ≤ m) (hmn : m < (n + 1) * M) (hc1 : 0 ≤ c1)
    (hc1' : (ρ * c1) ^ 2 ≤ 9 * (β * n)) (hc2 : 0 ≤ c2) (hc2' : c2 ^ 2 ≤ 9 * (β * n))
    (hβ : 0 < β) (hβ1 : β ≤ 8 / 7) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hK : 10 ^ 6 * p ≤ δ ^ 2 * (β * n)) :
    ρ * (ρ * ((1 - δ) * (β * m) + c1) + 6 * √p * c1) + 6 * √p * c2 ≤ (1 - δ / 2) * (β * n) := by
  have bn0 : 0 ≤ β * n := by positivity
  set A := √(β * n) with hA
  have hA2 : A ^ 2 = β * n := Real.sq_sqrt bn0
  have A0 : 0 ≤ A := Real.sqrt_nonneg _
  have r1 : ρ * c1 ≤ 3 * A := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ρ * c1)]
    exact sqrt_le_of_sq (by positivity) (by nlinarith)
  have r2 : c2 ≤ 3 * A := by
    rw [← Real.sqrt_sq hc2]
    exact sqrt_le_of_sq (by positivity) (by nlinarith)
  have p0 : 0 ≤ p := by linarith
  have sp0 := Real.sqrt_nonneg p
  have sp1 : 1 ≤ √p := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp
  have spA : √p ≤ δ * A / 1000 := sqrt_le_of_sq (by positivity) (by nlinarith)
  have F2 : √p * A ≤ δ * (β * n) / 1000 := by
    have h := mul_le_mul_of_nonneg_right spA A0
    have : δ * A / 1000 * A = δ * (β * n) / 1000 := by rw [← hA2]; ring
    linarith
  have ρm : ρ ^ 2 * m ≤ n + 1 := by
    have := mul_le_mul_of_nonneg_left hmn.le (sq_nonneg ρ)
    nlinarith
  have t1 : ρ * (ρ * ((1 - δ) * (β * m))) ≤ (1 - δ) * β * (n + 1) := by
    have := mul_le_mul_of_nonneg_left ρm (show 0 ≤ (1 - δ) * β by nlinarith)
    nlinarith
  have t2 : ρ * (ρ * c1) ≤ ρ * c1 := by
    have := mul_le_mul_of_nonneg_right hρ1 (show 0 ≤ ρ * c1 by positivity); linarith
  have t3 : √p * (ρ * c1) ≤ √p * (3 * A) := mul_le_mul_of_nonneg_left r1 sp0
  have t4 : √p * c2 ≤ √p * (3 * A) := mul_le_mul_of_nonneg_left r2 sp0
  have t5 : A ≤ √p * A := by have := mul_le_mul_of_nonneg_right sp1 A0; linarith
  have hδδ : δ ^ 2 * (β * n) ≤ δ * (β * n) := by
    have : δ ^ 2 ≤ δ := by nlinarith
    exact mul_le_mul_of_nonneg_right this bn0
  have h12 : β * (δ * n) ≤ 8 / 7 * (δ * n) := mul_le_mul_of_nonneg_right hβ1 (by positivity)
  have δn : 4 ≤ δ * n := by linarith
  have hb : β ≤ δ * (β * n) / 4 := by
    have := mul_le_mul_of_nonneg_left δn hβ.le; linarith
  have hδb : δ * β ≥ 0 := by positivity
  have e : ρ * (ρ * ((1 - δ) * (β * m) + c1) + 6 * √p * c1) + 6 * √p * c2 =
      ρ * (ρ * ((1 - δ) * (β * m))) + ρ * (ρ * c1) + 6 * (√p * (ρ * c1)) + 6 * (√p * c2) := by ring
  have e2 : (1 - δ) * β * (n + 1) = β * n - δ * (β * n) + β - δ * β := by ring
  rw [e]; nlinarith

end real

section graph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma ad_sq_le (β : ℝ) (hβ : 0 < β) (x y : V) : (ad G x y - β) ^ 2 ≤ ad G x y + β ^ 2 := by
  unfold ad; split_ifs <;> nlinarith

lemma ad_nonneg (x y : V) : 0 ≤ ad G x y := by unfold ad; split_ifs <;> norm_num
lemma ad_le_one (x y : V) : ad G x y ≤ 1 := by unfold ad; split_ifs <;> norm_num

/-- the squared row, restricted to a set -/
lemma row_sq (β : ℝ) (hβ : 0 < β) (S : Finset V) (x : V) :
    ∑ z, (if z ∈ S then ad G x z - β else 0) ^ 2 ≤ dg G x S + β ^ 2 * S.card := by
  have : ∀ z, (if z ∈ S then ad G x z - β else 0) ^ 2 = if z ∈ S then (ad G x z - β) ^ 2 else 0 :=
    fun z => by split_ifs <;> simp
  rw [sum_congr rfl fun z _ => this z, sum_ite_mem, univ_inter]
  refine (sum_le_sum fun z _ => ad_sq_le G β hβ x z).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_ad, sum_const, nsmul_eq_mul]; ring

lemma row_sq' (β : ℝ) (hβ : 0 < β) (S : Finset V) (y : V) :
    ∑ z, (if z ∈ S then ad G z y - β else 0) ^ 2 ≤ dg G y S + β ^ 2 * S.card := by
  have := row_sq G β hβ S y
  simpa only [ad_symm G _ y] using this

lemma dg_sdiff_le (v : V) {S T : Finset V} (h : T ⊆ S) : dg G v S ≤ dg G v T + (S.card - T.card) := by
  have := dg_union_le G v T (S \ T)
  rw [union_sdiff_of_subset h] at this
  have h2 : dg G v (S \ T) ≤ (S \ T).card := card_filter_le _ _
  rw [card_sdiff_of_subset h] at h2
  omega

lemma dg_le_card (v : V) (S : Finset V) : dg G v S ≤ S.card := card_filter_le _ _

/-- the weights of `split`, with the vertices left over put back -/
lemma wt_fix {p r : ℕ} (hp : 1 ≤ p) {v : V} {P S T : Finset V} (hT : T ⊆ S)
    (hST : S.card - T.card ≤ 2 ^ r)
    (h : |√(∑ x ∈ P, ad G v x) - rho ^ r * √(∑ x ∈ T, ad G v x)| ≤ 3 * √(8 * p)) :
    |√(dg G v P : ℝ) - rho ^ r * √(dg G v S : ℝ)| ≤ 10 * √p := by
  rw [sum_ad, sum_ad] at h
  have a := dg_sdiff_le G v hT
  have b : dg G v T ≤ dg G v S := dg_mono G hT
  have c : (dg G v S : ℝ) - dg G v T ≤ 2 ^ r := by
    have : dg G v S - dg G v T ≤ 2 ^ r := by omega
    have : ((dg G v S - dg G v T : ℕ) : ℝ) ≤ 2 ^ r := by exact_mod_cast this
    rwa [Nat.cast_sub b] at this
  have l := leftover r (by positivity) (by exact_mod_cast b) c
  have sp1 : 1 ≤ √(p : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hp)
  have s8 : √(8 * (p : ℝ)) ≤ 3 * √p := by
    refine sqrt_le_of_sq (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
  have := abs_sub_le (√(dg G v P : ℝ)) (rho ^ r * √(dg G v T : ℝ)) (rho ^ r * √(dg G v S : ℝ))
  rw [abs_sub_comm (rho ^ r * √(dg G v T : ℝ))] at this
  linarith

end graph

set_option maxHeartbeats 2000000 in
/-- **The cutting theorem.** -/
theorem cut_parts : CutParts (10 ^ 6) := by
  intro V _ _ G _ β δ η m n r p X Y hX hY hXY iX iY hβ hδ hδ1 hη hη1 hnm hmn hbil hdX hdY hp hK
  -- `p = 0` leaves no vertices
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · have hV : Fintype.card V = 0 := by
      by_contra h; have : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero h
      have : 8 ≤ 8 * Fintype.card V ^ 2 := by nlinarith
      simp at hp; omega
    haveI : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    have hm : m = 0 := by rw [← hX, Finset.eq_empty_of_isEmpty X]; rfl
    have hn : n = 0 := by
      subst hm; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rcases Nat.eq_zero_or_pos n with h | h
      · exact h
      · nlinarith
    subst hn
    refine ⟨fun _ => ∅, fun _ => ∅, fun _ => empty_subset _, fun _ => empty_subset _,
      fun _ _ _ => disjoint_empty_left _, fun _ _ _ => disjoint_empty_left _, fun i j => ?_,
      fun v => isEmptyElim v, fun v => isEmptyElim v⟩
    exact ⟨rfl, rfl, disjoint_empty_left _, by simp, by simp, fun f g => by simp, by simp, by simp⟩
  -- basic sizes
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      have : (10 : ℝ) ^ 6 * p ≤ 0 := by simpa using hK
      nlinarith
    · exact h
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hm1 : 1 ≤ m := by nlinarith
  have hmV : m ≤ Fintype.card V := hX ▸ card_le_univ X
  obtain ⟨x0, hx0⟩ : X.Nonempty := card_pos.1 (by omega)
  have : Nonempty V := ⟨x0⟩
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set M : ℝ := (2 : ℝ) ^ r with hMdef
  have hM : 0 < M := by positivity
  have hnmR : (n : ℝ) * M ≤ m := by
    have : ((2 ^ r * n : ℕ) : ℝ) ≤ m := by exact_mod_cast hnm
    push_cast at this; linarith
  have hmnR : (m : ℝ) < (n + 1) * M := by
    have : (m : ℝ) < ((2 ^ r * (n + 1) : ℕ) : ℝ) := by exact_mod_cast hmn
    push_cast at this; linarith
  have hρM : (rho ^ r) ^ 2 * M = 1 := rho_pow_sq r
  have hρ0 : 0 ≤ rho ^ r := pow_nonneg rho_pos.le r
  have hρ1 : rho ^ r ≤ 1 := pow_le_one₀ rho_pos.le (by linarith [rho_lt])
  -- `β ≤ 8/7`
  have hβ1 : β ≤ 8 / 7 := by
    have a := (abs_le.1 (hdX x0 hx0)).1
    have b : (dg G x0 Y : ℝ) ≤ m := by rw [← hY]; exact_mod_cast dg_le_card G x0 Y
    have : β * m * (7 / 8) ≤ m := by nlinarith
    nlinarith
  have hbn : 0 < β * n := by positivity
  have hKδ : 10 ^ 6 * (p : ℝ) ≤ δ ^ 2 * (β * n) := by
    have : η ^ 2 ≤ 1 := by nlinarith
    have : δ ^ 2 * η ^ 2 * (β * n) ≤ δ ^ 2 * (β * n) := by
      have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ δ ^ 2 * (β * n)); nlinarith
    linarith
  have hKη : 10 ^ 6 * (p : ℝ) ≤ η ^ 2 * (β * n) := by
    have : δ ^ 2 ≤ 1 := by nlinarith
    have : δ ^ 2 * η ^ 2 * (β * n) ≤ η ^ 2 * (β * n) := by
      have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ η ^ 2 * (β * n)); nlinarith
    linarith
  -- the centred matrix
  let Mx : V → V → ℝ := fun x y => ad G x y - β
  -- step 1: cut `X`
  obtain ⟨X', hX'X, hX'c⟩ := exists_subset_card_eq (show 2 ^ r * n ≤ X.card by omega)
  let F1 : Unit → V → V → ℝ := fun _ x z => if z ∈ Y then Mx x z else 0
  set c1 : ℝ := √(3 * (β * m)) with hc1
  have c1p : 0 < c1 := Real.sqrt_pos.2 (by positivity)
  have c1sq : c1 ^ 2 = 3 * (β * m) := Real.sq_sqrt (by positivity)
  set v0 : ℝ := (1 - δ) * (β * m) + c1 with hv0
  have v0p : 0 < v0 := by have : 0 ≤ (1 - δ) * (β * m) := by nlinarith
                          linarith
  have hw0 : ∀ l x : V, 0 ≤ ad G l x := ad_nonneg G
  have hw1 : ∀ l x : V, ad G l x ≤ 1 := ad_le_one G
  have cardV : Fintype.card V * (Fintype.card Unit + Fintype.card V) < 4 ^ p := by
    rw [Fintype.card_unit]; have : 1 ≤ Fintype.card V := by omega
    nlinarith
  have row1 : ∀ j : Unit, ∀ x ∈ X', ∑ z, F1 j x z ^ 2 ≤ c1 ^ 2 := by
    intro j x hx
    refine (row_sq G β hβ Y x).trans ?_
    rw [c1sq, hY]
    have a := (abs_le.1 (hdX x (hX'X hx))).2
    nlinarith
  have nb1 : ∀ j : Unit, NB (F1 j) X' v0 := by
    intro j g
    let f : V → ℝ := fun x => ∑ z, F1 j x z * g z
    have ef : ∀ x, f x = ∑ y ∈ Y, Mx x y * g y := fun x => by
      simp only [f, F1, ite_mul, zero_mul]; rw [sum_ite_mem, univ_inter]
    have hb := hbil f g
    have e : ∑ x ∈ X, ∑ y ∈ Y, f x * (ad G x y - β) * g y = ∑ x ∈ X, f x ^ 2 := by
      refine sum_congr rfl fun x _ => ?_
      rw [sq, ef x, mul_sum]; exact sum_congr rfl fun y _ => by simp only [Mx]; ring
    rw [e, abs_of_nonneg (by positivity)] at hb
    have gY : ∑ y ∈ Y, g y ^ 2 ≤ ∑ z, g z ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have h1 := sq_le_of_self (by positivity) (by positivity)
      (by nlinarith : 0 ≤ (1 - δ) * (β * m)) hb
    have h2 : ∑ x ∈ X', f x ^ 2 ≤ ∑ x ∈ X, f x ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hX'X fun _ _ _ => sq_nonneg _
    have h3 : ((1 - δ) * (β * m)) ^ 2 ≤ v0 ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) (by linarith) 2
    calc ∑ x ∈ X', f x ^ 2 ≤ ((1 - δ) * (β * m)) ^ 2 * ∑ y ∈ Y, g y ^ 2 := h2.trans h1
      _ ≤ v0 ^ 2 * ∑ z, g z ^ 2 := mul_le_mul h3 gY (by positivity) (by positivity)
  obtain ⟨P, hPX, hPd, hPc, hPnb, hPw⟩ := split F1 (fun _ => c1) (fun _ => v0) (fun _ => c1p)
    (fun _ => v0p) (fun l x => ad G l x) hw0 hw1 p hp0.ne' cardV n r X' hX'c row1 nb1
  have lefX : X.card - X'.card ≤ 2 ^ r := by
    rw [hX, hX'c]; have : 2 ^ r * (n + 1) = 2 ^ r * n + 2 ^ r := by ring
    omega
  have hPw' : ∀ v i, |√(dg G v (P i) : ℝ) - rho ^ r * √(dg G v X : ℝ)| ≤ 10 * √p :=
    fun v i => wt_fix G hp0 hX'X lefX (hPw i v)
  have ρm : (rho ^ r) ^ 2 * m ≤ n + 1 := by
    have h := mul_le_mul_of_nonneg_left hmnR.le (sq_nonneg (rho ^ r))
    have e : (rho ^ r) ^ 2 * ((n + 1) * M) = n + 1 := by
      rw [mul_comm ((n : ℝ) + 1), ← mul_assoc, hρM, one_mul]
    linarith
  have hpb : (p : ℝ) ≤ β * n / 10 ^ 6 := by
    have : δ ^ 2 * (β * n) ≤ β * n := by
      have : δ ^ 2 ≤ 1 := by nlinarith
      have := mul_le_mul_of_nonneg_right this hbn.le; linarith
    linarith
  -- step 2: cut `Y`
  obtain ⟨Y', hY'Y, hY'c⟩ := exists_subset_card_eq (show 2 ^ r * n ≤ Y.card by omega)
  let F2 : Fin (2 ^ r) → V → V → ℝ := fun i y x => if x ∈ P i then Mx x y else 0
  set c2 : ℝ := √(7 * (β * n)) with hc2
  have c2p : 0 < c2 := Real.sqrt_pos.2 (by positivity)
  have c2sq : c2 ^ 2 = 7 * (β * n) := Real.sq_sqrt (by positivity)
  set v1 : ℝ := rho ^ r * v0 + 6 * √p * c1 with hv1
  have v1p : 0 < v1 := by positivity
  have cardV2 : Fintype.card V * (Fintype.card (Fin (2 ^ r)) + Fintype.card V) < 4 ^ p := by
    rw [Fintype.card_fin]
    have : 2 ^ r ≤ Fintype.card V := le_trans (Nat.le_mul_of_pos_right _ hn1) (hnm.trans hmV)
    calc Fintype.card V * (2 ^ r + Fintype.card V) ≤ Fintype.card V * (Fintype.card V + Fintype.card V) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * Fintype.card V ^ 2 := by ring
      _ < 4 ^ p := by omega
  have row2 : ∀ i, ∀ y ∈ Y', ∑ z, F2 i y z ^ 2 ≤ c2 ^ 2 := by
    intro i y hy
    refine (row_sq' G β hβ (P i) y).trans ?_
    rw [c2sq, hPc i]
    have w := hPw' y i
    have D9 : (dg G y X : ℝ) ≤ 9 / 8 * (β * m) := by
      have := (abs_le.1 (hdY y (hY'Y hy))).2
      have := mul_le_mul_of_nonneg_right hη1 (show (0:ℝ) ≤ β * m by positivity)
      linarith
    set a := rho ^ r * √(dg G y X : ℝ)
    have a2 : a ^ 2 ≤ 9 / 8 * (β * (n + 1)) := by
      have : a ^ 2 = (rho ^ r) ^ 2 * dg G y X := by
        simp only [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [this]
      have h1 := mul_le_mul_of_nonneg_left D9 (sq_nonneg (rho ^ r))
      have h2 := mul_le_mul_of_nonneg_left ρm (show (0:ℝ) ≤ 9 / 8 * β by positivity)
      linarith
    have sd : √(dg G y (P i) : ℝ) ≤ a + 10 * √p := by linarith [(abs_le.1 w).2]
    have sd2 : (dg G y (P i) : ℝ) ≤ (a + 10 * √p) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : (0:ℝ) ≤ dg G y (P i))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) sd 2
    have hsp := Real.sq_sqrt (show (0:ℝ) ≤ p by positivity)
    have q1 := sq_nonneg (a - 10 * √p)
    have q2 : (a + 10 * √p) ^ 2 = 2 * a ^ 2 + 2 * (10 * √p) ^ 2 - (a - 10 * √p) ^ 2 := by ring
    have q2' : (10 * √(p : ℝ)) ^ 2 = 100 * p := by rw [mul_pow, hsp]; norm_num
    have q3 : β * (β * n) ≤ 8 / 7 * (β * n) := mul_le_mul_of_nonneg_right hβ1 hbn.le
    have q4 : β ≤ β * n := le_mul_of_one_le_right hβ.le hn1'
    have q5 : β ^ 2 * n = β * (β * n) := by ring
    linarith
  have nb2 : ∀ i, NB (F2 i) Y' v1 := fun i =>
    nb_mono_set (nb_transpose Mx (P i) Y v1p.le (hPnb i ())) hY'Y
  obtain ⟨Q, hQY, hQd, hQc, hQnb, hQw⟩ := split F2 (fun _ => c2) (fun _ => v1) (fun _ => c2p)
    (fun _ => v1p) (fun l x => ad G l x) hw0 hw1 p hp0.ne' cardV2 n r Y' hY'c row2 nb2
  have lefY : Y.card - Y'.card ≤ 2 ^ r := by
    rw [hY, hY'c]; have : 2 ^ r * (n + 1) = 2 ^ r * n + 2 ^ r := by ring
    omega
  have hQw' : ∀ v i, |√(dg G v (Q i) : ℝ) - rho ^ r * √(dg G v Y : ℝ)| ≤ 10 * √p :=
    fun v i => wt_fix G hp0 hY'Y lefY (hQw i v)
  -- the gap
  have gap : rho ^ r * v1 + 6 * √p * c2 ≤ (1 - δ / 2) * (β * n) := by
    have hc1' : (rho ^ r * c1) ^ 2 ≤ 9 * (β * n) := by
      rw [mul_pow, c1sq]
      have h := mul_le_mul_of_nonneg_left ρm (show (0:ℝ) ≤ 3 * β by positivity)
      have q4 : β ≤ β * n := le_mul_of_one_le_right hβ.le hn1'
      linarith
    exact gap_ok hM hρ0 hρ1 hρM (by positivity) hmnR c1p.le hc1' c2p.le
      (by rw [c2sq]; linarith)
      hβ hβ1 hδ hδ1 hn1' hp1 hKδ
  refine ⟨P, Q, fun i => (hPX i).trans hX'X, fun i => (hQY i).trans hY'Y, hPd, hQd,
    fun i j => ?_, hPw', hQw'⟩
  have sP := (hPX i).trans hX'X
  have sQ := (hQY j).trans hY'Y
  refine ⟨hPc i, hQc j, disjoint_of_subset_left sP (disjoint_of_subset_right sQ hXY),
    fun x hx y hy => iX x (sP hx) y (sP hy), fun x hx y hy => iY x (sQ hx) y (sQ hy),
    fun f g => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · have := bil_of_nb Mx (P i) (Q j) (by positivity) (hQnb j i) f g
    exact this.trans (mul_le_mul_of_nonneg_right gap (by positivity))
  · exact deg_close hM hρ0 hρM hnmR hmnR (by positivity) (by positivity) (hQw' x j)
      (hdX x (sP hx)) hβ hβ1 hη hη1 hn1' hp1 hKη
  · exact deg_close hM hρ0 hρM hnmR hmnR (by positivity) (by positivity) (hPw' y i)
      (hdY y (sQ hy)) hβ hβ1 hη hη1 hn1' hp1 hKη

end HamExp

#print axioms HamExp.cut_parts
