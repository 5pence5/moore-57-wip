import Cfg.Sharp

/-! # Step 2: small dense sets spread evenly (replaces the images under automorphisms in
Section 11 of Ma and Zhao) -/

open Finset Matrix
open scoped Classical

namespace Cfg

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {ι : Type} {c : V → V → ι}

/-- The simple random walk of a graph of degree `d`. -/
noncomputable def walk (G : SimpleGraph V) (d : ℕ) : Matrix V V ℝ :=
  fun x y => if G.Adj x y then 1 / (d : ℝ) else 0

/-- Every vertex has exactly `d` neighbours. -/
def Reg (G : SimpleGraph V) (d : ℕ) : Prop := ∀ x, (univ.filter fun y => G.Adj x y).card = d

theorem walk_sto {G : SimpleGraph V} {d : ℕ} (hd : 0 < d) (hG : Reg G d) : Sto (walk G d) where
  nonneg x y := by unfold walk; split_ifs <;> positivity
  symm x y := by simp [walk, G.adj_comm]
  row x := by
    have : (d : ℝ) ≠ 0 := by positivity
    simp only [walk, sum_ite, sum_const_zero, add_zero, sum_const, hG x, nsmul_eq_mul]
    field_simp

theorem walk_inv {G : SimpleGraph V} {d : ℕ} (h : Union c G) : Inv c (walk G d) := by
  intro x y x' y' e; simp only [walk, h x y x' y' e]

/-- Total weight of the sets containing both `y` and `z`. -/
noncomputable def cov (w : Finset V → ℝ) (y z : V) : ℝ :=
  ∑ Y : Finset V, if y ∈ Y ∧ z ∈ Y then w Y else 0

/-- Level sets of a nonnegative function, as finitely many weighted sets. -/
theorem levels (n : ℕ) : ∀ ψ : V → ℝ, (∀ y, 0 ≤ ψ y) → (univ.filter fun y => 0 < ψ y).card = n →
    ∃ w : Finset V → ℝ, (∀ Y, 0 ≤ w Y) ∧ (∀ Y, w Y ≠ 0 → Y.Nonempty ∧ ∀ y ∈ Y, 0 < ψ y) ∧
      ∀ y z, cov w y z = min (ψ y) (ψ z) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ψ h0 hn
  set Y0 := univ.filter fun y => 0 < ψ y with hY0
  have mem : ∀ y, y ∈ Y0 ↔ 0 < ψ y := fun y => by simp [hY0]
  have zero : ∀ y, y ∉ Y0 → ψ y = 0 := fun y hy =>
    le_antisymm (not_lt.1 fun h => hy ((mem y).2 h)) (h0 y)
  rcases Y0.eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun _ => le_rfl, fun Y h => absurd rfl h, fun y z => ?_⟩
    rw [zero y (by simp [he]), zero z (by simp [he])]; simp [cov]
  obtain ⟨y0, hy0, hmin⟩ := exists_min_image Y0 ψ hne
  set t := ψ y0 with ht
  have htp : 0 < t := (mem y0).1 hy0
  let ψ' : V → ℝ := fun y => if y ∈ Y0 then ψ y - t else 0
  have h0' : ∀ y, 0 ≤ ψ' y := by
    intro y; simp only [ψ']; split_ifs with h
    · linarith [hmin y h]
    · exact le_rfl
  have sub : (univ.filter fun y => 0 < ψ' y) ⊂ Y0 := by
    rw [ssubset_iff_of_subset]
    · exact ⟨y0, hy0, by simp [ψ', hy0, ht]⟩
    · intro y hy
      by_contra h
      simp [ψ', h] at hy
  obtain ⟨w, w0, w1, w2⟩ := ih _ (hn ▸ card_lt_card sub) ψ' h0' rfl
  refine ⟨fun Y => w Y + if Y = Y0 then t else 0, fun Y => ?_, fun Y hY => ?_, fun y z => ?_⟩
  · have := w0 Y
    show 0 ≤ w Y + if Y = Y0 then t else 0
    split_ifs <;> linarith
  · by_cases h : Y = Y0
    · rw [h]; exact ⟨hne, fun y hy => (mem y).1 hy⟩
    · simp only [if_neg h, add_zero] at hY
      refine ⟨(w1 Y hY).1, fun y hy => ?_⟩
      have := (w1 Y hY).2 y hy
      by_contra h'
      simp [ψ', mt (mem y).1 h'] at this
  · have e : cov (fun Y => w Y + if Y = Y0 then t else 0) y z =
        cov w y z + if y ∈ Y0 ∧ z ∈ Y0 then t else 0 := by
      have : ∀ Y : Finset V, (if y ∈ Y ∧ z ∈ Y then (w Y + if Y = Y0 then t else 0) else 0) =
          (if y ∈ Y ∧ z ∈ Y then w Y else 0) +
            if Y = Y0 then (if y ∈ Y0 ∧ z ∈ Y0 then t else 0) else 0 := by
        intro Y
        by_cases hY : Y = Y0
        · subst hY; split_ifs <;> simp_all
        · simp [hY]
      simp only [cov, this, sum_add_distrib]
      simp
    rw [e, w2]
    by_cases hy : y ∈ Y0 <;> by_cases hz : z ∈ Y0
    · simp only [ψ', hy, hz, and_self, if_true]
      rw [min_sub_sub_right]; ring
    · simp only [ψ', hy, hz, and_false, if_true, if_false, add_zero]
      rw [zero z hz, min_eq_right (h0 y), min_eq_right (by linarith [hmin y hy])]
    · simp only [ψ', hy, hz, false_and, if_true, if_false, add_zero]
      rw [zero y hy, min_eq_left (h0 z), min_eq_left (by linarith [hmin z hz])]
    · simp only [ψ', hy, hz, and_self, if_false, add_zero]
      rw [zero y hy, zero z hz]

/-! ### Returns of the walk -/

theorem pow_sto {R : Matrix V V ℝ} (hR : Sto R) (k : ℕ) : Sto (R ^ k) := by
  induction k with
  | zero => simpa using Sto.one
  | succ k ih =>
    have ht : (R ^ (k + 1))ᵀ = R ^ (k + 1) := by rw [transpose_pow, hR.transpose]
    refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun z _ => mul_nonneg (ih.nonneg _ _) (hR.nonneg _ _)
    · conv_lhs => rw [← ht]
      rfl
    · simp only [pow_succ, Matrix.mul_apply]
      rw [sum_comm]
      simp_rw [← mul_sum, hR.row, mul_one]
      exact ih.row x

/-- `∑_y (R^i)_xy (R^k)_yz = (R^(i+k))_xz`, written with both rows. -/
theorem pow_row {R : Matrix V V ℝ} (hR : Sto R) (i k : ℕ) (x z : V) :
    ∑ y, (R ^ i) x y * (R ^ k) z y = (R ^ (i + k)) x z := by
  rw [pow_add, Matrix.mul_apply]
  exact sum_congr rfl fun y _ => by rw [(pow_sto hR k).symm z y]

/-- A dense set: average inner degree at least `2 ε d`. -/
def Dense (G : SimpleGraph V) (d : ℕ) (ε : ℝ) (Y : Finset V) : Prop :=
  Y.Nonempty ∧ 2 * ε * d * Y.card ≤ ∑ y ∈ Y, ((Y.filter fun z => G.Adj y z).card : ℝ)

theorem ind_quad (M : Matrix V V ℝ) (Y : Finset V) :
    (fun y => if y ∈ Y then (1 : ℝ) else 0) ⬝ᵥ (M *ᵥ fun y => if y ∈ Y then (1 : ℝ) else 0) =
      ∑ y ∈ Y, ∑ z ∈ Y, M y z := by
  have e : ∀ F : V → ℝ, ∑ y, (if y ∈ Y then (1 : ℝ) else 0) * F y = ∑ y ∈ Y, F y := by
    intro F; simp [ite_mul]
  have e' : ∀ F : V → ℝ, ∑ y, F y * (if y ∈ Y then (1 : ℝ) else 0) = ∑ y ∈ Y, F y := by
    intro F; simp [mul_ite]
  simp only [dotProduct, mulVec]
  rw [e]
  exact sum_congr rfl fun y _ => e' _

theorem returns (hc : Coherent c) {G : SimpleGraph V} {d : ℕ} (hd : 0 < d) (hG : Reg G d)
    (hU : Union c G) {ε : ℝ} (hε : 0 < ε) {Y : Finset V} (hY : Dense G d ε Y) (x0 : V) (J : ℕ) :
    (2 * ε) ^ (2 * J) ≤ Y.card * (walk G d ^ (2 * J)) x0 x0 := by
  have hR := walk_sto hd hG
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : (0 : ℝ) < Y.card := by exact_mod_cast hY.1.card_pos
  set R := walk G d with hRd
  set u : V → ℝ := fun y => if y ∈ Y then 1 else 0 with hu
  let a : ℕ → ℝ := fun k => ((R ^ k) *ᵥ u) ⬝ᵥ ((R ^ k) *ᵥ u)
  have shift : ∀ i k, ((R ^ i) *ᵥ u) ⬝ᵥ ((R ^ k) *ᵥ u) = u ⬝ᵥ ((R ^ (i + k)) *ᵥ u) := by
    intro i k
    rw [pow_add, ← mulVec_mulVec, dotProduct_mulVec u, ← mulVec_transpose,
      (pow_sto hR i).transpose]
  have csd : ∀ p q : V → ℝ, (p ⬝ᵥ q) ^ 2 ≤ (p ⬝ᵥ p) * (q ⬝ᵥ q) := by
    intro p q
    have := sum_mul_sq_le_sq_mul_sq univ p q
    simpa [dotProduct, sq] using this
  have a0 : a 0 = Y.card := by simp [a, hu, dotProduct]
  have uRu : 2 * ε * Y.card ≤ u ⬝ᵥ (R *ᵥ u) := by
    have e : u ⬝ᵥ (R *ᵥ u) = (1 / d) * ∑ y ∈ Y, ((Y.filter fun z => G.Adj y z).card : ℝ) := by
      rw [hu, ind_quad, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [hRd, walk, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
      ring
    rw [e, one_div, ← div_eq_inv_mul, le_div_iff₀ hd']
    linarith [hY.2]
  have a1 : (2 * ε) ^ 2 * a 0 ≤ a 1 := by
    have h1 := csd u (R *ᵥ u)
    have h2 : u ⬝ᵥ u = Y.card := by simpa [a] using a0
    have h3 : a 1 = (R *ᵥ u) ⬝ᵥ (R *ᵥ u) := by simp [a]
    rw [h2, ← h3] at h1
    have h4 : (2 * ε * Y.card) ^ 2 ≤ Y.card * a 1 :=
      (pow_le_pow_left₀ (by positivity) uRu 2).trans h1
    rw [a0]
    refine le_of_mul_le_mul_left ?_ hm
    linarith
  have a2 : ∀ k, 0 < a k ∧ (2 * ε) ^ 2 * a k ≤ a (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [a0]; exact hm, a1⟩
    | succ k ih =>
      have p1 : 0 < a (k + 1) := lt_of_lt_of_le (mul_pos (by positivity) ih.1) ih.2
      refine ⟨p1, ?_⟩
      have h1 := csd ((R ^ k) *ᵥ u) ((R ^ (k + 2)) *ᵥ u)
      have h2 : ((R ^ k) *ᵥ u) ⬝ᵥ ((R ^ (k + 2)) *ᵥ u) = a (k + 1) := by
        simp only [a]; rw [shift, shift]; congr 3; omega
      rw [h2] at h1
      change a (k + 1) ^ 2 ≤ a k * a (k + 1 + 1) at h1
      have h3 : 0 ≤ a (k + 1 + 1) := by
        simp only [a, dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _
      have h4 : a (k + 1) * ((2 * ε) ^ 2 * a (k + 1)) ≤ a (k + 1) * a (k + 1 + 1) := by
        have := mul_le_mul_of_nonneg_right ih.2 h3
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 * ε) ^ 2)
        nlinarith
      exact le_of_mul_le_mul_left h4 p1
  have a3 : ∀ k, (2 * ε) ^ (2 * k) * Y.card ≤ a k := by
    intro k
    induction k with
    | zero => simp [a0]
    | succ k ih =>
      refine le_trans ?_ (a2 k).2
      have := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (2 * ε) ^ 2)
      calc _ = (2 * ε) ^ 2 * ((2 * ε) ^ (2 * k) * Y.card) := by ring
        _ ≤ _ := this
  -- entries of an even power are at most the diagonal entry
  have ent : ∀ y z, (R ^ (2 * J)) y z ≤ (R ^ (2 * J)) x0 x0 := by
    intro y z
    have hI := hc.inv_pow (walk_inv (d := d) hU) (2 * J)
    have dg : ∀ y, ∑ v, (R ^ J) y v ^ 2 = (R ^ (2 * J)) x0 x0 := by
      intro y
      rw [← hI y y x0 x0 (hc.diag _ _), two_mul, ← pow_row hR]
      exact sum_congr rfl fun v _ => sq _
    have e : (R ^ (2 * J)) y z = ∑ v, (R ^ J) y v * (R ^ J) z v := by rw [pow_row hR, two_mul]
    have h1 : ∑ v, (R ^ J) y v * (R ^ J) z v ≤
        ∑ v, ((R ^ J) y v ^ 2 / 2 + (R ^ J) z v ^ 2 / 2) :=
      sum_le_sum fun v _ => by nlinarith [sq_nonneg ((R ^ J) y v - (R ^ J) z v)]
    rw [sum_add_distrib, ← sum_div, ← sum_div, dg, dg] at h1
    rw [e]; linarith
  have h5 : a J ≤ Y.card * (Y.card * (R ^ (2 * J)) x0 x0) := by
    simp only [a]
    rw [shift, ← two_mul]
    rw [hu, ind_quad]
    calc _ ≤ ∑ y ∈ Y, ∑ z ∈ Y, (R ^ (2 * J)) x0 x0 :=
          sum_le_sum fun y _ => sum_le_sum fun z _ => ent y z
      _ = _ := by simp
  have := (a3 J).trans h5
  refine le_of_mul_le_mul_left ?_ hm
  linarith

/-- A scale at which the walk returns often. -/
theorem scale (p : ℕ → ℝ) {c : ℝ} (hc0 : 0 < c) (h1 : p 0 ≤ 1) (hmono : ∀ j, p (j + 1) ≤ p j)
    {J : ℕ} (hJ : 0 < J) (h : c ^ J ≤ p J) : ∃ j < J, c * p j ≤ p (j + 1) ∧ c ^ J ≤ p j := by
  by_contra hno
  push Not at hno
  have anti : Antitone p := antitone_nat_of_succ_le hmono
  have big : ∀ j ≤ J, c ^ J ≤ p j := fun j hj => h.trans (anti hj)
  have key : ∀ j ≤ J, 0 < j → p j < c ^ j := by
    intro j hj hj0
    induction j with
    | zero => omega
    | succ j ih =>
      have l : p (j + 1) < c * p j := by
        by_contra hh
        exact absurd (big j (by omega)) (not_le.2 (hno j (by omega) (not_lt.1 hh)))
      have : p j ≤ c ^ j := by
        rcases Nat.eq_zero_or_pos j with h' | h'
        · subst h'; simpa using h1
        · exact (ih (by omega) h').le
      calc p (j + 1) < c * p j := l
        _ ≤ c * c ^ j := mul_le_mul_of_nonneg_left this hc0.le
        _ = _ := by ring
  exact absurd h (not_le.2 (key J le_rfl hJ))
/-- Return probabilities at even times do not increase. -/
theorem return_mono {R : Matrix V V ℝ} (hR : Sto R) (x0 : V) (j : ℕ) :
    (R ^ (2 * (j + 1))) x0 x0 ≤ (R ^ (2 * j)) x0 x0 := by
  have nrm : ∀ i, (R ^ (2 * i)) x0 x0 = ∑ y, (R ^ i) x0 y ^ 2 := by
    intro i
    rw [two_mul, ← pow_row hR]; exact sum_congr rfl fun v _ => (sq _).symm
  rw [nrm, nrm]
  have e : ∀ y, (R ^ (j + 1)) x0 y = ∑ z, R y z * (R ^ j) x0 z := by
    intro y
    rw [pow_succ, Matrix.mul_apply]
    exact sum_congr rfl fun z _ => by rw [mul_comm, hR.symm z y]
  have q : ∀ y, (R ^ (j + 1)) x0 y ^ 2 ≤ ∑ z, R y z * (R ^ j) x0 z ^ 2 := by
    intro y
    have := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun z => R y z * (R ^ j) x0 z)
      (f := fun z => R y z) (g := fun z => R y z * (R ^ j) x0 z ^ 2)
      (fun z _ => hR.nonneg y z) (fun z _ => mul_nonneg (hR.nonneg y z) (sq_nonneg _))
      (fun z _ => le_of_eq (by ring))
    rw [hR.row, one_mul] at this
    rw [e]; exact this
  refine (sum_le_sum fun y _ => q y).trans (le_of_eq ?_)
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by
    rw [← sum_mul]; simp_rw [hR.symm _ z]; rw [hR.row, one_mul]


end Cfg
