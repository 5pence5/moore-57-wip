import Cfg.Cover

/-! # The even cover, with a small loss -/

open Finset Matrix
open scoped Classical

namespace Cfg

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {ι : Type} {c : V → V → ι}

/-- The square of the smaller value at the two ends of an edge, averaged over the edges, for
`h + θ g` where `g = R h` and `θ = |h| / |g|`. -/
theorem edge_min {R : Matrix V V ℝ} (hR : Sto R) {h g : V → ℝ} (h0 : ∀ y, 0 ≤ h y)
    (hg : ∀ y, g y = ∑ z, R y z * h z) {P1 θ P : ℝ} (hP1 : 0 < P1)
    (nh : ∑ y, h y ^ 2 = P) (ng : ∑ y, g y ^ 2 = P1) (hθ0 : 0 ≤ θ) (hθ : θ ^ 2 * P1 = P) :
    P1 / 2 ≤ ∑ y, ∑ z, R y z * min (h y + θ * g y) (h z + θ * g z) ^ 2 := by
  have g0 : ∀ y, 0 ≤ g y := fun y => by
    rw [hg]; exact sum_nonneg fun z _ => mul_nonneg (hR.nonneg _ _) (h0 z)
  have hP : 0 ≤ P := by rw [← nh]; exact sum_nonneg fun _ _ => sq_nonneg _
  set φ : V → ℝ := fun y => h y + θ * g y with hφ
  have φ0 : ∀ y, 0 ≤ φ y := fun y => add_nonneg (h0 y) (mul_nonneg hθ0 (g0 y))
  have nφ : ∑ y, φ y ^ 2 ≤ 4 * P := by
    have : ∀ y, φ y ^ 2 ≤ 2 * h y ^ 2 + 2 * θ ^ 2 * g y ^ 2 := fun y => by
      simp only [hφ]; nlinarith [sq_nonneg (h y - θ * g y)]
    have := sum_le_sum fun y (_ : y ∈ univ) => this y
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, nh, ng] at this
    linarith
  set A := ∑ y, ∑ z, R y z * min (φ y) (φ z) ^ 2 with hA
  have A0 : 0 ≤ A := sum_nonneg fun y _ => sum_nonneg fun z _ =>
    mul_nonneg (hR.nonneg _ _) (sq_nonneg _)
  have low : 2 * θ * P1 ≤ ∑ y, ∑ z, R y z * (φ y * φ z) := by
    have pt : ∀ y z, R y z * (θ * (h y * g z) + θ * (g y * h z)) ≤ R y z * (φ y * φ z) := by
      intro y z
      refine mul_le_mul_of_nonneg_left ?_ (hR.nonneg _ _)
      have := mul_nonneg (h0 y) (h0 z)
      have := mul_nonneg (mul_nonneg hθ0 hθ0) (mul_nonneg (g0 y) (g0 z))
      simp only [hφ]; nlinarith
    have e1 : ∑ y, ∑ z, R y z * (θ * (g y * h z)) = θ * P1 := by
      rw [← ng, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have : ∀ z, R y z * (θ * (g y * h z)) = θ * g y * (R y z * h z) := fun z => by ring
      simp only [this]; rw [← mul_sum, ← hg]; ring
    have e2 : ∑ y, ∑ z, R y z * (θ * (h y * g z)) = θ * P1 := by
      rw [sum_comm, ← e1]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [hR.symm z y]; ring
    have := sum_le_sum fun y (_ : y ∈ univ) => sum_le_sum fun z (_ : z ∈ univ) => pt y z
    simp only [mul_add, sum_add_distrib] at this
    rw [e1, e2] at this; linarith
  have up : ∑ y, ∑ z, R y z * max (φ y) (φ z) ^ 2 ≤ 8 * P := by
    have pt : ∀ y z, R y z * max (φ y) (φ z) ^ 2 ≤ R y z * φ y ^ 2 + R y z * φ z ^ 2 := by
      intro y z
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hR.nonneg _ _)
      rcases max_cases (φ y) (φ z) with h | h <;> rw [h.1] <;>
        nlinarith [sq_nonneg (φ y), sq_nonneg (φ z)]
    have := sum_le_sum fun y (_ : y ∈ univ) => sum_le_sum fun z (_ : z ∈ univ) => pt y z
    simp only [sum_add_distrib] at this
    have e1 : ∑ y, ∑ z, R y z * φ y ^ 2 = ∑ y, φ y ^ 2 :=
      sum_congr rfl fun y _ => by rw [← sum_mul, hR.row, one_mul]
    have e2 : ∑ y, ∑ z, R y z * φ z ^ 2 = ∑ y, φ y ^ 2 := by
      rw [sum_comm, ← e1]
      exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [hR.symm z y]
    rw [e1, e2] at this; linarith
  have cs : (∑ y, ∑ z, R y z * (φ y * φ z)) ^ 2 ≤ A * (8 * P) := by
    have := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (V × V))
      (r := fun p => R p.1 p.2 * (φ p.1 * φ p.2))
      (f := fun p => R p.1 p.2 * min (φ p.1) (φ p.2) ^ 2)
      (g := fun p => R p.1 p.2 * max (φ p.1) (φ p.2) ^ 2)
      (fun p _ => mul_nonneg (hR.nonneg _ _) (sq_nonneg _))
      (fun p _ => mul_nonneg (hR.nonneg _ _) (sq_nonneg _))
      (fun p _ => le_of_eq (by rw [← min_mul_max (φ p.1) (φ p.2)]; ring))
    simp only [← univ_product_univ, sum_product] at this
    exact this.trans (mul_le_mul_of_nonneg_left up A0)
  have c1 : (2 * θ * P1) ^ 2 ≤ A * (8 * P) := (pow_le_pow_left₀ (by positivity) low 2).trans cs
  have e : (2 * θ * P1) ^ 2 = 4 * P1 * P := by rw [← hθ]; ring
  rw [e] at c1
  have Pp : 0 < P := by
    rcases hP.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have z : ∀ y, h y = 0 := fun y => by
        have := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (h y)).1 (nh.trans h'.symm) y (mem_univ _)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      have : ∑ y, g y ^ 2 = 0 := sum_eq_zero fun y _ => by rw [hg]; simp [z]
      linarith
  have : P * (P1 / 2) ≤ P * A := by linarith
  exact le_of_mul_le_mul_left this Pp

theorem cover_core (hc : Coherent c) {G : SimpleGraph V} {d : ℕ} (hd : 0 < d) (hG : Reg G d)
    (hU : Union c G) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (x0 : V) {j J : ℕ}
    (h1 : a * (walk G d ^ (2 * j)) x0 x0 ≤ (walk G d ^ (2 * (j + 1))) x0 x0)
    (h2 : a ^ J ≤ (walk G d ^ (2 * j)) x0 x0) :
    ∃ (w : Finset V → ℝ) (G' : SimpleGraph V) (d' : ℕ) (r : ℝ),
      (∀ Y, 0 ≤ w Y) ∧
      (∀ Y, w Y ≠ 0 → Y.Nonempty ∧ (Y.card : ℝ) ≤ 16 / a ^ (3 + J)) ∧
      0 < r ∧ (∀ y, cov w y y = r) ∧ G' ≤ G ∧ Reg G' d' ∧ a / 32 * d ≤ d' ∧
      ∀ y z, G'.Adj y z → a / 32 * r ≤ cov w y z := by
  have hR := walk_sto hd hG
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hRI : Inv c (walk G d) := walk_inv hU
  set R := walk G d with hRd
  set P := (R ^ (2 * j)) x0 x0 with hP
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) h2
  set P1 := (R ^ (2 * (j + 1))) x0 x0 with hP1
  have P10 : 0 < P1 := lt_of_lt_of_le (by positivity) h1
  have P1le : P1 ≤ P := return_mono hR x0 j
  set θ : ℝ := Real.sqrt (P / P1) with hθ
  have θ0 : 0 ≤ θ := Real.sqrt_nonneg _
  have θs : θ ^ 2 * P1 = P := by
    rw [hθ, Real.sq_sqrt (by positivity)]; field_simp
  have θa : 1 + θ ≤ 2 / a := by
    have t1 : θ ≤ 1 / a := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_le_iff₀ P10]
      have : 1 / a ≤ (1 / a) ^ 2 := by
        have : 1 ≤ 1 / a := by rw [le_div_iff₀ ha0]; linarith
        nlinarith
      calc P = 1 / a * (a * P) := by field_simp
        _ ≤ 1 / a * P1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right this P10.le
    have t2 : 1 ≤ 1 / a := by rw [le_div_iff₀ ha0]; linarith
    calc 1 + θ ≤ 1 / a + 1 / a := add_le_add t2 t1
      _ = _ := by ring
  set Φ : Matrix V V ℝ := fun x y => (R ^ j) x y + θ * (R ^ (j + 1)) x y with hΦ
  have s1 := pow_sto hR j
  have s2 := pow_sto hR (j + 1)
  have Φ0 : ∀ x y, 0 ≤ Φ x y := fun x y =>
    add_nonneg (s1.nonneg x y) (mul_nonneg θ0 (s2.nonneg x y))
  have Φs : ∀ x y, Φ x y = Φ y x := fun x y => by
    simp only [hΦ]; rw [s1.symm, s2.symm]
  have Φr : ∀ x, ∑ y, Φ x y = 1 + θ := fun x => by
    simp only [hΦ, sum_add_distrib]; rw [s1.row, ← mul_sum, s2.row, mul_one]
  have ΦI : Inv c Φ := fun x y x' y' h => by
    simp only [hΦ]; rw [hc.inv_pow hRI j x y x' y' h, hc.inv_pow hRI (j + 1) x y x' y' h]
  obtain ⟨f, hf⟩ := ΦI.exists_fun
  have nrm : ∀ i x, ∑ y, (R ^ i) x y ^ 2 = (R ^ (2 * i)) x0 x0 := by
    intro i x
    rw [← hc.inv_pow hRI (2 * i) x x x0 x0 (hc.diag _ _), two_mul, ← pow_row hR]
    exact sum_congr rfl fun v _ => sq _
  set l : ℝ := a ^ (2 + J) / 8 with hl
  have hl0 : 0 < l := by positivity
  have hlP : (1 + θ) * l ≤ a / 4 * P := by
    calc (1 + θ) * l ≤ 2 / a * l := mul_le_mul_of_nonneg_right θa hl0.le
      _ = a / 4 * a ^ J := by rw [hl]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  let ψ : V → V → ℝ := fun x y => max (Φ x y ^ 2 - l ^ 2) 0
  have ψ0 : ∀ x y, 0 ≤ ψ x y := fun x y => le_max_right _ _
  choose w w0 w1 w2 using fun x => levels _ (ψ x) (ψ0 x) rfl
  let W : Finset V → ℝ := fun Y => ∑ x, w x Y
  have W0 : ∀ Y, 0 ≤ W Y := fun Y => sum_nonneg fun x _ => w0 x Y
  have covW : ∀ y z, cov W y z = ∑ x, min (ψ x y) (ψ x z) := by
    intro y z
    simp only [← w2, cov]
    rw [sum_comm]
    exact sum_congr rfl fun Y _ => by split_ifs <;> simp [W]
  have CI : Inv c (cov W) := by
    intro y z y' z' h
    rw [covW, covW]
    have := hc.sum_eq h fun i k => min (max (f i ^ 2 - l ^ 2) 0) (max (f k ^ 2 - l ^ 2) 0)
    simp only [← hf] at this
    have e : ∀ y z, ∑ x, min (ψ x y) (ψ x z) =
        ∑ x, min (max (Φ y x ^ 2 - l ^ 2) 0) (max (Φ x z ^ 2 - l ^ 2) 0) := fun y z =>
      sum_congr rfl fun x _ => by simp only [ψ]; rw [Φs x y]
    rw [e, e, this]
  set r := cov W x0 x0 with hr
  have rr : ∀ y, cov W y y = r := fun y => CI y y x0 x0 (hc.diag _ _)
  have rle : r ≤ 4 * P := by
    rw [hr, covW]
    have b : ∀ x, min (ψ x x0) (ψ x x0) ≤ 2 * (R ^ j) x0 x ^ 2 + 2 * θ ^ 2 * (R ^ (j + 1)) x0 x ^ 2 := by
      intro x
      rw [min_self]
      refine max_le ?_ (by positivity)
      rw [Φs]
      simp only [hΦ]
      nlinarith [sq_nonneg ((R ^ j) x0 x - θ * (R ^ (j + 1)) x0 x), sq_nonneg l]
    have := sum_le_sum fun x (_ : x ∈ univ) => b x
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, nrm, nrm] at this
    linarith
  -- the lower bound for the average over edges
  have low : ∀ x, a / 4 * P ≤ ∑ y, ∑ z, R y z * min (ψ x y) (ψ x z) := by
    intro x
    have t := edge_min hR (h := (R ^ j) x) (g := (R ^ (j + 1)) x) (fun y => s1.nonneg x y)
      (fun y => by
        rw [pow_succ, Matrix.mul_apply]
        exact sum_congr rfl fun z _ => by rw [mul_comm, hR.symm z y]) P10 (nrm j x)
      (nrm (j + 1) x) θ0 θs
    have pt : ∀ y z, min (Φ x y) (Φ x z) ^ 2 - l * Φ x y ≤ min (ψ x y) (ψ x z) := by
      intro y z
      set u := min (Φ x y) (Φ x z) with hu
      have u0 : 0 ≤ u := le_min (Φ0 x y) (Φ0 x z)
      have uy : u ≤ Φ x y := min_le_left _ _
      have uz : u ≤ Φ x z := min_le_right _ _
      have b : u ^ 2 - l * Φ x y ≤ max (u ^ 2 - l ^ 2) 0 := by
        have := mul_le_mul_of_nonneg_left uy hl0.le
        rcases le_total l u with h | h
        · exact le_trans (by nlinarith) (le_max_left _ _)
        · exact le_trans (by nlinarith) (le_max_right _ _)
      refine b.trans (le_min ?_ ?_)
      · exact max_le_max (sub_le_sub_right (pow_le_pow_left₀ u0 uy 2) _) le_rfl
      · exact max_le_max (sub_le_sub_right (pow_le_pow_left₀ u0 uz 2) _) le_rfl
    have q : ∑ y, ∑ z, R y z * (min (Φ x y) (Φ x z) ^ 2 - l * Φ x y) ≤
        ∑ y, ∑ z, R y z * min (ψ x y) (ψ x z) :=
      sum_le_sum fun y _ => sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (pt y z) (hR.nonneg y z)
    have e : ∑ y, ∑ z, R y z * (l * Φ x y) = (1 + θ) * l := by
      have : ∀ y, ∑ z, R y z * (l * Φ x y) = l * Φ x y := fun y => by
        rw [← sum_mul, hR.row, one_mul]
      rw [sum_congr rfl fun y _ => this y, ← mul_sum, Φr]; ring
    simp only [mul_sub, sum_sub_distrib] at q
    rw [e] at q
    have t' : a / 2 * P ≤ P1 / 2 := by linarith
    change P1 / 2 ≤ ∑ y, ∑ z, R y z * min (Φ x y) (Φ x z) ^ 2 at t
    linarith
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x0⟩
  have rowC : ∀ y, a / 4 * P ≤ ∑ z, R y z * cov W y z := by
    intro y
    have I : Inv c (fun y z => R y z * cov W y z) := by
      intro x y x' y' h; show R x y * _ = R x' y' * _; rw [hRI x y x' y' h, CI x y x' y' h]
    have e : ∑ y', ∑ z, R y' z * cov W y' z = Fintype.card V * ∑ z, R y z * cov W y z := by
      rw [sum_congr rfl fun y' _ => hc.row_sum I y' y]; simp
    have e2 : ∑ y', ∑ z, R y' z * cov W y' z = ∑ x, ∑ y, ∑ z, R y z * min (ψ x y) (ψ x z) := by
      simp only [covW, mul_sum]
      calc _ = ∑ y, ∑ x, ∑ z, R y z * min (ψ x y) (ψ x z) :=
            sum_congr rfl fun y _ => sum_comm
        _ = _ := sum_comm
    have e3 := sum_le_sum fun x (_ : x ∈ univ) => low x
    rw [← e2, e, sum_const, card_univ, nsmul_eq_mul] at e3
    exact le_of_mul_le_mul_left e3 hn
  have cle : ∀ y z, cov W y z ≤ r := by
    intro y z
    rw [← rr y, covW, covW]
    exact sum_le_sum fun x _ => by rw [min_self]; exact min_le_left _ _
  have rpos : 0 < r := by
    have h3 := rowC x0
    have h4 : ∑ z, R x0 z * cov W x0 z ≤ r := by
      calc _ ≤ ∑ z, R x0 z * r :=
            sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (cle _ _) (hR.nonneg _ _)
        _ = r := by rw [← sum_mul, hR.row, one_mul]
    exact lt_of_lt_of_le (by positivity) (h3.trans h4)
  have csym : ∀ y z, cov W y z = cov W z y := fun y z => by
    rw [covW, covW]; exact sum_congr rfl fun x _ => min_comm _ _
  let G' : SimpleGraph V :=
    { Adj := fun y z => G.Adj y z ∧ a / 32 * r ≤ cov W y z
      symm := ⟨fun y z h => ⟨h.1.symm, by rw [csym]; exact h.2⟩⟩
      loopless := ⟨fun y h => G.loopless.irrefl y h.1⟩ }
  have hU' : Union c G' := by
    intro x y x' y' h
    show (_ ∧ _) ↔ (_ ∧ _)
    rw [hU x y x' y' h, CI x y x' y' h]
  let M : Matrix V V ℝ := fun y z => if G'.Adj y z then 1 else 0
  have MI : Inv c M := by intro x y x' y' h; simp only [M, hU' x y x' y' h]
  have Mc : ∀ y, ∑ z, M y z = (univ.filter fun z => G'.Adj y z).card := by
    intro y; simp only [M]; exact Finset.sum_boole _ _
  refine ⟨W, G', (univ.filter fun z => G'.Adj x0 z).card, r, W0, ?_, rpos, rr, fun _ _ h => h.1,
    ?_, ?_, fun y z h => h.2⟩
  · intro Y hY
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hY
    obtain ⟨n1, n2⟩ := w1 x Y hx
    refine ⟨n1, ?_⟩
    have big : ∀ y ∈ Y, l ≤ Φ x y := by
      intro y hy
      have := n2 y hy
      simp only [ψ, lt_max_iff, lt_irrefl, or_false, sub_pos] at this
      exact (lt_of_pow_lt_pow_left₀ 2 (Φ0 x y) this).le
    have : Y.card * l ≤ 2 / a := by
      calc (Y.card : ℝ) * l = ∑ y ∈ Y, l := by simp
        _ ≤ ∑ y ∈ Y, Φ x y := sum_le_sum big
        _ ≤ ∑ y, Φ x y := sum_le_univ_sum_of_nonneg (Φ0 x)
        _ = 1 + θ := Φr x
        _ ≤ _ := θa
    rw [hl, le_div_iff₀ ha0] at this
    rw [le_div_iff₀ (by positivity)]
    have e : a ^ (3 + J) = a ^ (2 + J) * a := by ring
    rw [e]; linarith
  · intro y
    have := hc.row_sum MI y x0
    rw [Mc, Mc] at this
    have := Nat.cast_injective this
    convert this
  · have h3 := rowC x0
    have h4 : ∀ z, R x0 z * cov W x0 z ≤ (1 / d) * r * M x0 z + a / 32 * r * R x0 z := by
      intro z
      by_cases hz : G.Adj x0 z
      · have e : R x0 z = 1 / d := by simp [hRd, walk, hz]
        rw [e]
        by_cases hz' : a / 32 * r ≤ cov W x0 z
        · have e' : M x0 z = 1 := if_pos ⟨hz, hz'⟩
          rw [e']
          have := mul_le_mul_of_nonneg_left (cle x0 z) (by positivity : (0 : ℝ) ≤ 1 / d)
          have : 0 ≤ a / 32 * r * (1 / d) := by positivity
          linarith
        · have e' : M x0 z = 0 := if_neg fun h => hz' h.2
          rw [e']
          have := mul_le_mul_of_nonneg_left (not_le.1 hz').le (by positivity : (0 : ℝ) ≤ 1 / d)
          linarith
      · have e : R x0 z = 0 := by simp [hRd, walk, hz]
        have e' : M x0 z = 0 := if_neg fun h => hz h.1
        rw [e, e']; simp
    have h5 := h3.trans (sum_le_sum fun z _ => h4 z)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hR.row, Mc, mul_one] at h5
    have h6 : a / 16 * r ≤ a / 4 * P := by
      have := mul_le_mul_of_nonneg_left rle (by positivity : (0 : ℝ) ≤ a / 16)
      linarith
    set D : ℝ := ((univ.filter fun z => G'.Adj x0 z).card : ℝ) with hD
    have h7 : a / 32 * r ≤ 1 / d * r * D := by linarith
    have h8 : r * (a / 32 * d) ≤ r * D := by
      have := mul_le_mul_of_nonneg_left h7 hd'.le
      have e : (d : ℝ) * (1 / d * r * D) = r * D := by field_simp
      rw [e] at this; linarith
    exact le_of_mul_le_mul_left h8 rpos


/-- **The even cover, with sizes.** A dense set of at most `m` vertices, of density `ρ`, gives
small sets that cover the graph evenly. The loss `c / 32` may be taken as close to `ρ ^ 2` as we
like, at the price of a larger power of `m` in the size. -/
theorem even_cover (hc : Coherent c) {G : SimpleGraph V} {d : ℕ} (hd : 0 < d) (hG : Reg G d)
    (hU : Union c G) {ε : ℝ} (hε : 0 < ε) {Y : Finset V} (hY : Dense G d ε Y)
    {m b q : ℝ} {s : ℕ} (hm : (Y.card : ℝ) ≤ m) (m1 : 1 < m) (b0 : 0 < b) (b1 : b ≤ 1)
    (q1 : 1 < q) (hq : b * q = (2 * ε) ^ 2) (hs : 1 / b ≤ q ^ s) :
    ∃ (w : Finset V → ℝ) (G' : SimpleGraph V) (d' : ℕ) (r : ℝ),
      (∀ Y, 0 ≤ w Y) ∧
      (∀ Z, w Z ≠ 0 → Z.Nonempty ∧ (Z.card : ℝ) ≤ 16 * (1 / b) ^ 3 * (m * q) ^ s) ∧
      0 < r ∧ (∀ y, cov w y y = r) ∧ G' ≤ G ∧ Reg G' d' ∧ b / 32 * d ≤ d' ∧
      ∀ y z, G'.Adj y z → b / 32 * r ≤ cov w y z := by
  obtain ⟨x0, hx0⟩ := hY.1
  have m0 : 0 < m := by linarith
  have q0 : 0 < q := by linarith
  have lq : 0 < Real.log q := Real.log_pos q1
  have lm : 0 < Real.log m := Real.log_pos m1
  set J := ⌈Real.log m / Real.log q⌉₊ with hJ
  have J0 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have J1 : m ≤ q ^ J := by
    have := Nat.le_ceil (Real.log m / Real.log q)
    rw [div_le_iff₀ lq] at this
    rw [← Real.log_le_log_iff m0 (by positivity), Real.log_pow]; exact this
  have J2 : q ^ J ≤ m * q := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log m / Real.log q)).le
    rw [← hJ] at this
    have h3 : (J : ℝ) * Real.log q ≤ Real.log m + Real.log q := by
      have := mul_le_mul_of_nonneg_right this lq.le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ lq.ne'] at this
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
      Real.log_mul m0.ne' q0.ne']
    exact h3
  have hR := walk_sto hd hG
  set p : ℕ → ℝ := fun j => (walk G d ^ (2 * j)) x0 x0 with hp
  have pn : 0 ≤ p J := (pow_sto hR _).nonneg _ _
  have top : b ^ J ≤ p J := by
    have h := (returns hc hd hG hU hε hY x0 J).trans (mul_le_mul_of_nonneg_right hm pn)
    have a2 : m * b ^ J ≤ (2 * ε) ^ (2 * J) := by
      calc m * b ^ J ≤ q ^ J * b ^ J := mul_le_mul_of_nonneg_right J1 (by positivity)
        _ = (b * q) ^ J := by rw [mul_pow, mul_comm]
        _ = _ := by rw [hq, pow_mul]
    exact le_of_mul_le_mul_left (a2.trans h) m0
  obtain ⟨j, -, c1, c2⟩ := scale p (c := b) b0 (by simp [hp]) (return_mono hR x0) J0 top
  obtain ⟨w, G', d', r, w0, w1, r0, w2, le, reg, dd, w3⟩ :=
    cover_core hc hd hG hU b0 b1 x0 c1 c2
  refine ⟨w, G', d', r, w0, fun Z hZ => ⟨(w1 Z hZ).1, (w1 Z hZ).2.trans ?_⟩, r0, w2, le, reg,
    dd, w3⟩
  have t : (1 / b) ^ J ≤ (m * q) ^ s := by
    calc (1 / b) ^ J ≤ (q ^ s) ^ J := pow_le_pow_left₀ (by positivity) hs J
      _ = (q ^ J) ^ s := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) J2 s
  calc 16 / b ^ (3 + J) = 16 * (1 / b) ^ 3 * (1 / b) ^ J := by
        rw [one_div, inv_pow, inv_pow, pow_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by positivity)

end Cfg
