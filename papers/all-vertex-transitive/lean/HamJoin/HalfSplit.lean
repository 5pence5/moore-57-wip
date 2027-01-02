import HamExp.Main

/-! Splitting what is left of a regular graph into two halves. -/
open Finset
namespace HamJoin
open HamExp
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

set_option maxHeartbeats 2000000 in
/-- After a few vertices are set aside, the rest splits into two halves with good bounds. -/
theorem half_split {d : ℕ} {δ : ℝ} (hn : 2 ≤ Fintype.card V)
    (hG : G.IsRegularOfDegree d) (hδ0 : 0 < δ) (hδ : δ < 1)
    (hs : ∀ f : V → ℝ, ∑ x, f x = 0 →
      |∑ x, ∑ y, if G.Adj x y then f x * f y else 0| ≤ (1 - δ) * d * ∑ x, f x ^ 2)
    {p : ℕ} (hp1 : 1 ≤ p) (hp : 8 * (Fintype.card V) ^ 2 < 4 ^ p) (hp2 : 10 ^ 30 * (p:ℝ) ^ 2 ≤ δ ^ 4 * d)
    {Z : Finset V} {n' : ℕ} (hZn : (univ \ Z).card = 2 * n') (hZd : 10 ^ 6 * ((Z.card : ℝ) + 1) ≤ δ * d) :
    ∃ (X Y : Finset V) (m : ℕ) (β : ℝ), X.card = m + 1 ∧ Y.card = m + 1 ∧ Disjoint X Y ∧
      X ∪ Y = univ \ Z ∧ 0 < β ∧
      (∀ f g : V → ℝ, |∑ x ∈ X, ∑ y ∈ Y, f x * (ad G x y - β) * g y|
        ≤ (1 - δ / 2) * (β * m) * (√(∑ x ∈ X, f x ^ 2) * √(∑ y ∈ Y, g y ^ 2))) ∧
      (∀ x, β * m * (1 - δ / 2 / 1024) + 1 ≤ dg G x Y ∧ dg G x Y ≤ β * m * (1 + δ / 2 / 1024)) ∧
      (∀ y, β * m * (1 - δ / 2 / 1024) + 1 ≤ dg G y X ∧ dg G y X ≤ β * m * (1 + δ / 2 / 1024)) ∧
      (d:ℝ) / 4 ≤ β * m := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hp1r : (1:ℝ) ≤ p := by exact_mod_cast hp1
  have hpp : (p:ℝ) ≤ p ^ 2 := by nlinarith
  have hd00 : (0:ℝ) ≤ d := by positivity
  have hd2 : 10 ^ 30 * (p:ℝ) ≤ δ ^ 2 * d := by
    have h1 : δ ^ 4 * d ≤ δ ^ 2 * d :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hδ0.le hδ.le (by norm_num)) hd00
    linarith
  have hZdd : (Z.card:ℝ) * 10 ^ 6 ≤ d := by
    have h1 : δ * d ≤ 1 * d := mul_le_mul_of_nonneg_right hδ.le hd00
    have h2 : (0:ℝ) ≤ Z.card := by positivity
    linarith
  have hdd : 10 ^ 30 ≤ δ * d := by
    have h1 : δ ^ 2 * d ≤ δ * d := by
      refine mul_le_mul_of_nonneg_right ?_ hd00
      calc δ ^ 2 ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0.le hδ.le (by norm_num)
        _ = δ := pow_one _
    linarith
  have hd30 : (10:ℝ) ^ 30 ≤ d := by
    have : δ * d ≤ 1 * d := mul_le_mul_of_nonneg_right hδ.le hd00
    linarith
  set n := Fintype.card V with hnn
  have dgU : ∀ x, dg G x univ = d := fun x => by
    rw [← hG x, ← G.card_neighborFinset_eq_degree]
    unfold dg; congr 1; ext y; simp
  have hdn : d ≤ n := by
    obtain ⟨v⟩ := ‹Nonempty V›
    rw [← dgU v, hnn, ← card_univ]; exact card_le_card (filter_subset _ _)
  have hdnr : (d:ℝ) ≤ n := by exact_mod_cast hdn
  have hn0 : (0:ℝ) < n := by linarith
  set β : ℝ := d / n with hβ
  have hβn : β * n = d := by rw [hβ]; field_simp
  have hβ0 : 0 < β := div_pos (by linarith) hn0
  -- the whole matrix
  let A : Matrix V V ℝ := fun x y => ad G x y - β
  have cU : ((univ : Finset V).card : ℝ) = n := by rw [card_univ]
  have rowU : ∀ x, ∑ y, ad G x y = d := fun x => by rw [sum_ad]; exact_mod_cast dgU x
  have K0 : 0 ≤ (1 - δ) * d := mul_nonneg (by linarith) hd00
  have hA : ∀ f : V → ℝ, |∑ x, ∑ y, f x * A x y * f y| ≤ (1 - δ) * d * ∑ x, f x ^ 2 := by
    intro f
    have h1 := mean_off (fun x y => ad G x y) univ univ hn0 cU cU (fun x _ => rowU x)
      (fun y _ => by rw [sum_congr rfl fun x _ => ad_comm x y]; exact rowU y) f f
    change |∑ x, ∑ y, f x * (ad G x y - β) * f y| ≤ _
    rw [hβ, ← h1]
    refine le_trans (le_of_eq ?_) ((hs (fun x => f x - (∑ x, f x) / n) (mean_zero univ hn0 cU f)).trans
      (mul_le_mul_of_nonneg_left (mean_sq univ hn0 cU f) K0))
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold ad; split_ifs <;> ring
  obtain ⟨F, sg, hsg, hF1, hF2, hF3⟩ := sym_factor A
    (by ext x y; change ad G y x - β = ad G x y - β; rw [ad_comm]) hA (c := √d) (by positivity) (by
      intro x
      rw [Real.sq_sqrt hd00]
      have : ∑ y, A x y ^ 2 = ∑ y, (ad G x y + (- 2 * β * ad G x y + β ^ 2)) := by
        refine sum_congr rfl fun y _ => ?_
        change (ad G x y - β) ^ 2 = _
        unfold ad; split_ifs <;> ring
      rw [this, sum_add_distrib, sum_add_distrib, ← mul_sum, rowU, sum_const, nsmul_eq_mul, cU]
      have : (n:ℝ) * β ^ 2 = β * d := by rw [← hβn]; ring
      rw [this]; nlinarith)
  have hnZ : n = 2 * n' + Z.card := by
    rw [← hZn, card_sdiff_of_subset (subset_univ _), card_univ]
    have := card_le_univ Z; omega
  have hcQ : 0 < √(√(d:ℝ)) := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hv0 : 0 < √((1 - δ) * d) := Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith))
  obtain ⟨I', hI1, hI2, hI3, hI4, hI5⟩ := halve (J := Unit) (Λ := V) (Z := V) (fun _ => F) (fun _ => √(√(d:ℝ)))
    (fun _ => √((1 - δ) * d)) (fun _ => hcQ) (fun _ => hv0) (fun l x => ad G l x)
    (fun l x => ad_nonneg G l x) (fun l x => ad_le_one G l x) p (by omega)
    (by rw [← hnn, Fintype.card_unit]; nlinarith) n' (univ \ Z) hZn
    (fun _ x _ => by rw [Real.sq_sqrt (by positivity)]; exact hF2 x)
    (fun _ g => by
      rw [Real.sq_sqrt K0]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans (hF3 g))
  simp only [sum_ad] at hI5
  have hnr : (n:ℝ) = 2 * n' + Z.card := by exact_mod_cast hnZ
  have hZ0r : (0:ℝ) ≤ Z.card := by positivity
  obtain ⟨m, hm⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by
    have : (Z.card:ℝ) * 2 ≤ n := by linarith
    have : (0:ℝ) < n' := by linarith
    have : 0 < n' := by exact_mod_cast this
    omega⟩
  have hmr : (n':ℝ) = m + 1 := by exact_mod_cast hm
  -- the numbers
  set ε : ℝ := δ / 10 ^ 5 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 10 ^ 5 := by rw [hε]; linarith
  have hεd : 10 * (Z.card + 1) ≤ ε * d := by rw [hε]; linarith
  have hεd1 : 10 ≤ ε * d := by linarith
  have b0 : 2 * (β * m) + 2 * β + β * Z.card = d := by
    rw [← hβn, hnr, hmr]; ring
  have b00 : 0 ≤ β * Z.card := by positivity
  have b1 : β * m ≤ d / 2 := by linarith
  have b2 : d / 2 * (1 - ε) ≤ β * m := by
    have h1 : β ≤ 1 := by rw [hβ, div_le_one hn0]; exact hdnr
    have h2 : β * Z.card ≤ Z.card := mul_le_of_le_one_left hZ0r h1
    linarith
  set u := √(d:ℝ) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = d := Real.sq_sqrt hd00
  have hq : √(8 * (p:ℝ)) ≤ ε * u := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, hu2, hε]; nlinarith
  have hdgZ : ∀ x, (d:ℝ) - Z.card ≤ dg G x (univ \ Z) ∧ (dg G x (univ \ Z) : ℝ) ≤ d := by
    intro x
    have h1 := dg_union_le G x (univ \ Z) Z
    have h2 : univ \ Z ∪ Z = (univ : Finset V) := by simp
    have h3 : dg G x Z ≤ Z.card := card_le_card (filter_subset _ _)
    have h4 := dg_mono G (x := x) (subset_univ (univ \ Z))
    rw [h2, dgU] at h1; rw [dgU] at h4
    have h5 : d ≤ dg G x (univ \ Z) + Z.card := by omega
    have h5' : (d:ℝ) ≤ dg G x (univ \ Z) + Z.card := by exact_mod_cast h5
    exact ⟨by linarith, by exact_mod_cast h4⟩
  have degs : ∀ b x, d / 2 * (1 - 4 * ε) ≤ dg G x (I' b) ∧ (dg G x (I' b) : ℝ) ≤ d / 2 * (1 + 4 * ε) := by
    intro b x
    obtain ⟨h1, h2⟩ := hI5 b x
    obtain ⟨h3, h4⟩ := hdgZ x
    have w1 : √(dg G x (univ \ Z) : ℝ) ≤ u := Real.sqrt_le_sqrt h4
    have w2 : (1 - ε) * u ≤ √(dg G x (univ \ Z) : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      rw [mul_pow, hu2]; nlinarith
    have r0 := rho_pos; have r2 := rho_sq
    set y := √(dg G x (I' b) : ℝ) with hy
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    have hy2 : y ^ 2 = dg G x (I' b) := Real.sq_sqrt (by positivity)
    have u1 : y ≤ rho * ((1 + ε) * u) := h1.trans (mul_le_mul_of_nonneg_left (by linarith) r0.le)
    have u2 : rho * ((1 - 2 * ε) * u) ≤ y := le_trans (mul_le_mul_of_nonneg_left (by linarith) r0.le) h2
    have u3 := pow_le_pow_left₀ hy0 u1 2
    have u4 := pow_le_pow_left₀ (mul_nonneg r0.le (mul_nonneg (by linarith) hu0)) u2 2
    rw [hy2, mul_pow, mul_pow, r2, hu2] at u3 u4
    constructor <;> nlinarith
  have hunion : I' true ∪ I' false = univ \ Z := by
    apply eq_of_subset_of_card_le (union_subset (hI1 _) (hI1 _))
    rw [card_union_of_disjoint hI2, hI3, hI3, hZn]; omega
  have deg2 : ∀ b x, β * m * (1 - δ / 2 / 1024) + 1 ≤ dg G x (I' b) ∧ dg G x (I' b) ≤ β * m * (1 + δ / 2 / 1024) := by
    intro b x
    obtain ⟨h1, h2⟩ := degs b x
    have e1 : δ / 2 / 1024 = 10 ^ 5 / 2048 * ε := by rw [hε]; ring
    rw [e1]
    constructor
    · refine le_trans ?_ h1
      have : β * m * (1 - 10 ^ 5 / 2048 * ε) ≤ d / 2 * (1 - 10 ^ 5 / 2048 * ε) :=
        mul_le_mul_of_nonneg_right b1 (by linarith)
      nlinarith
    · refine h2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right b2 (by positivity)))
      have : 0 ≤ d * ε * (1 / 10 ^ 5 - ε) := mul_nonneg (by positivity) (by linarith)
      nlinarith
  refine ⟨I' true, I' false, m, β, by rw [hI3, hm], by rw [hI3, hm], hI2, hunion, hβ0, ?_,
    fun x => deg2 _ x, fun x => deg2 _ x, by nlinarith⟩
  · intro f g
    set v' := rho * (√((1 - δ) * d) + 2 * √p * √u) with hv'
    have hv'0 : 0 ≤ v' := mul_nonneg rho_pos.le (by positivity)
    have tr : ∀ b (f : V → ℝ), ∑ z, (∑ x ∈ I' b, f x * F x z) ^ 2 ≤ v' ^ 2 * ∑ x ∈ I' b, f x ^ 2 := by
      intro b f
      have h1 := nb_transpose F (I' b) univ hv'0 (by
        have := hI4 b (); simpa using this) (fun x => if x ∈ I' b then f x else 0)
      refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
      · refine sum_congr rfl fun z _ => ?_
        congr 1
        rw [← sum_subset (subset_univ (I' b)) (fun x _ hx => by simp [hx])]
        exact sum_congr rfl fun x hx => by simp [hx, mul_comm]
      · congr 1
        rw [← sum_subset (subset_univ (I' b)) (fun x _ hx => by simp [hx])]
        exact sum_congr rfl fun x hx => by simp [hx]
    have e1 : ∑ x ∈ I' true, ∑ y ∈ I' false, f x * (ad G x y - β) * g y =
        ∑ z, sg z * ((∑ x ∈ I' true, f x * F x z) * (∑ y ∈ I' false, g y * F y z)) := by
      calc _ = ∑ x ∈ I' true, ∑ y ∈ I' false, ∑ z, sg z * ((f x * F x z) * (g y * F y z)) := by
            refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
            have : ad G x y - β = ∑ z, sg z * (F x z * F y z) := hF1 x y
            rw [this, mul_sum, sum_mul]; exact sum_congr rfl fun z _ => by ring
        _ = ∑ x ∈ I' true, ∑ z, ∑ y ∈ I' false, sg z * ((f x * F x z) * (g y * F y z)) :=
            sum_congr rfl fun x _ => sum_comm
        _ = ∑ z, ∑ x ∈ I' true, ∑ y ∈ I' false, sg z * ((f x * F x z) * (g y * F y z)) := sum_comm
        _ = _ := sum_congr rfl fun z _ => by rw [sum_mul_sum]; simp only [mul_sum]
    have e2 : |∑ x ∈ I' true, ∑ y ∈ I' false, f x * (ad G x y - β) * g y| ≤
        v' ^ 2 * (√(∑ x ∈ I' true, f x ^ 2) * √(∑ y ∈ I' false, g y ^ 2)) := by
      rw [e1]
      calc _ ≤ ∑ z, |∑ x ∈ I' true, f x * F x z| * |∑ y ∈ I' false, g y * F y z| := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
            rw [abs_mul, abs_mul]
            exact mul_le_of_le_one_left (by positivity) (hsg z)
        _ ≤ √(∑ z, |∑ x ∈ I' true, f x * F x z| ^ 2) * √(∑ z, |∑ y ∈ I' false, g y * F y z| ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ √(v' ^ 2 * ∑ x ∈ I' true, f x ^ 2) * √(v' ^ 2 * ∑ y ∈ I' false, g y ^ 2) := by
            simp only [sq_abs]
            exact mul_le_mul (Real.sqrt_le_sqrt (tr _ f)) (Real.sqrt_le_sqrt (tr _ g)) (by positivity) (by positivity)
        _ = _ := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv'0]; ring
    refine e2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have t1 : √((1 - δ) * d) ≤ (1 - δ / 2) * u := by
      rw [Real.sqrt_le_left (mul_nonneg (by linarith) hu0), mul_pow, hu2]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hd00
    have t2 : 256 * p ≤ δ ^ 2 * u := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, hu2]
      have : (δ ^ 2) ^ 2 = δ ^ 4 := by ring
      rw [this]; nlinarith
    have t3 : 2 * √p * √u ≤ δ / 8 * u := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hu0]
      nlinarith
    have t4 : √((1 - δ) * d) + 2 * √p * √u ≤ (1 - 3 * δ / 8) * u := by linarith
    have t5 := pow_le_pow_left₀ (by positivity) t4 2
    rw [hv', mul_pow, rho_sq]
    rw [mul_pow, hu2] at t5
    calc _ ≤ 1 / 2 * ((1 - 3 * δ / 8) ^ 2 * d) := mul_le_mul_of_nonneg_left t5 (by norm_num)
      _ ≤ (1 - δ / 2) * (d / 2 * (1 - ε)) := by
          have : (1 - 3 * δ / 8) ^ 2 ≤ (1 - δ / 2) * (1 - ε) := by rw [hε]; nlinarith
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by linarith)

end HamJoin
