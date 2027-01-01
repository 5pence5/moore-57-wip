import PetersenParity.Colouring
/-! # At most 52,681 saturated edges at degree 57

The largest-cut bound of Lemma 6.1 is 52,800. The improvement uses that every vertex has an odd number `c v` of
neighbours on the other side, so that `(c - 31)(c - 33) ≥ 0` and `(c - 33)(c - 35) ≥ 0`. -/
set_option linter.unusedSectionVars false
namespace PetersenParity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
namespace Moore
variable (hG : Moore G k)
include hG

/-- The matrix equation `A² = (k-1) I + J - A`, applied to a vector. -/
theorem sum_sum (x : V → ℤ) (v : V) :
    ∑ w with G.Adj v w, ∑ y with G.Adj w y, x y =
      (k - 1) * x v + ∑ y, x y - ∑ y with G.Adj v y, x y := by
  have h1 : ∀ y, ((Finset.univ.filter fun w => G.Adj v w ∧ G.Adj w y).card : ℤ) =
      (if y = v then (k : ℤ) - 1 else 0) + 1 - (if G.Adj v y then 1 else 0) := by
    intro y
    by_cases hy : y = v
    · subst hy
      have : (Finset.univ.filter fun w => G.Adj y w ∧ G.Adj w y) =
          Finset.univ.filter fun w => G.Adj y w := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩
      rw [this, hG.nbr_card]; simp
    · by_cases ha : G.Adj v y
      · have : (Finset.univ.filter fun w => G.Adj v w ∧ G.Adj w y) = ∅ := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          exact fun h => hG.tri h.1 h.2 ha.symm
        rw [this]; simp [hy, ha]
      · have hf : Far G v y := ⟨Ne.symm hy, ha⟩
        have hc := hG.cn_spec hf
        have : (Finset.univ.filter fun w => G.Adj v w ∧ G.Adj w y) = {hG.cn v y} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · exact fun h => hG.uniq hf.1 h.1.symm h.2 hc.1 hc.2
          · rintro rfl; exact ⟨hc.1.symm, hc.2⟩
        rw [this]; simp [hy, ha]
  have h2 : ∑ w with G.Adj v w, ∑ y with G.Adj w y, x y =
      ∑ y, ((Finset.univ.filter fun w => G.Adj v w ∧ G.Adj w y).card : ℤ) * x y := by
    have e1 : ∀ w, (if G.Adj v w then ∑ y, (if G.Adj w y then x y else 0) else 0) =
        ∑ y, if G.Adj v w ∧ G.Adj w y then x y else 0 := by
      intro w; by_cases h : G.Adj v w <;> simp [h]
    simp only [Finset.sum_filter, e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h2]
  simp only [h1, sub_mul, add_mul, one_mul, ite_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [Finset.sum_filter]

omit hG in
theorem sum_nbr_comm (f g : V → ℤ) :
    ∑ v, f v * ∑ w with G.Adj v w, g w = ∑ w, g w * ∑ v with G.Adj w v, f v := by
  simp only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [G.adj_comm v w, mul_comm]

/-- **The cut bound.** At degree 57, if every vertex has an odd number of neighbours on the other
side of `A`, and `A` has odd size, then at most 52,681 edges leave `A`. -/
theorem cut_le (hk : k = 57) (hne : Nonempty V) (A : Finset V) (hA : Odd A.card)
    (hodd : ∀ v, Odd (Finset.univ.filter fun w => G.Adj v w ∧ ¬ (w ∈ A ↔ v ∈ A)).card) :
    ∑ v ∈ A, (Finset.univ.filter fun w => G.Adj v w ∧ ¬ (w ∈ A ↔ v ∈ A)).card ≤ 52681 := by
  subst hk
  have hn : Fintype.card V = 3250 := by rw [hG.card_V hne]; norm_num
  let x : V → ℤ := fun v => if v ∈ A then 1 else -1
  let c : V → ℤ := fun v => ((Finset.univ.filter fun w => G.Adj v w ∧ ¬ (w ∈ A ↔ v ∈ A)).card : ℤ)
  let T : V → ℤ := fun v => ∑ w with G.Adj v w, x w
  have hx2 : ∀ v, x v * x v = 1 := fun v => by by_cases h : v ∈ A <;> simp [x, h]
  have hT : ∀ v, T v = x v * (57 - 2 * c v) := by
    intro v
    have h1 : ∀ w, x w = x v * (1 - 2 * if ¬ (w ∈ A ↔ v ∈ A) then 1 else 0) := by
      intro w; by_cases h : v ∈ A <;> by_cases h' : w ∈ A <;> simp [x, h, h']
    simp only [T]
    rw [Finset.sum_congr rfl (fun w _ => h1 w), ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, hG.nbr_card, ← Finset.sum_filter, Finset.filter_filter]
    simp [c]
  -- class sizes and sums over the classes
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ v ∈ A, c v := ⟨_, rfl⟩
  have split : ∀ f : V → ℤ, ∑ v, f v = ∑ v ∈ A, f v + ∑ v ∈ Aᶜ, f v := fun f =>
    (Finset.sum_add_sum_compl A f).symm
  have hCB : ∑ v ∈ Aᶜ, c v = C := by
    have e1 : ∀ S : Finset V, ∑ v ∈ S, c v = ∑ v, ∑ w,
        if v ∈ S ∧ G.Adj v w ∧ ¬ (w ∈ A ↔ v ∈ A) then (1 : ℤ) else 0 := by
      intro S
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ S)]
      have z : ∑ v with ¬ v ∈ S, ∑ w, (if v ∈ S ∧ G.Adj v w ∧ ¬ (w ∈ A ↔ v ∈ A) then (1 : ℤ) else 0)
          = 0 := Finset.sum_eq_zero fun v hv => by
        have : v ∉ S := by simpa using hv
        simp [this]
      rw [z, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [hv, true_and, c, Finset.card_filter]; push_cast; rfl
    rw [hC, e1, e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    congr 1
    rw [G.adj_comm w v, Finset.mem_compl]
    exact propext ⟨fun h => ⟨by tauto, h.2.1, by tauto⟩, fun h => ⟨by tauto, h.2.1, by tauto⟩⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = A.card := ⟨_, rfl⟩
  have hb : ((Aᶜ).card : ℤ) = 3250 - a := by
    rw [ha]; have := Finset.card_add_card_compl A; rw [hn] at this; omega
  have hσ : ∑ v, x v = 2 * a - 3250 := by
    rw [split, Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun v hv => by simp [x, hv]),
      Finset.sum_congr (s₁ := Aᶜ) rfl (g := fun _ => (-1 : ℤ)) (fun v hv => by
        have : v ∉ A := by simpa using hv
        simp [x, this])]
    simp only [Finset.sum_const, nsmul_eq_mul, hb, ← ha]; ring
  have hc1 : ∑ v, c v = 2 * C := by rw [split, hCB, ← hC]; ring
  have hcard : ∑ _v : V, (1 : ℤ) = 3250 := by simp [hn]
  -- the sum of squares
  have hsq : ∑ v, T v * T v = 56 * 3250 + (2 * a - 3250) ^ 2 - (57 * 3250 - 4 * C) := by
    have e1 : ∑ v, T v * T v = ∑ w, x w * ∑ v with G.Adj w v, T v := sum_nbr_comm T x
    have e2 : ∀ w, x w * ∑ v with G.Adj w v, T v =
        56 * 1 + (2 * a - 3250) * x w - (57 * 1 - 2 * c w) := by
      intro w
      have h1 := hG.sum_sum x w
      rw [hσ] at h1
      change ∑ v with G.Adj w v, T v = _ - T w at h1
      have h3 := hx2 w
      rw [h1, hT]; push_cast
      linear_combination (56 - (57 - 2 * c w)) * h3
    rw [e1, Finset.sum_congr rfl (fun w _ => e2 w), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hσ, hc1, hcard]; ring
  have hcc : 4 * ∑ v, c v * c v = 460 * C - 3250 * 3250 + (2 * a - 3250) ^ 2 := by
    have e : ∀ v, T v * T v = 3249 * 1 - 228 * c v + 4 * (c v * c v) := by
      intro v; rw [hT]; linear_combination (57 - 2 * c v) ^ 2 * hx2 v
    rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hc1, hcard] at hsq
    linarith
  have hco : ∀ v, ∃ d : ℤ, c v = 2 * d + 1 := by
    intro v; obtain ⟨d, hd⟩ := hodd v; exact ⟨d, by simp only [c]; rw [hd]; push_cast; ring⟩
  -- inequality 1, with its congruence
  have i1 : ∃ m : ℤ, 0 ≤ m ∧ ∑ v, (c v - 31) * (c v - 33) = 8 * m := by
    have : ∀ v, ∃ m : ℤ, 0 ≤ m ∧ (c v - 31) * (c v - 33) = 8 * m := by
      intro v; obtain ⟨d, hd⟩ := hco v
      obtain ⟨e, he⟩ := Int.even_mul_succ_self (d - 16)
      refine ⟨e, ?_, by rw [hd]; linear_combination 4 * he⟩
      have : 0 ≤ (d - 16) * (d - 16 + 1) := by
        rcases le_or_gt 0 (d - 16) with h | h
        · positivity
        · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
      omega
    choose m hm0 hm using this
    exact ⟨∑ v, m v, Finset.sum_nonneg fun v _ => hm0 v, by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => hm v⟩
  have i1' : ∑ v, (c v - 31) * (c v - 33) = ∑ v, c v * c v - 128 * C + 1023 * 3250 := by
    have e : ∀ v, (c v - 31) * (c v - 33) = c v * c v - 64 * c v + 1023 * 1 := fun v => by ring
    rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hc1, hcard]; ring
  -- inequality 2, on either side
  have p1 : ∀ v, 0 ≤ (c v - 33) * (c v - 35) := by
    intro v; obtain ⟨d, hd⟩ := hco v
    rw [hd, show (2 * d + 1 - 33) * (2 * d + 1 - 35) = 4 * ((d - 16) * (d - 17)) by ring]
    rcases le_or_gt 17 d with h | h
    · have := mul_nonneg (show 0 ≤ d - 16 by omega) (show 0 ≤ d - 17 by omega); omega
    · have := mul_nonneg_of_nonpos_of_nonpos (show d - 16 ≤ 0 by omega) (show d - 17 ≤ 0 by omega)
      omega
  have p0 : ∀ v, 0 ≤ (c v - 31) * (c v - 33) := by
    intro v; obtain ⟨d, hd⟩ := hco v
    rw [hd, show (2 * d + 1 - 31) * (2 * d + 1 - 33) = 4 * ((d - 15) * (d - 16)) by ring]
    rcases le_or_gt 16 d with h | h
    · have := mul_nonneg (show 0 ≤ d - 15 by omega) (show 0 ≤ d - 16 by omega); omega
    · have := mul_nonneg_of_nonpos_of_nonpos (show d - 15 ≤ 0 by omega) (show d - 16 ≤ 0 by omega)
      omega
  have sumon : ∀ (S : Finset V) (α β : ℤ), ∑ v ∈ S, (c v - α) * (c v - β) =
      ∑ v ∈ S, c v * c v - (α + β) * ∑ v ∈ S, c v + α * β * S.card := by
    intro S α β
    have e : ∀ v, (c v - α) * (c v - β) = c v * c v - (α + β) * c v + α * β := fun v => by ring
    rw [Finset.sum_congr rfl (fun v _ => e v), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have i2 : 0 ≤ ∑ v, c v * c v - 64 * C - 68 * C + 1023 * a + 1155 * (3250 - a) := by
    have h1 := Finset.sum_nonneg fun v (_ : v ∈ A) => p0 v
    have h2 := Finset.sum_nonneg fun v (_ : v ∈ Aᶜ) => p1 v
    rw [sumon, ← hC, ← ha] at h1
    rw [sumon, hCB, hb] at h2
    rw [split (fun v => c v * c v)]; linarith
  have i3 : 0 ≤ ∑ v, c v * c v - 64 * C - 68 * C + 1155 * a + 1023 * (3250 - a) := by
    have h1 := Finset.sum_nonneg fun v (_ : v ∈ A) => p1 v
    have h2 := Finset.sum_nonneg fun v (_ : v ∈ Aᶜ) => p0 v
    rw [sumon, ← hC, ← ha] at h1
    rw [sumon, hCB, hb] at h2
    rw [split (fun v => c v * c v)]; linarith
  -- the eigenvalue bound, as a sum of squares
  have i4 : 200 * C ≤ 10562500 - (2 * a - 3250) ^ 2 := by
    have h1 : 0 ≤ ∑ v, (50 * (T v + 8 * x v) - (2 * a - 3250)) ^ 2 :=
      Finset.sum_nonneg fun v _ => sq_nonneg _
    have hTs : ∑ v, T v = 57 * (2 * a - 3250) := by
      have := sum_nbr_comm (G := G) (fun _ => (1 : ℤ)) x
      simp only [one_mul, Finset.sum_const, hG.nbr_card, nsmul_eq_mul, mul_one] at this
      change ∑ v, T v = _ at this
      rw [this, ← Finset.sum_mul, hσ]; push_cast; ring
    have e : ∀ v, (50 * (T v + 8 * x v) - (2 * a - 3250)) ^ 2 =
        2500 * (T v * T v) + 40000 * (57 * 1 - 2 * c v) + 160000 * 1 - 100 * (2 * a - 3250) * T v
        - 800 * (2 * a - 3250) * x v + (2 * a - 3250) ^ 2 * 1 := by
      intro v
      have := hT v
      have h2 := hx2 v
      have h3 : x v * T v = 57 - 2 * c v := by rw [this]; linear_combination (57 - 2 * c v) * h2
      linear_combination 40000 * h3 + 160000 * h2
    rw [Finset.sum_congr rfl (fun v _ => e v)] at h1
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    rw [hsq, hTs, hσ, hc1, hcard] at h1
    nlinarith
  have hCo : ∃ e : ℤ, C = 2 * e + 1 := by
    choose d hd using hco
    obtain ⟨r, hr⟩ := hA
    refine ⟨∑ v ∈ A, d v + r, ?_⟩
    rw [hC, Finset.sum_congr rfl (fun v _ => hd v), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, hr]; push_cast; ring
  have hao : ∃ t : ℤ, a = 1625 + 2 * t := by
    obtain ⟨r, hr⟩ := hA
    exact ⟨r - 812, by rw [ha, hr]; push_cast; ring⟩
  have goal : C ≤ 52681 := by
    obtain ⟨m, hm0, hm⟩ := i1
    obtain ⟨e, he⟩ := hCo
    obtain ⟨t, ht⟩ := hao
    rw [i1'] at hm
    by_contra hlt
    have hC2 : 52683 ≤ C := by omega
    have q1 : 32 * m = 2736500 + 16 * t ^ 2 - 52 * C := by
      rw [ht] at hcc; linarith [show (2 * (1625 + 2 * t) - 3250) ^ 2 = 16 * t ^ 2 by ring]
    have q2 : 68 * C ≤ 3594500 + 16 * t ^ 2 - 1056 * t := by
      rw [ht] at hcc i2; linarith [show (2 * (1625 + 2 * t) - 3250) ^ 2 = 16 * t ^ 2 by ring]
    have q3 : 68 * C ≤ 3594500 + 16 * t ^ 2 + 1056 * t := by
      rw [ht] at hcc i3; linarith [show (2 * (1625 + 2 * t) - 3250) ^ 2 = 16 * t ^ 2 by ring]
    have q4 : 200 * C ≤ 10562500 - 16 * t ^ 2 := by
      rw [ht] at i4; linarith [show (2 * (1625 + 2 * t) - 3250) ^ 2 = 16 * t ^ 2 by ring]
    have b1 : t ≤ 41 := by nlinarith
    have b2 : -41 ≤ t := by nlinarith
    interval_cases t <;> omega
  have : ((∑ v ∈ A, (Finset.univ.filter fun w => G.Adj v w ∧ ¬ (w ∈ A ↔ v ∈ A)).card : ℕ) : ℤ) = C := by
    rw [hC]; push_cast; rfl
  omega

end Moore

/-- **Theorem 1.4 (1) and Proposition 8.2.** A Moore graph of degree 57 has at most 52,681 saturated edges. -/
theorem saturated_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth) :
    {e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ InvolutiveAt G u v}.ncard ≤ 52681 := by
  have hG := Moore.of_girth hreg hcard hgirth
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨A, h1, h2, h3⟩ := theorem_8_1 G 57 hreg hcard hgirth (by norm_num)
  refine le_trans ?_ (hG.cut_le rfl hne A h1 h2)
  rw [← Finset.card_sigma]
  let D := A.sigma fun v => Finset.univ.filter fun w => G.Adj v w ∧ ¬ (w ∈ A ↔ v ∈ A)
  change _ ≤ D.card
  refine le_trans (Set.ncard_le_ncard (t := ↑(D.image fun p => s(p.1, p.2))) ?_
    (Finset.finite_toSet _)) (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le)
  rintro _ ⟨u, v, rfl, huv, hI⟩
  have h := h3 u v huv hI
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, D, Finset.mem_sigma,
    Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hu : u ∈ A
  · exact ⟨⟨u, v⟩, ⟨hu, huv, by tauto⟩, rfl⟩
  · exact ⟨⟨v, u⟩, ⟨by tauto, huv.symm, by tauto⟩, Sym2.eq_swap⟩

end PetersenParity
