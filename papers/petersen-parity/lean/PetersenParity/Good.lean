import PetersenParity.Cut
/-! # At most 377 good vertices at degree 57 (Theorem 9.2, first statement)

A vertex is good if every claw centred there has an involutive return map. The proof follows
Section 9 of the paper for 378 vertices, with a slightly different first bound on the holes. -/
set_option linter.unusedSectionVars false
namespace PetersenParity
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- The sum of `f` over the neighbours of `v`. -/
def nsum (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℤ) (v : V) : ℤ := ∑ w with G.Adj v w, f w

/-- The indicator function of a set. -/
def ind (A : Finset V) (v : V) : ℤ := if v ∈ A then 1 else 0

theorem nsum_ind (A : Finset V) (v : V) :
    nsum G (ind A) v = ((Finset.univ.filter fun w => G.Adj v w ∧ w ∈ A).card : ℤ) := by
  simp only [nsum, ind]
  rw [← Finset.sum_filter, Finset.filter_filter]; simp

theorem sum_ind (A : Finset V) : ∑ v, ind A v = A.card := by simp [ind]

theorem nsum_nonneg (A : Finset V) (v : V) : 0 ≤ nsum G (ind A) v := by
  rw [nsum_ind]; positivity

theorem nsum_zero {A : Finset V} {v : V} : nsum G (ind A) v = 0 ↔ ∀ w, G.Adj v w → w ∉ A := by
  rw [nsum_ind]; simp [Finset.filter_eq_empty_iff]

namespace Moore
variable (hG : Moore G k)
include hG

theorem nsum_nsum (f : V → ℤ) (v : V) :
    nsum G (nsum G f) v = (k - 1) * f v + ∑ y, f y - nsum G f v := hG.sum_sum f v

theorem sum_nsum (f : V → ℤ) : ∑ v, nsum G f v = k * ∑ v, f v := by
  have := sum_nbr_comm (G := G) (fun _ => 1) f
  simp only [one_mul, Finset.sum_const, hG.nbr_card, nsmul_eq_mul, mul_one] at this
  rw [Finset.mul_sum]
  exact this.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- `⟨Af, Ag⟩ = (k-1)⟨f,g⟩ + (∑f)(∑g) - ⟨f, Ag⟩`. -/
theorem sum_mul (f g : V → ℤ) : ∑ v, nsum G f v * nsum G g v =
    (k - 1) * ∑ v, f v * g v + (∑ v, f v) * ∑ v, g v - ∑ v, f v * nsum G g v := by
  have h := sum_nbr_comm (G := G) (nsum G g) f
  have e : ∑ v, nsum G f v * nsum G g v = ∑ w, f w * nsum G (nsum G g) w := by
    rw [← show _ = ∑ w, f w * nsum G (nsum G g) w from h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e]
  simp only [hG.nsum_nsum, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, Finset.mul_sum (f := fun v => f v * g v)]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- No 378 vertices of one class have all their neighbours in the other class. -/
theorem no_378 (hk : k = 57) (hne : Nonempty V) (A D : Finset V) (hA : Odd A.card)
    (hodd : ∀ v, Odd (Finset.univ.filter fun w => G.Adj v w ∧ ¬ (w ∈ A ↔ v ∈ A)).card)
    (hDA : D ⊆ A) (hD : D.card = 378) (hnb : ∀ v ∈ D, ∀ w, G.Adj v w → w ∉ A) : False := by
  subst hk
  have hn : Fintype.card V = 3250 := by rw [hG.card_V hne]; norm_num
  let H : Finset V := Finset.univ.filter fun x => x ∉ D ∧ nsum G (ind D) x = 0
  have hH : ∀ x, x ∈ H ↔ x ∉ D ∧ nsum G (ind D) x = 0 := fun x => by simp [H]
  let d := nsum G (ind D)
  let j := nsum G (ind H)
  have hdD : ∀ x ∈ D, d x = 0 := fun x hx => nsum_zero.2 fun w hw hwD => hnb x hx w hw (hDA hwD)
  have hjD : ∀ x ∈ D, j x = 0 := fun x hx => nsum_zero.2 fun w hw hwH =>
    nsum_zero.1 ((hH w).1 hwH).2 x hw.symm hx
  have hJ : ∀ x ∈ A, x ∉ D → x ∈ H := fun x hx hxD => (hH x).2
    ⟨hxD, nsum_zero.2 fun w hw hwD => hnb w hwD x hw.symm hx⟩
  have hj0 : ∀ x, 0 ≤ j x := fun x => nsum_nonneg H x
  -- outside `D` and `H`, a vertex with no neighbour in `H` has an odd number of neighbours in `D`
  have hpar : ∀ x, x ∉ D → x ∉ H → j x = 0 → d x ≠ 8 := by
    intro x hxD hxH hj h8
    have hxA : x ∉ A := fun h => hxH (hJ x h hxD)
    have h1 := hodd x
    have h2 : (Finset.univ.filter fun w => G.Adj x w ∧ ¬ (w ∈ A ↔ x ∈ A)) =
        Finset.univ.filter fun w => G.Adj x w ∧ w ∈ D := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hxA, iff_false, not_not]
      refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, hDA h.2⟩⟩
      by_contra hw
      exact nsum_zero.1 hj w h.1 (hJ w h.2 hw)
    rw [h2] at h1
    have h3 : ((Finset.univ.filter fun w => G.Adj x w ∧ w ∈ D).card : ℤ) = 8 := by
      rw [← nsum_ind]; exact h8
    have h4 : (Finset.univ.filter fun w => G.Adj x w ∧ w ∈ D).card = 8 := by exact_mod_cast h3
    rw [h4] at h1; exact absurd h1 (by decide)
  obtain ⟨h, hh⟩ : ∃ h : ℤ, h = H.card := ⟨_, rfl⟩
  have iD : ∑ v, ind D v = 378 := by rw [sum_ind, hD]; rfl
  have iH : ∑ v, ind H v = h := by rw [sum_ind, hh]
  have i1 : ∑ _v : V, (1 : ℤ) = 3250 := by simp [hn]
  have sq : ∀ (B : Finset V), ∑ v, ind B v * ind B v = ∑ v, ind B v := fun B =>
    Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ B <;> simp [ind, hv]
  have DH : ∑ v, ind H v * ind D v = 0 := Finset.sum_eq_zero fun v _ => by
    by_cases hv : v ∈ H
    · simp [ind, ((hH v).1 hv).1]
    · simp [ind, hv]
  have Dd : ∑ v, ind D v * d v = 0 := Finset.sum_eq_zero fun v _ => by
    by_cases hv : v ∈ D
    · simp [hdD v hv]
    · simp [ind, hv]
  have Dj : ∑ v, ind D v * j v = 0 := Finset.sum_eq_zero fun v _ => by
    by_cases hv : v ∈ D
    · simp [hjD v hv]
    · simp [ind, hv]
  have Hd : ∑ v, ind H v * d v = 0 := Finset.sum_eq_zero fun v _ => by
    by_cases hv : v ∈ H
    · simp [d, ((hH v).1 hv).2]
    · simp [ind, hv]
  have dd : ∑ v, d v * d v = 164052 := by
    rw [hG.sum_mul, sq, iD, Dd]; norm_num
  have jd : ∑ v, j v * d v = 378 * h := by
    rw [hG.sum_mul, DH, iD, iH, Hd]; ring
  have jj : ∑ v, j v * j v = 56 * h + h * h - ∑ v, ind H v * j v := by
    rw [hG.sum_mul, sq, iH]; push_cast; ring
  have sd : ∑ v, d v = 21546 := by rw [hG.sum_nsum, iD]; norm_num
  have sj : ∑ v, j v = 57 * h := by rw [hG.sum_nsum, iH]; norm_num
  -- first inequality: few holes
  have I1 : ∑ v, (1 - ind D v + 63 * ind H v) ≤
      ∑ v, (d v * d v - 16 * d v + 64 - 64 * ind D v + 16 * (ind D v * d v) + j v) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have h0 := hj0 v
    by_cases hv : v ∈ D
    · have : v ∉ H := fun hh => ((hH v).1 hh).1 hv
      simp [ind, hv, this, hdD v hv, h0]
    · by_cases hv' : v ∈ H
      · have : d v = 0 := ((hH v).1 hv').2
        simp [ind, hv, hv', this, h0]
      · simp only [ind, hv, hv', ite_false]
        rcases h0.lt_or_eq with h1 | h1
        · nlinarith [sq_nonneg (d v - 8)]
        · have h2 := hpar v hv hv' h1.symm
          have : 1 ≤ (d v - 8) * (d v - 8) := by
            rcases lt_or_gt_of_ne h2 with h3 | h3 <;> nlinarith
          nlinarith
  have I2 : ∑ v, (1 - ind D v + 14 * ind H v) ≤
      ∑ v, (d v * d v - 16 * d v + 64 - 64 * ind D v + 16 * (ind D v * d v) + j v
        + j v * j v + 2 * (j v * d v) + 16 * (ind D v * j v) - 16 * j v + ind H v * j v) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have h0 := hj0 v
    by_cases hv : v ∈ D
    · have : v ∉ H := fun hh => ((hH v).1 hh).1 hv
      simp [ind, hv, this, hdD v hv, hjD v hv]
    · by_cases hv' : v ∈ H
      · have : d v = 0 := ((hH v).1 hv').2
        simp only [ind, hv, hv', this, ite_false, ite_true]
        nlinarith [sq_nonneg (j v - 7)]
      · simp only [ind, hv, hv', ite_false]
        rcases h0.lt_or_eq with h1 | h1
        · nlinarith [sq_nonneg (d v - 8 + j v)]
        · have h2 := hpar v hv hv' h1.symm
          have : 1 ≤ (d v - 8) * (d v - 8) := by
            rcases lt_or_gt_of_ne h2 with h3 | h3 <;> nlinarith
          rw [← h1]; nlinarith
  have i64 : ∑ _v : V, (64 : ℤ) = 208000 := by simp [hn]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, i1, i64, iD, iH, dd,
    jd, jj, sd, sj, Dd, Dj] at I1 I2
  have b1 : h ≤ 42 := by linarith
  have b2 : 0 ≤ h * h - 57 * h + 252 := by linarith
  have b3 : h ≤ 4 := by
    by_contra hc
    have : 5 ≤ h := by omega
    nlinarith
  -- the rest of the class has one or three vertices and is independent
  have hJle : (A \ D).card ≤ 4 := by
    have h1 : (A \ D).card ≤ H.card := Finset.card_le_card fun x hx => by
      rw [Finset.mem_sdiff] at hx; exact hJ x hx.1 hx.2
    have : (H.card : ℤ) ≤ 4 := hh ▸ b3
    omega
  have hAD : A.card = 378 + (A \ D).card := by
    have := Finset.card_sdiff_add_card_eq_card hDA; omega
  have hJodd : Odd (A \ D).card := by
    rw [hAD] at hA; rw [Nat.odd_iff] at hA ⊢; omega
  have heven : ∀ v ∈ A, Even (Finset.univ.filter fun w => G.Adj v w ∧ w ∈ A).card := by
    intro v hv
    have h1 := hodd v
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun w => G.Adj v w) (fun w => w ∈ A)
    rw [hG.nbr_card, Finset.filter_filter, Finset.filter_filter] at h2
    simp only [hv, iff_true] at h1
    rw [Nat.odd_iff] at h1; rw [Nat.even_iff]; omega
  have hnoD : ∀ v ∈ A, ∀ w ∈ A, G.Adj v w → v ∈ A \ D ∧ w ∈ A \ D := fun v hv w hw e =>
    ⟨Finset.mem_sdiff.2 ⟨hv, fun hD' => hnb v hD' w e hw⟩,
      Finset.mem_sdiff.2 ⟨hw, fun hD' => hnb w hD' v e.symm hv⟩⟩
  have hind : ∀ v ∈ A, ∀ w ∈ A, ¬ G.Adj v w := by
    intro v hv w hw e
    -- a second neighbour of `p` in the class, other than `q`
    have second : ∀ p ∈ A, ∀ q ∈ A, G.Adj p q → ∃ r ∈ A, r ≠ q ∧ G.Adj p r := by
      intro p hp q hq e
      have h1 := heven p hp
      have h2 : q ∈ Finset.univ.filter fun w => G.Adj p w ∧ w ∈ A := by simp [e, hq]
      have h3 : 1 < (Finset.univ.filter fun w => G.Adj p w ∧ w ∈ A).card := by
        have := Finset.card_pos.2 ⟨q, h2⟩
        rw [Nat.even_iff] at h1; omega
      obtain ⟨r, hr, hrq⟩ := Finset.exists_mem_ne h3 q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact ⟨r, hr.2, hrq, hr.1⟩
    obtain ⟨r, hr, hrw, evr⟩ := second v hv w hw e
    obtain ⟨t, ht, htv, ewt⟩ := second w hw v hv e.symm
    have htr : t ≠ r := fun h => hG.tri e (h ▸ ewt) evr.symm
    have hsub : ({v, w, r, t} : Finset V) ⊆ A \ D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (hnoD _ hv _ hw e).1
      · exact (hnoD _ hv _ hw e).2
      · exact (hnoD _ hv _ hr evr).2
      · exact (hnoD _ hw _ ht ewt).2
    have hc : ({v, w, r, t} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [htr.symm]
      · simp [hrw.symm, ewt.ne]
      · simp [e.ne, evr.ne, htv.symm]
    have := Finset.card_le_card hsub
    rw [Nat.odd_iff] at hJodd; omega
  -- squares modulo 8
  have hA0 : ∑ v, ind A v * nsum G (ind A) v = 0 := Finset.sum_eq_zero fun v _ => by
    by_cases hv : v ∈ A
    · rw [nsum_zero.2 fun w e hw => hind v hv w hw e, mul_zero]
    · simp [ind, hv]
  have hs := hG.sum_mul (ind A) (ind A)
  rw [hA0, sq, sum_ind] at hs
  have hm : ∑ v, nsum G (ind A) v * nsum G (ind A) v ≡ ∑ v, (1 - ind A v) [ZMOD 8] := by
    refine Int.ModEq.sum fun v _ => ?_
    by_cases hv : v ∈ A
    · rw [nsum_zero.2 fun w e hw => hind v hv w hw e]; simp [ind, hv]
    · have h1 := hodd v
      simp only [hv, iff_false, not_not] at h1
      rw [nsum_ind]
      obtain ⟨m, hm⟩ := h1
      rw [hm]
      have h2 : (m : ℤ) * (m + 1) % 2 = 0 := Int.even_iff.1 (Int.even_mul_succ_self _)
      simp only [ind, hv, ite_false, Int.ModEq]
      obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h2
      have : ((2 * m + 1 : ℕ) : ℤ) * ((2 * m + 1 : ℕ) : ℤ) = 1 + 8 * c := by
        push_cast; linear_combination 4 * hc
      rw [this]; omega
  rw [hs, Finset.sum_sub_distrib, i1, sum_ind, hAD] at hm
  have hJ13 : (A \ D).card = 1 ∨ (A \ D).card = 3 := by rw [Nat.odd_iff] at hJodd; omega
  rcases hJ13 with h1 | h1 <;> rw [h1] at hm <;> exact absurd hm (by decide)

end Moore

/-- **Theorem 9.2, first statement.** In a Moore graph of degree 57 there are at most 377 vertices
`v` such that every claw centred at `v` has an involutive return map. -/
theorem good_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth)
    (U : Finset V) (hU : ∀ v ∈ U, ∀ a, InvolutiveAt G v a) : U.card ≤ 377 := by
  have hG := Moore.of_girth hreg hcard hgirth
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨A, hA, hodd, hsat⟩ := theorem_8_1 G 57 hreg hcard hgirth (by norm_num)
  have key : ∀ B : Finset V, Odd B.card →
      (∀ v, Odd (Finset.univ.filter fun w => G.Adj v w ∧ ¬ (w ∈ B ↔ v ∈ B)).card) →
      (∀ v ∈ U, ∀ w, G.Adj v w → ¬ (v ∈ B ↔ w ∈ B)) → U ⊆ B → U.card ≤ 377 := by
    intro B hB ho hs hUB
    by_contra hc
    obtain ⟨D, hDU, hD⟩ := Finset.exists_subset_card_eq (show 378 ≤ U.card by omega)
    exact hG.no_378 rfl hne B D hB ho (hDU.trans hUB) hD fun v hv w e hw =>
      hs v (hDU hv) w e ⟨fun _ => hw, fun _ => hUB (hDU hv)⟩
  have hs : ∀ v ∈ U, ∀ w, G.Adj v w → ¬ (v ∈ A ↔ w ∈ A) := fun v hv w e => hsat v w e (hU v hv w)
  -- good vertices in different classes are adjacent
  have adj : ∀ p ∈ U, ∀ q ∈ U, p ∈ A → q ∉ A → G.Adj p q := by
    intro p hp q hq hpA hqA
    by_contra hn
    obtain ⟨w, h1, h2⟩ := hG.ex (fun h : p = q => hqA (h ▸ hpA)) hn
    have := hs p hp w h1.symm
    have := hs q hq w h2.symm
    tauto
  by_cases hP : ∃ p ∈ U, p ∈ A
  · by_cases hQ : ∃ q ∈ U, q ∉ A
    · -- both classes occur: at most 58 good vertices
      obtain ⟨p, hp, hpA⟩ := hP
      obtain ⟨q, hq, hqA⟩ := hQ
      have hsub : U ⊆ (Finset.univ.filter fun w => G.Adj p w) ∪ (Finset.univ.filter fun w => G.Adj q w) := by
        intro x hx
        by_cases hxA : x ∈ A
        · exact Finset.mem_union_right _ (by simpa using (adj x hx q hq hxA hqA).symm)
        · exact Finset.mem_union_left _ (by simpa using adj p hp x hx hpA hxA)
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hG.nbr_card, hG.nbr_card] at this; omega
    · push Not at hQ
      exact key A hA hodd hs hQ
  · push Not at hP
    refine key Aᶜ ?_ ?_ ?_ fun x hx => Finset.mem_compl.2 (hP x hx)
    · have := Finset.card_add_card_compl A
      rw [hcard] at this
      rw [Nat.odd_iff] at hA ⊢; omega
    · intro v
      have := hodd v
      simpa only [Finset.mem_compl, not_iff_not] using this
    · intro v hv w e
      simpa only [Finset.mem_compl, not_iff_not] using hs v hv w e
end PetersenParity
