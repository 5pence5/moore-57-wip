import HamExp.Connect

/-! Good pairs: nearly regular bipartite pairs with an eigenvalue gap. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- adjacency as a number -/
def ad (x y : V) : ℝ := if G.Adj x y then 1 else 0

lemma ad_symm (x y : V) : ad G x y = ad G y x := by simp [ad, G.adj_comm]

lemma sum_ad (x : V) (S : Finset V) : ∑ y ∈ S, ad G x y = dg G x S := by
  simp [ad, dg]

/-- `(P, Q)` is a pair of sets of size `n` with density near `β`, gap `δ` and degree error `η` -/
structure Good (β δ η : ℝ) (n : ℕ) (P Q : Finset V) : Prop where
  cP : P.card = n
  cQ : Q.card = n
  disj : Disjoint P Q
  iP : ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y
  iQ : ∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y
  bil : ∀ f g : V → ℝ, |∑ x ∈ P, ∑ y ∈ Q, f x * (ad G x y - β) * g y|
      ≤ (1 - δ) * (β * n) * (√(∑ x ∈ P, f x ^ 2) * √(∑ y ∈ Q, g y ^ 2))
  dP : ∀ x ∈ P, |(dg G x Q : ℝ) - β * n| ≤ η * (β * n)
  dQ : ∀ y ∈ Q, |(dg G y P : ℝ) - β * n| ≤ η * (β * n)

variable {G} {β δ η : ℝ} {n : ℕ} {P Q : Finset V}

lemma Good.symm (h : Good G β δ η n P Q) : Good G β δ η n Q P where
  cP := h.cQ
  cQ := h.cP
  disj := h.disj.symm
  iP := h.iQ
  iQ := h.iP
  bil f g := by
    have := h.bil g f
    rw [sum_comm] at this
    rw [mul_comm √(∑ x ∈ Q, f x ^ 2)]
    convert this using 2
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ad_symm]; ring
  dP := h.dQ
  dQ := h.dP

/-- a sum of square roots over an index set -/
lemma sum_sqrt_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, √(a i) ≤ √s.card * √(∑ i ∈ s, a i) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  refine (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => √(a i))).trans ?_
  rw [sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)]

/-- **Unions of good parts are good.** -/
theorem good_union {ι κ : Type} (s : Finset ι) (t : Finset κ) (P : ι → Finset V)
    (Q : κ → Finset V) {N : ℕ} (hs : s.card = N) (ht : t.card = N)
    (hP : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j))
    (hQ : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (Q i) (Q j))
    (hdis : Disjoint (s.biUnion P) (t.biUnion Q))
    (iP : ∀ x ∈ s.biUnion P, ∀ y ∈ s.biUnion P, ¬ G.Adj x y)
    (iQ : ∀ x ∈ t.biUnion Q, ∀ y ∈ t.biUnion Q, ¬ G.Adj x y)
    (hβ : 0 ≤ β) (hδ : δ ≤ 1)
    (h : ∀ i ∈ s, ∀ j ∈ t, Good G β δ η n (P i) (Q j)) (hN : 0 < N) :
    Good G β δ η (N * n) (s.biUnion P) (t.biUnion Q) := by
  obtain ⟨i0, hi0⟩ := card_pos.1 (hs ▸ hN)
  obtain ⟨j0, hj0⟩ := card_pos.1 (ht ▸ hN)
  have hdg : ∀ (x : V) {α : Type} (u : Finset α) (R : α → Finset V),
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (R i) (R j)) →
      (dg G x (u.biUnion R) : ℝ) = ∑ i ∈ u, (dg G x (R i) : ℝ) := by
    intro x α u R hR
    simp only [← sum_ad]; rw [sum_biUnion hR]
  have hdeg : ∀ (x : V) {α : Type} (u : Finset α) (R : α → Finset V), u.card = N →
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j → Disjoint (R i) (R j)) →
      (∀ i ∈ u, |(dg G x (R i) : ℝ) - β * n| ≤ η * (β * n)) →
      |(dg G x (u.biUnion R) : ℝ) - β * ((N * n : ℕ) : ℝ)| ≤ η * (β * ((N * n : ℕ) : ℝ)) := by
    intro x α u R hu hR hd
    have : (dg G x (u.biUnion R) : ℝ) - β * ((N * n : ℕ) : ℝ)
        = ∑ i ∈ u, ((dg G x (R i) : ℝ) - β * n) := by
      rw [hdg x u R hR, sum_sub_distrib, sum_const, hu]; push_cast; simp; ring
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hd).trans ?_)
    rw [sum_const, hu]; push_cast; simp; apply le_of_eq; ring
  refine ⟨?_, ?_, hdis, iP, iQ, ?_, ?_, ?_⟩
  · rw [card_biUnion hP, sum_congr rfl fun i hi => (h i hi j0 hj0).cP, sum_const, hs, smul_eq_mul]
  · rw [card_biUnion hQ, sum_congr rfl fun j hj => (h i0 hi0 j hj).cQ, sum_const, ht, smul_eq_mul]
  · intro f g
    have e : ∑ x ∈ s.biUnion P, ∑ y ∈ t.biUnion Q, f x * (ad G x y - β) * g y
        = ∑ i ∈ s, ∑ j ∈ t, ∑ x ∈ P i, ∑ y ∈ Q j, f x * (ad G x y - β) * g y := by
      rw [sum_biUnion hP]
      refine sum_congr rfl fun i _ => ?_
      refine Eq.trans ?_ sum_comm
      exact sum_congr rfl fun x _ => sum_biUnion (f := fun y => f x * (ad G x y - β) * g y) hQ
    have hc : 0 ≤ (1 - δ) * (β * n) := mul_nonneg (by linarith) (by positivity)
    rw [e, sum_biUnion hP, sum_biUnion hQ]
    calc _ ≤ ∑ i ∈ s, ∑ j ∈ t, (1 - δ) * (β * n) *
            (√(∑ x ∈ P i, f x ^ 2) * √(∑ y ∈ Q j, g y ^ 2)) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
          exact (h i hi j hj).bil f g
      _ = (1 - δ) * (β * n) * ((∑ i ∈ s, √(∑ x ∈ P i, f x ^ 2)) * ∑ j ∈ t, √(∑ y ∈ Q j, g y ^ 2)) := by
          rw [sum_mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_sum]
      _ ≤ (1 - δ) * (β * n) * ((√s.card * √(∑ i ∈ s, ∑ x ∈ P i, f x ^ 2)) *
            (√t.card * √(∑ j ∈ t, ∑ y ∈ Q j, g y ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ hc
          refine mul_le_mul (sum_sqrt_le _ _ fun i _ => by positivity)
            (sum_sqrt_le _ _ fun i _ => by positivity) (by positivity) (by positivity)
      _ = _ := by
          rw [hs, ht]
          have : √(N:ℝ) * √N = N := Real.mul_self_sqrt (by positivity)
          push_cast
          linear_combination ((1 - δ) * (β * n) * (√(∑ i ∈ s, ∑ x ∈ P i, f x ^ 2)
            * √(∑ j ∈ t, ∑ y ∈ Q j, g y ^ 2))) * this
  · intro x hx
    obtain ⟨i, hi, hx⟩ := mem_biUnion.1 hx
    exact hdeg x t Q ht hQ fun j hj => (h i hi j hj).dP x hx
  · intro y hy
    obtain ⟨j, hj, hy⟩ := mem_biUnion.1 hy
    exact hdeg y s P hs hP fun i hi => (h i hi j hj).dQ y hy

/-- number of edges between two subsets of a good pair -/
lemma Good.edges_le (h : Good G β δ η n P Q) (hβ : 0 ≤ β) (hδ : δ ≤ 1) (hη : 0 ≤ η) (hn : 0 < n)
    {S T : Finset V} (hS : S ⊆ P) (hT : T ⊆ Q) :
    (n:ℝ) * ∑ x ∈ S, (dg G x T : ℝ) ≤ β * n * (2 * ((S.card : ℝ) * T.card)
      + (1 - δ) * ((S.card : ℝ) * (n - T.card) + T.card * (n - S.card))) / 2
      + 3 * η * (β * n) * ((S.card : ℝ) * T.card) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set p : ℝ := (S.card : ℝ)
  set q : ℝ := (T.card : ℝ)
  have hp : p ≤ n := by have := card_le_card hS; rw [h.cP] at this; exact Nat.cast_le.2 this
  have hq : q ≤ n := by have := card_le_card hT; rw [h.cQ] at this; exact Nat.cast_le.2 this
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  -- centred indicators, scaled by `n`
  let f : V → ℝ := fun x => n * (if x ∈ S then 1 else 0) - p
  let g : V → ℝ := fun y => n * (if y ∈ T then 1 else 0) - q
  have ind : ∀ {A B : Finset V}, A ⊆ B → ∀ F : V → ℝ,
      ∑ x ∈ B, (if x ∈ A then (1:ℝ) else 0) * F x = ∑ x ∈ A, F x := by
    intro A B hAB F
    simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
    rw [filter_mem_eq_inter, inter_eq_right.2 hAB]
  have sqsum : ∀ {A B : Finset V}, A ⊆ B → B.card = n →
      ∑ x ∈ B, ((n:ℝ) * (if x ∈ A then 1 else 0) - (A.card : ℝ)) ^ 2 = (n:ℝ) * A.card * (n - A.card) := by
    intro A B hAB hB
    have : ∀ x, ((n:ℝ) * (if x ∈ A then 1 else 0) - (A.card : ℝ)) ^ 2
        = (if x ∈ A then (1:ℝ) else 0) * ((n:ℝ) ^ 2 - 2 * n * A.card) + (A.card : ℝ) ^ 2 := by
      intro x; split_ifs <;> ring
    simp only [this]; rw [sum_add_distrib, ind hAB, sum_const, sum_const, hB]
    simp only [nsmul_eq_mul]; ring
  have hb := h.bil f g
  have e1 : ∑ x ∈ P, f x ^ 2 = n * p * (n - p) := sqsum hS h.cP
  have e2 : ∑ y ∈ Q, g y ^ 2 = n * q * (n - q) := sqsum hT h.cQ
  have hrt : √(∑ x ∈ P, f x ^ 2) * √(∑ y ∈ Q, g y ^ 2) ≤ n * (p * (n - q) + q * (n - p)) / 2 := by
    rw [e1, e2, ← Real.sqrt_mul (by have : 0 ≤ (n:ℝ) - p := by linarith
                                    positivity)]
    have a1 : 0 ≤ p * ((n:ℝ) - q) := mul_nonneg hp0 (by linarith)
    have a2 : 0 ≤ q * ((n:ℝ) - p) := mul_nonneg hq0 (by linarith)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg (p * ((n:ℝ) - q) - q * (n - p)))]
  -- row and column sums of the centred matrix
  have rowsum : ∀ x ∈ P, |∑ y ∈ Q, (ad G x y - β)| ≤ η * (β * n) := by
    intro x hx
    rw [sum_sub_distrib, sum_ad, sum_const, h.cQ, nsmul_eq_mul, mul_comm (n:ℝ)]; exact h.dP x hx
  have colsum : ∀ y ∈ Q, |∑ x ∈ P, (ad G x y - β)| ≤ η * (β * n) := by
    intro y hy
    have := h.dQ y hy
    rw [sum_sub_distrib, sum_const, h.cP, nsmul_eq_mul, mul_comm (n:ℝ)]
    rwa [← sum_ad, sum_congr rfl fun x _ => ad_symm G y x] at this
  have R1 : |∑ x ∈ S, ∑ y ∈ Q, (ad G x y - β)| ≤ p * (η * (β * n)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => rowsum x (hS hx)).trans ?_)
    rw [sum_const, nsmul_eq_mul]
  have R2 : |∑ y ∈ T, ∑ x ∈ P, (ad G x y - β)| ≤ q * (η * (β * n)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => colsum x (hT hx)).trans ?_)
    rw [sum_const, nsmul_eq_mul]
  have R3 : |∑ x ∈ P, ∑ y ∈ Q, (ad G x y - β)| ≤ n * (η * (β * n)) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => rowsum x hx).trans ?_)
    rw [sum_const, h.cP, nsmul_eq_mul]
  have ex : ∑ x ∈ P, ∑ y ∈ Q, f x * (ad G x y - β) * g y
      = n ^ 2 * ∑ x ∈ S, ∑ y ∈ T, (ad G x y - β) - n * q * ∑ x ∈ S, ∑ y ∈ Q, (ad G x y - β)
        - p * n * ∑ y ∈ T, ∑ x ∈ P, (ad G x y - β) + p * q * ∑ x ∈ P, ∑ y ∈ Q, (ad G x y - β) := by
    have s1 : ∑ x ∈ S, ∑ y ∈ T, (ad G x y - β)
        = ∑ x ∈ P, ∑ y ∈ Q, (if x ∈ S then (1:ℝ) else 0) * ((if y ∈ T then 1 else 0) * (ad G x y - β)) := by
      rw [← ind hS]; exact sum_congr rfl fun x _ => by rw [← mul_sum, ind hT]
    have s2 : ∑ x ∈ S, ∑ y ∈ Q, (ad G x y - β)
        = ∑ x ∈ P, ∑ y ∈ Q, (if x ∈ S then (1:ℝ) else 0) * (ad G x y - β) := by
      rw [← ind hS]; exact sum_congr rfl fun x _ => by rw [← mul_sum]
    have s3 : ∑ y ∈ T, ∑ x ∈ P, (ad G x y - β)
        = ∑ x ∈ P, ∑ y ∈ Q, (if y ∈ T then (1:ℝ) else 0) * (ad G x y - β) := by
      rw [sum_comm]; exact sum_congr rfl fun x _ => by rw [ind hT]
    rw [s1, s2, s3]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [f, g]; ring
  have es : ∑ x ∈ S, ∑ y ∈ T, (ad G x y - β) = ∑ x ∈ S, (dg G x T : ℝ) - β * (p * q) := by
    simp only [sum_sub_distrib, sum_ad, sum_const, nsmul_eq_mul]; ring
  rw [ex, es] at hb
  set E := ∑ x ∈ S, (dg G x T : ℝ)
  set A := ∑ x ∈ S, ∑ y ∈ Q, (ad G x y - β)
  set B := ∑ y ∈ T, ∑ x ∈ P, (ad G x y - β)
  set C := ∑ x ∈ P, ∑ y ∈ Q, (ad G x y - β)
  have hc : 0 ≤ (1 - δ) * (β * n) := mul_nonneg (by linarith) (by positivity)
  have hb' := (abs_le.1 hb).2.trans (mul_le_mul_of_nonneg_left hrt hc)
  have t1 := mul_le_mul_of_nonneg_left (abs_le.1 R1).2 (mul_nonneg hn'.le hq0)
  have t2 := mul_le_mul_of_nonneg_left (abs_le.1 R2).2 (mul_nonneg hp0 hn'.le)
  have t3 := mul_le_mul_of_nonneg_left (abs_le.1 R3).1 (mul_nonneg hp0 hq0)
  have fin : (n:ℝ) * (n * E) ≤ n * (β * n * (2 * (p * q)
      + (1 - δ) * (p * (n - q) + q * (n - p))) / 2 + 3 * η * (β * n) * (p * q)) := by
    nlinarith
  exact le_of_mul_le_mul_left fin hn'

/-- **Expansion of a good pair.** -/
theorem Good.expand (h : Good G β δ η n P Q) (hβ : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hη : 0 ≤ η)
    (hn : 0 < n) (S : Finset V) (hS : S ⊆ P ∪ Q) (hSc : 4 * S.card ≤ 3 * (P ∪ Q).card) :
    (δ / 4 - 4 * η) * (β * n) * S.card ≤ ∑ x ∈ S, (dg G x ((P ∪ Q) \ S) : ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set S1 := S ∩ P
  set S2 := S ∩ Q
  have hd : Disjoint S1 S2 :=
    disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right h.disj)
  have hSe : S = S1 ∪ S2 := by rw [← inter_union_distrib_left, inter_eq_left.2 hS]
  have hc : S.card = S1.card + S2.card := by
    conv_lhs => rw [hSe]
    exact card_union_of_disjoint hd
  rw [card_union_of_disjoint h.disj, h.cP, h.cQ] at hSc
  have key : ∀ {P Q : Finset V}, Good G β δ η n P Q → S ⊆ P ∪ Q → ∀ x ∈ S ∩ P,
      (1 - η) * (β * n) - dg G x (S ∩ Q) ≤ dg G x ((P ∪ Q) \ S) := by
    intro P Q h hS x hx
    have h1 := (abs_le.1 (h.dP x (mem_inter.1 hx).2)).1
    have h2 : dg G x Q ≤ dg G x ((P ∪ Q) \ S) + dg G x (S ∩ Q) := by
      refine (dg_mono G ?_).trans (dg_union_le G x _ _)
      intro y hy; simp only [mem_union, mem_sdiff, mem_inter]; tauto
    have h2' : (dg G x Q : ℝ) ≤ dg G x ((P ∪ Q) \ S) + dg G x (S ∩ Q) := by exact_mod_cast h2
    linarith
  have k1 := sum_le_sum (key h hS)
  have k2 := sum_le_sum (key h.symm (by rwa [union_comm]))
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at k1
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, union_comm Q P] at k2
  have hE : ∑ x ∈ S2, (dg G x S1 : ℝ) = ∑ x ∈ S1, (dg G x S2 : ℝ) := by
    exact_mod_cast (sum_dg_comm G S1 S2).symm
  have he := h.edges_le hβ hδ hη hn (S := S1) (T := S2) inter_subset_right inter_subset_right
  rw [hSe, sum_union hd, ← hSe]
  have hcr : (S.card : ℝ) = S1.card + S2.card := by exact_mod_cast hc
  have hp : (S1.card : ℝ) ≤ n := by rw [← h.cP]; exact_mod_cast card_le_card inter_subset_right
  have hq : (S2.card : ℝ) ≤ n := by rw [← h.cQ]; exact_mod_cast card_le_card inter_subset_right
  have hsz : 2 * ((S1.card : ℝ) + S2.card) ≤ 3 * n := by
    have : 2 * (S1.card + S2.card) ≤ 3 * n := by omega
    exact_mod_cast this
  rw [hcr]
  set E := ∑ x ∈ S1, (dg G x S2 : ℝ)
  set p : ℝ := (S1.card : ℝ)
  set q : ℝ := (S2.card : ℝ)
  change _ - ∑ x ∈ S1, (dg G x S2 : ℝ) ≤ _ at k1
  change _ - ∑ x ∈ S2, (dg G x S1 : ℝ) ≤ _ at k2
  rw [hE] at k2
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  refine le_trans ?_ (add_le_add k1 k2)
  have e1 : p * q ≤ n * (p + q) / 2 := by nlinarith
  have e2 : n * (p + q) / 4 ≤ n * (p + q) - 2 * (p * q) := by nlinarith [sq_nonneg (p - q)]
  have hb : 0 ≤ β * n := by positivity
  have e3 := mul_le_mul_of_nonneg_left e1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hη) hb)
  have e4 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hb hδ0)
  have fin : (n:ℝ) * ((δ / 4 - 4 * η) * (β * n) * (p + q))
      ≤ n * (p * ((1 - η) * (β * n)) - E + (q * ((1 - η) * (β * n)) - E)) := by nlinarith
  exact le_of_mul_le_mul_left fin hn'

/-- **Separated sets in a good pair.** If no edge joins `S ⊆ P` to `T ⊆ Q` then the vertices
outside number at least a share of the smaller one. -/
theorem Good.sep (h : Good G β δ η n P Q) (hβ : 0 < β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hη : 0 ≤ η)
    (hn : 0 < n) {α : ℝ} (hα : α = δ / 4 - 4 * η) (hα' : 2 * η ≤ α) {S T : Finset V} (hS : S ⊆ P)
    (hT : T ⊆ Q) (hST : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) (hle : S.card ≤ T.card) :
    α * S.card ≤ (n:ℝ) - S.card - T.card := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hD : 0 < β * n := by positivity
  set Z := S ∪ (Q \ T)
  have hZ : Z ⊆ P ∪ Q := union_subset_union hS sdiff_subset
  have hdS : Disjoint S (Q \ T) := disjoint_of_subset_left hS (disjoint_of_subset_right sdiff_subset h.disj)
  have hQT : (Q \ T).card + T.card = n := by rw [card_sdiff_add_card_eq_card hT, h.cQ]
  have hZc : Z.card = S.card + (Q \ T).card := card_union_of_disjoint hdS
  have hTn : T.card ≤ n := by omega
  have hex := h.expand hβ.le hδ0 hδ hη hn Z hZ (by
    rw [card_union_of_disjoint h.disj, h.cP, h.cQ]; omega)
  rw [sum_union hdS, ← hα] at hex
  have a1 : ∑ x ∈ S, (dg G x ((P ∪ Q) \ Z) : ℝ) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have : dg G x ((P ∪ Q) \ Z) = 0 := by
      rw [dg, card_eq_zero, filter_eq_empty_iff]
      intro y hy hxy
      simp only [Z, mem_sdiff, mem_union] at hy
      rcases hy.1 with hyP | hyQ
      · exact h.iP x (hS hx) y hyP hxy
      · exact hST x hx y (by tauto) hxy
    exact_mod_cast this
  have a2 : ∑ y ∈ Q \ T, (dg G y ((P ∪ Q) \ Z) : ℝ)
      ≤ ∑ y ∈ Q \ T, (dg G y P : ℝ) - ∑ y ∈ Q \ T, (dg G y S : ℝ) := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun y hy => ?_
    have hyQ := (mem_sdiff.1 hy).1
    have : dg G y ((P ∪ Q) \ Z) + dg G y S ≤ dg G y P := by
      rw [dg, dg, ← card_union_of_disjoint]
      · refine card_le_card fun z hz => ?_
        simp only [mem_union, mem_filter, mem_sdiff, Z] at hz ⊢
        rcases hz with ⟨⟨hz1 | hz1, hz2⟩, hz3⟩ | ⟨hz1, hz3⟩
        · exact ⟨hz1, hz3⟩
        · exact absurd hz3 (h.iQ y hyQ z hz1)
        · exact ⟨hS hz1, hz3⟩
      · rw [Finset.disjoint_left]; intro z hz hz'
        simp only [mem_filter, mem_sdiff, mem_union, Z] at hz hz'; tauto
    have : (dg G y ((P ∪ Q) \ Z) : ℝ) + dg G y S ≤ dg G y P := by exact_mod_cast this
    linarith
  have a3 : ∑ y ∈ Q \ T, (dg G y P : ℝ) ≤ (Q \ T).card * ((1 + η) * (β * n)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun y hy => ?_
    have := (abs_le.1 (h.dQ y (mem_sdiff.1 hy).1)).2; linarith
  have a4 : S.card * ((1 - η) * (β * n)) ≤ ∑ y ∈ Q \ T, (dg G y S : ℝ) := by
    have : ∑ y ∈ Q \ T, (dg G y S : ℝ) = ∑ x ∈ S, (dg G x (Q \ T) : ℝ) := by
      exact_mod_cast (sum_dg_comm G S (Q \ T)).symm
    rw [this, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have h1 := (abs_le.1 (h.dP x (hS hx))).1
    have h2 : dg G x Q ≤ dg G x (Q \ T) := by
      refine card_le_card fun y hy => ?_
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨hy1, fun hyT => hST x hx y hyT hy2⟩, hy2⟩
    have h2' : (dg G x Q : ℝ) ≤ dg G x (Q \ T) := by exact_mod_cast h2
    linarith
  have hZr : (Z.card : ℝ) = S.card + (Q \ T).card := by exact_mod_cast hZc
  have hQr : ((Q \ T).card : ℝ) + T.card = n := by exact_mod_cast hQT
  have hle' : (S.card : ℝ) ≤ T.card := by exact_mod_cast hle
  rw [hZr, a1, zero_add] at hex
  have hh : ((Q \ T).card : ℝ) = S.card + (n - S.card - T.card) := by linarith
  rw [hh] at hex a3
  set s : ℝ := (S.card : ℝ)
  set w : ℝ := (n:ℝ) - s - (T.card : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have main : β * n * (α * (2 * s + w)) ≤ β * n * (2 * η * s + (1 + η) * w) := by nlinarith
  have main' := le_of_mul_le_mul_left main hD
  have hα1 : α ≤ 1 / 4 := by linarith
  have hα0 : 0 ≤ α := by linarith
  -- `w (1 + η - α) ≥ 2 (α - η) s ≥ α s`
  have h1 : α * s ≤ (1 + η - α) * w := by nlinarith
  have hw : 0 ≤ w := by
    by_contra hw; push Not at hw
    have : (1 + η - α) * w < 0 := mul_neg_of_pos_of_neg (by linarith) hw
    have : 0 ≤ α * s := by positivity
    linarith
  have : (η - α) * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hw
  linarith

/-- **Perfect matching with extras.** -/
theorem Good.matching (h : Good G β δ η n P Q) (hβ : 0 < β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hη : 0 ≤ η)
    (hn : 0 < n) {α : ℝ} (hα : α = δ / 4 - 4 * η) (hα' : 2 * η ≤ α) (hα0 : 0 < α)
    {X Y : Finset V} (hX : Disjoint P X) (hY : Disjoint Q Y) (hXY : X.card = Y.card)
    (dX : ∀ x ∈ X, β * n / 2 ≤ dg G x Q) (dY : ∀ y ∈ Y, β * n / 2 ≤ dg G y P)
    (eX : ∀ v ∈ Q, (dg G v X : ℝ) ≤ α / 20 * (β * n)) (eY : ∀ v ∈ P, (dg G v Y : ℝ) ≤ α / 20 * (β * n)) :
    ∃ f : V → V, Set.InjOn f (P ∪ X : Finset V) ∧ ∀ x ∈ P ∪ X, f x ∈ Q ∪ Y ∧ G.Adj x (f x) := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hD : 0 < β * n := by positivity
  have hα1 : α ≤ 1 / 4 := by linarith
  let t : (P ∪ X : Finset V) → Finset V := fun x => (Q ∪ Y).filter (G.Adj x.1)
  have hall : ∀ s : Finset (P ∪ X : Finset V), s.card ≤ (s.biUnion t).card := by
    intro s
    by_contra hcon
    push Not at hcon
    set S' : Finset V := s.map (Function.Embedding.subtype _) with hS'
    have hS'c : S'.card = s.card := card_map _
    have hS'sub : S' ⊆ P ∪ X := by
      intro x hx; obtain ⟨y, _, rfl⟩ := mem_map.1 hx; exact y.2
    have hno : ∀ x ∈ S', ∀ y ∈ Q ∪ Y, y ∉ s.biUnion t → ¬ G.Adj x y := by
      intro x hx y hy hyt hxy
      obtain ⟨z, hz, rfl⟩ := mem_map.1 hx
      exact hyt (mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨hy, hxy⟩⟩)
    set N := s.biUnion t
    have hNsub : N ⊆ Q ∪ Y := biUnion_subset.2 fun x _ => filter_subset _ _
    set S := S' ∩ P
    set T := Q \ N
    set X1 := S' ∩ X
    set Y1 := Y \ N
    have c1 : S'.card = S.card + X1.card := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right hX)), ← inter_union_distrib_left,
        inter_eq_left.2 hS'sub]
    have c2 : T.card + Y1.card + N.card = n + Y.card := by
      have e1 : T ∪ Y1 = (Q ∪ Y) \ N := by rw [union_sdiff_distrib]
      have e2 : (T ∪ Y1).card = T.card + Y1.card := card_union_of_disjoint
        (disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset hY))
      have e3 := card_sdiff_add_card_eq_card hNsub
      rw [card_union_of_disjoint hY, h.cQ] at e3
      rw [← e2, e1]; exact e3
    have c3 : X1.card ≤ Y.card := hXY ▸ card_le_card inter_subset_right
    have c4 : Y1.card ≤ Y.card := card_le_card sdiff_subset
    have hST : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y := fun x hx y hy =>
      hno x (mem_inter.1 hx).1 y (mem_union_left _ (mem_sdiff.1 hy).1) (mem_sdiff.1 hy).2
    have hTn : T.card ≤ n := by rw [← h.cQ]; exact card_le_card sdiff_subset
    have hSn : S.card ≤ n := by rw [← h.cP]; exact card_le_card inter_subset_right
    -- counting edges at the extra vertices
    have cnt : ∀ {Q X : Finset V} (X1 T : Finset V), X1 ⊆ X → T ⊆ Q → Q.card = n →
        (∀ x ∈ X, β * n / 2 ≤ dg G x Q) → (∀ v ∈ Q, (dg G v X : ℝ) ≤ α / 20 * (β * n)) →
        (∀ x ∈ X1, ∀ y ∈ T, ¬ G.Adj x y) → (X1.card : ℝ) ≤ α / 10 * (n - T.card) := by
      intro Q X X1 T hX1 hT hQ d1 d2 d3
      have b1 : X1.card * (β * n / 2) ≤ ∑ x ∈ X1, (dg G x (Q \ T) : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun x hx => (d1 x (hX1 hx)).trans ?_
        have : dg G x Q ≤ dg G x (Q \ T) := by
          refine card_le_card fun y hy => ?_
          obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
          exact mem_filter.2 ⟨mem_sdiff.2 ⟨hy1, fun hyT => d3 x hx y hyT hy2⟩, hy2⟩
        exact_mod_cast this
      have b2 : ∑ x ∈ X1, (dg G x (Q \ T) : ℝ) = ∑ y ∈ Q \ T, (dg G y X1 : ℝ) := by
        exact_mod_cast sum_dg_comm G X1 (Q \ T)
      have b3 : ∑ y ∈ Q \ T, (dg G y X1 : ℝ) ≤ (Q \ T).card * (α / 20 * (β * n)) := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine sum_le_sum fun y hy => le_trans ?_ (d2 y (mem_sdiff.1 hy).1)
        exact_mod_cast dg_mono G hX1
      have b4 : ((Q \ T).card : ℝ) + T.card = n := by
        rw [← hQ]; exact_mod_cast card_sdiff_add_card_eq_card hT
      have b5 : ((Q \ T).card : ℝ) = n - T.card := by linarith
      rw [b5] at b3
      have : β * n * X1.card ≤ β * n * (α / 10 * (n - T.card)) := by nlinarith
      exact le_of_mul_le_mul_left this hD
    have k1 := cnt X1 T inter_subset_right sdiff_subset h.cQ dX eX (fun x hx y hy =>
      hno x (mem_inter.1 hx).1 y (mem_union_left _ (mem_sdiff.1 hy).1) (mem_sdiff.1 hy).2)
    have k2 := cnt Y1 S sdiff_subset inter_subset_right h.cP dY eY (fun y hy x hx hyx =>
      hno x (mem_inter.1 hx).1 y (mem_union_right _ (mem_sdiff.1 hy).1) (mem_sdiff.1 hy).2 hyx.symm)
    have w1 : n + 1 ≤ S.card + T.card + X1.card := by omega
    have w2 : n + 1 ≤ S.card + T.card + Y1.card := by omega
    have w1' : (n:ℝ) + 1 ≤ S.card + T.card + X1.card := by exact_mod_cast w1
    have w2' : (n:ℝ) + 1 ≤ S.card + T.card + Y1.card := by exact_mod_cast w2
    rcases le_total S.card T.card with hle | hle
    · have := h.sep hβ hδ0 hδ hη hn hα hα' inter_subset_right sdiff_subset hST hle
      have hs0 : (0:ℝ) ≤ S.card := by positivity
      have : 0 ≤ α * S.card := by positivity
      nlinarith
    · have := h.symm.sep hβ hδ0 hδ hη hn hα hα' sdiff_subset inter_subset_right
        (fun y hy x hx hyx => hST x hx y hy hyx.symm) hle
      have hs0 : (0:ℝ) ≤ T.card := by positivity
      have : 0 ≤ α * T.card := by positivity
      nlinarith
  obtain ⟨f, hf1, hf2⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨fun x => if hx : x ∈ P ∪ X then f ⟨x, hx⟩ else x, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' : x ∈ P ∪ X := hx
    have hy' : y ∈ P ∪ X := hy
    simp only [hx', hy', dite_eq_left] at hxy
    exact congrArg Subtype.val (hf1 hxy)
  · intro x hx
    simp only [hx, dite_eq_left]
    exact mem_filter.1 (hf2 ⟨x, hx⟩)

end HamExp
