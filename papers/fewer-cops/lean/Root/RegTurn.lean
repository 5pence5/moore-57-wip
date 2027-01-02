import Root.Places
import Root.Srg

/-!
# One turn on a regular graph

Two cops stand at each of the places `P i`. Let the robber be at `r`. Vertices `q` that share many
neighbours with `r` are called heavy, the others light. A place is good if at most half of its
neighbours are heavy. Both cops of a bad place go to random neighbours. The second cop of a good
place goes to a heavy neighbour with twice the natural probability. These are few cops. The first
cops of the good places go to light vertices and cover disjoint sets. All others are guards.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Root

open Cops Nib

lemma miss_le {V : Type*} [Fintype V] (W : V → ℝ) (h1 : ∑ q, W q = 1) (R : V → Prop) :
    ∑ q, W q * (if R q then 0 else 1) ≤ Real.exp (-∑ q, if R q then W q else 0) := by
  have h : ∑ q, W q * (if R q then (0 : ℝ) else 1) = 1 - ∑ q, if R q then W q else 0 := by
    have h0 : ∀ z : ℝ, 1 - z = (∑ q, W q) - z := fun z => by rw [h1]
    rw [h0, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases h : R q <;> simp [h]
  rw [h]; exact Real.one_sub_le_exp_neg _

lemma tau_le {a b y : ℝ} (h : y ≤ 2 * (a + b)) :
    max 0 (1 - b) * Real.exp (-(2 * a)) ≤ Real.exp (1 - y) / 2 := by
  have h1 : max 0 (1 - b) ≤ Real.exp (1 - 2 * b) / 2 := by
    refine max_le (by positivity) ?_
    linarith [Real.add_one_le_exp (1 - 2 * b)]
  calc _ ≤ Real.exp (1 - 2 * b) / 2 * Real.exp (-(2 * a)) := by gcongr
    _ = Real.exp (1 - 2 * b + -(2 * a)) / 2 := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr; linarith

/-- The natural probability to go from `p` to `q`. -/
noncomputable def mv {V : Type*} (G : SimpleGraph V) (k : ℕ) (p q : V) : ℝ :=
  if G.Adj p q then 1 / (k : ℝ) else 0

/-- `q` is light when the robber is at `r`. -/
def Light {V : Type*} [Fintype V] (G : SimpleGraph V) (L : ℕ) (r q : V) : Prop :=
  q ≠ r ∧ #(co G q r) ≤ L

theorem reg_turn {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (L : ℕ) : ∃ κ₀ > (0 : ℝ),
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (h e k : ℕ) (P : Fin h → V) (x₀ r : V)
      (y θ κ : ℝ), (∀ u v, ∃ w, Step G u w ∧ Step G w v) → (∀ v, #(nb G v) = k) → 0 < k →
      (∀ u, y ≤ 2 * ∑ i, if P i ≠ u then ∑ q, (if G.Adj q u then mv G k (P i) q else 0) else 0) →
      (∑ i, ∑ q, (if Light G L r q then 0 else mv G k (P i) q) ≤ θ) →
      (∀ i u, P i ≠ u → ∑ q, (if G.Adj q u then mv G k (P i) q else 0) ≤ κ) →
      (∀ u v, u ≠ v → ∑ i, ∑ q, (if G.Adj q u ∧ G.Adj q v then mv G k (P i) q else 0) ≤ κ) →
      0 ≤ κ → κ ≤ κ₀ →
      6 * ε * k + (1 + ε) * (k * (Real.exp (1 - y) / 2) + 2 * θ + k * κ) + 1 ≤ h + e →
      Win G (Sum.elim (Sum.elim P P) (fun _ : Fin e => x₀)) r := by
  obtain ⟨κ₀, hκ₀, hturn⟩ := turn_sharp hε hε1 L
  refine ⟨κ₀, hκ₀, ?_⟩
  intro V _ G h e k P x₀ r y θ κ hcom hdeg hk hT hη hp1 hp2 hκ0 hκ hfin
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : ∀ p q, 0 ≤ mv G k p q := by intro p q; unfold mv; split_ifs <;> positivity
  have hm1 : ∀ p, ∑ q, mv G k p q = 1 := by
    intro p; unfold mv
    have := hdeg p
    rw [nb] at this
    rw [← sum_filter, sum_const, nsmul_eq_mul, this]; field_simp
  have hmadj : ∀ p q, mv G k p q ≠ 0 → G.Adj p q := by
    intro p q hq; by_contra hc; exact hq (by simp [mv, hc])
  have hmpp : ∀ p, mv G k p p = 0 := fun p => by simp [mv]
  let li : V → Prop := Light G L r
  let η : Fin h → ℝ := fun i => ∑ q, if li q then 0 else mv G k (P i) q
  have hη0 : ∀ i, 0 ≤ η i := fun i => sum_nonneg fun q _ => by split_ifs <;> [rfl; exact hm0 _ _]
  let good : Fin h → Prop := fun i => η i ≤ 1 / 2
  let W : Fin h ⊕ Fin h → V → ℝ := Sum.elim
    (fun i q => if good i then (if q = P i then 1 else 0) else mv G k (P i) q)
    (fun i q => if good i then (if q = P i then 1 - 2 * η i else 0)
      + 2 * (if li q then 0 else mv G k (P i) q) else mv G k (P i) q)
  have hW0 : ∀ j q, 0 ≤ W j q := by
    rintro (i | i) q
    · simp only [W, Sum.elim_inl]; split_ifs <;> first | exact hm0 _ _ | norm_num
    · simp only [W, Sum.elim_inr]
      by_cases hg : good i
      · rw [ite_eq_left hg]
        have h1 : η i ≤ 1 / 2 := hg
        refine add_nonneg ?_ (mul_nonneg two_pos.le ?_)
        · split_ifs <;> linarith
        · split_ifs <;> [rfl; exact hm0 _ _]
      · rw [ite_eq_right hg]; exact hm0 _ _
  have hW1 : ∀ j, ∑ q, W j q = 1 := by
    rintro (i | i)
    · by_cases hg : good i
      · simp [W, hg]
      · simp only [W, Sum.elim_inl, hg, ite_false]; exact hm1 _
    · by_cases hg : good i
      · simp only [W, Sum.elim_inr, hg, ite_true]
        rw [sum_add_distrib, ← mul_sum, sum_ite_eq' univ (P i), ite_eq_left (mem_univ _)]
        show 1 - 2 * η i + 2 * η i = 1
        ring
      · simp only [W, Sum.elim_inr, hg, ite_false]; exact hm1 _
  let R : Fin h ⊕ Fin h → V → V → Prop := Sum.elim
    (fun i q u => ¬ good i ∧ G.Adj q u)
    (fun i q u => G.Adj q u ∧ (¬ good i ∨ (¬ li q ∧ q ≠ P i)))
  let c : Fin h ⊕ Fin h → V → ℝ := Sum.elim (fun _ _ => 0)
    (fun i q => if q = P i ∧ good i then 0 else 1)
  let A : Fin h → V → ℝ := fun i u => if P i ≠ u then
    ∑ q, (if (good i → ¬ li q) ∧ G.Adj q u then mv G k (P i) q else 0) else 0
  let b : V → ℝ := fun u => ∑ i, ∑ q,
    if P i ≠ u ∧ (good i ∧ li q) ∧ G.Adj q u then mv G k (P i) q else 0
  let τ : V → ℝ := fun u => max 0 (1 - b u)
  have hτ0 : ∀ u, 0 ≤ τ u := fun u => le_max_left _ _
  -- the two kinds of mass add up
  have hab : ∀ u, ∑ i, A i u + b u
      = ∑ i, if P i ≠ u then ∑ q, (if G.Adj q u then mv G k (P i) q else 0) else 0 := by
    intro u
    simp only [b]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hu : P i = u
    · simp [A, hu]
    · simp only [A, ne_eq, hu, not_false_eq_true, ite_true, true_and]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      by_cases h1 : good i <;> by_cases h2 : li q <;> by_cases h3 : G.Adj q u <;> simp [h1, h2, h3]
  -- the chance to miss `u`
  have hfac : ∀ i u, (∑ q, W (Sum.inl i) q * (if R (Sum.inl i) q u then 0 else 1))
      * (∑ q, W (Sum.inr i) q * (if R (Sum.inr i) q u then 0 else 1)) ≤ Real.exp (-(2 * A i u)) := by
    intro i u
    have h1 := miss_le (W (Sum.inl i)) (hW1 _) (fun q => R (Sum.inl i) q u)
    have h2 := miss_le (W (Sum.inr i)) (hW1 _) (fun q => R (Sum.inr i) q u)
    have h3 : 0 ≤ ∑ q, W (Sum.inr i) q * (if R (Sum.inr i) q u then (0 : ℝ) else 1) :=
      sum_nonneg fun q _ => mul_nonneg (hW0 _ _) (by split_ifs <;> norm_num)
    refine (mul_le_mul h1 h2 h3 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← neg_add, neg_le_neg_iff]
    have h4 : A i u ≤ ∑ q, (if (good i → ¬ li q) ∧ G.Adj q u then mv G k (P i) q else 0) := by
      by_cases h5 : P i = u
      · simp only [A, h5, ne_eq, not_true_eq_false, ite_false]
        exact sum_nonneg fun q _ => by split_ifs <;> [exact hm0 _ _; rfl]
      · simp only [A, ne_eq, h5, not_false_eq_true, ite_true]; rfl
    refine (mul_le_mul_of_nonneg_left h4 two_pos.le).trans ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    have h5 := hm0 (P i) q
    by_cases hg : good i
    · by_cases hq : q = P i
      · have h6 : mv G k (P i) q = 0 := by rw [hq]; exact hmpp _
        simp [R, hg, hq, hmpp]
      · by_cases h7 : li q <;> by_cases h8 : G.Adj q u <;> simp [R, W, hg, hq, h7, h8]
    · by_cases h8 : G.Adj q u
      · simp [R, W, hg, h8]; linarith
      · simp [R, W, hg, h8]
  have hcost : ∀ i, ∑ q, W (Sum.inr i) q * c (Sum.inr i) q ≤ 2 * η i := by
    intro i
    by_cases hg : good i
    · simp only [η]
      rw [mul_sum]
      refine sum_le_sum fun q _ => ?_
      by_cases hq : q = P i
      · simp [c, W, hg, hq, hmpp]
      · simp [c, W, hg, hq]
    · have h1 : 1 / 2 < η i := not_le.1 hg
      have h2 : ∑ q, W (Sum.inr i) q * c (Sum.inr i) q = 1 := by
        rw [← hW1 (Sum.inr i)]
        exact sum_congr rfl fun q _ => by simp [c, hg]
      linarith
  obtain ⟨D, hD1, hD2⟩ := pick_sum W hW0 hW1 (nb G r) τ R c
  set U := (nb G r).filter fun u => ∀ j, ¬ R j (D j) u with hU
  have hmean : ∑ u ∈ nb G r, τ u * ∏ j, ∑ q, W j q * (if R j q u then 0 else 1)
      + ∑ j, ∑ q, W j q * c j q ≤ k * (Real.exp (1 - y) / 2) + 2 * θ := by
    refine add_le_add ?_ ?_
    · calc _ ≤ ∑ u ∈ nb G r, Real.exp (1 - y) / 2 := by
            refine sum_le_sum fun u _ => ?_
            have h1 : ∏ j, ∑ q, W j q * (if R j q u then (0 : ℝ) else 1)
                ≤ Real.exp (-(2 * ∑ i, A i u)) := by
              rw [Fintype.prod_sum_type, ← prod_mul_distrib]
              calc _ ≤ ∏ i, Real.exp (-(2 * A i u)) := prod_le_prod₀ (fun i _ => mul_nonneg
                    (sum_nonneg fun q _ => mul_nonneg (hW0 _ _) (by split_ifs <;> norm_num))
                    (sum_nonneg fun q _ => mul_nonneg (hW0 _ _) (by split_ifs <;> norm_num)))
                    fun i _ => hfac i u
                _ = _ := by rw [← Real.exp_sum, sum_neg_distrib, mul_sum]
            refine (mul_le_mul_of_nonneg_left h1 (hτ0 u)).trans ?_
            refine tau_le ?_
            rw [hab]; exact hT u
        _ = _ := by rw [sum_const, nsmul_eq_mul, hdeg]
    · rw [Fintype.sum_sum_type]
      have h1 : ∑ i : Fin h, ∑ q, W (Sum.inl i) q * c (Sum.inl i) q = 0 := by simp [c]
      rw [h1, zero_add]
      refine (sum_le_sum fun i _ => hcost i).trans ?_
      rw [← mul_sum]; linarith [hη]
  -- the light moves
  obtain ⟨f, hf1, hf2⟩ := hturn V G h P (fun i q => mv G k (P i) q) U (fun i q => good i ∧ li q)
    τ κ hκ hτ0 hκ0 (fun i q => hm0 _ _) (fun i => hm1 _) (fun i q hq => hmadj _ _ hq)
    (fun i q hq => by
      refine (card_le_card fun u hu => ?_).trans hq.2.2
      rw [mem_filter, hU, mem_filter, mem_nb] at hu
      exact mem_co.2 ⟨hu.2, hu.1.1.symm⟩)
    (fun u _ => by
      have h1 : 1 - b u ≤ τ u := le_max_right _ _
      have h2 : 1 - τ u ≤ b u := by linarith
      exact h2.trans (le_of_eq (by simp only [b]; congr!)))
    (fun i u _ h1 => hp1 i u h1) (fun u _ v _ huv => hp2 u v huv)
  let mover : Fin h → Prop := fun i => ¬ (D (Sum.inr i) = P i ∧ good i)
  let fA : Fin h → V := fun i => if good i then f i else D (Sum.inl i)
  have hfA : ∀ i, Step G (P i) (fA i) := by
    intro i; simp only [fA]; split_ifs with hg
    · exact hf1 i
    · have h1 := hD1 (Sum.inl i)
      simp only [W, Sum.elim_inl, hg, ite_false] at h1
      exact Or.inr (hmadj _ _ h1)
  have hfB : ∀ i, Step G (P i) (D (Sum.inr i)) := by
    intro i
    have h1 := hD1 (Sum.inr i)
    by_cases hg : good i
    · by_cases h2 : D (Sum.inr i) = P i
      · exact Or.inl h2.symm
      · simp only [W, Sum.elim_inr, hg, ite_true, h2, ite_false, zero_add] at h1
        refine Or.inr (hmadj _ _ fun h3 => h1 ?_)
        rw [h3]; simp
    · simp only [W, Sum.elim_inr, hg, ite_false] at h1
      exact Or.inr (hmadj _ _ h1)
  set Y := insert r ((nb G r).filter fun u =>
    (∀ i, ¬ Step G (fA i) u) ∧ ∀ i, mover i → ¬ Step G (D (Sum.inr i)) u) with hYd
  have hYc : #Y ≤ #(U.filter fun u => ∀ i, ¬ ((good i ∧ li (f i)) ∧ G.Adj (f i) u)) + 1 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_card fun u hu => ?_))
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hu
    refine mem_filter.2 ⟨mem_filter.2 ⟨h1, ?_⟩, ?_⟩
    · rintro (i | i) hR
      · simp only [R, Sum.elim_inl] at hR
        refine h2 i (Or.inr ?_)
        simp only [fA, hR.1, ite_false]; exact hR.2
      · simp only [R, Sum.elim_inr] at hR
        refine h3 i ?_ (Or.inr hR.1)
        rintro ⟨h4, h5⟩
        rcases hR.2 with h6 | h6
        · exact h6 h5
        · exact h6.2 h4
    · rintro i ⟨⟨h4, _⟩, h5⟩
      refine h2 i (Or.inr ?_)
      simp only [fA, h4, ite_true]; exact h5
  have hmv : (#(univ.filter mover) : ℝ) = ∑ j, c j (D j) := by
    rw [Fintype.sum_sum_type, card_filter]
    push_cast
    have h1 : ∑ i : Fin h, c (Sum.inl i) (D (Sum.inl i)) = 0 := by simp [c]
    rw [h1, zero_add]
    refine sum_congr rfl fun i _ => ?_
    by_cases h2 : D (Sum.inr i) = P i ∧ good i <;> simp [mover, c, h2]
  have hgd : Fintype.card {i // ¬ mover i} + #(univ.filter mover) = h := by
    rw [Fintype.card_subtype, add_comm, card_filter_add_card_filter_not]
    simp
  have hcard : #Y ≤ Fintype.card ({i // ¬ mover i} ⊕ Fin e) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    have h1 : (#Y : ℝ) ≤ #(U.filter fun u => ∀ i, ¬ ((good i ∧ li (f i)) ∧ G.Adj (f i) u)) + 1 := by
      exact_mod_cast hYc
    have hf3 : (#(U.filter fun u => ∀ i, ¬ ((good i ∧ li (f i)) ∧ G.Adj (f i) u)) : ℝ)
        ≤ 6 * ε * #U + (1 + ε) * ∑ u ∈ U, (τ u + κ) := by convert hf2
    have h2 : (#U : ℝ) ≤ k := by
      rw [← hdeg r]; exact_mod_cast card_le_card (filter_subset _ _)
    have h3 : ∑ u ∈ U, (τ u + κ) ≤ ∑ u ∈ U, τ u + k * κ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]; gcongr
    have h4 : ∑ u ∈ U, τ u + #(univ.filter mover) ≤ k * (Real.exp (1 - y) / 2) + 2 * θ := by
      rw [hmv]; exact hD2.trans hmean
    have h5 : (0 : ℝ) ≤ #(univ.filter mover) := Nat.cast_nonneg _
    have h6 : (Fintype.card {i // ¬ mover i} : ℝ) + #(univ.filter mover) = h := by
      exact_mod_cast hgd
    have h7 : 6 * ε * (#U : ℝ) ≤ 6 * ε * k := by gcongr
    have h8 : (1 + ε) * ∑ u ∈ U, (τ u + κ) + #(univ.filter mover)
        ≤ (1 + ε) * (k * (Real.exp (1 - y) / 2) + 2 * θ + k * κ) := by
      calc _ ≤ (1 + ε) * (∑ u ∈ U, τ u + k * κ) + (1 + ε) * #(univ.filter mover) := by
            have : (#(univ.filter mover) : ℝ) ≤ (1 + ε) * #(univ.filter mover) := by nlinarith
            have h9 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 + ε by linarith)
            linarith
        _ = (1 + ε) * ((∑ u ∈ U, τ u + #(univ.filter mover)) + k * κ) := by ring
        _ ≤ _ := by gcongr
    have h9 : (#Y : ℝ) ≤ Fintype.card {i // ¬ mover i} + e := by linarith
    exact_mod_cast h9
  obtain ⟨g⟩ : Nonempty (Y ↪ ({i // ¬ mover i} ⊕ Fin e)) := by
    rw [Function.Embedding.nonempty_iff_card_le]; simpa using hcard
  have : Nonempty Y := ⟨⟨r, by rw [hYd]; exact mem_insert_self _ _⟩⟩
  let g' : ({i // ¬ mover i} ⊕ Fin e) → V := fun j => (Function.invFun g j : Y)
  choose m hmm1 hmm2 using fun j : {i // ¬ mover i} ⊕ Fin e =>
    hcom (Sum.elim (fun i => P i.1) (fun _ => x₀) j) (g' j)
  let fB : Fin h → V := fun i => if hm : mover i then D (Sum.inr i) else m (Sum.inl ⟨i, hm⟩)
  refine Win.step _ (Sum.elim (Sum.elim fA fB) fun j => m (Sum.inr j)) r ?_ ?_
  · rintro ((i | i) | j)
    · exact hfA i
    · show Step G (P i) (fB i)
      simp only [fB]; split_ifs with hm
      · exact hfB i
      · exact hmm1 (Sum.inl ⟨i, hm⟩)
    · exact hmm1 (Sum.inr j)
  · intro r' hr'
    have hwatch : ∀ u ∈ Y, Win G (Sum.elim (Sum.elim fA fB) fun j => m (Sum.inr j)) u := by
      intro u hu
      have h2 : g' (g ⟨u, hu⟩) = u := by
        simp only [g']; rw [Function.leftInverse_invFun g.injective]
      have h3 := hmm2 (g ⟨u, hu⟩)
      rw [h2] at h3
      rcases hgu : g ⟨u, hu⟩ with ⟨i, hm⟩ | j
      · rw [hgu] at h3
        refine Win.capture _ _ (Sum.inl (Sum.inr i)) ?_
        show Step G (fB i) u
        simp only [fB, hm, dite_false]; exact h3
      · rw [hgu] at h3
        exact Win.capture _ _ (Sum.inr j) h3
    rcases hr' with rfl | hr'
    · exact hwatch _ (mem_insert_self _ _)
    · by_cases h1 : ∃ i, Step G (fA i) r'
      · obtain ⟨i, hi⟩ := h1
        exact Win.capture _ _ (Sum.inl (Sum.inl i)) hi
      · by_cases h2 : ∃ i, mover i ∧ Step G (D (Sum.inr i)) r'
        · obtain ⟨i, hi1, hi2⟩ := h2
          refine Win.capture _ _ (Sum.inl (Sum.inr i)) ?_
          show Step G (fB i) r'
          simp only [fB, hi1, dite_true]; exact hi2
        · exact hwatch _ (mem_insert_of_mem (mem_filter.2 ⟨mem_nb.2 hr',
            fun i hi => h1 ⟨i, hi⟩, fun i hi1 hi2 => h2 ⟨i, hi1, hi2⟩⟩))

end Root
