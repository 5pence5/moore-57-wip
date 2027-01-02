import MetricDimension.Covering

/-! The form of the matching theorem that the strategies for Latin squares use, with a proof. To control
how many edges the matching takes from a set `A j`, each of these edges gets one more vertex, from a pool
of about `#(A j) / n` vertices, in all possible ways. -/

open Finset Filter

namespace MetricDimension

/-- The share of choices with a given value at one place. -/
lemma share_one {u : Fin 3 → ℕ} (u0 : ∀ j, 0 < u j) (j : Fin 3) (t : Fin (u j)) :
    ∑ a : (∀ j, Fin (u j)), (if a j = t then ∏ i, (1 / (u i : ℝ)) else 0) = 1 / u j := by
  have h1 : ∀ a : (∀ j, Fin (u j)), (if a j = t then ∏ i, (1 / (u i : ℝ)) else 0) =
      ∏ i, if ∀ h : i = j, a i = h ▸ t then 1 / (u i : ℝ) else 0 := fun a => by
    split_ifs with h
    · refine prod_congr rfl fun i _ => (if_pos ?_).symm
      rintro rfl; exact h
    · refine (prod_eq_zero (mem_univ j) (if_neg fun q => h (q rfl))).symm
  have h2 := prod_univ_sum (fun i => (univ : Finset (Fin (u i))))
    fun i s => if ∀ h : i = j, s = h ▸ t then 1 / (u i : ℝ) else 0
  rw [Fintype.piFinset_univ] at h2
  rw [sum_congr rfl fun a _ => h1 a, ← h2, prod_eq_single j]
  · simp
  · intro i _ ij
    have : (u i : ℝ) ≠ 0 := by exact_mod_cast (u0 i).ne'
    simp [ij, this]
  · simp

lemma share_two {u : Fin 3 → ℕ} (u0 : ∀ j, 0 < u j) {j k : Fin 3} (jk : j ≠ k) (t : Fin (u j)) (s : Fin (u k)) :
    ∑ a : (∀ j, Fin (u j)), (if a j = t ∧ a k = s then ∏ i, (1 / (u i : ℝ)) else 0) = 1 / u j * (1 / u k) := by
  have h1 : ∀ a : (∀ j, Fin (u j)), (if a j = t ∧ a k = s then ∏ i, (1 / (u i : ℝ)) else 0) =
      ∏ i, if (∀ h : i = j, a i = h ▸ t) ∧ ∀ h : i = k, a i = h ▸ s then 1 / (u i : ℝ) else 0 := fun a => by
    split_ifs with h
    · refine prod_congr rfl fun i _ => (if_pos ⟨?_, ?_⟩).symm
      · rintro rfl; exact h.1
      · rintro rfl; exact h.2
    · by_cases q : a j = t
      · exact (prod_eq_zero (mem_univ k) (if_neg fun q' => h ⟨q, q'.2 rfl⟩)).symm
      · exact (prod_eq_zero (mem_univ j) (if_neg fun q' => q (q'.1 rfl))).symm
  have h2 := prod_univ_sum (fun i => (univ : Finset (Fin (u i))))
    fun i x => if (∀ h : i = j, x = h ▸ t) ∧ ∀ h : i = k, x = h ▸ s then 1 / (u i : ℝ) else 0
  rw [Fintype.piFinset_univ] at h2
  rw [sum_congr rfl fun a _ => h1 a, ← h2, prod_eq_mul j k jk]
  · simp [jk, jk.symm]
  · rintro i _ ⟨ij, ik⟩
    have : (u i : ℝ) ≠ 0 := by exact_mod_cast (u0 i).ne'
    simp [ij, ik, this]
  · simp
  · simp

lemma share_all {u : Fin 3 → ℕ} (u0 : ∀ j, 0 < u j) :
    ∑ _a : (∀ j, Fin (u j)), ∏ i, (1 / (u i : ℝ)) = 1 := by
  have : ∏ i, (u i : ℝ) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (u0 i).ne'
  rw [sum_const, card_univ, Fintype.card_pi, nsmul_eq_mul, prod_div_distrib, prod_const_one]
  simp only [Fintype.card_fin]; push_cast
  field_simp

set_option maxHeartbeats 1000000 in
/-- At most `n ^ 2` edges, degrees at most `n`, codegrees at most `2`, and three sets of edges that each
have at least `α n ^ 2` edges: some disjoint edges take the right share of each of the three sets. -/
theorem nibble (r : ℕ) (hr : 2 ≤ r) {α η : ℝ} (ha : 0 < α) (he : 0 < η) :
    ∃ n0 : ℕ, ∀ n, n0 ≤ n → ∀ (J V : Type) [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
      (f : J → Finset V), (∀ i, (f i).card = r) →
      (∀ v, (univ.filter fun i => v ∈ f i).card ≤ n) →
      (∀ u v, u ≠ v → (univ.filter fun i => u ∈ f i ∧ v ∈ f i).card ≤ 2) →
      Fintype.card J ≤ n ^ 2 → ∀ A : Fin 3 → Finset J, (∀ j, α * (n : ℝ) ^ 2 ≤ (A j).card) →
      ∃ M : Finset J, (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (f i) (f j)) ∧
        ∀ j, (1 - η) * ((A j).card / n) ≤ ((M ∩ A j).card : ℝ) := by
  set ε : ℝ := min 1 (η * α / 12) with hε
  have e0 : 0 < ε := by positivity
  have e1 : ε ≤ 1 := min_le_left _ _
  have e2 : ε ≤ η * α / 12 := min_le_right _ _
  obtain ⟨κ, hκ, H⟩ := cost_matching e0 (r + 3)
  obtain ⟨m1, hm1⟩ := exists_nat_gt ((2 + 1 / α + 1 / α ^ 2) / κ)
  obtain ⟨m2, hm2⟩ := exists_nat_gt (12 / (η * α))
  refine ⟨max (max m1 m2) 1, fun n hn J V _ _ _ _ f cf deg cod cJ A cA => ?_⟩
  have n1 : 1 ≤ n := (le_max_right _ _).trans hn
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have nm1 : (m1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have nm2 : (m2 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have k1 : 2 + 1 / α + 1 / α ^ 2 ≤ κ * n := by rw [div_lt_iff₀ hκ] at hm1; nlinarith
  have k2 : 12 ≤ η * α * n := by rw [div_lt_iff₀ (by positivity)] at hm2; nlinarith [mul_pos he ha]
  have p1 : 0 < 1 / α := by positivity
  have p2 : 0 < 1 / α ^ 2 := by positivity
  let u : Fin 3 → ℕ := fun j => ⌈((A j).card : ℝ) / n⌉₊
  have ul : ∀ j, ((A j).card : ℝ) / n ≤ u j := fun j => Nat.le_ceil _
  have al : ∀ j, α * n ≤ ((A j).card : ℝ) / n := fun j => by
    rw [le_div_iff₀ (by linarith)]; nlinarith [cA j]
  have ua : ∀ j, α * n ≤ u j := fun j => (al j).trans (ul j)
  have up : ∀ j, (0 : ℝ) < u j := fun j => lt_of_lt_of_le (by positivity) (ua j)
  have u0 : ∀ j, 0 < u j := fun j => by exact_mod_cast up j
  have uu : ∀ j, (u j : ℝ) ≤ (A j).card / n + 1 := fun j => (Nat.ceil_lt_add_one (by positivity)).le
  have cAn : ∀ j, ((A j).card : ℝ) ≤ (n : ℝ) ^ 2 := fun j => by exact_mod_cast (card_le_univ _).trans cJ
  have un : ∀ j, (u j : ℝ) ≤ n + 1 := fun j => (uu j).trans (by
    have : ((A j).card : ℝ) / n ≤ n := by rw [div_le_iff₀ (by linarith)]; nlinarith [cAn j]
    linarith)
  let Q := ∀ j, Fin (u j)
  let g : ℝ := ∏ i, (1 / (u i : ℝ))
  have g0 : 0 ≤ g := prod_nonneg fun i _ => by positivity
  let VV := V ⊕ (Σ j, Fin (u j))
  let vr : J × Q → Finset VV := fun e => by
    classical
    exact univ.filter fun z => Sum.elim (fun v => v ∈ f e.1) (fun t : (Σ j, Fin (u j)) => e.1 ∈ A t.1 ∧ e.2 t.1 = t.2) z
  have mv : ∀ e v, Sum.inl v ∈ vr e ↔ v ∈ f e.1 := fun e v => by simp [vr]
  have mp : ∀ (e : J × Q) j t, (Sum.inr ⟨j, t⟩ : VV) ∈ vr e ↔ e.1 ∈ A j ∧ e.2 j = t := fun e j t => by simp [vr]
  let ld : VV → ℝ := fun z => ∑ e with z ∈ vr e, g / n
  have sv : ∀ p : J → Prop, ∀ [DecidablePred p], ∑ e : J × Q with p e.1, g / (n : ℝ) =
      ((univ.filter p).card : ℝ) / n := fun p _ => by
    rw [sum_filter, Fintype.sum_prod_type]
    have : ∀ i, ∑ _a : Q, (if p i then g / (n : ℝ) else 0) = if p i then 1 / (n : ℝ) else 0 := fun i => by
      split_ifs
      · rw [← sum_div, share_all u0]
      · simp
    rw [sum_congr rfl fun i _ => this i, ← sum_filter, sum_const, nsmul_eq_mul]; ring
  have sp : ∀ (p : J → Prop) [DecidablePred p] (j : Fin 3) (t : Fin (u j)),
      ∑ e : J × Q with p e.1 ∧ e.2 j = t, g / (n : ℝ) = ((univ.filter p).card : ℝ) / n * (1 / u j) := fun p _ j t => by
    rw [sum_filter, Fintype.sum_prod_type]
    have : ∀ i, ∑ a : Q, (if p i ∧ a j = t then g / (n : ℝ) else 0) = if p i then 1 / (n : ℝ) * (1 / u j) else 0 := fun i => by
      by_cases q : p i
      · simp only [q, true_and, ite_true]
        rw [← share_one u0 j t, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        split_ifs <;> first | (simp only [g]; ring) | ring
      · simp [q]
    rw [sum_congr rfl fun i _ => this i, ← sum_filter, sum_const, nsmul_eq_mul]; ring
  have sq' : ∀ (p : J → Prop) [DecidablePred p] (j k : Fin 3) (_ : j ≠ k) (t : Fin (u j)) (s : Fin (u k)),
      ∑ e : J × Q with p e.1 ∧ e.2 j = t ∧ e.2 k = s, g / (n : ℝ) =
        ((univ.filter p).card : ℝ) / n * (1 / u j * (1 / u k)) := fun p _ j k jk t s => by
    rw [sum_filter, Fintype.sum_prod_type]
    have : ∀ i, ∑ a : Q, (if p i ∧ a j = t ∧ a k = s then g / (n : ℝ) else 0) =
        if p i then 1 / (n : ℝ) * (1 / u j * (1 / u k)) else 0 := fun i => by
      by_cases q : p i
      · simp only [q, true_and, ite_true]
        rw [← share_two u0 jk t s, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        split_ifs <;> first | (simp only [g]; ring) | ring
      · simp [q]
    rw [sum_congr rfl fun i _ => this i, ← sum_filter, sum_const, nsmul_eq_mul]; ring
  have lv : ∀ v, ld (.inl v) = ((univ.filter fun i => v ∈ f i).card : ℝ) / n := fun v => by
    simp only [ld, mv]; exact sv fun i => v ∈ f i
  have lp : ∀ j t, ld (.inr ⟨j, t⟩) = ((A j).card : ℝ) / n * (1 / u j) := fun j t => by
    simp only [ld, mp]; rw [sp fun i => i ∈ A j]; simp
  have l1 : ∀ z, ld z ≤ 1 := by
    rintro (v | ⟨j, t⟩)
    · rw [lv, div_le_one (by linarith)]; exact_mod_cast deg v
    · rw [lp, mul_one_div, div_le_one (up j)]; exact ul j
  have ui : ∀ j, 1 / (u j : ℝ) ≤ κ := fun j => by
    have h1 : 1 / (u j : ℝ) ≤ 1 / (α * n) := one_div_le_one_div_of_le (by positivity) (ua j)
    refine h1.trans ?_
    rw [← one_div_mul_one_div, mul_one_div, div_le_iff₀ (by linarith)]; linarith
  let vs : (J × Q) ⊕ VV → Finset VV := Sum.elim vr fun z => {z}
  let w : (J × Q) ⊕ VV → ℝ := Sum.elim (fun _ => g / n) fun z => 1 - ld z
  have pairs : ∀ v j t, ∑ e with (Sum.inl v : VV) ∈ vr e ∧ (Sum.inr ⟨j, t⟩ : VV) ∈ vr e, g / (n : ℝ) ≤ κ := fun v j t => by
    simp only [mv, mp, ← and_assoc]
    rw [sp fun i => v ∈ f i ∧ i ∈ A j]
    have h1 : ((univ.filter fun i => v ∈ f i ∧ i ∈ A j).card : ℝ) / n ≤ 1 := by
      rw [div_le_one (by linarith)]
      have h0 : (univ.filter fun i => v ∈ f i ∧ i ∈ A j) ⊆ univ.filter fun i => v ∈ f i := fun i hi =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
      exact_mod_cast (card_le_card h0).trans (deg v)
    have h2 : 0 ≤ 1 / (u j : ℝ) := by positivity
    exact (mul_le_of_le_one_left h2 h1).trans (ui j)
  have hyp : Nib.Hyp vs w (r + 3) κ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (e | z)
      · obtain ⟨v, hv⟩ := card_pos.mp (by rw [cf e.1]; omega : 0 < (f e.1).card)
        exact ⟨.inl v, (mv e v).mpr hv⟩
      · exact ⟨z, mem_singleton_self z⟩
    · rintro (e | z)
      · have : vr e ⊆ (f e.1).image Sum.inl ∪ univ.image fun j => Sum.inr ⟨j, e.2 j⟩ := by
          rintro (v | ⟨j, t⟩) hz
          · exact mem_union_left _ (mem_image_of_mem _ ((mv e v).mp hz))
          · refine mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, ?_⟩)
            rw [((mp e j t).mp hz).2]
        refine (card_le_card this).trans ((card_union_le _ _).trans (add_le_add (card_image_le.trans (cf _).le) ?_))
        exact card_image_le
      · show ({z} : Finset VV).card ≤ _
        rw [card_singleton]; omega
    · rintro (e | z)
      · show 0 ≤ g / (n : ℝ); positivity
      · have := l1 z; show 0 ≤ 1 - ld z; linarith
    · intro z
      rw [sum_filter, Fintype.sum_sum_type]
      simp only [vs, w, Sum.elim_inl, Sum.elim_inr, mem_singleton]
      rw [sum_ite_eq univ, ite_eq_left (mem_univ _)]
      have : ∑ e, (if z ∈ vr e then g / (n : ℝ) else 0) = ld z := (sum_filter _ _).symm
      exact (congrArg (· + (1 - ld z)) this).trans (by ring)
    · intro z y zy
      rw [sum_filter, Fintype.sum_sum_type]
      simp only [vs, w, Sum.elim_inl, Sum.elim_inr, mem_singleton]
      rw [sum_eq_zero (s := (univ : Finset VV)) fun v _ => if_neg fun q => zy (q.1.trans q.2.symm),
        add_zero]
      refine (le_of_eq (sum_filter (fun e => z ∈ vr e ∧ y ∈ vr e) fun _ => g / (n : ℝ)).symm).trans ?_
      rcases z with v | ⟨j, t⟩ <;> rcases y with v' | ⟨k, s⟩
      · simp only [mv]
        rw [sv fun i => v ∈ f i ∧ v' ∈ f i, div_le_iff₀ (by linarith)]
        have : ((univ.filter fun i => v ∈ f i ∧ v' ∈ f i).card : ℝ) ≤ 2 := by
          exact_mod_cast cod v v' fun q => zy (by rw [q])
        linarith
      · exact pairs v k s
      · simp only [and_comm (a := (Sum.inr _ : VV) ∈ _)]; exact pairs v' j t
      · by_cases jk : j = k
        · subst jk
          rw [filter_eq_empty_iff.mpr fun e _ (q : (Sum.inr ⟨j, t⟩ : VV) ∈ vr e ∧ (Sum.inr ⟨j, s⟩ : VV) ∈ vr e) => zy (by
            rw [← ((mp e j t).mp q.1).2, ← ((mp e j s).mp q.2).2])]
          simpa using hκ.le
        · have h1 : (univ.filter fun e : J × Q => (Sum.inr ⟨j, t⟩ : VV) ∈ vr e ∧ (Sum.inr ⟨k, s⟩ : VV) ∈ vr e) =
              univ.filter fun e => (e.1 ∈ A j ∧ e.1 ∈ A k) ∧ e.2 j = t ∧ e.2 k = s := by
            ext e; simp only [mem_filter, mem_univ, true_and, mp]; tauto
          rw [h1, sq' (fun i => i ∈ A j ∧ i ∈ A k) j k jk t s]
          have h2 : ((univ.filter fun i => i ∈ A j ∧ i ∈ A k).card : ℝ) / n ≤ n := by
            rw [div_le_iff₀ (by linarith)]
            have : ((univ.filter fun i => i ∈ A j ∧ i ∈ A k).card : ℝ) ≤ (n : ℝ) ^ 2 := by
              exact_mod_cast (card_le_univ _).trans cJ
            nlinarith
          have h3 : ∀ j, 1 / (u j : ℝ) ≤ 1 / (α * n) := fun j => one_div_le_one_div_of_le (by positivity) (ua j)
          calc _ ≤ (n : ℝ) * (1 / (α * n) * (1 / (α * n))) := by
                refine mul_le_mul h2 (mul_le_mul (h3 j) (h3 k) (by positivity) (by positivity)) (by positivity) (by positivity)
            _ = 1 / α ^ 2 / n := by field_simp
            _ ≤ κ := by rw [div_le_iff₀ (by linarith)]; linarith
  let pool : VV → ℝ := Sum.elim (fun _ => 0) fun _ => 1
  have po : ∀ z, 0 ≤ pool z := by rintro (v | t) <;> simp [pool]
  let c : (J × Q) ⊕ VV → ℝ := Sum.elim (fun _ => 0) pool
  have c0 : ∀ e, 0 ≤ c e := by
    rintro (e | z)
    · exact le_rfl
    · exact po z
  obtain ⟨M, dis, hM⟩ := H _ _ vs w hyp pool c po c0
  have cp : ∑ z, pool z = ∑ j, (u j : ℝ) := by
    rw [Fintype.sum_sum_type]; simp [pool]
  have fl : ∑ e, c e * w e ≤ 3 := by
    rw [Fintype.sum_sum_type]
    simp only [c, w, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, zero_add]
    rw [Fintype.sum_sum_type]
    simp only [pool, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, zero_add, one_mul]
    rw [Fintype.sum_sigma]
    have : ∀ j : Fin 3, ∑ t : Fin (u j), (1 - ld (.inr ⟨j, t⟩)) ≤ 1 := fun j => by
      rw [sum_congr rfl fun t _ => by rw [lp], sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (u j : ℝ) * (1 - (A j).card / n * (1 / u j)) = u j - (A j).card / n := by
        have := (up j).ne'; field_simp
      rw [this]; linarith [uu j]
    refine (sum_le_sum fun j _ => this j).trans ?_
    simp
  have bound : ∑ v with ∀ e ∈ M, v ∉ vs e, pool v + ∑ e ∈ M, c e ≤ η * (α * n) := by
    refine le_trans (by convert hM) ?_
    have h1 : ∑ j, (u j : ℝ) ≤ 3 * (n + 1) := (sum_le_sum fun j _ => un j).trans (by simp; linarith)
    rw [cp]
    have h2 := mul_le_mul_of_nonneg_left h1 e0.le
    have h3 := mul_le_mul_of_nonneg_left fl (show 0 ≤ 1 + ε by linarith)
    have h4 := mul_le_mul_of_nonneg_right e2 (show (0 : ℝ) ≤ 3 * (n + 1) by linarith)
    nlinarith [mul_pos he ha]
  let N : Finset J := by
    classical
    exact univ.filter fun i => ∃ a, .inl (i, a) ∈ M
  have mN : ∀ i, i ∈ N ↔ ∃ a, .inl (i, a) ∈ M := fun i => by simp [N]
  refine ⟨N, fun i hi j hj ij => ?_, fun j => ?_⟩
  · obtain ⟨a, ha⟩ := (mN i).mp hi
    obtain ⟨b, hb⟩ := (mN j).mp hj
    refine disjoint_left.mpr fun v h1 h2 => ?_
    exact disjoint_left.mp (dis _ ha _ hb fun q => ij (Prod.mk.inj (Sum.inl.inj q)).1)
      ((mv (i, a) v).mpr h1) ((mv (j, b) v).mpr h2)
  · -- the pool of `A j`
    let T1 : Finset (Fin (u j)) := by
      classical
      exact univ.filter fun t => ∃ i ∈ A j, ∃ a, .inl (i, a) ∈ M ∧ a j = t
    have mT1 : ∀ t, t ∈ T1 ↔ ∃ i ∈ A j, ∃ a, .inl (i, a) ∈ M ∧ a j = t := fun t => by simp [T1]
    let T2 : Finset (Fin (u j)) := univ.filter fun t => .inr (.inr ⟨j, t⟩) ∈ M
    let T3 : Finset (Fin (u j)) := univ.filter fun t => ∀ e ∈ M, (.inr ⟨j, t⟩ : VV) ∉ vs e
    have cov : (univ : Finset (Fin (u j))) ⊆ T1 ∪ T2 ∪ T3 := fun t _ => by
      by_cases q : ∀ e ∈ M, (.inr ⟨j, t⟩ : VV) ∉ vs e
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, q⟩)
      · push Not at q
        obtain ⟨e | z, he, hz⟩ := q
        · obtain ⟨h1, h2⟩ := (mp e j t).mp hz
          exact mem_union_left _ (mem_union_left _ ((mT1 t).mpr ⟨e.1, h1, e.2, he, h2⟩))
        · have : (.inr ⟨j, t⟩ : VV) = z := mem_singleton.mp hz
          subst this
          exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, he⟩))
    have inj : Function.Injective fun t : Fin (u j) => (.inr ⟨j, t⟩ : VV) := fun t s q => by
      simpa using q
    have h1 : T1.card ≤ (N ∩ A j).card := by
      have pk : ∀ t ∈ T1, ∃ q : J × Q, q.1 ∈ N ∩ A j ∧ .inl q ∈ M ∧ q.2 j = t := fun t ht => by
        obtain ⟨i, hi, a, h1, h2⟩ := (mT1 t).mp ht
        exact ⟨(i, a), mem_inter.mpr ⟨(mN i).mpr ⟨a, h1⟩, hi⟩, h1, h2⟩
      haveI : Nonempty Q := ⟨fun j => ⟨0, u0 j⟩⟩
      haveI : Nonempty J := by
        have : (0 : ℝ) < (A 0).card := lt_of_lt_of_le (by positivity) (cA 0)
        obtain ⟨i, _⟩ := card_pos.mp (by exact_mod_cast this : 0 < (A 0).card)
        exact ⟨i⟩
      choose! φ hφ hb hb' using pk
      refine card_le_card_of_injOn (fun t => (φ t).1) hφ fun t ht s hs q => ?_
      by_contra ts
      obtain ⟨v, hv⟩ := card_pos.mp (by rw [cf (φ t).1]; omega : 0 < (f (φ t).1).card)
      refine disjoint_left.mp (dis _ (hb t ht) _ (hb s hs) fun q' => ts ?_)
        ((mv (φ t) v).mpr hv) ((mv (φ s) v).mpr ((show (φ t).1 = (φ s).1 from q) ▸ hv))
      rw [← hb' t ht, ← hb' s hs, Sum.inl.inj q']
    have h2 : (T2.card : ℝ) ≤ ∑ e ∈ M, c e := by
      have : ∑ e ∈ T2.image fun t => (.inr (.inr ⟨j, t⟩) : (J × Q) ⊕ VV), c e = T2.card := by
        rw [sum_image fun _ _ _ _ q => inj (Sum.inr.inj q)]; simp [c, pool]
      rw [← this]
      refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => c0 e
      obtain ⟨t, ht, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp ht).2
    have h3 : (T3.card : ℝ) ≤ ∑ v with ∀ e ∈ M, v ∉ vs e, pool v := by
      have : ∑ v ∈ T3.image fun t => (.inr ⟨j, t⟩ : VV), pool v = T3.card := by
        rw [sum_image fun _ _ _ _ q => inj q]; simp [pool]
      rw [← this]
      refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun e _ _ => po e
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
    have h4 := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_univ, Fintype.card_fin] at h4
    have h5 : (u j : ℝ) ≤ T1.card + T2.card + T3.card := by exact_mod_cast h4
    have h6 : (T1.card : ℝ) ≤ (N ∩ A j).card := by exact_mod_cast h1
    have h7 := mul_le_mul_of_nonneg_left (al j) he.le
    linarith [ul j]

end MetricDimension
