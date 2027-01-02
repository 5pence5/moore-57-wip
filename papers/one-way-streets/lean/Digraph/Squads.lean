import Mathlib

/-! # Squads that suit many situations at once -/

namespace Chase
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Few places that hit every large set many times. `M q T` is any family of sets, and the same places
`R` serve all `q` and all `T` with `k |T| ≤ |M q T|`. -/
lemma exists_places (hn : 2 ≤ Fintype.card V) (M : V → Finset V → Finset V) {k r : ℕ} (hk : 1 ≤ k)
    (hr : 5 * Fintype.card V * Real.log (Fintype.card V) ≤ (k - 1) * r) :
    ∃ R : Fin r → V, ∀ q T, k * #T ≤ #(M q T) → #T ≤ #(M q T ∩ univ.image R) := by
  obtain ⟨n, hnd⟩ : ∃ n, n = Fintype.card V := ⟨_, rfl⟩
  rw [← hnd] at hn hr
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  by_contra! hcon
  choose q T h1 h2 using hcon
  -- what a failing choice avoids
  let Ix : Type := V × (Σ m : Fin n, (Fin (m + 1) → V) × (Fin (m + 1) → V))
  let Z : Ix → Finset V := fun x => M x.1 (univ.image x.2.2.1) \ univ.image x.2.2.2
  let E : Ix → Finset (Fin r → V) := fun x =>
    if (k - 1 : ℝ) * (x.2.1 + 1 : ℕ) ≤ #(Z x) then Fintype.piFinset fun _ => (Z x)ᶜ else ∅
  have hcover : (univ : Finset (Fin r → V)) ⊆ univ.biUnion E := fun R _ => by
    have hT : 0 < #(T R) := (Nat.zero_le _).trans_lt (h2 R)
    obtain ⟨m, hm⟩ : ∃ m, #(T R) = m + 1 := ⟨#(T R) - 1, by omega⟩
    have hmn : m < n := by have := card_le_univ (T R); omega
    have hW : #(M (q R) (T R) ∩ univ.image R) ≤ m + 1 := by have := h2 R; omega
    have hex : ∀ S : Finset V, #S ≤ m + 1 → ∃ t : Fin (m + 1) → V, S ⊆ univ.image t := fun S hS => by
      rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · obtain ⟨a, _⟩ := card_pos.1 hT; exact ⟨fun _ => a, empty_subset _⟩
      · have : Nonempty S := ⟨⟨a, ha⟩⟩
        obtain ⟨e⟩ : Nonempty (S ↪ Fin (m + 1)) :=
          Function.Embedding.nonempty_of_card_le (by simpa using hS)
        refine ⟨fun j => (Function.invFun e j).1, fun v hv => mem_image.2 ⟨e ⟨v, hv⟩, mem_univ _, ?_⟩⟩
        exact congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨v, hv⟩)
    have hexT : ∃ t : Fin (m + 1) → V, univ.image t = T R := by
      let e := ((T R).equivFinOfCardEq hm).symm
      refine ⟨fun j => (e j).1, ?_⟩
      ext v
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ (e j).2, fun hv => ⟨e.symm ⟨v, hv⟩, by simp⟩⟩
    obtain ⟨t, ht⟩ := hexT
    obtain ⟨u, hu⟩ := hex _ hW
    refine mem_biUnion.2 ⟨(q R, ⟨⟨m, hmn⟩, t, u⟩), mem_univ _, ?_⟩
    have hZ : (k - 1 : ℝ) * (m + 1 : ℕ) ≤ #(Z (q R, ⟨⟨m, hmn⟩, t, u⟩)) := by
      have h3 : #(M (q R) (T R)) - #(univ.image u) ≤ #(M (q R) (T R) \ univ.image u) := le_card_sdiff _ _
      have h4 : #(univ.image u) ≤ m + 1 := card_image_le.trans (by simp)
      have h5 := h1 R
      rw [hm] at h5
      have h6 : k * (m + 1) ≤ #(M (q R) (T R) \ univ.image u) + (m + 1) := by omega
      have h7 : (k : ℝ) * (m + 1 : ℕ) ≤ #(M (q R) (T R) \ univ.image u) + (m + 1 : ℕ) := by exact_mod_cast h6
      simp only [Z, ht]
      linarith
    simp only [E]
    rw [if_pos hZ, Fintype.mem_piFinset]
    intro j
    rw [mem_compl]
    intro hj
    simp only [Z, ht, mem_sdiff] at hj
    exact hj.2 (hu (mem_inter.2 ⟨hj.1, mem_image_of_mem _ (mem_univ j)⟩))
  have hE : ∀ x : Ix, (#(E x) : ℝ) ≤ (n : ℝ) ^ r * ((n : ℝ) ^ (5 * (x.2.1.1 + 1)))⁻¹ := fun x => by
    simp only [E]
    split_ifs with h
    · rw [Fintype.card_piFinset_const, card_compl, ← hnd]
      have h3 : #(Z x) ≤ n := by rw [hnd]; exact card_le_univ _
      push_cast [Nat.cast_sub h3]
      have h4 : (n : ℝ) - #(Z x) = n * (1 - #(Z x) / n) := by field_simp
      have h3' : (#(Z x) : ℝ) ≤ n := by exact_mod_cast h3
      rw [h4, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h5 : 1 - (#(Z x) : ℝ) / n ≤ Real.exp (-(#(Z x) / n)) := by
        have := Real.add_one_le_exp (-((#(Z x) : ℝ) / n)); linarith
      have h6 : 0 ≤ 1 - (#(Z x) : ℝ) / n := by rw [sub_nonneg, div_le_one hn0]; exact h3'
      calc (1 - (#(Z x) : ℝ) / n) ^ r ≤ Real.exp (-(#(Z x) / n)) ^ r := pow_le_pow_left₀ h6 h5 r
        _ = Real.exp (-(r * (#(Z x) / n))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-((5 * (x.2.1.1 + 1) : ℕ) * Real.log n)) := by
            refine Real.exp_le_exp.2 (neg_le_neg ?_)
            rw [mul_div_assoc', le_div_iff₀ hn0]
            have h7 := mul_le_mul_of_nonneg_right hr (show (0 : ℝ) ≤ (x.2.1.1 + 1 : ℕ) by positivity)
            have h8 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ r by positivity)
            push_cast at h7 h8 ⊢
            nlinarith
        _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn0]
    · simp only [card_empty, Nat.cast_zero]; positivity
  have h3 : ((n : ℝ) ^ r) ≤ ∑ x : Ix, (n : ℝ) ^ r * ((n : ℝ) ^ (5 * (x.2.1.1 + 1)))⁻¹ := by
    have h4 : ((#(univ : Finset (Fin r → V)) : ℕ) : ℝ) ≤ ∑ x : Ix, (#(E x) : ℝ) := by
      exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, ← hnd] at h4
    push_cast at h4
    exact h4.trans (sum_le_sum fun x _ => hE x)
  have h4 : ∑ x : Ix, (n : ℝ) ^ r * ((n : ℝ) ^ (5 * (x.2.1.1 + 1)))⁻¹ ≤ n ^ r * (n * (n * ((n : ℝ) ^ 3)⁻¹)) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, ← hnd, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hn0.le
    rw [Fintype.sum_sigma]
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← hnd, nsmul_eq_mul]
    have : ∀ m : Fin n, ((n ^ ((m : ℕ) + 1) * n ^ ((m : ℕ) + 1) : ℕ) : ℝ) * ((n : ℝ) ^ (5 * ((m : ℕ) + 1)))⁻¹ ≤
        ((n : ℝ) ^ 3)⁻¹ := fun m => by
      obtain ⟨j, hj⟩ : ∃ j, j = (m : ℕ) + 1 := ⟨_, rfl⟩
      rw [← hj, show 5 * j = j + j + 3 * j by ring, pow_add _ (j + j), pow_add _ j j]
      push_cast
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    refine (sum_le_sum fun m _ => this m).trans ?_
    simp
  have h5 : (n : ℝ) * (n * ((n : ℝ) ^ 3)⁻¹) = (n : ℝ)⁻¹ := by field_simp
  have h6 : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hn1
  have h7 : (0 : ℝ) < n ^ r := by positivity
  rw [h5] at h4
  nlinarith

/-- **Squads.** `N T` is the neighbourhood of `T` for some relation `D q`. For every `q` let `A q` be a set and
`S q ⊆ A q` a largest subset with `|N S| ≤ k |S|`. One squad of `r` cops can, for every `q`, send different
cops to all elements of `A q \ S q`. -/
lemma exists_squad (hn : 2 ≤ Fintype.card V) (D : V → V → V → Prop) [∀ q, DecidableRel (D q)] (A S : V → Finset V)
    {k r : ℕ} (hk : 1 ≤ k) (hr : 5 * Fintype.card V * Real.log (Fintype.card V) ≤ (k - 1) * r)
    (hSA : ∀ q, S q ⊆ A q) (hS : ∀ q, #(univ.filter fun v => ∃ u ∈ S q, D q u v) ≤ k * #(S q))
    (hmax : ∀ q, ∀ S' ⊆ A q, #(univ.filter fun v => ∃ u ∈ S', D q u v) ≤ k * #S' → #S' ≤ #(S q)) :
    ∃ R : Fin r → V, ∀ q, ∃ f : V → Option (Fin r), (∀ a ∈ A q \ S q, ∃ j, f a = some j ∧ D q a (R j)) ∧
      ∀ a ∈ A q \ S q, ∀ a' ∈ A q \ S q, f a = f a' → a = a' := by
  let N : V → Finset V → Finset V := fun q T => univ.filter fun v => ∃ u ∈ T, D q u v
  obtain ⟨R, hR⟩ := exists_places hn (fun q T => N q T \ N q (S q)) hk hr
  refine ⟨R, fun q => ?_⟩
  have hall : ∀ T ⊆ A q \ S q, #T ≤ #(N q T ∩ univ.image R) := fun T hT => by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    have hdis : Disjoint (S q) T := disjoint_left.2 fun a ha ha' => (mem_sdiff.1 (hT ha')).2 ha
    have h1 : k * #(S q ∪ T) < #(N q (S q ∪ T)) := by
      by_contra! h
      have := hmax q (S q ∪ T) (union_subset (hSA q) fun a ha => (mem_sdiff.1 (hT ha)).1) h
      rw [card_union_of_disjoint hdis] at this
      have := hne.card_pos
      omega
    have h2 : N q (S q ∪ T) ⊆ N q (S q) ∪ (N q T \ N q (S q)) := fun v hv => by
      simp only [N, mem_filter, mem_union, mem_sdiff, mem_univ, true_and] at hv ⊢
      obtain ⟨u, hu | hu, h⟩ := hv
      · exact Or.inl ⟨u, hu, h⟩
      · by_cases h3 : ∃ u ∈ S q, D q u v
        · exact Or.inl h3
        · exact Or.inr ⟨⟨u, hu, h⟩, h3⟩
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 : #(N q (S q)) ≤ k * #(S q) := hS q
    rw [card_union_of_disjoint hdis, mul_add] at h1
    exact (hR q T (by omega)).trans (card_le_card (inter_subset_inter_right sdiff_subset))
  let t : {a // a ∈ A q \ S q} → Finset (Fin r) := fun a => univ.filter fun j => D q a.1 (R j)
  obtain ⟨g, hg1, hg2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun s => by
    have h1 := hall (s.map (Function.Embedding.subtype _)) fun a ha => by
      obtain ⟨b, -, rfl⟩ := mem_map.1 ha; exact b.2
    rw [card_map] at h1
    refine h1.trans ?_
    refine (card_le_card (t := (s.biUnion t).image R) fun v hv => ?_).trans card_image_le
    obtain ⟨h2, h3⟩ := mem_inter.1 hv
    obtain ⟨j, -, rfl⟩ := mem_image.1 h3
    simp only [N, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coe_subtype] at h2
    obtain ⟨u, ⟨b, hb, rfl⟩, h4⟩ := h2
    exact mem_image_of_mem _ (mem_biUnion.2 ⟨b, hb, by simp [t, h4]⟩)
  refine ⟨fun a => if h : a ∈ A q \ S q then some (g ⟨a, h⟩) else none, fun a ha => ?_, fun a ha a' ha' h => ?_⟩
  · have := hg2 ⟨a, ha⟩
    exact ⟨g ⟨a, ha⟩, by simp only [dif_pos ha], by simpa [t] using this⟩
  · simp only [dif_pos ha, dif_pos ha', Option.some.injEq] at h
    exact congrArg Subtype.val (hg1 h)

end Chase
