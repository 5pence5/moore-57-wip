import Root.Cover
import Cops.Game

/-!
# One turn of the cops

Cops at `P i` may move to random places with distribution `W i`. If these places dominate the set `X`
fractionally, and the sets they cover are small and spread out, one can choose a place for each cop
so that almost all of `X` is dominated.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Nib

/-- Trim a sum to at most one. -/
lemma trim {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) {κ δ : ℝ}
    (hκ : ∀ a ∈ s, f a ≤ κ) (hκ0 : 0 ≤ κ) (hδ : 0 ≤ δ) (h : 1 - δ ≤ ∑ a ∈ s, f a) :
    ∃ t ⊆ s, ∑ a ∈ t, f a ≤ 1 ∧ 1 - δ - κ ≤ ∑ a ∈ t, f a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp, by simp at h ⊢; linarith⟩
  | insert a s ha ih =>
    by_cases h1 : ∑ b ∈ insert a s, f b ≤ 1
    · exact ⟨_, Subset.rfl, h1, by linarith⟩
    · by_cases h2 : 1 - δ ≤ ∑ b ∈ s, f b
      · obtain ⟨t, h3, h4⟩ := ih (fun b hb => hf b (mem_insert_of_mem hb))
          (fun b hb => hκ b (mem_insert_of_mem hb)) h2
        exact ⟨t, h3.trans (subset_insert _ _), h4⟩
      · refine ⟨s, subset_insert _ _, by linarith, ?_⟩
        rw [sum_insert ha] at h1
        have := hκ a (mem_insert_self _ _)
        linarith

/-- Loads may differ, and each cop has its own set of allowed moves. -/
theorem turn_sharp {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (L : ℕ) : ∃ κ₀ > (0 : ℝ),
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (K : ℕ) (P : Fin K → V) (W : Fin K → V → ℝ)
      (X : Finset V) (ok : Fin K → V → Prop) (δ : V → ℝ) (κ : ℝ), κ ≤ κ₀ → (∀ u, 0 ≤ δ u) → 0 ≤ κ →
      (∀ i q, 0 ≤ W i q) → (∀ i, ∑ q, W i q = 1) → (∀ i q, W i q ≠ 0 → G.Adj (P i) q) →
      (∀ i q, ok i q → #(X.filter fun u => G.Adj q u) ≤ L) →
      (∀ u ∈ X, 1 - δ u ≤ ∑ i, ∑ q, if P i ≠ u ∧ ok i q ∧ G.Adj q u then W i q else 0) →
      (∀ i, ∀ u ∈ X, P i ≠ u → ∑ q, (if G.Adj q u then W i q else 0) ≤ κ) →
      (∀ u ∈ X, ∀ v ∈ X, u ≠ v →
        ∑ i, ∑ q, (if G.Adj q u ∧ G.Adj q v then W i q else 0) ≤ κ) →
      ∃ f : Fin K → V, (∀ i, Cops.Step G (P i) (f i)) ∧
        (#(X.filter fun u => ∀ i, ¬ (ok i (f i) ∧ G.Adj (f i) u)) : ℝ)
          ≤ 6 * ε * #X + (1 + ε) * ∑ u ∈ X, (δ u + κ) := by
  obtain ⟨κ₀, hκ₀, main⟩ := exists_matching_sharp hε hε1 (L + 1)
  refine ⟨κ₀, hκ₀, ?_⟩
  intro V _ G K P W X ok δ κ hκκ hδ hκ0 hW0 hW1 hWadj hok hT hp1 hp2
  -- the pairs that may cover `u`
  let R₀ : V → Finset (Fin K × V) := fun u =>
    univ.filter fun x => P x.1 ≠ u ∧ ok x.1 x.2 ∧ G.Adj x.2 u ∧ W x.1 x.2 ≠ 0
  have hR₀ : ∀ u ∈ X, 1 - δ u ≤ ∑ x ∈ R₀ u, W x.1 x.2 := by
    intro u hu
    refine (hT u hu).trans (le_of_eq ?_)
    rw [← Fintype.sum_prod_type' (fun i q => if P i ≠ u ∧ ok i q ∧ G.Adj q u then W i q else 0),
      sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : W x.1 x.2 = 0 <;> simp [h]
  have hsingle : ∀ u ∈ X, ∀ x ∈ R₀ u, W x.1 x.2 ≤ κ := by
    intro u hu x hx
    simp only [R₀, mem_filter, mem_univ, true_and] at hx
    refine le_trans ?_ (hp1 x.1 u hu hx.1)
    have := single_le_sum (f := fun q => if G.Adj q u then W x.1 q else 0)
      (fun q _ => by split_ifs <;> [exact hW0 _ _; rfl]) (mem_univ x.2)
    simpa [hx.2.2.1] using this
  have hR : ∀ u, ∃ t ⊆ R₀ u, ∑ x ∈ t, W x.1 x.2 ≤ 1 ∧
      (u ∈ X → 1 - δ u - κ ≤ ∑ x ∈ t, W x.1 x.2) ∧ (u ∉ X → t = ∅) := by
    intro u
    by_cases hu : u ∈ X
    · obtain ⟨t, h1, h2, h3⟩ := trim (R₀ u) (fun x => W x.1 x.2) (fun x _ => hW0 _ _)
        (hsingle u hu) hκ0 (hδ u) (hR₀ u hu)
      exact ⟨t, h1, h2, fun _ => h3, fun h => absurd hu h⟩
    · exact ⟨∅, by simp, by simp, fun h => absurd h hu, fun _ => rfl⟩
  choose R hR1 hR2 hR3 hR4 using hR
  have hRX : ∀ u x, x ∈ R u → u ∈ X := by
    intro u x hx; by_contra h; rw [hR4 u h] at hx; simp at hx
  have hRm : ∀ u x, x ∈ R u → P x.1 ≠ u ∧ ok x.1 x.2 ∧ G.Adj x.2 u ∧ W x.1 x.2 ≠ 0 := by
    intro u x hx; simpa [R₀] using hR1 u hx
  -- the hypergraph
  let vs : (Fin K × V) ⊕ V → Finset (Fin K ⊕ V) := Sum.elim
    (fun x => insert (Sum.inl x.1) ((univ.filter fun u => x ∈ R u).map Function.Embedding.inr))
    (fun u => {Sum.inr u})
  let w : (Fin K × V) ⊕ V → ℝ := Sum.elim (fun x => W x.1 x.2) (fun u => 1 - ∑ x ∈ R u, W x.1 x.2)
  have hvl : ∀ x i, Sum.inl i ∈ vs (Sum.inl x) ↔ i = x.1 := by intro x i; simp [vs]
  have hvr : ∀ x u, Sum.inr u ∈ vs (Sum.inl x) ↔ x ∈ R u := by intro x u; simp [vs]
  have hvl' : ∀ u i, Sum.inl i ∉ vs (Sum.inr u) := by intro x i; simp [vs]
  have hvr' : ∀ v u, Sum.inr u ∈ vs (Sum.inr v) ↔ u = v := by intro x u; simp [vs]
  have hw0 : ∀ e, 0 ≤ w e := by
    rintro (x | u)
    · exact hW0 _ _
    · simp only [w, Sum.elim_inr]; linarith [hR2 u]
  have hsw : ∀ (p : (Fin K × V) ⊕ V → Prop) [DecidablePred p], ∑ e with p e, w e
      = (∑ i, ∑ q, if p (Sum.inl (i, q)) then W i q else 0)
        + ∑ u, if p (Sum.inr u) then 1 - ∑ x ∈ R u, W x.1 x.2 else 0 := by
    intro p _
    rw [sum_filter, Fintype.sum_sum_type]
    congr 1
    rw [← Fintype.sum_prod_type' (fun i q => if p (Sum.inl (i, q)) then W i q else 0)]
    rfl
  have H : Hyp vs w (L + 1) κ₀ := by
    refine ⟨?_, ?_, hw0, ?_, ?_⟩
    · rintro (x | u)
      · exact ⟨Sum.inl x.1, by simp [vs]⟩
      · exact ⟨Sum.inr u, by simp [vs]⟩
    · rintro (x | u)
      · refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        rw [card_map]
        by_cases hx : ok x.1 x.2
        · refine (card_le_card ?_).trans (hok x.1 x.2 hx)
          intro u hu
          simp only [mem_filter, mem_univ, true_and] at hu ⊢
          exact ⟨hRX u x hu, (hRm u x hu).2.2.1⟩
        · rw [card_eq_zero.2]
          · exact Nat.zero_le _
          · rw [filter_eq_empty_iff]; intro u _ hu; exact hx (hRm u x hu).2.1
      · simp [vs]
    · rintro (i | u)
      · rw [hsw (fun e => Sum.inl i ∈ vs e)]
        simp only [hvl, hvl', if_false, sum_const_zero, add_zero]
        rw [← hW1 i, sum_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
      · rw [hsw (fun e => Sum.inr u ∈ vs e)]
        simp only [hvr, hvr']
        rw [sum_ite_eq]
        have : ∑ i, ∑ q, (if (i, q) ∈ R u then W i q else 0) = ∑ x ∈ R u, W x.1 x.2 := by
          rw [← Fintype.sum_prod_type' (fun i q => if (i, q) ∈ R u then W i q else 0)]
          simp
        rw [this]; simp
    · have hlr : ∀ i u, ∑ e with Sum.inl i ∈ vs e ∧ Sum.inr u ∈ vs e, w e ≤ κ := by
        intro i u
        rw [hsw (fun e => Sum.inl i ∈ vs e ∧ Sum.inr u ∈ vs e)]
        simp only [hvl, hvl', hvr, false_and, if_false, sum_const_zero, add_zero]
        rw [sum_eq_single i (by intro j _ hj; simp [Ne.symm hj]) (by simp)]
        by_cases hu : u ∈ X ∧ P i ≠ u
        · refine le_trans (sum_le_sum fun q _ => ?_) (hp1 i u hu.1 hu.2)
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hRm u _ h1.2).2.2.1 h2
          · exact hW0 _ _
          · rfl
        · rw [sum_eq_zero]
          · exact hκ0
          · intro q _
            rw [if_neg]
            rintro ⟨_, h⟩
            exact hu ⟨hRX u _ h, (hRm u _ h).1⟩
      rintro (i | u) (j | v) huv
      · rw [hsw (fun e => Sum.inl i ∈ vs e ∧ Sum.inl j ∈ vs e)]
        simp only [hvl, hvl', false_and, if_false, sum_const_zero, add_zero]
        rw [sum_eq_zero]
        · exact hκ₀.le
        · intro l _; refine sum_eq_zero fun q _ => ?_
          rw [if_neg]; rintro ⟨h1, h2⟩; exact huv (by rw [h1, h2])
      · exact (hlr i v).trans hκκ
      · refine le_trans (le_of_eq ?_) ((hlr j u).trans hκκ)
        congr 1; ext e; simp only [mem_filter]; tauto
      · rw [hsw (fun e => Sum.inr u ∈ vs e ∧ Sum.inr v ∈ vs e)]
        have huv' : u ≠ v := fun h => huv (by rw [h])
        have h0 : ∑ x, (if Sum.inr u ∈ vs (Sum.inr x) ∧ Sum.inr v ∈ vs (Sum.inr x) then
            1 - ∑ y ∈ R x, W y.1 y.2 else 0) = 0 := by
          refine sum_eq_zero fun x _ => ?_
          rw [if_neg]; rw [hvr', hvr']; rintro ⟨h1, h2⟩; exact huv' (h1.trans h2.symm)
        rw [h0, add_zero]
        simp only [hvr]
        by_cases hu : u ∈ X ∧ v ∈ X
        · refine le_trans (sum_le_sum fun i _ => sum_le_sum fun q _ => ?_)
            ((hp2 u hu.1 v hu.2 huv').trans hκκ)
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd ⟨(hRm u _ h1.1).2.2.1, (hRm v _ h1.2).2.2.1⟩ h2
          · exact hW0 _ _
          · rfl
        · rw [sum_eq_zero]
          · exact hκ₀.le
          · intro i _; refine sum_eq_zero fun q _ => ?_
            rw [if_neg]; rintro ⟨h1, h2⟩; exact hu ⟨hRX u _ h1, hRX v _ h2⟩
  obtain ⟨M, hM1, hM2⟩ := main _ _ vs w H (X.map Function.Embedding.inr)
    (X.map Function.Embedding.inr)
  -- the moves
  let f : Fin K → V := fun i =>
    if h : ∃ q, Sum.inl (i, q) ∈ M ∧ W i q ≠ 0 then h.choose else P i
  have hf : ∀ i q, Sum.inl (i, q) ∈ M → W i q ≠ 0 → f i = q := by
    intro i q hq hq0
    have h : ∃ q, Sum.inl (i, q) ∈ M ∧ W i q ≠ 0 := ⟨q, hq, hq0⟩
    have h1 : f i = h.choose := by simp only [f]; rw [dif_pos h]
    rw [h1]
    by_contra hne
    have h2 := hM1 _ h.choose_spec.1 _ hq (by simpa using hne)
    rw [disjoint_left] at h2
    exact h2 ((hvl _ i).2 rfl) ((hvl _ i).2 rfl)
  refine ⟨f, ?_, ?_⟩
  · intro i
    by_cases h : ∃ q, Sum.inl (i, q) ∈ M ∧ W i q ≠ 0
    · have h1 := hf i _ h.choose_spec.1 h.choose_spec.2
      rw [h1]; exact Or.inr (hWadj _ _ h.choose_spec.2)
    · left; simp only [f]; rw [dif_neg h]
  · have h1 : X.filter (fun u => ∀ i, ¬ (ok i (f i) ∧ G.Adj (f i) u)) ⊆
        (X.filter fun u => ∀ e ∈ M, Sum.inr u ∉ vs e) ∪ X.filter fun u => Sum.inr u ∈ M := by
      intro u hu
      rw [mem_filter] at hu
      rw [mem_union, mem_filter, mem_filter]
      by_cases h : ∀ e ∈ M, Sum.inr u ∉ vs e
      · exact Or.inl ⟨hu.1, h⟩
      · right
        push_neg at h
        obtain ⟨e, he, hue⟩ := h
        rcases e with ⟨i, q⟩ | v
        · rw [hvr] at hue
          have h3 := hRm u _ hue
          have := hf i q he h3.2.2.2
          exact absurd ⟨this.symm ▸ h3.2.1, this.symm ▸ h3.2.2.1⟩ (hu.2 i)
        · rw [hvr'] at hue; subst hue; exact ⟨hu.1, he⟩
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : #((X.map Function.Embedding.inr).filter fun v => ∀ e ∈ M, v ∉ vs e)
        = #(X.filter fun u => ∀ e ∈ M, (Sum.inr u : Fin K ⊕ V) ∉ vs e) := by
      rw [filter_map, card_map]; rfl
    have h4 : #((X.map (Function.Embedding.inr : V ↪ (Fin K × V) ⊕ V)) ∩ M)
        = #(X.filter fun u => (Sum.inr u : (Fin K × V) ⊕ V) ∈ M) := by
      rw [← filter_mem_eq_inter, filter_map, card_map]; rfl
    rw [h3, h4, sum_map, card_map] at hM2
    have h5 : ∑ u ∈ X, w (Function.Embedding.inr u) ≤ ∑ u ∈ X, (δ u + κ) := by
      refine sum_le_sum fun u hu => ?_
      have := hR3 u hu
      show 1 - ∑ x ∈ R u, W x.1 x.2 ≤ _
      linarith
    have h6 : (#(X.filter fun u => ∀ i, ¬ (ok i (f i) ∧ G.Adj (f i) u)) : ℝ) ≤
        #(X.filter fun u => ∀ e ∈ M, (Sum.inr u : Fin K ⊕ V) ∉ vs e)
        + #(X.filter fun u => (Sum.inr u : (Fin K × V) ⊕ V) ∈ M) := by exact_mod_cast h2
    nlinarith

theorem turn {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (L : ℕ) : ∃ κ₀ > (0 : ℝ),
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (K : ℕ) (P : Fin K → V) (W : Fin K → V → ℝ)
      (X : Finset V) (ok : V → Prop) (δ κ : ℝ), κ ≤ κ₀ → 0 ≤ δ → 0 ≤ κ →
      (∀ i q, 0 ≤ W i q) → (∀ i, ∑ q, W i q = 1) → (∀ i q, W i q ≠ 0 → G.Adj (P i) q) →
      (∀ q, ok q → #(X.filter fun u => G.Adj q u) ≤ L) →
      (∀ u ∈ X, 1 - δ ≤ ∑ i, ∑ q, if P i ≠ u ∧ ok q ∧ G.Adj q u then W i q else 0) →
      (∀ i, ∀ u ∈ X, P i ≠ u → ∑ q, (if G.Adj q u then W i q else 0) ≤ κ) →
      (∀ u ∈ X, ∀ v ∈ X, u ≠ v →
        ∑ i, ∑ q, (if G.Adj q u ∧ G.Adj q v then W i q else 0) ≤ κ) →
      ∃ f : Fin K → V, (∀ i, Cops.Step G (P i) (f i)) ∧
        (#(X.filter fun u => ∀ i, ¬ G.Adj (f i) u) : ℝ) ≤ (6 * ε + 2 * (δ + κ)) * #X := by
  obtain ⟨κ₀, hκ₀, h⟩ := turn_sharp hε hε1 L
  refine ⟨κ₀, hκ₀, ?_⟩
  intro V _ G K P W X ok δ κ hκκ hδ hκ0 hW0 hW1 hWadj hok hT hp1 hp2
  obtain ⟨f, h1, h2⟩ := h V G K P W X (fun _ => ok) (fun _ => δ) κ hκκ (fun _ => hδ) hκ0 hW0 hW1
    hWadj (fun _ => hok) hT hp1 hp2
  refine ⟨f, h1, ?_⟩
  have h3 : (#(X.filter fun u => ∀ i, ¬ G.Adj (f i) u) : ℝ)
      ≤ #(X.filter fun u => ∀ i, ¬ (ok (f i) ∧ G.Adj (f i) u)) := by
    exact_mod_cast card_le_card fun u hu => by
      rw [mem_filter] at hu ⊢
      exact ⟨hu.1, fun i h4 => hu.2 i h4.2⟩
  rw [sum_const, nsmul_eq_mul] at h2
  have h4 : (0 : ℝ) ≤ #X * (δ + κ) := by positivity
  nlinarith

end Nib
