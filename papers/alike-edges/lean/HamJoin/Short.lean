import HamJoin.Gap
import HamExp.Connect

/-! Short disjoint paths for given pairs of vertices in a graph which expands. -/
open Finset Classical
namespace HamJoin
open UniformPaths HamExp
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] {G : SimpleGraph V} {d : ℕ} {γ : ℝ}

lemma cut_eq (S : Finset V) : edgeSum G (fun x y => if x ∈ S ∧ y ∉ S then (1:ℝ) else 0) =
    ∑ x ∈ S, (dg G x (univ \ S) : ℝ) := by
  unfold edgeSum
  rw [← sum_subset (subset_univ S) fun x _ hx => by simp [hx]]
  refine sum_congr rfl fun x hx => ?_
  unfold dg
  rw [card_eq_sum_ones, sum_filter]; push_cast
  rw [← sum_subset (subset_univ (univ \ S)) fun y _ hy => by
    have : y ∈ S := by simpa using hy
    simp [this]]
  refine sum_congr rfl fun y hy => ?_
  have : y ∉ S := by simpa using hy
  simp [this, hx]

lemma expand34 (hγ : 0 ≤ γ) (hE : Expands G d γ) (S : Finset V) (hS : 4 * #S ≤ 3 * #(univ : Finset V)) :
    γ * d / 3 * #S ≤ ∑ x ∈ S, (dg G x (univ \ S) : ℝ) := by
  have h0 : 0 ≤ γ * d * #S := by positivity
  by_cases h : 3 * #S ≤ 2 * Fintype.card V
  · have := hE S h; rw [cut_eq] at this; linarith
  · have hc := card_add_card_compl S
    rw [card_univ] at hS
    have h1 := hE Sᶜ (by omega)
    rw [cut_eq, ← compl_eq_univ_sdiff, compl_compl] at h1
    have h2 : ∑ x ∈ Sᶜ, (dg G x S : ℝ) = ∑ x ∈ S, (dg G x (univ \ S) : ℝ) := by
      rw [← compl_eq_univ_sdiff]; exact_mod_cast sum_dg_comm G Sᶜ S
    rw [h2] at h1
    have h3 : (#S : ℝ) ≤ 3 * #Sᶜ := by exact_mod_cast (by omega : #S ≤ 3 * #Sᶜ)
    have h4 : γ * d * #S ≤ γ * d * (3 * #Sᶜ) := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith

/-- the list `a, …, b` is a path of `G` -/
structure IsP (G : SimpleGraph V) (a b : V) (l : List V) : Prop where
  chain : l.IsChain G.Adj
  head : l.head? = some a
  last : l.getLast? = some b
  nodup : l.Nodup

lemma one_path {U : Finset V} {a b : V} {n : ℕ} (hd : 0 < d) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hdeg : ∀ v, dg G v univ ≤ d ∧ d ≤ 2 * dg G v univ) (hE : Expands G d γ)
    (haU : a ∈ U) (hbU : b ∈ U) (hab : a ≠ b)
    (hU : 1000 * (#U : ℝ) ≤ γ * d) (hn : (Fintype.card V : ℝ) < 2 * (1 + γ / 6) ^ n) :
    ∃ l, IsP G a b l ∧ l.length ≤ 2 * n + 3 ∧ ∀ v ∈ l, v = a ∨ v = b ∨ v ∉ U := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hNr : (d:ℝ) ≤ 2 * Fintype.card V := by
    have h2 : dg G a univ ≤ #(univ : Finset V) := card_le_card (filter_subset _ _)
    have h3 := (hdeg a).2
    rw [card_univ] at h2
    exact_mod_cast (by omega : d ≤ 2 * Fintype.card V)
  have hκ : 2 * (d:ℝ) / (γ * d / 3) = 6 / γ := by field_simp; norm_num
  have h7 : 1 + 6 / γ ≤ 7 / γ := by
    have h1 : 1 ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
    have h2 : 7 / γ = 1 / γ + 6 / γ := by ring
    linarith
  have h8 : (1 + 6 / γ) * #U ≤ 7 / 1000 * d := by
    calc (1 + 6 / γ) * #U ≤ 7 / γ * #U := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = 7 / 1000 * (1000 * #U) / γ := by ring
      _ ≤ 7 / 1000 * (γ * d) / γ := by gcongr
      _ = _ := by field_simp
  have hde : ∀ v, (d:ℝ) / 2 ≤ dg G v univ := fun v => by
    have : (d:ℝ) ≤ 2 * dg G v univ := by exact_mod_cast (hdeg v).2
    linarith
  obtain ⟨_, _, x, y, hax, hyb, p, hp1, hp2⟩ := join_one G (R := univ) (U := U) (subset_univ _)
    (κ := γ * d / 3) (Δ := d) (d := d / 2) (τ := 2) (by positivity) hdr
    (fun S _ hS => expand34 hγ.le hE S hS) (fun v _ => by exact_mod_cast (hdeg v).1)
    ({()} : Finset Unit) (singleton_nonempty _) (fun _ => a) (fun _ => b) (fun _ _ => hde a) (fun _ _ => hde b)
    (fun v _ => by
      have h1 : #(({()} : Finset Unit).filter fun _ => G.Adj v a) ≤ 1 := card_filter_le _ _
      have h2 : #(({()} : Finset Unit).filter fun _ => G.Adj v b) ≤ 1 := card_filter_le _ _
      have h1' : ((#(({()} : Finset Unit).filter fun _ => G.Adj v a) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h1
      have h2' : ((#(({()} : Finset Unit).filter fun _ => G.Adj v b) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h2
      linarith) (by norm_num)
    (by rw [hκ, card_univ]; linarith)
    (by rw [hκ, card_singleton]; push_cast; linarith) n
    (by
      have : γ * d / 3 / (2 * d) = γ / 6 := by field_simp; norm_num
      rw [this, card_univ]; exact hn)
  have hs : ∀ v ∈ p.bypass.support, v ∉ U := fun v hv =>
    (mem_sdiff.1 (hp2 v (p.support_bypass_subset_support hv))).2
  let w := SimpleGraph.Walk.cons hax (p.bypass.concat hyb)
  have ew : w.support = a :: (p.bypass.support ++ [b]) := by
    simp [w, SimpleGraph.Walk.support_concat]
  refine ⟨w.support, ⟨w.isChain_adj_support, by rw [ew]; rfl, ?_, ?_⟩, ?_, fun v hv => ?_⟩
  · rw [ew, ← List.cons_append, List.getLast?_append]; rfl
  · rw [ew, List.nodup_cons, List.nodup_append]
    refine ⟨fun h => ?_, p.bypass_isPath.support_nodup, by simp, fun u hu v hv h => ?_⟩
    · rcases List.mem_append.1 h with h | h
      · exact hs _ h haU
      · exact hab (List.mem_singleton.1 h)
    · rw [List.mem_singleton.1 hv] at h; exact hs _ hu (h ▸ hbU)
  · rw [ew]
    have := p.length_bypass_le_length
    simp only [List.length_cons, List.length_append, SimpleGraph.Walk.length_support, List.length_nil]
    omega
  · rw [ew, List.mem_cons, List.mem_append, List.mem_singleton] at hv
    rcases hv with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (hs v h))
    · exact Or.inr (Or.inl h)

theorem short_paths {ι : Type} [Fintype ι] {s e : ι → V} {n : ℕ} (hd : 0 < d) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hdeg : ∀ v, dg G v univ ≤ d ∧ d ≤ 2 * dg G v univ) (hE : Expands G d γ)
    (hs : Function.Injective s) (he : Function.Injective e) (hse : ∀ i j, s i ≠ e j)
    (hq : 1000 * ((Fintype.card ι * (2 * n + 5) : ℕ) : ℝ) ≤ γ * d)
    (hn : (Fintype.card V : ℝ) < 2 * (1 + γ / 6) ^ n) (I : Finset ι) :
    ∃ P : ι → List V, (∀ i ∈ I, IsP G (s i) (e i) (P i) ∧ (P i).length ≤ 2 * n + 3) ∧
      (∀ i ∈ I, ∀ j ∈ I, ∀ v, v ∈ P i → v ∈ P j → i = j) ∧
      (∀ i ∈ I, ∀ j, s j ∈ P i → i = j) ∧ (∀ i ∈ I, ∀ j, e j ∈ P i → i = j) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => [], by simp⟩
  | insert i I hi ih =>
    obtain ⟨P, h1, h2, h3, h4⟩ := ih
    let U : Finset V := (univ.image s ∪ univ.image e) ∪ I.biUnion fun j => (P j).toFinset
    have hU : #U ≤ Fintype.card ι * (2 * n + 5) := by
      have a1 : #(univ.image s) ≤ Fintype.card ι := card_image_le
      have a2 : #(univ.image e) ≤ Fintype.card ι := card_image_le
      have a3 : #(I.biUnion fun j => (P j).toFinset) ≤ #I * (2 * n + 3) :=
        card_biUnion_le_card_mul _ _ _ fun j hj => (List.toFinset_card_le _).trans (h1 j hj).2
      have a4 : #I ≤ Fintype.card ι := card_le_univ _
      have a5 := card_union_le (univ.image s ∪ univ.image e) (I.biUnion fun j => (P j).toFinset)
      have a6 := card_union_le (univ.image s) (univ.image e)
      have a7 : #I * (2 * n + 3) ≤ Fintype.card ι * (2 * n + 3) := Nat.mul_le_mul_right _ a4
      have a8 : Fintype.card ι * (2 * n + 5) = Fintype.card ι * (2 * n + 3) + 2 * Fintype.card ι := by ring
      change #((univ.image s ∪ univ.image e) ∪ I.biUnion fun j => (P j).toFinset) ≤ _
      omega
    have sU : ∀ j, s j ∈ U := fun j => mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
    have eU : ∀ j, e j ∈ U := fun j => mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    have pU : ∀ j ∈ I, ∀ v ∈ P j, v ∈ U := fun j hj v hv =>
      mem_union_right _ (mem_biUnion.2 ⟨j, hj, List.mem_toFinset.2 hv⟩)
    obtain ⟨l, hl, hl2, hl3⟩ := one_path hd hγ hγ1 hdeg hE (sU i) (eU i) (hse i i) (by
      refine le_trans ?_ hq; gcongr) hn
    have lP : ∀ j ∈ I, ∀ v ∈ l, v ∉ P j := by
      intro j hj v hv hv'
      rcases hl3 v hv with rfl | rfl | h
      · exact hi (h3 j hj i hv' ▸ hj)
      · exact hi (h4 j hj i hv' ▸ hj)
      · exact h (pU j hj v hv')
    have ne : ∀ j ∈ I, j ≠ i := fun j hj h => hi (h ▸ hj)
    refine ⟨Function.update P i l, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]; exact ⟨hl, hl2⟩
      · rw [Function.update_of_ne (ne j hj)]; exact h1 j hj
    · intro j hj k hk v
      rcases mem_insert.1 hj with rfl | hj' <;> rcases mem_insert.1 hk with rfl | hk'
      · intros; rfl
      · rw [Function.update_self, Function.update_of_ne (ne k hk')]
        exact fun h h' => absurd h' (lP k hk' v h)
      · rw [Function.update_self, Function.update_of_ne (ne j hj')]
        exact fun h h' => absurd h (lP j hj' v h')
      · rw [Function.update_of_ne (ne j hj'), Function.update_of_ne (ne k hk')]; exact h2 j hj' k hk' v
    · intro j hj k
      rcases mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]; intro h
        rcases hl3 _ h with h | h | h
        · exact (hs h).symm
        · exact absurd h (hse _ _)
        · exact absurd (sU k) h
      · rw [Function.update_of_ne (ne j hj)]; exact h3 j hj k
    · intro j hj k
      rcases mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]; intro h
        rcases hl3 _ h with h | h | h
        · exact absurd h.symm (hse _ _)
        · exact (he h).symm
        · exact absurd (eU k) h
      · rw [Function.update_of_ne (ne j hj)]; exact h4 j hj k

end HamJoin
