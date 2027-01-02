import Mathlib

/-!
# Paths through all vertices of a graph with large degrees

If `deg x + deg y ≥ N + 1` for all non-adjacent `x ≠ y` in a graph on `N` vertices, any two vertices
are the ends of a path through all vertices (Ore 1963).
-/

open Finset Classical

namespace CB

variable {W : Type*} [Fintype W]

/-- Turning round the middle part of a path. -/
lemma chain_turn {K : SimpleGraph W} {X M Y : List W} {x m m' y : W}
    (h : (X ++ M ++ Y).IsChain fun a b => K.Adj a b ∨ (a = x ∧ b = m) ∨ (a = m' ∧ b = y))
    (hnd : (X ++ M ++ Y).Nodup)
    (hX : X.getLast? = some x) (hM : M.head? = some m) (hM' : M.getLast? = some m')
    (hY : Y.head? = some y) (h1 : K.Adj x m') (h2 : K.Adj m y) :
    (X ++ M.reverse ++ Y).IsChain K.Adj := by
  have memX : x ∈ X := List.mem_of_getLast? hX
  have memY : y ∈ Y := List.mem_of_head? hY
  have memM : m ∈ M := List.mem_of_head? hM
  have memM' : m' ∈ M := List.mem_of_getLast? hM'
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨n1, n2, n3⟩, n4, n5⟩ := hnd
  rw [List.isChain_append, List.isChain_append] at h
  obtain ⟨⟨c1, c2, -⟩, c3, -⟩ := h
  have k1 : X.IsChain K.Adj := by
    refine List.IsChain.imp_of_mem_imp ?_ c1
    intro a b ha hb h
    rcases h with h | ⟨-, rfl⟩ | ⟨rfl, -⟩
    · exact h
    · exact absurd rfl (n3 _ hb _ memM)
    · exact absurd rfl (n3 _ ha _ memM')
  have k2 : M.IsChain K.Adj := by
    refine List.IsChain.imp_of_mem_imp ?_ c2
    intro a b ha hb h
    rcases h with h | ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact h
    · exact absurd rfl (n3 _ memX _ ha)
    · exact absurd rfl (n5 _ (List.mem_append_right _ hb) _ memY)
  have k3 : Y.IsChain K.Adj := by
    refine List.IsChain.imp_of_mem_imp ?_ c3
    intro a b ha hb h
    rcases h with h | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact h
    · exact absurd rfl (n5 _ (List.mem_append_left _ memX) _ ha)
    · exact absurd rfl (n5 _ (List.mem_append_right _ memM') _ ha)
  have k2' : M.reverse.IsChain K.Adj := by
    rw [List.isChain_reverse]; exact k2.imp fun _ _ h => h.symm
  rw [List.isChain_append, List.isChain_append]
  refine ⟨⟨k1, k2', ?_⟩, k3, ?_⟩
  · intro a ha b hb
    rw [hX] at ha; rw [List.head?_reverse, hM'] at hb
    cases ha; cases hb; exact h1
  · intro a ha b hb
    have : (X ++ M.reverse).getLast? = some m := by
      rw [List.getLast?_append, List.getLast?_reverse, hM]; rfl
    rw [this] at ha; rw [hY] at hb
    cases ha; cases hb; exact h2

/-- **Ore 1963.** -/
theorem ore_path (k : ℕ) : ∀ (K : SimpleGraph W),
    #{e : W × W | ¬ K.Adj e.1 e.2} ≤ k →
    (∀ x y, x ≠ y → ¬ K.Adj x y →
      Fintype.card W + 1 ≤ #{z | K.Adj x z} + #{z | K.Adj y z}) →
    ∀ s e, s ≠ e → ∃ l : List W, l.IsChain K.Adj ∧ l.head? = some s ∧ l.getLast? = some e ∧
      l.Nodup ∧ ∀ w, w ∈ l := by
  induction k with
  | zero =>
    intro K hk _ s e hse
    have := (filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 hk))) (mem_univ (s, s))
    simp at this
  | succ k ih =>
  intro K hk hK s e hse
  by_cases hc : ∀ x y, x ≠ y → K.Adj x y
  · let R : Finset W := {w | w ≠ s ∧ w ≠ e}
    have nd : (s :: (R.toList ++ [e])).Nodup := by
      simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or, List.nodup_append]
      refine ⟨⟨by simp [R], hse⟩, R.nodup_toList, by simp, ?_⟩
      rintro w hw _ rfl rfl
      simp [R] at hw
    refine ⟨s :: (R.toList ++ [e]), (List.Pairwise.imp (fun h => hc _ _ h) nd).isChain, rfl, ?_,
      nd, ?_⟩
    · rw [← List.cons_append, List.getLast?_append]; simp
    · intro w; by_cases h1 : w = s <;> by_cases h2 : w = e <;> simp [R, h1, h2]
  push Not at hc
  obtain ⟨u, v, huv, hnuv⟩ := hc
  let K' : SimpleGraph W := K ⊔ SimpleGraph.edge u v
  have hK' : ∀ a b, K'.Adj a b ↔ K.Adj a b ∨ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
    intro a b
    simp only [K', SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact huv.symm
  have hle : K ≤ K' := le_sup_left
  have h1 : #{e : W × W | ¬ K'.Adj e.1 e.2} ≤ k := by
    have : #{e : W × W | ¬ K'.Adj e.1 e.2} < #{e : W × W | ¬ K.Adj e.1 e.2} := by
      refine card_lt_card ⟨fun e he => ?_, fun h => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at he ⊢
        exact fun h => he (hle h)
      · have := h (mem_filter.2 ⟨mem_univ (u, v), hnuv⟩)
        simp only [mem_filter, mem_univ, true_and] at this
        exact this ((hK' u v).2 (by simp))
    omega
  obtain ⟨l, l1, l2, l3, l4, l5⟩ := ih K' (by convert h1) (by
    intro x y hxy hn
    refine (hK x y hxy fun h => hn (hle h)).trans (Nat.add_le_add ?_ ?_) <;>
    · refine card_le_card fun z hz => ?_
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      exact hle hz) s e hse
  by_cases hl : l.IsChain K.Adj
  · exact ⟨l, hl, l2, l3, l4, l5⟩
  -- the new edge is used
  have hlen : l.length = Fintype.card W := by
    rw [← List.toFinset_card_of_nodup l4, ← card_univ]
    congr 1; ext w; simp [l5 w]
  obtain ⟨j, hj, hjn⟩ : ∃ j, ∃ h : j + 1 < l.length, ¬ K.Adj l[j] l[j + 1] := by
    by_contra hcon
    push Not at hcon
    exact hl (List.isChain_iff_getElem.2 hcon)
  have hjs := List.isChain_iff_getElem.1 l1 j hj
  have huse := ((hK' _ _).1 hjs).resolve_left hjn
  have hne : l[j] ≠ l[j + 1] := hjs.ne
  have hdeg := hK _ _ hne hjn
  set N := Fintype.card W with hN
  have inj : ∀ a b (ha : a < l.length) (hb : b < l.length), l[a] = l[b] → a = b :=
    fun a b ha hb h => (List.Nodup.getElem_inj_iff l4).1 h
  have other : ∀ i (h : i + 1 < l.length), i ≠ j → K.Adj l[i] l[i + 1] := by
    intro i hi hij
    refine ((hK' _ _).1 (List.isChain_iff_getElem.1 l1 i hi)).resolve_right fun h => ?_
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases huse with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hij (inj _ _ _ _ (h1.trans h3.symm))
    · have a := inj _ _ _ _ (h1.trans h4.symm)
      have b := inj _ _ _ _ (h2.trans h3.symm)
      omega
    · have a := inj _ _ _ _ (h1.trans h4.symm)
      have b := inj _ _ _ _ (h2.trans h3.symm)
      omega
    · exact hij (inj _ _ _ _ (h1.trans h3.symm))
  let d : W := s
  let A : Finset ℕ := {i ∈ range (N - 1) | i ≠ j ∧ K.Adj l[j] (l.getD i d)}
  let B : Finset ℕ := {i ∈ range (N - 1) | i ≠ j ∧ K.Adj l[j + 1] (l.getD (i + 1) d)}
  have gd : ∀ i (h : i < l.length), l.getD i d = l[i] := fun i h => by simp [h]
  have hA : #{z | K.Adj l[j] z} ≤ #A + 1 := by
    have : ({z | K.Adj l[j] z} : Finset W) ⊆ insert e (A.image fun i => l.getD i d) := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (l5 z)
      by_cases hi' : i = N - 1
      · refine mem_insert.2 (Or.inl ?_)
        rw [List.getLast?_eq_getElem?] at l3
        have : l[i]? = some e := by rw [hi', ← hlen]; exact l3
        rw [List.getElem?_eq_getElem hi] at this
        exact Option.some.inj this
      · refine mem_insert_of_mem (mem_image.2 ⟨i, ?_, gd i hi⟩)
        simp only [A, mem_filter, mem_range]
        refine ⟨by omega, ?_, by rw [gd i hi]; exact hz⟩
        rintro rfl; exact hz.ne rfl
    exact (card_le_card this).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have hB : #{z | K.Adj l[j + 1] z} ≤ #B + 1 := by
    have : ({z | K.Adj l[j + 1] z} : Finset W) ⊆
        insert l[0] (B.image fun i => l.getD (i + 1) d) := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (l5 z)
      rcases i with _ | i
      · exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_image.2 ⟨i, ?_, gd (i + 1) hi⟩)
        simp only [B, mem_filter, mem_range]
        refine ⟨by omega, ?_, by rw [gd _ hi]; exact hz⟩
        rintro rfl; exact hz.ne rfl
    exact (card_le_card this).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))
  have hAB : (A ∩ B).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h0
    have h1 := card_union_add_card_inter A B
    rw [h0, card_empty] at h1
    have h2 : A ∪ B ⊆ (range (N - 1)).erase j := by
      intro i hi
      simp only [A, B, mem_union, mem_filter] at hi
      rw [mem_erase]; tauto
    have h3 := card_le_card h2
    rw [card_erase_of_mem (mem_range.2 (by omega)), card_range] at h3
    omega
  obtain ⟨i, hi⟩ := hAB
  simp only [A, B, mem_inter, mem_filter, mem_range] at hi
  obtain ⟨⟨hi1, hij, hia⟩, -, -, hib⟩ := hi
  rw [gd i (by omega)] at hia
  rw [gd (i + 1) (by omega)] at hib
  -- `a < b` are `i` and `j` in order
  have turn : ∀ a b (hab : a < b) (hb : b + 1 < l.length),
      (∀ t (h : t + 1 < l.length), t ≠ a → t ≠ b → K.Adj l[t] l[t + 1]) →
      K.Adj l[a] l[b] → K.Adj l[a + 1] l[b + 1] →
      ∃ l : List W, l.IsChain K.Adj ∧ l.head? = some s ∧ l.getLast? = some e ∧
        l.Nodup ∧ ∀ w, w ∈ l := by
    intro a b hab hb hch e1 e2
    let X := l.take (a + 1)
    let M := (l.take (b + 1)).drop (a + 1)
    let Y := l.drop (b + 1)
    have hXM : X ++ M = l.take (b + 1) := by
      have := List.take_append_drop (a + 1) (l.take (b + 1))
      rwa [List.take_take, min_eq_left (by omega)] at this
    have hl' : X ++ M ++ Y = l := by rw [hXM]; exact List.take_append_drop _ _
    have hp : (X ++ M.reverse ++ Y).Perm l := by
      conv_rhs => rw [← hl']
      exact ((List.reverse_perm M).append_left X).append_right Y
    have hXl : X.getLast? = some l[a] := by
      simp only [X]
      rw [List.getLast?_take]; simp [show a < l.length by omega]
    have hXne : X ≠ [] := by rintro h; rw [h] at hXl; simp at hXl
    have hYl : Y.head? = some l[b + 1] := by simp [Y, hb]
    have hYne : Y ≠ [] := by rintro h; rw [h] at hYl; simp at hYl
    refine ⟨X ++ M.reverse ++ Y, ?_, ?_, ?_, hp.nodup_iff.2 l4, fun w => hp.mem_iff.2 (l5 w)⟩
    · refine chain_turn (x := l[a]) (m := l[a + 1]) (m' := l[b]) (y := l[b + 1]) ?_ ?_ hXl ?_ ?_ hYl
        e1 e2
      · rw [hl', List.isChain_iff_getElem]
        intro t ht
        by_cases ta : t = a
        · subst ta; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        by_cases tb : t = b
        · subst tb; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        exact Or.inl (hch t ht ta tb)
      · rw [hl']; exact l4
      · simp only [M]; rw [List.head?_drop, List.getElem?_take]
        simp [hab, show a + 1 < l.length by omega]
      · simp only [M]; rw [List.getLast?_drop, List.getLast?_take]
        simp [show b < l.length by omega, show a < b by omega]
    · rw [List.append_assoc, List.head?_append_of_ne_nil _ hXne, ← l2]
      conv_rhs => rw [← hl', List.append_assoc, List.head?_append_of_ne_nil _ hXne]
    · rw [List.getLast?_append_of_ne_nil _ hYne, ← l3]
      conv_rhs => rw [← hl', List.getLast?_append_of_ne_nil _ hYne]
  rcases lt_or_gt_of_ne hij with h | h
  · exact turn i j h hj (fun t ht _ h2 => other t ht h2) hia.symm hib.symm
  · exact turn j i h (by omega) (fun t ht h1 _ => other t ht h1) hia hib

end CB
