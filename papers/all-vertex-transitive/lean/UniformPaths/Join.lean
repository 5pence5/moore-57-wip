import Mathlib

/-!
# Joining pieces along a closed tour

The vertices are divided into pieces. A closed tour of the pieces that uses each piece only a few
times is turned into a Hamilton cycle, by paths that cover each piece.
-/

open Finset Classical

namespace UniformPaths

section ham

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma ham_of_path {a b : V} (p : G.Walk a b) (hp : p.IsPath) (cov : ∀ v, v ∈ p.support)
    (e : G.Adj b a) (h3 : 3 ≤ Fintype.card V) : G.IsHamiltonian := by
  intro _
  have hlen : p.support.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hp.support_nodup, ← card_univ]
    congr 1; ext v; simp [cov v]
  have hl : 2 ≤ p.length := by rw [SimpleGraph.Walk.length_support] at hlen; omega
  refine ⟨b, .cons e p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨?_, fun v => ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hp, fun hmem => ?_⟩
    cases p with
    | nil => simp at hl
    | cons h q =>
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      rcases hmem with h1 | h1
      · rw [Sym2.eq_iff] at h1
        rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact e.ne rfl
        · have := SimpleGraph.Walk.isPath_iff_nil.1 hp.1
          have := SimpleGraph.Walk.length_eq_zero_iff.2 this
          rw [SimpleGraph.Walk.length_cons] at hl; omega
      · exact hp.2 (q.snd_mem_support_of_mem_edges h1)
  · rw [SimpleGraph.Walk.support_cons, List.tail_cons]
    exact List.count_eq_one_of_mem hp.support_nodup (cov v)

lemma ham_of_list (l : List V) (ch : l.IsChain G.Adj) (nd : l.Nodup) (cov : ∀ v, v ∈ l) {a b : V}
    (ha : l.head? = some a) (hb : l.getLast? = some b) (e : G.Adj b a) (h3 : 3 ≤ Fintype.card V) :
    G.IsHamiltonian := by
  have hne : l ≠ [] := by rintro rfl; simp at ha
  have ha' : l.head hne = a := by rw [List.head?_eq_some_head hne] at ha; simpa using ha
  have hb' : l.getLast hne = b := by rw [List.getLast?_eq_some_getLast hne] at hb; simpa using hb
  refine ham_of_path (.ofSupport l hne ch) ?_ ?_ (by rw [ha', hb']; exact e) h3
  · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_ofSupport]; exact nd
  · intro v; rw [SimpleGraph.Walk.support_ofSupport]; exact cov v

end ham

/-- A closed tour that visits `u` at most once more than the number of its neighbours. -/
lemma tour {Q : Type*} [Fintype Q] (R : Q → Q → Prop) (hR : ∀ u v, R u v → R v u) (q₀ : Q)
    (conn : ∀ X : Finset Q, q₀ ∈ X → X ≠ univ → ∃ u ∈ X, ∃ v, v ∉ X ∧ R u v) :
    ∃ W : List Q, W.IsChain R ∧ W.head? = some q₀ ∧ W.getLast? = some q₀ ∧ (∀ u, u ∈ W) ∧
      ∀ u, W.count u ≤ 1 + #{v | R u v} := by
  have key : ∀ m, 1 ≤ m → m ≤ Fintype.card Q → ∃ (X : Finset Q) (W : List Q), #X = m ∧ q₀ ∈ X ∧
      W.IsChain R ∧ W.head? = some q₀ ∧ W.getLast? = some q₀ ∧ (∀ u, u ∈ W ↔ u ∈ X) ∧
      ∀ u, W.count u ≤ 1 + #{v ∈ X | R u v} := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      refine ⟨{q₀}, [q₀], by simp, by simp, by simp, by simp, by simp, by simp, fun u => ?_⟩
      exact (List.count_le_length).trans (by simp)
    | succ m hm ih =>
      intro hle
      obtain ⟨X, W, hX, hq, ch, hh, hl, hmem, hc⟩ := ih (by omega)
      obtain ⟨u, hu, v, hv, huv⟩ := conn X hq (by
        rintro rfl; rw [card_univ] at hX; omega)
      obtain ⟨A, B, rfl⟩ := List.append_of_mem ((hmem u).2 hu)
      have hvW : v ∉ A ++ u :: B := fun h => hv ((hmem v).1 h)
      refine ⟨insert v X, A ++ u :: v :: u :: B, by rw [card_insert_of_notMem hv, hX],
        mem_insert_of_mem hq, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.isChain_append] at ch ⊢
        refine ⟨ch.1, ?_, by simpa using ch.2.2⟩
        rw [List.isChain_cons_cons, List.isChain_cons_cons]
        exact ⟨huv, hR _ _ huv, ch.2.1⟩
      · rw [← hh]; cases A <;> simp
      · rw [← hl]
        rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
        simp [List.getLast?_cons_cons]
      · intro w
        rw [mem_insert, ← hmem]
        simp only [List.mem_append, List.mem_cons]; tauto
      · intro w
        have h1 := hc w
        have e1 : (A ++ u :: v :: u :: B).count w
            = (A ++ u :: B).count w + ((if v = w then 1 else 0) + if u = w then 1 else 0) := by
          simp only [List.count_append, List.count_cons, beq_iff_eq]; ring
        rw [e1]
        by_cases hvw : v = w
        · subst hvw
          have : (A ++ u :: B).count v = 0 := List.count_eq_zero.2 hvW
          have huv' : u ≠ v := by rintro rfl; exact hv hu
          rw [this]; simp [huv']
        · have h2 : #{z ∈ X | R w z} ≤ #{z ∈ insert v X | R w z} :=
            card_le_card (filter_subset_filter _ (subset_insert _ _))
          by_cases huw : u = w
          · subst huw
            have : #{z ∈ insert v X | R u z} = #{z ∈ X | R u z} + 1 := by
              rw [filter_insert, ite_eq_left huv, card_insert_of_notMem (by simp [hv])]
            simp only [hvw, ite_true, ite_false]; omega
          · simp only [hvw, huw, ite_false]; omega
  have : Nonempty Q := ⟨q₀⟩
  obtain ⟨X, W, hX, -, ch, hh, hl, hmem, hc⟩ := key (Fintype.card Q) Fintype.card_pos le_rfl
  have hXu : X = univ := (card_eq_iff_eq_univ X).1 hX
  subst hXu
  exact ⟨W, ch, hh, hl, fun u => (hmem u).2 (mem_univ u), hc⟩

/-- Lists `P i` in `H`, from `s i` to `e i`, that together contain every vertex exactly once. -/
structure Covers {W ι : Type*} (H : SimpleGraph W) (s e : ι → W) (P : ι → List W) : Prop where
  chain : ∀ i, (P i).IsChain H.Adj
  head : ∀ i, (P i).head? = some (s i)
  last : ∀ i, (P i).getLast? = some (e i)
  nodup : ∀ i, (P i).Nodup
  disj : ∀ i j v, v ∈ P i → v ∈ P j → i = j
  cover : ∀ v, ∃ i, v ∈ P i

section join

variable {V Q : Type*} [Fintype V] {G : SimpleGraph V} (π : V → Q) (B : ℕ → Q) (L : ℕ)

omit [Fintype V] in
/-- Choose one edge for each step of the tour, no two with a common vertex. -/
lemma connectors {N : Type*} [Fintype N] (c : ℕ) (hc : ∀ q, #{j ∈ range (L + 1) | B j = q} ≤ c)
    (f g : ℕ → N → V) (hf : ∀ j, j < L → Function.Injective (f j))
    (hg : ∀ j, j < L → Function.Injective (g j)) (pf : ∀ j, j < L → ∀ n, π (f j n) = B j)
    (pg : ∀ j, j < L → ∀ n, π (g j n) = B (j + 1))
    (adj : ∀ j, j < L → ∀ n, G.Adj (f j n) (g j n)) (hN : 4 * c < Fintype.card N) :
    ∃ x y : ℕ → V, (∀ j, j < L → π (x j) = B j ∧ π (y j) = B (j + 1) ∧ G.Adj (x j) (y j)) ∧
      (∀ i j, i < L → j < L → x i = x j → i = j) ∧ (∀ i j, i < L → j < L → y i = y j → i = j) ∧
      ∀ i j, i < L → j < L → x i ≠ y j := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
    exact ⟨fun _ => f 0 (Classical.arbitrary N), fun _ => f 0 (Classical.arbitrary N), by simp⟩
  suffices key : ∀ m, m ≤ L → ∃ x y : ℕ → V,
      (∀ j, j < m → π (x j) = B j ∧ π (y j) = B (j + 1) ∧ G.Adj (x j) (y j)) ∧
      (∀ i j, i < m → j < m → x i = x j → i = j) ∧ (∀ i j, i < m → j < m → y i = y j → i = j) ∧
      ∀ i j, i < m → j < m → x i ≠ y j from key L le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    have : Nonempty N := Fintype.card_pos_iff.1 (by omega)
    exact ⟨fun _ => f 0 (Classical.arbitrary N), fun _ => f 0 (Classical.arbitrary N), by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨x, y, h1, h2, h3, h4⟩ := ih (by omega)
    set U : Finset V := (range m).image x ∪ (range m).image y with hU
    have small : ∀ q, #{u ∈ U | π u = q} ≤ 2 * c := by
      intro q
      have hsub : ({u ∈ U | π u = q} : Finset V) ⊆
          ({j ∈ range (L + 1) | B j = q} : Finset ℕ).image x ∪
          ({j ∈ range (L + 1) | B j = q} : Finset ℕ).image (fun j => y (j - 1)) := by
        intro u hu
        simp only [hU, mem_filter, mem_union, mem_image, mem_range] at hu ⊢
        obtain ⟨⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, hq⟩ := hu
        · exact Or.inl ⟨j, ⟨by omega, by rw [← (h1 j hj).1, hq]⟩, rfl⟩
        · exact Or.inr ⟨j + 1, ⟨by omega, by rw [← (h1 j hj).2.1, hq]⟩, by simp⟩
      calc _ ≤ _ := card_le_card hsub
        _ ≤ _ := card_union_le _ _
        _ ≤ c + c := add_le_add (card_image_le.trans (hc q)) (card_image_le.trans (hc q))
        _ = _ := by ring
    have bad : ∀ (F : N → V) (q : Q), Function.Injective F → (∀ n, π (F n) = q) →
        #{n | F n ∈ U} ≤ 2 * c := by
      intro F q hF hq
      refine le_trans ?_ (small q)
      rw [← card_image_of_injective _ hF]
      refine card_le_card fun u hu => ?_
      simp only [mem_image, mem_filter, mem_univ, true_and] at hu ⊢
      obtain ⟨n, hn, rfl⟩ := hu
      exact ⟨hn, hq n⟩
    obtain ⟨n, hn⟩ : ∃ n : N, n ∉ (univ.filter fun n => f m n ∈ U) ∪
        univ.filter fun n => g m n ∈ U := by
      by_contra hcon
      push Not at hcon
      have h5 : Fintype.card N ≤ #((univ.filter fun n => f m n ∈ U) ∪
          univ.filter fun n => g m n ∈ U) := by
        rw [← card_univ]; exact card_le_card fun n _ => hcon n
      have h6 := card_union_le ({n | f m n ∈ U} : Finset N) ({n | g m n ∈ U} : Finset N)
      have h7 := bad (f m) _ (hf m (by omega)) (pf m (by omega))
      have h8 := bad (g m) _ (hg m (by omega)) (pg m (by omega))
      omega
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at hn
    have ux : ∀ j, j < m → x j ∈ U := fun j hj =>
      mem_union_left _ (mem_image_of_mem _ (mem_range.2 hj))
    have uy : ∀ j, j < m → y j ∈ U := fun j hj =>
      mem_union_right _ (mem_image_of_mem _ (mem_range.2 hj))
    refine ⟨Function.update x m (f m n), Function.update y m (g m n), ?_, ?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · simpa [Function.update_of_ne hj.ne] using h1 j hj
      · simp [pf j (by omega), pg j (by omega), adj j (by omega)]
    · intro i j hi hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · simpa [Function.update_of_ne hi.ne, Function.update_of_ne hj.ne] using h2 i j hi hj
      · simp only [Function.update_of_ne hi.ne, Function.update_self]
        intro e; exact absurd (e ▸ ux i hi) hn.1
      · simp only [Function.update_of_ne hj.ne, Function.update_self]
        intro e; exact absurd (e ▸ ux j hj) hn.1
      · simp
    · intro i j hi hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · simpa [Function.update_of_ne hi.ne, Function.update_of_ne hj.ne] using h3 i j hi hj
      · simp only [Function.update_of_ne hi.ne, Function.update_self]
        intro e; exact absurd (e ▸ uy i hi) hn.2
      · simp only [Function.update_of_ne hj.ne, Function.update_self]
        intro e; exact absurd (e ▸ uy j hj) hn.2
      · simp
    · intro i j hi hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · simpa [Function.update_of_ne hi.ne, Function.update_of_ne hj.ne] using h4 i j hi hj
      · simp only [Function.update_of_ne hi.ne, Function.update_self]
        intro e; exact absurd (e ▸ ux i hi) hn.2
      · simp only [Function.update_of_ne hj.ne, Function.update_self]
        intro e; exact absurd (e.symm ▸ uy j hj) hn.1
      · simpa using (adj _ (by omega) n).ne

/-- **Joining.** `P j` runs from `s j` to `x j` inside the piece `B j`, and `x j` is adjacent to
`s (j+1)`, and the last one to `s 0`. -/
lemma join (hL : 0 < L) (s x : ℕ → V) (P : ℕ → List V) (h3 : 3 ≤ Fintype.card V)
    (chain : ∀ j, j < L → (P j).IsChain G.Adj) (head : ∀ j, j < L → (P j).head? = some (s j))
    (last : ∀ j, j < L → (P j).getLast? = some (x j)) (nodup : ∀ j, j < L → (P j).Nodup)
    (disj : ∀ i j, i < L → j < L → ∀ v, v ∈ P i → v ∈ P j → i = j)
    (cover : ∀ v, ∃ j, j < L ∧ v ∈ P j) (next : ∀ j, j + 1 < L → G.Adj (x j) (s (j + 1)))
    (close : G.Adj (x (L - 1)) (s 0)) : G.IsHamiltonian := by
  have hne : ∀ j, j < L → P j ≠ [] := by
    intro j hj h; have := head j hj; rw [h] at this; simp at this
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  refine ham_of_list (((List.range (M + 1)).map P).flatten) ?_ ?_ ?_ (a := s 0) (b := x M) ?_ ?_
    (by simpa using close) h3
  · rw [List.isChain_flatten]
    · constructor
      · intro l hl
        simp only [List.mem_map, List.mem_range] at hl
        obtain ⟨j, hj, rfl⟩ := hl
        exact chain j hj
      · rw [List.isChain_map, List.isChain_iff_getElem]
        intro i hi
        simp only [List.length_range] at hi
        simp only [List.getElem_range]
        intro u hu v hv
        rw [last i (by omega)] at hu
        rw [head (i + 1) (by omega)] at hv
        cases hu; cases hv
        exact next i hi
    · intro h
      simp only [List.mem_map, List.mem_range] at h
      obtain ⟨j, hj, e⟩ := h
      exact hne j hj e
  · rw [List.nodup_flatten]
    constructor
    · intro l hl
      simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨j, hj, rfl⟩ := hl
      exact nodup j hj
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := M + 1))
      intro i j hi hj hij v hv hv'
      exact hij (disj i j (List.mem_range.1 hi) (List.mem_range.1 hj) v hv hv')
  · intro v
    obtain ⟨j, hj, hv⟩ := cover v
    rw [List.mem_flatten]
    exact ⟨P j, List.mem_map_of_mem (List.mem_range.2 hj), hv⟩
  · rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.head?_append,
      head 0 (by omega)]; rfl
  · rw [List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [List.getLast?_append, last M (by omega)]; rfl

end join

end UniformPaths
