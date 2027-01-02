import CB.Trail
import CB.Cross

/-!
# Graphs whose edges are covered by overlapping cliques

**Theorem.** Let the edges of a graph be covered by a family of at least two cliques, and let `κ`
vertices be needed to separate the graph. If the sum of `1 / min (|C|, κ)` over the cliques `C` at a
vertex is at most `1/2` for every vertex, the graph has a Hamilton cycle. No symmetry is assumed.
-/

open Finset Classical Submodule UniformPaths

namespace CB

section steps

variable {E P : Type*} {p q : E → P}

lemma Tr.first {a b : P} {l : List (E × Bool)} (h : Tr p q a b l) (hl : 0 < l.length) :
    src p q l[0] = a := by
  cases l with
  | nil => simp at hl
  | cons d l => exact h.1

lemma Tr.step {a b : P} {l : List (E × Bool)} (h : Tr p q a b l) :
    ∀ j (hj : j + 1 < l.length), tgt p q (l[j]'(by omega)) = src p q l[j + 1] := by
  induction l generalizing a with
  | nil => intro j hj; simp at hj
  | cons d l ih =>
    intro j hj
    rcases j with _ | j
    · have := Tr.first h.2 (by simpa using hj); simpa using this.symm
    · simpa using ih h.2 j (by simpa using hj)

lemma Tr.final {a b : P} {l : List (E × Bool)} (h : Tr p q a b l) :
    ∀ (hl : 0 < l.length), tgt p q (l[l.length - 1]'(by omega)) = b := by
  induction l generalizing a with
  | nil => intro hl; simp at hl
  | cons d l ih =>
    intro hl
    rcases l with _ | ⟨d', l⟩
    · exact h.2
    · simpa using ih h.2 (by simp)

end steps

variable {V C : Type} [Fintype V] [Fintype C]

/-- A vertex and two different cliques that contain it. -/
abbrev Link (mem : V → C → Prop) := {e : V × C × C // mem e.1 e.2.1 ∧ mem e.1 e.2.2 ∧ e.2.1 ≠ e.2.2}

/-- A closed trail through all cliques, along different vertices, gives a Hamilton cycle. -/
lemma ham_of_trail (G : SimpleGraph V) (mem : V → C → Prop)
    (clique : ∀ v w c, mem v c → mem w c → v ≠ w → G.Adj v w) (every : ∀ v, ∃ c, mem v c)
    (h3 : 3 ≤ Fintype.card V) (q₀ : C) (l : List (Link mem × Bool)) (hl : l ≠ [])
    (tr : Tr (fun e : Link mem => e.1.2.1) (fun e => e.1.2.2) q₀ q₀ l)
    (nd : (l.map fun d => d.1.1.1).Nodup)
    (cov : ∀ c, ∃ d ∈ l, src (fun e : Link mem => e.1.2.1) (fun e => e.1.2.2) d = c) :
    G.IsHamiltonian := by
  set L := l.length with hL
  have hLpos : 0 < L := List.length_pos_iff.2 hl
  let d₀ := l[0]
  let d : ℕ → Link mem × Bool := fun j => l.getD j d₀
  have hd : ∀ j (h : j < L), d j = l[j] := fun j h => by simp [d, hL ▸ h]
  let v : ℕ → V := fun j => (d j).1.1.1
  let B : ℕ → C := fun j => tgt (fun e : Link mem => e.1.2.1) (fun e => e.1.2.2) (d j)
  let A : ℕ → C := fun j => src (fun e : Link mem => e.1.2.1) (fun e => e.1.2.2) (d j)
  have mA : ∀ j, mem (v j) (A j) := by
    intro j; simp only [v, A, src]; split_ifs
    · exact (d j).1.2.1
    · exact (d j).1.2.2.1
  have mB : ∀ j, mem (v j) (B j) := by
    intro j; simp only [v, B, tgt]; split_ifs
    · exact (d j).1.2.2.1
    · exact (d j).1.2.1
  have hAB : ∀ j, A j ≠ B j := by
    intro j; simp only [A, B, src, tgt]; split_ifs
    · exact (d j).1.2.2.2
    · exact (d j).1.2.2.2.symm
  have step : ∀ j, j + 1 < L → B j = A (j + 1) := by
    intro j hj
    simp only [A, B]; rw [hd j (by omega), hd (j + 1) hj]; exact Tr.step tr j hj
  have first : A 0 = q₀ := by simp only [A]; rw [hd 0 hLpos]; exact Tr.first tr hLpos
  have final : B (L - 1) = q₀ := by
    simp only [B]; rw [hd (L - 1) (by omega)]; exact Tr.final tr hLpos
  have hL2 : 2 ≤ L := by
    by_contra h
    have : L = 1 := by omega
    rw [this] at final
    exact hAB 0 (first.trans final.symm)
  have vinj : ∀ i j, i < L → j < L → v i = v j → i = j := by
    intro i j hi hj h
    have h1 := List.Nodup.getElem_inj_iff nd (i := i) (j := j) (hi := by simpa using hi)
      (hj := by simpa using hj)
    apply h1.1
    simp only [v, hd i hi, hd j hj] at h
    simpa using h
  have covB : ∀ c, ∃ j, j < L ∧ B j = c := by
    intro c
    obtain ⟨e, he, rfl⟩ := cov c
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    rcases j with _ | j
    · refine ⟨L - 1, by omega, ?_⟩
      rw [final, ← first]; simp only [A]; rw [hd 0 hLpos]
    · refine ⟨j, by omega, ?_⟩
      rw [step j hj]; simp only [A]; rw [hd (j + 1) hj]
  -- the place of each further vertex
  have pl : ∀ w, ∃ j, j < L ∧ mem w (B j) := by
    intro w
    obtain ⟨c, hc⟩ := every w
    obtain ⟨j, hj, rfl⟩ := covB c
    exact ⟨j, hj, hc⟩
  choose τ hτ1 hτ2 using pl
  let R : ℕ → Finset V := fun j => {w | τ w = j ∧ ∀ i, i < L → w ≠ v i}
  let S : ℕ → List V := fun j => v j :: (R j).toList
  have memS : ∀ j w, w ∈ S j ↔ w = v j ∨ (τ w = j ∧ ∀ i, i < L → w ≠ v i) := by
    intro j w; simp [S, R]
  have memSB : ∀ j w, w ∈ S j → mem w (B j) := by
    intro j w hw
    rcases (memS j w).1 hw with rfl | ⟨rfl, -⟩
    · exact mB j
    · exact hτ2 w
  have ndS : ∀ j, j < L → (S j).Nodup := by
    intro j hj
    refine List.nodup_cons.2 ⟨fun h => ?_, (R j).nodup_toList⟩
    exact (mem_filter.1 (mem_toList.1 h)).2.2 j hj rfl
  have disj : ∀ i j, i < L → j < L → ∀ w, w ∈ S i → w ∈ S j → i = j := by
    intro i j hi hj w h1 h2
    rcases (memS i w).1 h1 with rfl | ⟨rfl, h3⟩
    · rcases (memS j _).1 h2 with h | ⟨-, h⟩
      · exact vinj i j hi hj h
      · exact absurd rfl (h i hi)
    · rcases (memS j _).1 h2 with h | ⟨h, -⟩
      · exact absurd h (h3 j hj)
      · exact h
  let x : ℕ → V := fun j => (S j).getLast (by simp [S])
  have hx : ∀ j, x j ∈ S j := fun j => List.getLast_mem _
  refine UniformPaths.join (G := G) L hLpos v x S h3 ?_ (fun j _ => rfl)
    (fun j _ => List.getLast?_eq_getLast_of_ne_nil _) ndS disj ?_ ?_ ?_
  · intro j hj
    have := ndS j hj
    unfold List.Nodup at this
    refine (List.Pairwise.imp_of_mem ?_ this).isChain
    intro a b ha hb hab
    exact clique a b (B j) (memSB j a ha) (memSB j b hb) hab
  · intro w
    by_cases h : ∃ i, i < L ∧ w = v i
    · obtain ⟨i, hi, rfl⟩ := h; exact ⟨i, hi, (memS _ _).2 (Or.inl rfl)⟩
    · push Not at h
      exact ⟨τ w, hτ1 w, (memS _ _).2 (Or.inr ⟨rfl, h⟩)⟩
  · intro j hj
    refine clique _ _ (B j) (memSB j _ (hx j)) (step j hj ▸ mA (j + 1)) fun h => ?_
    have := disj j (j + 1) (by omega) hj (x j) (hx j) (h ▸ (memS _ _).2 (Or.inl rfl))
    omega
  · refine clique _ _ (B (L - 1)) (memSB _ _ (hx _)) ?_ fun h => ?_
    · rw [final, ← first]; exact mA 0
    · have := disj (L - 1) 0 (by omega) hLpos _ (hx _) (h ▸ (memS _ _).2 (Or.inl rfl))
      omega

lemma gain_top {𝕜 W : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W]
    [Nonempty C] (G : SimpleGraph V) (mem : V → C → Prop)
    (edges : ∀ v w, G.Adj v w → ∃ c, mem v c ∧ mem w c) (every : ∀ v, ∃ c, mem v c)
    (μ : C → ℝ) (κ : ℕ) (h0 : ∀ c, 0 ≤ μ c) (h1 : ∀ c, 1 ≤ #{v | mem v c} * μ c)
    (h2 : ∀ c, 1 ≤ κ * μ c) (load : ∀ v, ∑ c with mem v c, μ c ≤ 1 / 2)
    (sep : ∀ Y : Finset V, Y.Nonempty → (∃ u, u ∉ Y ∧ u ∉ nb G Y) → κ ≤ #(nb G Y))
    (φ : C → W) (U : Submodule 𝕜 W) (Z : Finset V)
    (hZ : ∀ v c c', mem v c → mem v c' → c ≠ c' → φ c - φ c' ∉ U → v ∈ Z) :
    2 * Module.finrank 𝕜 (U ⊔ dif 𝕜 ⊤ φ : Submodule 𝕜 W) ≤ 2 * Module.finrank 𝕜 U + #Z := by
  have top : ∀ x y : C, (⊤ : SimpleGraph C).Reachable x y := fun x y => by
    by_cases h : x = y
    · rw [h]
    · exact SimpleGraph.Adj.reachable h
  have g2 := gain_succ (𝕜 := 𝕜) (⊤ : SimpleGraph C) φ U
  have g3 := cross_count' G mem edges every μ κ h0 h1 h2 load sep
    (cell 𝕜 (⊤ : SimpleGraph C) φ U) Z (by
      intro v c c' hc hc' hne
      have hcc : c ≠ c' := fun h => hne (by rw [h])
      refine hZ v c c' hc hc' hcc fun hm => hne (cell_eq ?_).symm
      exact mem_cell.2 ⟨top _ _, hm⟩) (univ.image (cell 𝕜 (⊤ : SimpleGraph C) φ U))
    (fun x hx => by obtain ⟨c, -, h⟩ := mem_image.1 hx; exact ⟨c, h⟩)
  omega

/-- **Overlapping cliques.** `mem v c` says that `v` is in the clique `c`. Here `μ c` plays the role
of `1 / min (|c|, κ)`. -/
theorem overlap (G : SimpleGraph V) (mem : V → C → Prop)
    (clique : ∀ v w c, mem v c → mem w c → v ≠ w → G.Adj v w)
    (edges : ∀ v w, G.Adj v w → ∃ c, mem v c ∧ mem w c) (every : ∀ v, ∃ c, mem v c)
    (h3 : 3 ≤ Fintype.card V) (hC : 2 ≤ Fintype.card C)
    (μ : C → ℝ) (κ : ℕ) (h0 : ∀ c, 0 ≤ μ c) (h1 : ∀ c, 1 ≤ #{v | mem v c} * μ c)
    (h2 : ∀ c, 1 ≤ κ * μ c) (load : ∀ v, ∑ c with mem v c, μ c ≤ 1 / 2)
    (sep : ∀ Y : Finset V, Y.Nonempty → (∃ u, u ∉ Y ∧ u ∉ nb G Y) → κ ≤ #(nb G Y)) :
    G.IsHamiltonian := by
  have hCne : Nonempty C := Fintype.card_pos_iff.1 (by omega)
  let p : Link mem → C := fun e => e.1.2.1
  let q : Link mem → C := fun e => e.1.2.2
  have hdd : ∀ (i : Bool) (x y : C), (dd i x - dd i y : _ → ZMod 2) = dd i x + dd i y :=
    fun i x y => by ext z; exact CharTwo.sub_eq_add _ _
  obtain ⟨F, hF, hspan⟩ := exists_basis1 (K := ZMod 2) (vv p q)
    (fun d : Link mem × Bool => d.1.1.1) (by
    intro I Z hI ⟨e₀, he₀⟩ hZ
    by_contra hcon
    push Not at hcon
    set U := span (ZMod 2) (vv p q '' (I : Set (Link mem × Bool))) with hU
    have hUr : Module.finrank (ZMod 2) U = #I := by
      have := finrank_span_eq_card (R := ZMod 2) (b := fun x : I => vv p q x) hI
      rw [Fintype.card_coe] at this
      rw [← this, hU, Set.image_eq_range]; rfl
    have top : ∀ x y : C, (⊤ : SimpleGraph C).Reachable x y := fun x y => by
      by_cases h : x = y
      · rw [h]
      · exact SimpleGraph.Adj.reachable h
    have gain : ∀ (i : Bool) (U' : Submodule (ZMod 2) (C × Bool → ZMod 2)), U ≤ U' →
        2 * Module.finrank (ZMod 2) (U' ⊔ dif (ZMod 2) ⊤ (fun x => dd i x) : Submodule _ _) ≤
          2 * Module.finrank (ZMod 2) U' + #Z := by
      intro i U' hU'
      refine gain_top G mem edges every μ κ h0 h1 h2 load sep _ U' Z ?_
      intro v c c' hc hc' hcc hn
      refine hcon (⟨(v, c, c'), hc, hc', hcc⟩, i) fun hm => hn (hU' ?_)
      rw [vv_eq] at hm
      rw [hdd]; exact hm
    set U₁ := U ⊔ dif (ZMod 2) ⊤ (fun x => dd false x) with hU₁
    set U₂ := U₁ ⊔ dif (ZMod 2) ⊤ (fun x => dd true x) with hU₂
    have g1 : 2 * Module.finrank (ZMod 2) U₁ ≤ 2 * Module.finrank (ZMod 2) U + #Z :=
      gain false U le_rfl
    have g2 : 2 * Module.finrank (ZMod 2) U₂ ≤ 2 * Module.finrank (ZMod 2) U₁ + #Z :=
      gain true U₁ le_sup_left
    have hle : span (ZMod 2) (Set.range (vv p q)) ≤ U₂ := by
      rw [span_le]
      rintro _ ⟨⟨⟨⟨v, x, y⟩, hxy⟩, i⟩, rfl⟩
      rw [vv_eq]
      change dd i x + dd i y ∈ U₂
      rw [← hdd]
      have := dif_mem (𝕜 := ZMod 2) (φ := fun x => (dd i x : C × Bool → ZMod 2)) (top x y)
      cases i
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right this)
      · exact Submodule.mem_sup_right this
    have hfin : Module.finrank (ZMod 2) (span (ZMod 2) (Set.range (vv p q))) ≤
        Module.finrank (ZMod 2) U₂ := Submodule.finrank_mono hle
    have hlt : Module.finrank (ZMod 2) U <
        Module.finrank (ZMod 2) (span (ZMod 2) (Set.range (vv p q))) := by
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (span_mono (Set.image_subset_range _ _)) fun e => ?_)
      exact he₀ (e ▸ subset_span ⟨e₀, rfl⟩)
    omega)
  obtain ⟨T, t1, t2, t3⟩ := even_of_basis (a := fun e : Link mem => e.1.1)
    (b := fun e => e.1.1) F hF hspan
  obtain ⟨q₀⟩ := hCne
  have cross : ∀ Y : Finset C, q₀ ∈ Y → Y ≠ univ →
      ∃ e : Link mem, ∃ i, src p q (e, i) ∈ Y ∧ tgt p q (e, i) ∉ Y := by
    intro Y hY hYu
    by_contra hcon
    push Not at hcon
    have g := cross_count' G mem edges every μ κ h0 h1 h2 load sep (fun c => decide (c ∈ Y)) ∅ (by
      intro v c c' hc hc' hne
      have hcc : c ≠ c' := fun h => hne (by rw [h])
      exfalso
      by_cases h : c ∈ Y
      · have := hcon ⟨(v, c, c'), hc, hc', hcc⟩ true h
        simp only [tgt, q, ite_true] at this
        exact hne (by simp [h, this])
      · by_cases h' : c' ∈ Y
        · have := hcon ⟨(v, c', c), hc', hc, hcc.symm⟩ true h'
          simp only [tgt, q, ite_true] at this
          exact h this
        · exact hne (by simp [h, h'])) {true, false} (by
      intro b _
      obtain ⟨c, hc⟩ : ∃ c, c ∉ Y := by
        by_contra h; push Not at h; exact hYu (eq_univ_iff_forall.2 h)
      cases b
      · exact ⟨c, by simp [hc]⟩
      · exact ⟨q₀, by simp [hY]⟩)
    simp at g
  obtain ⟨l, l1, l2, l3, l4⟩ := closed_trail T q₀ t2 fun Y hY hYu => t3 Y (cross Y hY hYu)
  have hl : l ≠ [] := by
    rintro rfl
    have : ∀ c, c = q₀ := fun c => by simpa using l4 c
    have := Fintype.card_le_one_iff.2 fun a b => (this a).trans (this b).symm
    omega
  refine ham_of_trail G mem clique every h3 q₀ l hl l1 ?_ ?_
  · unfold List.Nodup at l2 ⊢
    rw [List.pairwise_map] at l2 ⊢
    refine List.Pairwise.imp_of_mem ?_ l2
    intro a b ha hb hab h
    exact hab (t1 _ (l3 a ha) _ (l3 b hb) (Or.inl h))
  · intro c
    rcases l4 c with h' | h'
    · rw [h']
      cases l with
      | nil => exact absurd rfl hl
      | cons d l => exact ⟨d, by simp, l1.1⟩
    · exact h'

end CB
