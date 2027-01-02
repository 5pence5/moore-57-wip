import CB.Cut
import CB.Clique

/-!
# Vertex-transitive graphs with an invariant partition into stacks of cliques

Every block consists of `m` cliques with `s` vertices, and consecutive cliques are joined column by
column. `12 g ≤ s m`, and the `s` columns can be divided into at most `s - 2` classes with at most
`g` columns each. Then the graph has a Hamilton cycle.

First join the blocks as if they were complete graphs, by edges that use each class of each clique at
most once. Then replace the complete graphs by the stacks, one block at a time.
-/

open Finset Classical UniformPaths

namespace CB

variable {V Q : Type} [Fintype V] {s m : ℕ}

/-- One block at a time. -/
theorem swap_blocks (hs : 3 ≤ s) (hm : 0 < m) (π : V → Q) (lay : V → ℕ) (col : V → Fin s)
    (hlay : ∀ x, lay x < m)
    (inj : ∀ x y, π x = π y → lay x = lay y → col x = col y → x = y)
    (sur : ∀ x, ∀ i < m, ∀ c, ∃ y, π y = π x ∧ lay y = i ∧ col y = c)
    (H : SimpleGraph V) (hH1 : ∀ x y, x ≠ y → π x = π y → lay x = lay y → H.Adj x y)
    (hH2 : ∀ x y, π x = π y → lay y = lay x + 1 → col x = col y → H.Adj x y)
    (F : V → V → Prop) (Fπ : ∀ x y, F x y → π x ≠ π y) (Fs : ∀ x y, F x y → F y x)
    (Fm : ∀ x y z, F x y → F x z → y = z)
    (free : ∀ x, ∀ i < m, 2 ≤ #{c | ∀ y, π y = π x → lay y = i → col y = c → ∀ w, ¬ F y w})
    (top : (SimpleGraph.fromRel fun x y => π x = π y ∨ F x y).IsHamiltonian) :
    (SimpleGraph.fromRel fun x y => H.Adj x y ∨ F x y).IsHamiltonian := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · intro h
    obtain ⟨a, _⟩ := top h
    exact hV.elim a
  have h3 : 3 ≤ Fintype.card V := by
    choose y hy using sur x₀ 0 hm
    have : Function.Injective y := fun a b h => by rw [← (hy a).2.2, ← (hy b).2.2, h]
    have := Fintype.card_le_of_injective y this
    rw [Fintype.card_fin] at this; omega
  let Γ : Finset Q → SimpleGraph V := fun B =>
    SimpleGraph.fromRel fun x y => (π x = π y ∧ (π x ∈ B ∨ H.Adj x y)) ∨ F x y
  have aΓ : ∀ B x y, (Γ B).Adj x y ↔ x ≠ y ∧ ((π x = π y ∧ (π x ∈ B ∨ H.Adj x y)) ∨ F x y) := by
    intro B x y
    simp only [Γ, SimpleGraph.fromRel_adj]
    refine and_congr_right fun _ => ⟨?_, Or.inl⟩
    rintro (h | ⟨h1, h2⟩ | h)
    · exact h
    · exact Or.inl ⟨h1.symm, by rw [← h1]; exact h2.imp_right fun h => h.symm⟩
    · exact Or.inr (Fs _ _ h)
  have key : ∀ B : Finset Q, (Γ B).IsHamiltonian → (Γ ∅).IsHamiltonian := by
    intro B
    induction B using Finset.induction_on with
    | empty => exact id
    | @insert q B hq ih =>
      intro ham
      refine ih ?_
      by_cases hex : ∃ x, π x = q
      swap
      · refine ham.mono ?_
        intro x y h
        rw [aΓ] at h ⊢
        refine ⟨h.1, h.2.imp_left fun h1 => ⟨h1.1, h1.2.imp_left fun h2 => ?_⟩⟩
        exact (mem_insert.1 h2).resolve_left fun e => hex ⟨x, e⟩
      obtain ⟨x, rfl⟩ := hex
      let S : Finset V := {y | π y = π x}
      have mS : ∀ y, y ∈ S ↔ π y = π x := by simp [S]
      obtain ⟨μ, r, hμ⟩ := R.cut (Γ := Γ B) h3 ham S ⟨x, by simp [S]⟩ (by
          intro a b h
          rw [aΓ] at h
          by_cases h1 : a ∈ S ∧ b ∈ S
          · exact Or.inl h1
          · right; rw [aΓ]
            refine ⟨h.1, h.2.imp_left fun h2 => ⟨h2.1, h2.2.imp_left fun h4 => ?_⟩⟩
            refine (mem_insert.1 h4).resolve_left fun e => h1 ?_
            exact ⟨(mS a).2 e, (mS b).2 (h2.1 ▸ e)⟩) (by
          intro a ha w w' hw hw' h h'
          rw [aΓ] at h h'
          rw [mS] at ha hw hw'
          have h1 := h.2.resolve_left fun h => hw (h.1 ▸ ha)
          have h2 := h'.2.resolve_left fun h => hw' (h.1 ▸ ha)
          exact Fm a w w' h1 h2)
      have hμF : ∀ z ∈ S, (∀ w, ¬ F z w) → μ z = z := by
        intro z hz h
        by_contra hne
        obtain ⟨w, hw, hw'⟩ := hμ z hz hne
        rw [aΓ] at hw'
        rw [mS] at hz hw
        exact h w (hw'.2.resolve_left fun h => hw (h.1 ▸ hz))
      -- coordinates
      have hv : ∀ z : ℕ × Fin s, ∃ y, z.1 < m → π y = π x ∧ lay y = z.1 ∧ col y = z.2 := by
        intro z
        by_cases h : z.1 < m
        · obtain ⟨y, hy⟩ := sur x z.1 h z.2; exact ⟨y, fun _ => hy⟩
        · exact ⟨x, fun h' => absurd h' h⟩
      choose v hv using hv
      let u : V → ℕ × Fin s := fun y => (lay y, col y)
      have vu : ∀ y ∈ S, v (u y) = y := by
        intro y hy
        have h := hv (u y) (hlay y)
        exact inj _ _ (h.1.trans ((mS y).1 hy).symm) h.2.1 h.2.2
      have uv : ∀ z : ℕ × Fin s, z.1 < m → u (v z) = z := fun z hz => Prod.ext (hv z hz).2.1 (hv z hz).2.2
      let D : Finset (ℕ × Fin s) := range m ×ˢ univ
      have mD : ∀ z, z ∈ D ↔ z.1 < m := by intro z; simp [D]
      have vS : ∀ z ∈ D, v z ∈ S := fun z hz => (mS _).2 (hv z ((mD z).1 hz)).1
      have uD : ∀ y, u y ∈ D := fun y => (mD _).2 (hlay y)
      obtain ⟨p, hp⟩ := r
      have r' : R (Γ B) v D (fun z => u (μ (v z))) := by
        refine ⟨fun z => p (v z), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro z _; exact uD _
        · intro z hz
          change u (μ (v (u (μ (v z))))) = z
          rw [vu _ (hp.mem _ (vS z hz)), hp.inv _ (vS z hz), uv z ((mD z).1 hz)]
        · intro z hz; exact hp.ch _ (vS z hz)
        · intro z hz; exact hp.hd _ (vS z hz)
        · intro z hz
          rw [vu _ (hp.mem _ (vS z hz))]; exact hp.la _ (vS z hz)
        · intro z hz; exact hp.nd _ (vS z hz)
        · intro z hz
          rw [vu _ (hp.mem _ (vS z hz))]; exact hp.rev _ (vS z hz)
        · intro z hz z' hz' w hw hw'
          rcases hp.dj _ (vS z hz) _ (vS z' hz') w hw hw' with h | h
          · left; rw [← uv z ((mD z).1 hz), ← uv z' ((mD z').1 hz'), h]
          · right; rw [← h, uv z' ((mD z').1 hz')]
        · intro w
          obtain ⟨y, hy, hw⟩ := hp.cv w
          exact ⟨u y, uD y, by rw [vu y hy]; exact hw⟩
      have inS : ∀ z z' : ℕ × Fin s, z.1 < m → z'.1 < m → z ≠ z' → H.Adj (v z) (v z') →
          (Γ B).Adj (v z) (v z') := by
        intro z z' h1 h2 hne h
        rw [aΓ]
        exact ⟨h.ne, Or.inl ⟨(hv z h1).1.trans (hv z' h2).1.symm, Or.inr h⟩⟩
      refine stack_ind (m := m) (v := v) hs h3 ?_ ?_ (m - 1) 0 univ D _ (by omega) ?_ r' ?_ (Or.inl rfl)
      · intro i hi c c' hc
        have hne : ((i, c) : ℕ × Fin s) ≠ (i, c') := fun e => hc (Prod.ext_iff.1 e).2
        refine inS _ _ hi hi hne (hH1 _ _ ?_ ?_ ?_)
        · intro e; apply hne; rw [← uv (i, c) hi, ← uv (i, c') hi, e]
        · exact (hv _ hi).1.trans (hv _ hi).1.symm
        · exact (hv (i, c) hi).2.1.trans (hv (i, c') hi).2.1.symm
      · intro i hi c
        have hi' : i < m := by omega
        refine inS _ _ hi' hi (fun e => by simp at e) (hH2 _ _ ?_ ?_ ?_)
        · exact (hv (i, c) hi').1.trans (hv (i + 1, c) hi).1.symm
        · rw [(hv (i, c) hi').2.1, (hv (i + 1, c) hi).2.1]
        · exact (hv (i, c) hi').2.2.trans (hv (i + 1, c) hi).2.2.symm
      · intro z; rw [mD]; simp; omega
      · intro j _ hj
        refine (free x j hj).trans (card_le_card ?_)
        intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        have h := hv (j, c) hj
        rw [hμF _ ((mS _).2 h.1) (hc _ h.1 h.2.1 h.2.2), uv _ hj]
  have h1 : (Γ (univ.image π)).IsHamiltonian := by
    refine top.mono ?_
    intro x y h
    rw [SimpleGraph.fromRel_adj] at h
    rw [aΓ]
    refine ⟨h.1, ?_⟩
    rcases h.2 with (h | h) | (h | h)
    · exact Or.inl ⟨h, Or.inl (mem_image_of_mem _ (mem_univ _))⟩
    · exact Or.inr h
    · exact Or.inl ⟨h.symm, Or.inl (mem_image_of_mem _ (mem_univ _))⟩
    · exact Or.inr (Fs _ _ h)
  refine (key _ h1).mono ?_
  intro x y h
  rw [aΓ] at h
  rw [SimpleGraph.fromRel_adj]
  refine ⟨h.1, Or.inl ?_⟩
  rcases h.2 with ⟨_, h | h⟩ | h
  · simp at h
  · exact Or.inl h
  · exact Or.inr h

lemma Tr.congr' {E P : Type*} {p q p' q' : E → P} {a b : P} {l : List (E × Bool)} (h : Tr p q a b l)
    (hp : ∀ d ∈ l, p d.1 = p' d.1) (hq : ∀ d ∈ l, q d.1 = q' d.1) : Tr p' q' a b l := by
  induction l generalizing a with
  | nil => exact h
  | cons d l ih =>
    have h1 := hp d (by simp); have h2 := hq d (by simp)
    refine ⟨by rw [← h.1]; unfold src; rw [h1, h2], ?_⟩
    have : tgt p' q' d = tgt p q d := by unfold tgt; rw [h1, h2]
    rw [this]
    exact ih h.2 (fun d hd => hp d (by simp [hd])) fun d hd => hq d (by simp [hd])

/-- **Stacks of cliques.** -/
theorem stack_blocks (hs : 3 ≤ s) (G : SimpleGraph V) (hG : G.Connected) (π : V → Q) (lay : V → ℕ)
    (col : V → Fin s) (hlay : ∀ x, lay x < m)
    (inj : ∀ x y, π x = π y → lay x = lay y → col x = col y → x = y)
    (sur : ∀ x, ∀ i < m, ∀ c, ∃ y, π y = π x ∧ lay y = i ∧ col y = c)
    (clique : ∀ x y, x ≠ y → π x = π y → lay x = lay y → G.Adj x y)
    (rung : ∀ x y, π x = π y → lay y = lay x + 1 → col x = col y → G.Adj x y)
    (trans : ∀ x y, ∃ σ : G ≃g G, σ x = y ∧ ∀ u v, π (σ u) = π (σ v) ↔ π u = π v)
    (g : ℕ) (big : 12 * g ≤ s * m) (κ : Fin s → ℕ) (hκ : ∀ z, #{c | κ c = z} ≤ g)
    (hκ' : #(univ.image κ) + 2 ≤ s) : G.IsHamiltonian := by
  obtain ⟨a⟩ := hG.nonempty
  have hm : 0 < m := (Nat.zero_le _).trans_lt (hlay a)
  let K : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ π x = π y
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hKr : ∀ x y, K.Reachable x y ↔ π x = π y := by
    intro x y
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => rfl
      | cons e _ ih => exact e.2.trans ih
    · intro h
      by_cases hxy : x = y
      · rw [hxy]
      · exact SimpleGraph.Adj.reachable (show K.Adj x y from ⟨hxy, h⟩)
  have tr : ∀ x y, ∃ σ ∈ Sym' G K, σ x = y := by
    intro x y
    obtain ⟨σ, h1, h2⟩ := trans x y
    refine ⟨σ.toEquiv, ⟨fun u v => σ.map_adj_iff, fun u v => ?_⟩, h1⟩
    change (σ u ≠ σ v ∧ π (σ u) = π (σ v)) ↔ (u ≠ v ∧ π u = π v)
    rw [h2, σ.injective.ne_iff]
  have hcard : ∀ x, #{y | K.Reachable x y} = s * m := by
    intro x
    have : #(({y | K.Reachable x y} : Finset V)) = #(univ ×ˢ range m : Finset (Fin s × ℕ)) := by
      refine card_bij (fun y _ => (col y, lay y)) ?_ ?_ ?_
      · intro y _; simp [hlay y]
      · intro y hy z hz e
        simp only [mem_filter, mem_univ, true_and, hKr] at hy hz
        exact inj y z (hy.symm.trans hz) (Prod.ext_iff.1 e).2 (Prod.ext_iff.1 e).1
      · rintro ⟨c, i⟩ h
        have hi : i < m := by simpa using h
        obtain ⟨y, h1, h2, h3⟩ := sur x i hi c
        exact ⟨y, by simp [hKr, h1], by rw [h2, h3]⟩
    rw [this, card_product, card_univ, Fintype.card_fin, card_range]
  have h3 : 3 ≤ Fintype.card V := by
    have : s * m ≤ Fintype.card V := by rw [← hcard a]; exact card_le_univ _
    have : s * 1 ≤ s * m := Nat.mul_le_mul_left _ hm
    omega
  -- It is enough to find the connecting edges.
  suffices ∃ F : V → V → Prop, (∀ x y, F x y → G.Adj x y) ∧ (∀ x y, F x y → π x ≠ π y) ∧
      (∀ x y, F x y → F y x) ∧
      (∀ x x' y y', F x y → F x' y' → π x = π x' → lay x = lay x' → κ (col x) = κ (col x') →
        x = x' ∧ y = y') ∧
      (SimpleGraph.fromRel fun x y => π x = π y ∨ F x y).IsHamiltonian by
    obtain ⟨F, FG, Fπ, Fs, Fm, top⟩ := this
    have := swap_blocks hs hm π lay col hlay inj sur
      (G ⊓ K) (fun x y h1 h2 h3 => ⟨clique x y h1 h2 h3, h1, h2⟩)
      (fun x y h1 h2 h3 => ⟨rung x y h1 h2 h3, (rung x y h1 h2 h3).ne, h1⟩) F Fπ Fs
      (fun x y z h1 h2 => (Fm x x y z h1 h2 rfl rfl rfl).2) ?_ top
    · refine this.mono ?_
      intro x y h
      rw [SimpleGraph.fromRel_adj] at h
      rcases h.2 with (h | h) | (h | h)
      · exact h.1
      · exact FG _ _ h
      · exact h.1.symm
      · exact (FG _ _ h).symm
    · intro x i hi
      have h1 : #({c | ∀ y, π y = π x → lay y = i → col y = c → ∀ w, ¬ F y w} : Finset (Fin s))ᶜ ≤
          #(univ.image κ) := by
        refine card_le_card_of_injOn κ (fun c _ => mem_coe.2 (mem_image_of_mem _ (mem_univ _))) ?_
        intro c hc c' hc' e
        simp only [coe_compl, Set.mem_compl_iff, mem_coe, mem_filter, mem_univ, true_and, not_forall,
          not_not] at hc hc'
        obtain ⟨y, a1, a2, a3, w, hw⟩ := hc
        obtain ⟨y', b1, b2, b3, w', hw'⟩ := hc'
        have := (Fm y y' w w' hw hw' (a1.trans b1.symm) (a2.trans b2.symm) (by rw [a3, b3]; exact e)).1
        rw [← a3, ← b3, this]
      have h2 := card_add_card_compl
        ({c | ∀ y, π y = π x → lay y = i → col y = c → ∀ w, ¬ F y w} : Finset (Fin s))
      rw [Fintype.card_fin] at h2
      omega
  by_cases hone : ∀ x y, π x = π y
  · refine ⟨fun _ _ => False, by simp, by simp, by simp, by simp, ?_⟩
    have ch : (univ : Finset V).toList.IsChain (SimpleGraph.fromRel fun x y => π x = π y ∨ False).Adj :=
      (List.Pairwise.imp (fun h => by
        rw [SimpleGraph.fromRel_adj]; exact ⟨h, Or.inl (Or.inl (hone _ _))⟩)
        (univ : Finset V).nodup_toList).isChain
    have hne : (univ : Finset V).toList ≠ [] := by
      intro h; have := (mem_toList (s := univ)).2 (mem_univ a); rw [h] at this; simp at this
    refine ham_of_list _ ch (nodup_toList _) (fun v => by simp)
      (List.head?_eq_some_head hne) (List.getLast?_eq_some_getLast hne) ?_ h3
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun e => ?_, Or.inl (Or.inl (hone _ _))⟩
    have nd := (univ : Finset V).nodup_toList
    have hl : (univ : Finset V).toList.length = Fintype.card V := by simp
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at e
    have := (nd.getElem_inj_iff).1 e
    omega
  let lab : V → Q × ℕ × ℕ := fun x => (π x, lay x, κ (col x))
  have : Nonempty V := ⟨a⟩
  let π' : V → K.ConnectedComponent := K.connectedComponentMk
  have hπ' : ∀ x y, π' x = π' y ↔ π x = π y := fun x y => SimpleGraph.ConnectedComponent.eq.trans (hKr x y)
  obtain ⟨l, l1, l2, l3, l4⟩ := trail hG tr lab (s * m) g (fun x => by convert hcard x) (by
    intro z
    refine le_trans ?_ (hκ z.2.2)
    refine card_le_card_of_injOn col ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      rw [← hx]
    · intro x hx y hy e
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      have := hx.trans hy.symm
      simp only [lab, Prod.ext_iff] at this
      exact inj x y this.1 this.2.1 e) big (π' a)
  have hl : l ≠ [] := by
    rintro rfl
    apply hone
    intro x y
    have h1 := l4 (π' x); have h2 := l4 (π' y)
    simp at h1 h2; rw [← hπ', h1, h2]
  have hlab : ∀ e : Out G K, lab e.1.1 ≠ lab e.1.2 := fun e he =>
    e.2.2 ((hKr _ _).2 (Prod.ext_iff.1 he).1)
  let F : V → V → Prop := fun x y => ∃ d ∈ l,
    (x = d.1.1.1 ∧ y = d.1.1.2) ∨ (x = d.1.1.2 ∧ y = d.1.1.1)
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x y ⟨d, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact d.1.2.1
    · exact d.1.2.1.symm
  · rintro x y ⟨d, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ h
    · exact d.1.2.2 ((hKr _ _).2 h)
    · exact d.1.2.2 ((hKr _ _).2 h.symm)
  · rintro x y ⟨d, hd, h⟩; exact ⟨d, hd, h.symm.imp And.symm And.symm⟩
  · rintro x x' y y' ⟨d, hd, h⟩ ⟨d', hd', h'⟩ e1 e2 e3
    have e : lab x = lab x' := by simp only [lab, e1, e2, e3]
    have hdd : d.1 = d'.1 := by
      refine l3 d hd d' hd' ?_
      unfold Meet
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    have := hlab d.1
    rw [← hdd] at h'
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd e this
    · exact absurd e.symm this
    · exact ⟨rfl, rfl⟩
  · obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil l hl
    let r : Out G K → Out G K := fun e => if e ∈ l.map Prod.fst then e else d₀.1
    have hr : ∀ e, ∃ d ∈ l, r e = d.1 := by
      intro e
      by_cases h : e ∈ l.map Prod.fst
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
        exact ⟨d, hd, by simp only [r, h, ite_true]⟩
      · exact ⟨d₀, hd₀, by simp only [r, h, ite_false]⟩
    have hrl : ∀ d ∈ l, r d.1 = d.1 := by
      intro d hd
      have : d.1 ∈ l.map Prod.fst := List.mem_map.2 ⟨d, hd, rfl⟩
      simp only [r, this, ite_true]
    refine assemble_trail (G := SimpleGraph.fromRel fun x y => π x = π y ∨ F x y) π'
      (fun e : Out G K => (r e).1.1) (fun e => (r e).1.2) (fun v => v) ?_ ?_ K ?_ h3
      (Fintype.card V) l (π' a) hl ?_ l2 ?_ ?_ ?_ ?_
    · intro e
      obtain ⟨d, hd, h⟩ := hr e
      rw [SimpleGraph.fromRel_adj, h]
      exact ⟨d.1.2.1.ne, Or.inl (Or.inr ⟨d, hd, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · intro e; exact (r e).2.1.ne
    · intro x y h
      rw [SimpleGraph.fromRel_adj]; exact ⟨h.1, Or.inl (Or.inl h.2)⟩
    · refine Tr.congr' l1 ?_ ?_ <;> intro d hd <;> simp only [hrl d hd] <;> rfl
    · intro d hd d' hd' h
      refine l3 d hd d' hd' ?_
      simp only [Meet, hrl d hd, hrl d' hd'] at h ⊢
      rcases h with h | h | h | h
      · exact Or.inl (congrArg lab h)
      · exact Or.inr (Or.inl (congrArg lab h))
      · exact Or.inr (Or.inr (Or.inl (congrArg lab h)))
      · exact Or.inr (Or.inr (Or.inr (congrArg lab h)))
    · intro w
      have sr : ∀ d ∈ l, src (fun e => π' (r e).1.1) (fun e => π' (r e).1.2) d =
          src (fun e : Out G K => π' e.1.1) (fun e => π' e.1.2) d := by
        intro d hd; unfold src; simp only [hrl d hd]
      rcases l4 (π' w) with h' | h'
      · rw [h']
        cases l with
        | nil => exact absurd rfl hl
        | cons d l => exact ⟨d, by simp, (sr d (by simp)).trans l1.1⟩
      · obtain ⟨d, hd, h⟩ := h'; exact ⟨d, hd, (sr d hd).trans h⟩
    · intro q; exact ⟨univ, le_rfl, fun v _ => mem_univ _⟩
    · intro q ι _ _ s' e hs' he hse _ _
      refine complete_cover ?_ s' e hs' he hse
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      exact ⟨fun h => hxy (Subtype.ext h), (hπ' x y).1 (hx.trans hy.symm)⟩

end CB
