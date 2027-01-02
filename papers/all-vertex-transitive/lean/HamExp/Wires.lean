import HamExp.Router
import HamExp.Connect

/-! Gluing: layers joined by matchings, paths through reservoirs, and switches. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- a path through inner set `s` between `a` and `b`, as a graph: degrees are as expected -/
lemma wire_graph {a b : V} {s : Finset V} (hab : a ≠ b) (ha : a ∉ s) (hb : b ∉ s)
    (h : ∃ x y, G.Adj a x ∧ G.Adj y b ∧ ∃ p : G.Walk x y, p.IsPath ∧ p.support.toFinset = s) :
    ∃ W : SimpleGraph V, W ≤ G ∧ (W.neighborSet a).ncard = 1 ∧ (W.neighborSet b).ncard = 1 ∧
      (∀ v ∈ s, (W.neighborSet v).ncard = 2) ∧ (∀ v, v ≠ a → v ≠ b → v ∉ s → W.neighborSet v = ∅) ∧
      (∀ v ∈ s, W.Reachable v a) ∧ W.Reachable a b ∧ (∀ x y, W.Adj x y → x ∈ s ∨ y ∈ s) := by
  obtain ⟨x, y, hax, hyb, p, hp, hps⟩ := h
  have hs : ∀ v, v ∈ s ↔ v ∈ p.support := fun v => by rw [← hps, List.mem_toFinset]
  have h1 : (p.concat hyb).IsPath := hp.concat (fun h => hb ((hs _).2 h)) hyb
  have hsup1 : (p.concat hyb).support = p.support ++ [b] := by
    rw [SimpleGraph.Walk.support_concat]
  have h2 : (SimpleGraph.Walk.cons hax (p.concat hyb)).IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨h1, ?_⟩
    rw [hsup1, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact ha ((hs _).2 h)
    · exact hab h
  set q := SimpleGraph.Walk.cons hax (p.concat hyb) with hq
  have hqs : ∀ v, v ∈ q.support ↔ v = a ∨ v ∈ s ∨ v = b := by
    intro v; rw [hq, SimpleGraph.Walk.support_cons, List.mem_cons, hsup1, List.mem_append,
      List.mem_singleton, hs]
  have hnil : ¬ q.Nil := by simp [hq]
  have hlen : q.length = p.length + 2 := by simp [hq]
  have hedge : ∀ x y, q.toSubgraph.Adj x y → x ∈ s ∨ y ∈ s := by
    intro u v huv
    have hu : u ∈ q.support := q.mem_verts_toSubgraph.1 (q.toSubgraph.edge_vert huv)
    have hv : v ∈ q.support := q.mem_verts_toSubgraph.1 (q.toSubgraph.edge_vert huv.symm)
    by_contra hcon
    push Not at hcon
    have n1 : q.toSubgraph.neighborSet a = {q.snd} := h2.neighborSet_toSubgraph_startpoint hnil
    have hsnd : q.snd = x := by simp [hq]
    rw [hsnd] at n1
    have hxs : x ∈ s := (hs _).2 p.start_mem_support
    rcases (hqs u).1 hu with rfl | h | rfl
    · have : v ∈ q.toSubgraph.neighborSet u := huv
      rw [n1] at this; exact hcon.2 (Set.mem_singleton_iff.1 this ▸ hxs)
    · exact hcon.1 h
    · rcases (hqs v).1 hv with rfl | h | rfl
      · have : u ∈ q.toSubgraph.neighborSet v := huv.symm
        rw [n1] at this; exact hcon.1 (Set.mem_singleton_iff.1 this ▸ hxs)
      · exact hcon.2 h
      · exact huv.ne rfl
  refine ⟨q.toSubgraph.spanningCoe, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact q.toSubgraph.spanningCoe_le
  · change (q.toSubgraph.neighborSet a).ncard = 1
    rw [h2.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]
  · change (q.toSubgraph.neighborSet b).ncard = 1
    rw [h2.neighborSet_toSubgraph_endpoint hnil, Set.ncard_singleton]
  · intro v hv
    obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 ((hqs v).2 (Or.inr (Or.inl hv)))
    change (q.toSubgraph.neighborSet v).ncard = 2
    rw [← hi]
    refine h2.ncard_neighborSet_toSubgraph_internal_eq_two ?_ ?_
    · rintro rfl; rw [SimpleGraph.Walk.getVert_zero] at hi; exact ha (hi ▸ hv)
    · refine lt_of_le_of_ne hil ?_
      rintro rfl; rw [SimpleGraph.Walk.getVert_length] at hi; exact hb (hi ▸ hv)
  · intro v h1 h2 h3
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hw
    have : v ∈ q.support := q.mem_verts_toSubgraph.1 (q.toSubgraph.edge_vert hw)
    rcases (hqs v).1 this with h | h | h
    · exact h1 h
    · exact h3 h
    · exact h2 h
  · intro v hv
    exact (q.toSubgraph_connected.preconnected
      ⟨v, q.mem_verts_toSubgraph.2 ((hqs v).2 (Or.inr (Or.inl hv)))⟩
      ⟨a, q.mem_verts_toSubgraph.2 q.start_mem_support⟩).map
      (⟨Subtype.val, fun h => h⟩ : q.toSubgraph.coe →g q.toSubgraph.spanningCoe)
  · exact (q.toSubgraph_connected.preconnected
      ⟨a, q.mem_verts_toSubgraph.2 q.start_mem_support⟩
      ⟨b, q.mem_verts_toSubgraph.2 q.end_mem_support⟩).map
      (⟨Subtype.val, fun h => h⟩ : q.toSubgraph.coe →g q.toSubgraph.spanningCoe)
  · exact hedge

/-- graph of a partial function -/
def LL (f : V → V) (D : Finset V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => x ∈ D ∧ y = f x

lemma LL_adj {f : V → V} {D : Finset V} (h : V → ℕ) (hrk : ∀ x ∈ D, h (f x) = h x + 1) {x y : V} :
    (LL f D).Adj x y ↔ (x ∈ D ∧ y = f x) ∨ (y ∈ D ∧ x = f y) := by
  rw [LL, SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h' => ⟨?_, h'⟩⟩
  rintro rfl
  rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> · have := hrk x h1; rw [← h2] at this; omega

/-- **Gluing.** -/
theorem assemble {g : ℕ} (hg : 0 < g) {c : Fin g → ℕ → V} {r : Fin g → ℕ} (hr : ∀ i, 2 ≤ r i)
    (hinj : ∀ i j a b, a < 2 * r i → b < 2 * r j → c i a = c j b → i = j ∧ a = b)
    (hG : ∀ i, ∀ a < 2 * r i, ∀ b < 2 * r i, (b = a + 1 ∨ (a = 2 * r i - 1 ∧ b = 0)) → G.Adj (c i a) (c i b))
    {Ω : Type*} (a b : Ω → V) (s : Ω → Finset V)
    (hw : ∀ ω, Jn G a b ω (s ω)) (hsd : ∀ ω ω', ω ≠ ω' → Disjoint (s ω) (s ω'))
    (he1 : ∀ ω ω', a ω = a ω' → ω = ω') (he2 : ∀ ω ω', b ω = b ω' → ω = ω') (he3 : ∀ ω ω', a ω ≠ b ω')
    (hes1 : ∀ ω ω', a ω ∉ s ω') (hes2 : ∀ ω ω', b ω ∉ s ω')
    (f : V → V) (D : Finset V) (h : V → ℕ) (hf : ∀ x ∈ D, G.Adj x (f x)) (hfi : Set.InjOn f D)
    (hrk : ∀ x ∈ D, h (f x) = h x + 1)
    (hΓD : ∀ i, ∀ x < 2 * r i, c i x ∉ D ∧ c i x ∉ D.image f)
    (hΓe : ∀ i, ∀ x < 2 * r i, ∃ ω, c i x = a ω ∨ c i x = b ω)
    (hDe : ∀ v, (v ∈ D ∧ v ∉ D.image f) ∨ (v ∉ D ∧ v ∈ D.image f) → ∃ ω, v = b ω)
    (hDn : ∀ ω, ¬ (b ω ∈ D ∧ b ω ∈ D.image f))
    (hsD : ∀ ω, ∀ v ∈ s ω, v ∉ D ∧ v ∉ D.image f)
    (hcov : ∀ v, (∃ i, ∃ x < 2 * r i, v = c i x) ∨ v ∈ D ∨ v ∈ D.image f ∨ ∃ ω, v ∈ s ω)
    (hgw : ∀ ω, ∃ i, ∃ x < 2 * r i, a ω = c i x)
    (hch : ∀ i x y, chord (r i) x y → ∃ ω, (a ω = c i x ∧ b ω = c i y) ∨ (a ω = c i y ∧ b ω = c i x))
    (hlink : ∀ i j : Fin g, j.1 = i.1 + 1 → ∃ x < 2 * r i, ∃ y < 2 * r j, ∃ ω, a ω = c i x ∧ b ω = c j y) :
    G.IsHamiltonian := by
  classical
  have hW := fun ω => wire_graph (he3 ω ω) (hes1 ω ω) (hes2 ω ω) (hw ω)
  choose W w1 w2 w3 w4 w5 w6 w7 w8 using hW
  let E0 : SimpleGraph V := LL f D ⊔ ⨆ ω, W ω
  have hE : ∀ x y, E0.Adj x y ↔ ((x ∈ D ∧ y = f x) ∨ (y ∈ D ∧ x = f y)) ∨ ∃ ω, (W ω).Adj x y := by
    intro x y; simp only [E0, SimpleGraph.sup_adj, LL_adj h hrk, SimpleGraph.iSup_adj]
  have hWle : ∀ ω, W ω ≤ E0 := fun ω => (le_iSup W ω).trans le_sup_right
  have hLle : LL f D ≤ E0 := le_sup_left
  -- a vertex on one path is on no other
  have uniq : ∀ ω v, v = a ω ∨ v = b ω ∨ v ∈ s ω → ∀ y, (∃ ω', (W ω').Adj v y) ↔ (W ω).Adj v y := by
    intro ω v hv y
    refine ⟨?_, fun h => ⟨ω, h⟩⟩
    rintro ⟨ω', h'⟩
    by_cases hne : ω' = ω
    · subst hne; exact h'
    have : v ∈ ({v | v = a ω' ∨ v = b ω' ∨ v ∈ s ω'} : Set V) := by
      by_contra hcon
      simp only [Set.mem_ofPred_eq, not_or] at hcon
      have := w5 ω' v hcon.1 hcon.2.1 hcon.2.2
      have h'' : y ∈ (W ω').neighborSet v := h'
      rw [this] at h''; exact h''
    exfalso
    rcases hv with rfl | rfl | hv <;> rcases this with h1 | h1 | h1
    · exact hne (he1 _ _ h1).symm
    · exact he3 _ _ h1
    · exact hes1 _ _ h1
    · exact he3 _ _ h1.symm
    · exact hne (he2 _ _ h1).symm
    · exact hes2 _ _ h1
    · exact hes1 _ _ (h1 ▸ hv)
    · exact hes2 _ _ (h1 ▸ hv)
    · exact Finset.disjoint_left.1 (hsd _ _ hne) h1 hv
  have noW : ∀ v, (∀ ω, v ≠ a ω ∧ v ≠ b ω ∧ v ∉ s ω) → ∀ y, ¬ ∃ ω, (W ω).Adj v y := by
    rintro v hv y ⟨ω, h'⟩
    have := w5 ω v (hv ω).1 (hv ω).2.1 (hv ω).2.2
    have h'' : y ∈ (W ω).neighborSet v := h'
    rw [this] at h''; exact h''
  have noL : ∀ v, v ∉ D → v ∉ D.image f → ∀ y, ¬ ((v ∈ D ∧ y = f v) ∨ (y ∈ D ∧ v = f y)) := by
    rintro v h1 h2 y (h | ⟨h3, h4⟩)
    · exact h1 h.1
    · exact h2 (mem_image.2 ⟨y, h3, h4.symm⟩)
  have only : ∀ ω v, (v = a ω ∨ v = b ω ∨ v ∈ s ω) → v ∉ D → v ∉ D.image f →
      E0.neighborSet v = (W ω).neighborSet v := by
    intro ω v hv h1 h2
    ext y
    rw [SimpleGraph.mem_neighborSet, hE, SimpleGraph.mem_neighborSet, ← uniq ω v hv y]
    exact or_iff_right (noL v h1 h2 y)
  have hin : ∀ i, ∀ x < 2 * r i, ∀ ω, c i x ∉ s ω := by
    intro i x hx ω hs
    obtain ⟨ω', h1 | h1⟩ := hΓe i x hx
    · exact hes1 ω' ω (h1 ▸ hs)
    · exact hes2 ω' ω (h1 ▸ hs)
  have toG : ∀ ω, ∃ i, ∃ x < 2 * r i, E0.Reachable (b ω) (c i x) := by
    intro ω
    obtain ⟨i, x, hx, h⟩ := hgw ω
    exact ⟨i, x, hx, h ▸ ((w7 ω).mono (hWle ω)).symm⟩
  refine router (E0 := E0) hr hinj ?_ ?_ ?_ ?_ ?_ hg hG ?_ ?_
  · intro i x hx
    obtain ⟨h1, h2⟩ := hΓD i x hx
    obtain ⟨ω, h3 | h3⟩ := hΓe i x hx
    · rw [only ω _ (Or.inl h3) h1 h2, h3]; exact w2 ω
    · rw [only ω _ (Or.inr (Or.inl h3)) h1 h2, h3]; exact w3 ω
  · intro v hv
    rcases hcov v with ⟨i, x, hx, h⟩ | hrest
    · exact absurd h (hv i x hx)
    have hna : ∀ ω, v ≠ a ω := by
      intro ω h
      obtain ⟨i, x, hx, h'⟩ := hgw ω
      exact hv i x hx (h.trans h')
    by_cases hs : ∃ ω, v ∈ s ω
    · obtain ⟨ω, hs⟩ := hs
      obtain ⟨h1, h2⟩ := hsD ω v hs
      rw [only ω v (Or.inr (Or.inr hs)) h1 h2]; exact w4 ω v hs
    push Not at hs
    by_cases h1 : v ∈ D
    · by_cases h2 : v ∈ D.image f
      · obtain ⟨u, hu, huv⟩ := mem_image.1 h2
        have hnb : ∀ ω, v ≠ b ω := by rintro ω rfl; exact hDn ω ⟨h1, h2⟩
        have : E0.neighborSet v = {f v, u} := by
          ext y
          rw [SimpleGraph.mem_neighborSet, hE,
            or_iff_left (noW v (fun ω => ⟨hna ω, hnb ω, hs ω⟩) y)]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (⟨_, h⟩ | ⟨h3, h4⟩)
            · exact Or.inl h
            · exact Or.inr (hfi h3 hu (h4.symm.trans huv.symm))
          · rintro (h | h)
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨h ▸ hu, by rw [h, huv]⟩
        rw [this, Set.ncard_pair]
        intro h
        have e1 := hrk v h1; have e2 := hrk u hu
        rw [huv] at e2; rw [h] at e1; omega
      · obtain ⟨ω, rfl⟩ := hDe v (Or.inl ⟨h1, h2⟩)
        have : E0.neighborSet (b ω) = insert (f (b ω)) ((W ω).neighborSet (b ω)) := by
          ext y
          rw [SimpleGraph.mem_neighborSet, hE, uniq ω _ (Or.inr (Or.inl rfl)), Set.mem_insert_iff,
            SimpleGraph.mem_neighborSet]
          refine or_congr ⟨?_, fun h => Or.inl ⟨h1, h⟩⟩ Iff.rfl
          rintro (h | ⟨h3, h4⟩)
          · exact h.2
          · exact absurd (mem_image.2 ⟨y, h3, h4.symm⟩) h2
        rw [this, Set.ncard_insert_of_notMem ?_ (Set.toFinite _), w3 ω]
        intro h
        rcases w8 ω _ _ h with h | h
        · exact hes2 _ _ h
        · exact (hsD ω _ h).2 (mem_image_of_mem f h1)
    · have h2 : v ∈ D.image f := by
        rcases hrest with h | h | h
        · exact absurd h h1
        · exact h
        · obtain ⟨ω, h⟩ := h; exact absurd h (hs ω)
      obtain ⟨u, hu, huv⟩ := mem_image.1 h2
      obtain ⟨ω, rfl⟩ := hDe v (Or.inr ⟨h1, h2⟩)
      have : E0.neighborSet (b ω) = insert u ((W ω).neighborSet (b ω)) := by
        ext y
        rw [SimpleGraph.mem_neighborSet, hE, uniq ω _ (Or.inr (Or.inl rfl)), Set.mem_insert_iff,
          SimpleGraph.mem_neighborSet]
        refine or_congr ⟨?_, fun h => Or.inr ⟨h ▸ hu, by rw [h, huv]⟩⟩ Iff.rfl
        rintro (h | ⟨h3, h4⟩)
        · exact absurd h.1 h1
        · exact hfi h3 hu (h4.symm.trans huv.symm)
      rw [this, Set.ncard_insert_of_notMem ?_ (Set.toFinite _), w3 ω]
      intro h
      rcases w8 ω _ _ h with h | h
      · exact hes2 _ _ h
      · exact (hsD ω _ h).1 hu
  · intro i x hx y hy h
    rw [hE] at h
    rcases h with h | ⟨ω, h⟩
    · exact noL _ (hΓD i x hx).1 (hΓD i x hx).2 _ h
    · rcases w8 ω _ _ h with h | h
      · exact hin i x hx ω h
      · exact hin i y hy ω h
  · intro i x y hxy
    obtain ⟨ω, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hch i x y hxy
    · rw [← h1, ← h2]; exact (w7 ω).mono (hWle ω)
    · rw [← h1, ← h2]; exact ((w7 ω).mono (hWle ω)).symm
  · intro x y hxy
    rw [hE] at hxy
    rcases hxy with (⟨h1, rfl⟩ | ⟨h1, rfl⟩) | ⟨ω, h⟩
    · exact hf x h1
    · exact (hf y h1).symm
    · exact w1 ω h
  · intro i j hij
    obtain ⟨x, hx, y, hy, ω, h1, h2⟩ := hlink i j hij
    exact ⟨x, hx, y, hy, h1 ▸ h2 ▸ (w7 ω).mono (hWle ω)⟩
  · intro v
    -- along `f` the rank increases, so an end of a strand is reached
    have up : ∀ n v, v ∈ D ∨ v ∈ D.image f → (univ.sup h) - h v ≤ n →
        ∃ i, ∃ x < 2 * r i, E0.Reachable v (c i x) := by
      intro n
      induction n with
      | zero =>
        intro v hv hn
        by_cases h1 : v ∈ D
        · have e1 := hrk v h1
          have e2 : h (f v) ≤ univ.sup h := le_sup (mem_univ _)
          omega
        · obtain ⟨ω, rfl⟩ := hDe v (Or.inr ⟨h1, hv.resolve_left h1⟩)
          exact toG ω
      | succ n ih =>
        intro v hv hn
        by_cases h1 : v ∈ D
        · have e1 := hrk v h1
          obtain ⟨i, x, hx, h'⟩ := ih (f v) (Or.inr (mem_image_of_mem f h1)) (by omega)
          refine ⟨i, x, hx, .trans ?_ h'⟩
          exact SimpleGraph.Adj.reachable ((hE _ _).2 (Or.inl (Or.inl ⟨h1, rfl⟩)))
        · obtain ⟨ω, rfl⟩ := hDe v (Or.inr ⟨h1, hv.resolve_left h1⟩)
          exact toG ω
    rcases hcov v with ⟨i, x, hx, h⟩ | h | h | ⟨ω, h⟩
    · exact ⟨i, x, hx, h ▸ .refl _⟩
    · exact up _ v (Or.inl h) le_rfl
    · exact up _ v (Or.inr h) le_rfl
    · obtain ⟨i, x, hx, h'⟩ := hgw ω
      exact ⟨i, x, hx, h' ▸ (w6 ω v h).mono (hWle ω)⟩

end HamExp
