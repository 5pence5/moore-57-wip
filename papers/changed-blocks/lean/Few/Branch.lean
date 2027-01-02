import Kept.Free48

/-!
# Ten erased branches: lemmas for Theorem 1.7

`extends_branch`: if one erased branch has the same neighbourhoods in both graphs, it can be put back, and the
theorem for 48 kept branches of paper 35 does the rest.
-/

namespace Kept

open Finset
open scoped Classical

namespace Sys

variable {L X E X' E' : Type*} [Fintype L] [Fintype X] [Fintype E] [Fintype X'] [Fintype E']
  {J N : L → L → Prop} {t : ℕ}

/-- The trace of `x` in `S'` is no trace of `S`. -/
def New (S : Sys L X E J N t) (S' : Sys L X' E' J N t) (x : X') : Prop := ∀ y, S.tr y ≠ S'.tr x

theorem meet_one (S : Sys L X E J N t) {b y : X} (h : y ≠ b) : #(S.tr b ∩ S.tr y) ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  simp only [mem_inter, mem_tr] at hp hq
  by_contra hne
  exact h (S.lin y b p q hne hp.2 hq.2 hp.1 hq.1)

theorem card_erased (S : Sys L X E J N 47) (hE : Fintype.card E = 10) (hL : Fintype.card L = 2632) :
    Fintype.card X = 560 := by
  have h1 := card_eq_sum_card_fiberwise (f := S.br) (s := univ) (t := univ) (by simp)
  rw [sum_congr rfl (fun e _ => (by have := S.card_br e; omega : #{x | S.br x = e} = 56)), card_univ] at h1
  simpa [hE] using h1

end Sys

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
  {r : V} {r' : V'} {E : Finset V} {E' : Finset V'} {k : ℕ}

/-- An isomorphism from a one-to-one relation. -/
theorem iso_of_rel {P : Set V} {Q : Set V'} (R : V → V' → Prop) (h1 : ∀ v ∈ P, ∃ w ∈ Q, R v w)
    (h2 : ∀ w ∈ Q, ∃ v ∈ P, R v w) (h3 : ∀ v w w', R v w → R v w' → w = w')
    (h4 : ∀ v v' w, R v w → R v' w → v = v')
    (h5 : ∀ v w v' w', R v w → R v' w' → (G'.Adj w w' ↔ G.Adj v v')) :
    ∃ f : G.induce P ≃g G'.induce Q, ∀ v, R v.1 (f v).1 := by
  choose f f1 f2 using h1
  choose g g1 g2 using h2
  exact ⟨⟨⟨fun v => ⟨f v.1 v.2, f1 _ _⟩, fun w => ⟨g w.1 w.2, g1 _ _⟩,
    fun v => Subtype.ext (h4 _ _ _ (g2 _ _) (f2 _ _)), fun w => Subtype.ext (h3 _ _ _ (f2 _ _) (g2 _ _))⟩,
    fun {u v} => h5 _ _ _ _ (f2 _ _) (f2 _ _)⟩, fun v => f2 _ _⟩

/-- Kept after the branch of `c` is put back. -/
theorem kept_erase (hG : Moore G k) (hE : ∀ e ∈ E, G.Adj r e) {c : V} (hc : c ∈ E) (v : V) :
    IsKept G r (E.erase c) v ↔ IsKept G r E v ∨ v = c ∨ (G.Adj c v ∧ v ≠ r) := by
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl (.inl h)
    · by_cases hv : v = r
      · exact .inl (.inl hv)
      by_cases h3 : v = c
      · exact .inr (.inl h3)
      by_cases h4 : G.Adj c v
      · exact .inr (.inr ⟨h4, hv⟩)
      refine .inl (.inr ⟨fun h => h1 (mem_erase.2 ⟨h3, h⟩), fun e he h => ?_⟩)
      by_cases h5 : e = c
      · exact h4 (h5 ▸ h)
      · exact h2 e (mem_erase.2 ⟨h5, he⟩) h
  · rintro (h | h | ⟨h1, h2⟩)
    · exact h.imp id fun h => ⟨fun h1 => h.1 (mem_erase.1 h1).2, fun e he => h.2 e (mem_erase.1 he).2⟩
    · subst h
      exact .inr ⟨by simp, fun e he h => hG.tri r e v (hE e (mem_erase.1 he).2) h (hE v hc)⟩
    · refine .inr ⟨fun h => hG.tri r c v (hE c hc) h1 (hE v (mem_erase.1 h).2), fun e he h => ?_⟩
      exact (mem_erase.1 he).1 (par_eq hG hE h2 (hE e (mem_erase.1 he).2) h (hE c hc) h1)

/-- `x` and `y` have the same kept neighbours. -/
def Same (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v}) (x : V) (y : V') : Prop :=
  ∀ v, G'.Adj y (φ v).1 ↔ G.Adj x v.1

/-- **A branch is put back.** -/
theorem branch_add (hG : Moore G k) (hG' : Moore G' k) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (h1 : #E < k)
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v})
    (hr : (φ ⟨r, .inl rfl⟩).1 = r') {c : V} {c' : V'} (hc : c ∈ E) (hc' : c' ∈ E')
    (a : ∀ x, G.Adj c x → x ≠ r → ∃ y, G'.Adj c' y ∧ y ≠ r' ∧ Same φ x y)
    (b : ∀ y, G'.Adj c' y → y ≠ r' → ∃ x, G.Adj c x ∧ x ≠ r ∧ Same φ x y) :
    ∃ f : G.induce {v | IsKept G r (E.erase c) v} ≃g G'.induce {v | IsKept G' r' (E'.erase c') v},
      ∀ (v : {v | IsKept G r E v}) (h : IsKept G r (E.erase c) v.1), (f ⟨v.1, h⟩).1 = (φ v).1 := by
  let R : V → V' → Prop := fun v w => (∃ h : IsKept G r E v, (φ ⟨v, h⟩).1 = w) ∨ (v = c ∧ w = c') ∨
    (G.Adj c v ∧ v ≠ r ∧ G'.Adj c' w ∧ w ≠ r' ∧ Same φ v w)
  have no : ¬ IsKept G r E c := fun h =>
    h.elim (fun h => G.loopless.irrefl r (by simpa [h] using hE _ hc)) fun h => h.1 hc
  have no' : ¬ IsKept G' r' E' c' := fun h =>
    h.elim (fun h => G'.loopless.irrefl r' (by simpa [h] using hE' _ hc')) fun h => h.1 hc'
  have nx : ∀ {x}, G.Adj c x → x ≠ r → ¬ IsKept G r E x := fun h h2 => (isLost hG hE hc h2 h).1
  have nx' : ∀ {x}, G'.Adj c' x → x ≠ r' → ¬ IsKept G' r' E' x := fun h h2 => (isLost hG' hE' hc' h2 h).1
  have nbr : ∀ {x}, G.Adj c x → x ≠ r → ∃ v : {v | IsKept G r E v}, G.Adj x v.1 := by
    intro x h h2
    have h3 := size_aux hG hE ⟨x, isLost hG hE hc h2 h⟩
    obtain ⟨p, hp⟩ := card_pos.1 (by rw [h3]; omega)
    exact ⟨⟨p.1, p.2.1⟩, by simpa using hp⟩
  have rt : ∀ v (h : IsKept G r E v), G.Adj v c ↔ v = r := fun v h =>
    ⟨fun h1 => h.resolve_right fun h2 => h2.2 c hc h1.symm, fun h => h ▸ hE c hc⟩
  have rt' : ∀ v (h : IsKept G' r' E' v), G'.Adj v c' ↔ v = r' := fun v h =>
    ⟨fun h1 => h.resolve_right fun h2 => h2.2 c' hc' h1.symm, fun h => h ▸ hE' c' hc'⟩
  have rr : ∀ v (h : IsKept G r E v), (φ ⟨v, h⟩).1 = r' ↔ v = r := by
    intro v h
    constructor
    · intro h2
      exact congrArg Subtype.val (φ.injective (Subtype.ext (h2.trans hr.symm)))
    · rintro rfl; exact hr
  obtain ⟨f, hf⟩ := iso_of_rel (G := G) (G' := G') (P := {v | IsKept G r (E.erase c) v})
    (Q := {v | IsKept G' r' (E'.erase c') v}) R (by
      intro v hv
      rcases (kept_erase hG hE hc v).1 hv with h | h | ⟨h, h2⟩
      · exact ⟨_, (kept_erase hG' hE' hc' _).2 (.inl (φ ⟨v, h⟩).2), .inl ⟨h, rfl⟩⟩
      · exact ⟨c', (kept_erase hG' hE' hc' _).2 (.inr (.inl rfl)), .inr (.inl ⟨h, rfl⟩)⟩
      · obtain ⟨y, h3, h4, h5⟩ := a v h h2
        exact ⟨y, (kept_erase hG' hE' hc' _).2 (.inr (.inr ⟨h3, h4⟩)), .inr (.inr ⟨h, h2, h3, h4, h5⟩)⟩)
    (by
      intro w hw
      rcases (kept_erase hG' hE' hc' w).1 hw with h | h | ⟨h, h2⟩
      · obtain ⟨⟨v, hv⟩, e⟩ := φ.surjective ⟨w, h⟩
        exact ⟨v, (kept_erase hG hE hc _).2 (.inl hv), .inl ⟨hv, congrArg Subtype.val e⟩⟩
      · exact ⟨c, (kept_erase hG hE hc _).2 (.inr (.inl rfl)), .inr (.inl ⟨rfl, h⟩)⟩
      · obtain ⟨y, h3, h4, h5⟩ := b w h h2
        exact ⟨y, (kept_erase hG hE hc _).2 (.inr (.inr ⟨h3, h4⟩)), .inr (.inr ⟨h3, h4, h, h2, h5⟩)⟩)
    (by
      rintro v w w' (⟨h, e⟩ | ⟨h, e⟩ | ⟨h, h2, h3, h4, h5⟩) (⟨g, e'⟩ | ⟨g, e'⟩ | ⟨g, g2, g3, g4, g5⟩)
      · exact e.symm.trans e'
      · exact absurd (g ▸ h) no
      · exact absurd h (nx g g2)
      · exact absurd (h ▸ g) no
      · exact e.trans e'.symm
      · exact absurd (h ▸ g) (G.loopless.irrefl c)
      · exact absurd g (nx h h2)
      · exact absurd (g ▸ h) (G.loopless.irrefl c)
      · obtain ⟨p, hp⟩ := nbr h h2
        exact (hG'.quad c' (φ p).1 w w' h3 ((h5 p).2 hp) g3 ((g5 p).2 hp)).resolve_left
          fun h6 => no' (h6 ▸ (φ p).2))
    (by
      rintro v v' w (⟨h, e⟩ | ⟨h, e⟩ | ⟨h, h2, h3, h4, h5⟩) (⟨g, e'⟩ | ⟨g, e'⟩ | ⟨g, g2, g3, g4, g5⟩)
      · exact congrArg Subtype.val (φ.injective (Subtype.ext (e.trans e'.symm)))
      · exact absurd (e'.symm.trans e.symm ▸ (φ ⟨v, h⟩).2) no'
      · exact absurd (e ▸ (φ ⟨v, h⟩).2) (nx' g3 g4)
      · exact absurd (e.symm.trans e'.symm ▸ (φ ⟨v', g⟩).2) no'
      · exact h.trans g.symm
      · exact absurd (e ▸ g3) (G'.loopless.irrefl c')
      · exact absurd (e' ▸ (φ ⟨v', g⟩).2) (nx' h3 h4)
      · exact absurd (e' ▸ h3) (G'.loopless.irrefl c')
      · obtain ⟨p, hp⟩ := nbr h h2
        exact (hG.quad c p.1 v v' h hp g ((g5 p).1 ((h5 p).2 hp))).resolve_left fun h6 => no (h6 ▸ p.2))
    (by
      rintro v w v' w' (⟨h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, h2, h3, h4, h5⟩) (⟨g, rfl⟩ | ⟨rfl, rfl⟩ | ⟨g, g2, g3, g4, g5⟩)
      · exact φ.map_rel_iff (a := ⟨v, h⟩) (b := ⟨v', g⟩)
      · rw [rt v h, rt' _ (φ ⟨v, h⟩).2, rr]
      · rw [G'.adj_comm, G.adj_comm]; exact g5 ⟨v, h⟩
      · rw [G'.adj_comm, G.adj_comm, rt v' g, rt' _ (φ ⟨v', g⟩).2, rr]
      · simp
      · exact iff_of_true g3 g
      · exact h5 ⟨v', g⟩
      · exact iff_of_true h3.symm h.symm
      · exact iff_of_false (hG'.tri w c' w' h3.symm g3) (hG.tri v c v' h.symm g))
  refine ⟨f, fun v h => ?_⟩
  rcases hf ⟨v.1, h⟩ with ⟨_, e⟩ | ⟨e, _⟩ | ⟨h2, h3, _⟩
  · exact e.symm
  · have e : v.1 = c := e
    exact absurd (e ▸ v.2) no
  · exact absurd v.2 (nx h2 h3)

/-- Two Moore graphs with one kept part give two systems on the same leaves. -/
theorem pair (hG : Moore G k) (hG' : Moore G' k) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) {t : ℕ} (ht : k - #E = t) (ht' : k - #E' = t)
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v})
    (hr : (φ ⟨r, .inl rfl⟩).1 = r') :
    ∃ (S : Sys (Leaf G r E) (Lost G r E) E (JJ G r E) (fun p q => G.Adj p.1 q.1) t)
      (S' : Sys (Leaf G r E) (Lost G' r' E') E' (JJ G r E) (fun p q => G.Adj p.1 q.1) t),
      S.Tight ∧ S'.Tight ∧ (∀ x e, S.br x = e ↔ G.Adj e.1 x.1) ∧ (∀ x e, S'.br x = e ↔ G'.Adj e.1 x.1) ∧
      ∀ x y, S'.tr y = S.tr x ↔ Same φ x.1 y.1 := by
  have hN : ∀ p q : Leaf G r E, G'.Adj (leafEquiv φ hr p).1 (leafEquiv φ hr q).1 ↔ G.Adj p.1 q.1 :=
    fun p q => φ.map_rel_iff
  have hJ : ∀ p q : Leaf G r E, JJ G' r' E' (leafEquiv φ hr p) (leafEquiv φ hr q) ↔ JJ G r E p q := by
    intro p q
    unfold JJ
    rw [(leafEquiv φ hr).injective.ne_iff, hN]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h w hw h3 h4 => ?_,
      fun h w hw h3 h4 => ?_⟩
    · exact h _ (φ ⟨w, hw⟩).2 (φ.map_rel_iff.2 h3) (φ.map_rel_iff.2 h4)
    · obtain ⟨⟨u, hu⟩, huw⟩ := φ.surjective ⟨w, hw⟩
      have e : w = (φ ⟨u, hu⟩).1 := (congrArg Subtype.val huw).symm
      subst e
      exact h u hu (φ.map_rel_iff.1 h3) (φ.map_rel_iff.1 h4)
  refine ⟨sys hG hE ht, (sys hG' hE' ht').pull (leafEquiv φ hr) hJ hN, sys_tight hG hE ht,
    (sys_tight hG' hE' ht').pull (leafEquiv φ hr) hJ hN, fun x e => brr_eq hG hE, fun x e => brr_eq hG' hE',
    fun x y => ?_⟩
  have h1 : ∀ p : Leaf G r E, p ∈ ((sys hG' hE' ht').pull (leafEquiv φ hr) hJ hN).tr y ↔
      G'.Adj y.1 (φ ⟨p.1, p.2.1⟩).1 := fun p => Sys.mem_tr _
  have h2 : ∀ p : Leaf G r E, p ∈ (sys hG hE ht).tr x ↔ G.Adj x.1 p.1 := fun p => Sys.mem_tr _
  constructor
  · intro h v
    have key : ∀ hp : v.1 ≠ r ∧ ¬ G.Adj r v.1, G'.Adj y.1 (φ v).1 ↔ G.Adj x.1 v.1 := fun hp => by
      rw [← h1 ⟨v.1, v.2, hp⟩, ← h2 ⟨v.1, v.2, hp⟩, h]
    constructor
    · intro h3
      have h4 := isLeaf hG' hE' y (φ v).2 h3
      refine (key ⟨fun h5 => h4.2.1 ?_, fun h5 => h4.2.2 ?_⟩).1 h3
      · exact (congrArg (fun a => (φ a).1) (Subtype.ext h5 : v = ⟨r, .inl rfl⟩)).trans hr
      · have h6 : (G.induce {v | IsKept G r E v}).Adj ⟨r, .inl rfl⟩ v := h5
        have h7 := φ.map_rel_iff.2 h6
        have h8 : G'.Adj (φ ⟨r, .inl rfl⟩).1 (φ v).1 := h7
        rwa [hr] at h8
    · intro h3
      have h4 := isLeaf hG hE x v.2 h3
      exact (key ⟨h4.2.1, h4.2.2⟩).2 h3
  · intro h
    ext p
    rw [h1, h2]; exact h ⟨p.1, p.2.1⟩

/-- A whole common branch is enough when ten branches are erased. -/
theorem extends_branch (hG : Moore G 57) (hG' : Moore G' 57) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (h : #E = 10) (h' : #E' = 10)
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v})
    (hr : (φ ⟨r, .inl rfl⟩).1 = r') {c : V} {c' : V'} (hc : c ∈ E) (hc' : c' ∈ E')
    (a : ∀ x, G.Adj c x → x ≠ r → ∃ y, G'.Adj c' y ∧ y ≠ r' ∧ Same φ x y)
    (b : ∀ y, G'.Adj c' y → y ≠ r' → ∃ x, G.Adj c x ∧ x ≠ r ∧ Same φ x y) :
    ∃ ψ : G ≃g G', ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 := by
  obtain ⟨f, hf⟩ := branch_add hG hG' hE hE' (by omega) φ hr hc hc' a b
  obtain ⟨ψ, hψ⟩ := extends_free48 hG hG' (fun e he => hE e (mem_erase.1 he).2)
    (fun e he => hE' e (mem_erase.1 he).2) (by rw [card_erase_of_mem hc, card_erase_of_mem hc', h, h'])
    (by rw [card_erase_of_mem hc, h]) f
  exact ⟨ψ, fun v => (hψ ⟨v.1, (kept_erase hG hE hc _).2 (.inl v.2)⟩).trans (hf v _)⟩

end Kept
