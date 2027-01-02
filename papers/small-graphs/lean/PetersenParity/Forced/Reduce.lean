import PetersenParity.Forced.Sound
/-! # Patterns that cannot be taken apart

If everything smaller than `H` occurs, then `H` occurs, or every point of `H` has at least two neighbours and the second rule
applies to no line of `H`. -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Forced
open PetersenParity Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

theorem put {v : W} (f : H.induce ({v}ᶜ : Set W) ↪g G) {z : V} (hz : ∀ w, f w ≠ z) (ha : ∀ w, G.Adj z (f w) ↔ H.Adj v w) :
    Occ G H := by
  let F : W → V := fun w => if h : w = v then z else f ⟨w, h⟩
  have Fv : F v = z := dite_eq_left rfl
  have Fw : ∀ w (h : w ≠ v), F w = f ⟨w, h⟩ := fun w h => dite_eq_right h
  refine ⟨⟨⟨F, fun a b e => ?_⟩, fun {a b} => ?_⟩⟩
  · by_cases ha' : a = v <;> by_cases hb : b = v
    · rw [ha', hb]
    · subst ha'; rw [Fv, Fw b hb] at e; exact absurd e.symm (hz _)
    · subst hb; rw [Fv, Fw a ha'] at e; exact absurd e (hz _)
    · rw [Fw a ha', Fw b hb] at e; exact congrArg Subtype.val (f.injective e)
  · change G.Adj (F a) (F b) ↔ H.Adj a b
    by_cases ha' : a = v <;> by_cases hb : b = v
    · subst ha'; subst hb; simp
    · subst ha'; rw [Fv, Fw b hb]; exact ha _
    · subst hb; rw [Fv, Fw a ha', G.adj_comm, H.adj_comm]; exact ha _
    · rw [Fw a ha', Fw b hb]; exact f.map_adj_iff

/-- A neighbour of `y` outside `R` that is joined to nothing else in `R`. -/
theorem free (hG : Moore G k) {R : Finset V} {y : V} (hy : y ∈ R) (hR : R.card ≤ k) : ∃ p, G.Adj p y ∧ ¬ Moore.Hit G R y p := by
  classical
  by_contra c
  push Not at c
  have h1 : ((G.neighborFinset y).filter fun z => Moore.Hit G R y z).card ≤ R.card - 1 := hG.card_hit R (G.neighborFinset y) id hy Function.injective_id.injOn fun z hz => by
    rw [SimpleGraph.mem_neighborFinset] at hz; exact hz.symm
  rw [filter_true_of_mem fun z hz => c z (by rw [SimpleGraph.mem_neighborFinset] at hz; exact hz.symm),
    SimpleGraph.card_neighborFinset_eq_degree, hG.regular y] at h1
  have := card_pos.2 ⟨y, hy⟩
  omega

/-- A point with at most one neighbour can be put back. -/
theorem put_end (hG : Moore G k) [Nonempty V] {v : W} (hv : H.degree v ≤ 1) (hk : Fintype.card W ≤ k)
    (h : Occ G (H.induce ({v}ᶜ : Set W))) : Occ G H := by
  obtain ⟨f⟩ := h
  let R : Finset V := univ.image f
  have hR : R.card + 1 ≤ k := by
    have h1 : R.card ≤ Fintype.card ↥({v}ᶜ : Set W) := card_image_le
    have h2 : Fintype.card ↥({v}ᶜ : Set W) = Fintype.card W - 1 := by
      rw [Fintype.card_compl_set]; simp
    have : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨v⟩
    omega
  have fR : ∀ w, f w ∈ R := fun w => mem_image_of_mem _ (mem_univ _)
  by_cases h0 : ∃ x, H.Adj v x
  · obtain ⟨x, hx⟩ := h0
    have hxv : x ∈ ({v}ᶜ : Set W) := hx.ne'
    obtain ⟨p, h1, h2⟩ := free hG (fR ⟨x, hxv⟩) (by omega)
    refine put f (z := p) (fun w e => Moore.nmem_of h2 (e ▸ fR w)) fun w => ⟨fun e => ?_, fun e => ?_⟩
    · have := f.injective (Moore.hit_of h2 (fR w) e); subst this; exact hx
    · have : (w : W) = x := card_le_one.1 (by rw [H.card_neighborFinset_eq_degree]; exact hv) _ (by simpa using e) _
        (by simpa using hx)
      have : w = ⟨x, hxv⟩ := Subtype.ext this
      rw [this]; exact h1
  · push Not at h0
    by_cases hR0 : R.Nonempty
    · obtain ⟨y, hy⟩ := hR0
      obtain ⟨p, h1, h2⟩ := free hG hy (by omega)
      obtain ⟨q, h3, h4⟩ := free hG (mem_insert_self p R) (by rw [card_insert_of_notMem (Moore.nmem_of h2)]; exact hR)
      refine put f (z := q) (fun w e => Moore.nmem_of h4 (mem_insert_of_mem (e ▸ fR w))) fun w => ⟨fun e => ?_, fun e => absurd e (h0 _)⟩
      exact absurd (Moore.hit_of h4 (mem_insert_of_mem (fR w)) e ▸ fR w) (Moore.nmem_of h2)
    · refine put f (z := Classical.arbitrary V) (fun w => absurd ⟨_, fR w⟩ hR0) fun w => absurd ⟨_, fR w⟩ hR0

/-- At one end `s` of a line `st`, a neighbour `a ≠ t` such that all others, besides `t`, have exactly two neighbours. -/
theorem End.pick {s t : W} (h : End H s t) (hs : 2 ≤ H.degree s) (st : H.Adj s t) :
    ∃ a, H.Adj s a ∧ a ≠ t ∧ ∀ w, H.Adj s w → w ≠ t → w ≠ a → Two H w := by
  obtain ⟨a, ha⟩ := h
  by_cases h1 : H.Adj s a ∧ a ≠ t
  · exact ⟨a, h1.1, h1.2, fun w hw h2 h3 => (ha w hw h2).resolve_left h3⟩
  · have : 0 < ((H.neighborFinset s).erase t).card := by
      rw [card_erase_of_mem (by simpa using st), H.card_neighborFinset_eq_degree]; omega
    obtain ⟨b, hb⟩ := card_pos.1 this
    rw [mem_erase, H.mem_neighborFinset] at hb
    exact ⟨b, hb.2, hb.1, fun w hw h2 _ => (ha w hw h2).resolve_left fun e => h1 ⟨e ▸ hw, e ▸ h2⟩⟩

/-- The second rule at the line `st`. -/
theorem attach_line (hG : Moore G k) (g : Girth5 H) (hd : ∀ w, 2 ≤ H.degree w) (hk : (Fintype.card W - 1) ^ 2 < 4 * k)
    (hs : ∀ S : Finset W, S.Nonempty → Occ G (H.induce ((S : Set W)ᶜ))) {s t : W} (st : H.Adj s t)
    (h1 : End H s t) (h2 : End H t s) : Occ G H := by
  obtain ⟨a, a1, a2, a3⟩ := h1.pick (hd s) st
  obtain ⟨b, b1, b2, b3⟩ := h2.pick (hd t) st.symm
  have other : ∀ x y : W, Two H x → H.Adj x y → ∃ z, H.Adj x z ∧ z ≠ y ∧ ∀ w, H.Adj x w → w ≠ y → w = z := by
    intro x y hx hy
    have : (H.neighborFinset x).card = 2 := by rw [H.card_neighborFinset_eq_degree]; exact hx
    obtain ⟨p, q, hpq, e⟩ := card_eq_two.1 this
    have h : ∀ w, H.Adj x w ↔ w = p ∨ w = q := fun w => by rw [← H.mem_neighborFinset, e]; simp
    rcases (h y).1 hy with rfl | rfl
    · exact ⟨q, (h q).2 (Or.inr rfl), hpq.symm, fun w hw ne => ((h w).1 hw).resolve_left ne⟩
    · exact ⟨p, (h p).2 (Or.inl rfl), hpq, fun w hw ne => ((h w).1 hw).resolve_right ne⟩
  let S : Finset W := univ.filter fun x => x = s ∨ x = t ∨ (H.Adj s x ∧ x ≠ a) ∨ (H.Adj t x ∧ x ≠ b)
  have mS : ∀ x, x ∈ S ↔ x = s ∨ x = t ∨ (H.Adj s x ∧ x ≠ a) ∨ (H.Adj t x ∧ x ≠ b) := fun x => by simp [S]
  have sS := (mS s).2 (Or.inl rfl)
  have tS := (mS t).2 (Or.inr (Or.inl rfl))
  have aS : a ∉ S := by
    rw [mS]; rintro (h | h | h | h)
    · exact a1.ne' h
    · exact a2 h
    · exact h.2 rfl
    · exact g.tri a1 h.1.symm st.symm
  have bS : b ∉ S := by
    rw [mS]; rintro (h | h | h | h)
    · exact b2 h
    · exact b1.ne' h
    · exact g.tri b1 h.1.symm st
    · exact h.2 rfl
  have key : ∀ x, ∃ c, x ∈ S → (H.Adj x c ∧ c ∉ S) ∧ ∀ w, w ∉ S → H.Adj x w → w = c := by
    intro x
    by_cases e1 : x = s
    · subst e1
      exact ⟨a, fun _ => ⟨⟨a1, aS⟩, fun w hw h => by by_contra ne; exact hw ((mS w).2 (Or.inr (Or.inr (Or.inl ⟨h, ne⟩))))⟩⟩
    by_cases e2 : x = t
    · subst e2
      exact ⟨b, fun _ => ⟨⟨b1, bS⟩, fun w hw h => by by_contra ne; exact hw ((mS w).2 (Or.inr (Or.inr (Or.inr ⟨h, ne⟩))))⟩⟩
    by_cases hx : x ∈ S
    · rcases (mS x).1 hx with h | h | h | h
      · exact absurd h e1
      · exact absurd h e2
      · obtain ⟨z, z1, z2, z3⟩ := other x s (a3 x h.1 e2 h.2) h.1.symm
        refine ⟨z, fun _ => ⟨⟨z1, ?_⟩, fun w hw hw' => z3 w hw' fun e => hw (e ▸ sS)⟩⟩
        rw [mS]; rintro (q | rfl | q | q)
        · exact z2 q
        · exact g.tri h.1 z1 st.symm
        · exact g.tri h.1 z1 q.1.symm
        · exact e2 (g.uniq z2.symm h.1.symm z1 st.symm q.1)
      · obtain ⟨z, z1, z2, z3⟩ := other x t (b3 x h.1 e1 h.2) h.1.symm
        refine ⟨z, fun _ => ⟨⟨z1, ?_⟩, fun w hw hw' => z3 w hw' fun e => hw (e ▸ tS)⟩⟩
        rw [mS]; rintro (rfl | q | q | q)
        · exact g.tri h.1 z1 st
        · exact z2 q
        · exact e1 (g.uniq z2.symm h.1.symm z1 st q.1)
        · exact g.tri h.1 z1 q.1.symm
    · exact ⟨x, fun h => absurd h hx⟩
  choose c hc using key
  refine hG.attach g S c sS tS st (fun x hx => ?_) (fun x hx => (hc x hx).1) (fun x hx => (hc x hx).2) ?_ (hs S ⟨s, sS⟩)
  · rcases (mS x).1 hx with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h.1.symm))
    · exact Or.inr (Or.inr (Or.inr h.1.symm))
  · have q : S.card < Fintype.card W := card_lt_univ_of_notMem aS
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt q
    rw [hr, show S.card + r + 1 - 1 = S.card + r by omega] at hk
    rw [hr, show S.card + r + 1 - S.card - 1 = r by omega]
    zify at hk ⊢
    nlinarith [sq_nonneg ((S.card : ℤ) - r)]

/-- If all smaller parts of `H` occur, then `H` occurs or `H` cannot be taken apart. -/
theorem occ_or_stiff (hG : Moore G k) [Nonempty V] (g : Girth5 H) (hk : (Fintype.card W - 1) ^ 2 < 4 * k) (hk' : Fintype.card W ≤ k)
    (hs : ∀ S : Finset W, S.Nonempty → Occ G (H.induce ((S : Set W)ᶜ))) :
    Occ G H ∨ (∀ w, 2 ≤ H.degree w) ∧ ∀ s t, H.Adj s t → End H s t → End H t s → False := by
  by_cases h : Occ G H
  · exact Or.inl h
  have hd : ∀ w, 2 ≤ H.degree w := fun v => by
    by_contra c
    have := hs {v} (singleton_nonempty v)
    rw [coe_singleton] at this
    exact h (put_end hG (v := v) (by omega) hk' this)
  exact Or.inr ⟨hd, fun s t st h1 h2 => h (attach_line hG g hd hk hs st h1 h2)⟩
end PetersenParity.Forced
