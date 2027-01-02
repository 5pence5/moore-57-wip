import PetersenParity.Forced.Final
/-! # Sparse patterns on up to 31 points

Theorem E for 16 points extends to 31 points, and Theorem D to 22 points. The search is not repeated: a sparse pattern on more than
16 points always has a line to which the second rule applies, by counting. -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Forced
open PetersenParity Finset
universe u v
variable {V : Type v} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
section
variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- The second rule at the line `st`, with the exact condition on the sizes. -/
theorem attach_line_deg (hG : Moore G k) (g : Girth5 H) (hd : ∀ w, 2 ≤ H.degree w) 
    (hs : ∀ S : Finset W, S.Nonempty → Occ G (H.induce ((S : Set W)ᶜ))) {s t : W} (st : H.Adj s t)
    (hk : ∀ n, 2 ≤ n → n + 2 ≤ H.degree s + H.degree t → n * (Fintype.card W - n - 1) < k)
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
  · refine hk _ (one_lt_card.2 ⟨s, sS, t, tS, st.ne⟩) ?_
    have h1 : S ⊆ insert s (insert t (((H.neighborFinset s).erase t).erase a ∪ ((H.neighborFinset t).erase s).erase b)) := by
      intro x hx
      rw [mS] at hx
      simp only [mem_insert, mem_union, mem_erase, H.mem_neighborFinset]
      by_cases e1 : x = s
      · exact Or.inl e1
      by_cases e2 : x = t
      · exact Or.inr (Or.inl e2)
      rcases hx with h | h | h | h
      · exact absurd h e1
      · exact absurd h e2
      · exact Or.inr (Or.inr (Or.inl ⟨h.2, e2, h.1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h.2, e1, h.1⟩))
    have h2 := card_le_card h1
    have h3 := card_insert_le s (insert t (((H.neighborFinset s).erase t).erase a ∪ ((H.neighborFinset t).erase s).erase b))
    have h4 := card_insert_le t (((H.neighborFinset s).erase t).erase a ∪ ((H.neighborFinset t).erase s).erase b)
    have h5 := card_union_le (((H.neighborFinset s).erase t).erase a) (((H.neighborFinset t).erase s).erase b)
    have h6 : (((H.neighborFinset s).erase t).erase a).card = H.degree s - 2 := by
      rw [card_erase_of_mem (by simpa using ⟨a2, a1⟩), card_erase_of_mem (by simpa using st), H.card_neighborFinset_eq_degree]; omega
    have h7 : (((H.neighborFinset t).erase s).erase b).card = H.degree t - 2 := by
      rw [card_erase_of_mem (by simpa using ⟨b2, b1⟩), card_erase_of_mem (by simpa using st.symm), H.card_neighborFinset_eq_degree]; omega
    have := hd s; have := hd t
    omega

/-- The neighbours of `t` that have exactly two neighbours. -/
def twos (H : SimpleGraph W) [DecidableRel H.Adj] (t : W) : Finset W := (H.neighborFinset t).filter fun s => H.degree s = 2

/-- If no two points of degree two are joined, `2|W|` is at most the sum of `2 + |twos t|` over the other points `t`. -/
theorem count_twos (h : ∀ s t, H.Adj s t → H.degree s = 2 → H.degree t ≠ 2) :
    2 * Fintype.card W ≤ ∑ t ∈ univ.filter (fun t => H.degree t ≠ 2), (2 + (twos H t).card) := by
  have h1 : ∑ t ∈ univ.filter (fun t => H.degree t ≠ 2), (twos H t).card = ∑ s ∈ univ.filter (fun s => H.degree s = 2), H.degree s := by
    have e1 : ∀ t, (twos H t).card = ((univ.filter fun s => H.degree s = 2).filter fun s => H.Adj t s).card := fun t => by
      congr 1; ext s; simp [twos, and_comm]
    have e2 : ∀ s ∈ univ.filter (fun s => H.degree s = 2), H.degree s = ((univ.filter fun t => H.degree t ≠ 2).filter fun t => H.Adj t s).card := by
      intro s hs
      rw [← H.card_neighborFinset_eq_degree]
      congr 1; ext t
      simp only [H.mem_neighborFinset, mem_filter, mem_univ, true_and]
      exact ⟨fun e => ⟨h s t e (mem_filter.1 hs).2, e.symm⟩, fun e => e.2.symm⟩
    rw [sum_congr rfl e2, sum_congr rfl fun t _ => e1 t]
    exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  rw [sum_add_distrib, h1, sum_congr rfl fun s hs => (mem_filter.1 hs).2, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  have := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun s => H.degree s = 2)
  rw [card_univ] at this
  change _ + (univ.filter fun t => H.degree t ≠ 2).card = _ at this
  omega

/-- A sparse pattern with many points has a line to which the second rule applies. -/
theorem exists_line (hd : ∀ w, 2 ≤ H.degree w) {c : ℕ} (hc : ∑ w, H.degree w ≤ 2 * (Fintype.card W + c)) (h3 : 3 * c < Fintype.card W) :
    ∃ s t, H.Adj s t ∧ H.degree s = 2 ∧ End H s t ∧ End H t s ∧ H.degree t ≤ 3 ∧ (5 * c < Fintype.card W → H.degree t = 2) := by
  have e2 : ∀ s t, H.Adj s t → H.degree s = 2 → End H s t := by
    intro s t st hs
    have : ((H.neighborFinset s).erase t).card = 1 := by
      rw [card_erase_of_mem (by simpa using st), H.card_neighborFinset_eq_degree, hs]
    obtain ⟨a, ha⟩ := card_eq_one.1 this
    exact ⟨a, fun w hw hwt => Or.inl (mem_singleton.1 (ha ▸ mem_erase.2 ⟨hwt, by simpa using hw⟩))⟩
  by_cases h : ∃ s t, H.Adj s t ∧ H.degree s = 2 ∧ H.degree t = 2
  · obtain ⟨s, t, st, hs, ht⟩ := h
    exact ⟨s, t, st, hs, e2 s t st hs, e2 t s st.symm ht, by omega, fun _ => ht⟩
  push Not at h
  have C := count_twos h
  -- the sum of `degree - 2`
  have D : ∑ t ∈ univ.filter (fun t => H.degree t ≠ 2), (H.degree t - 2) ≤ 2 * c := by
    have h1 : ∑ t, (H.degree t - 2) + 2 * Fintype.card W = ∑ t, H.degree t := by
      rw [← card_univ, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by have := hd t; omega
    have h2 := sum_le_sum_of_subset (f := fun t => H.degree t - 2) (filter_subset (fun t => H.degree t ≠ 2) univ)
    omega
  have le : ∀ t, (twos H t).card ≤ H.degree t := fun t => by
    rw [← H.card_neighborFinset_eq_degree]; exact card_filter_le _ _
  have big : ¬ 5 * c < Fintype.card W := by
    intro hb
    have : ∑ t ∈ univ.filter (fun t => H.degree t ≠ 2), (2 + (twos H t).card) ≤ ∑ t ∈ univ.filter (fun t => H.degree t ≠ 2), 5 * (H.degree t - 2) :=
      sum_le_sum fun t ht => by have := hd t; have := le t; have := (mem_filter.1 ht).2; omega
    rw [← mul_sum] at this
    omega
  by_cases h' : ∃ t, H.degree t = 3 ∧ 2 ≤ (twos H t).card
  · obtain ⟨t, ht, h2⟩ := h'
    obtain ⟨s, hs, s', hs', ne⟩ := one_lt_card.1 h2
    simp only [twos, mem_filter, H.mem_neighborFinset] at hs hs'
    refine ⟨s, t, hs.1.symm, hs.2, e2 s t hs.1.symm hs.2, ?_, ht.le, fun hb => absurd hb big⟩
    have : (((H.neighborFinset t).erase s).erase s').card = 1 := by
      rw [card_erase_of_mem (by simpa using ⟨ne.symm, hs'.1⟩), card_erase_of_mem (by simpa using hs.1), H.card_neighborFinset_eq_degree, ht]
    obtain ⟨a, ha⟩ := card_eq_one.1 this
    refine ⟨a, fun w hw hws => ?_⟩
    by_cases e : w = s'
    · exact Or.inr (e ▸ hs'.2)
    · exact Or.inl (mem_singleton.1 (ha ▸ mem_erase.2 ⟨e, mem_erase.2 ⟨hws, by simpa using hw⟩⟩))
  push Not at h'
  exfalso
  have : ∑ t ∈ univ.filter (fun t => H.degree t ≠ 2), (2 + (twos H t).card) ≤ ∑ t ∈ univ.filter (fun t => H.degree t ≠ 2), 3 * (H.degree t - 2) :=
    sum_le_sum fun t ht => by
      have := hd t; have := le t; have := (mem_filter.1 ht).2; have := h' t; omega
  rw [← mul_sum] at this
  omega
end

open Classical in
/-- Sparse patterns: any `s` points span at most `s + c` lines. -/
def Spans {W : Type*} (H : SimpleGraph W) (c : ℕ) : Prop := ∀ S : Finset W, (H.induce (S : Set W)).edgeFinset.card ≤ S.card + c

theorem Spans.part {U W : Type*} {H : SimpleGraph W} {K : SimpleGraph U} {c : ℕ} (t : Spans H c) (f : K ↪g H) : Spans K c := by
  classical
  intro S
  have h := t (S.map f.toEmbedding)
  rw [card_map] at h
  refine le_trans ?_ h
  let g : ↥(S : Set U) → ↥((S.map f.toEmbedding : Finset W) : Set W) := fun x => ⟨f x, mem_map_of_mem _ x.2⟩
  have hg : Function.Injective g := fun x y e => Subtype.ext (f.injective (congrArg Subtype.val e))
  refine card_le_card_of_injOn (Sym2.map g) (fun e he => ?_) (Sym2.map.injective hg).injOn
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rw [Sym2.map_mk, mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact f.map_adj_iff.2 he

theorem egirth_part {U W : Type*} {H : SimpleGraph W} {K : SimpleGraph U} (h : 5 ≤ H.egirth) (f : K ↪g H) : 5 ≤ K.egirth := by
  rw [SimpleGraph.le_egirth] at h ⊢
  intro a w hw
  have := h _ (w.map f.toHom) ((SimpleGraph.Walk.isCycle_map_iff_of_injective f.injective).2 hw)
  rwa [SimpleGraph.Walk.length_map] at this

theorem NoPetersen.part {U W : Type*} {H : SimpleGraph W} {K : SimpleGraph U} (t : NoPetersen H) (f : K ↪g H) : NoPetersen K :=
  fun g hg => t (f.toHom.comp g) (f.injective.comp hg)

theorem Spans.sum {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] {c : ℕ} (t : Spans H c) :
    ∑ w, H.degree w ≤ 2 * (Fintype.card W + c) := by
  classical
  have h := t univ
  rw [H.sum_degrees_eq_twice_card_edges, ← card_univ]
  refine Nat.mul_le_mul_left 2 (le_trans ?_ h)
  let g : W → ↥((univ : Finset W) : Set W) := fun x => ⟨x, by simp⟩
  have hg : Function.Injective g := fun x y e => congrArg Subtype.val e
  refine card_le_card_of_injOn (Sym2.map g) (fun e he => ?_) (Sym2.map.injective hg).injOn
  induction e using Sym2.ind with
  | _ x y =>
    simp only [Sym2.map_mk, mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
    exact he

variable (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth)
include hreg hcard hgirth

theorem large {c N : ℕ} (hc : c ≤ 5) (hN : N ≤ 31) (hcN : N ≤ 22 ∨ c ≤ 4) :
    ∀ n ≤ N, ∀ (W : Type u) [Fintype W] (H : SimpleGraph W), Fintype.card W = n → Girth5 H → (5 ≤ H.egirth) → NoPetersen H → Spans H c → Occ G H := by
  classical
  have B := Base.of_57 hreg hcard hgirth
  have := B.ne
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn W _ H hW g hH hP hs
    by_cases h16 : n ≤ 16
    · exact patterns_16 hreg hcard hgirth H hH (hW.trans_le h16) hP fun S => by
        have := hs S
        exact le_trans this (by omega)
    have small : ∀ S : Finset W, S.Nonempty → Occ G (H.induce ((S : Set W)ᶜ)) := by
      intro S hS
      let f : H.induce ((S : Set W)ᶜ) ↪g H := SimpleGraph.Embedding.induce _
      have hc : Fintype.card ↥((S : Set W)ᶜ) < n := by
        obtain ⟨x, hx⟩ := hS
        rw [← hW]
        exact Fintype.card_subtype_lt (x := x) (by simpa using hx)
      exact ih _ hc (by omega) _ _ rfl (g.part f) (egirth_part hH f) (hP.part f) (hs.part f)
    by_contra hno
    have hd : ∀ w, 2 ≤ H.degree w := fun v => by
      by_contra c'
      have := small {v} (singleton_nonempty v)
      rw [coe_singleton] at this
      exact hno (put_end B.moore (v := v) (by omega) (by omega) this)
    obtain ⟨s, t, st, h1, h2, h3, h4, h5⟩ := exists_line hd hs.sum (by omega)
    refine hno (attach_line_deg B.moore g hd small st (fun m m2 mle => ?_) h2 h3)
    rw [hW]
    by_cases h22 : n ≤ 22
    · have : m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl <;> omega
    · have := h5 (by omega)
      have : m = 2 := by omega
      subst this; omega

variable {W : Type u} [Fintype W] (H : SimpleGraph W) (hH : 5 ≤ H.egirth)
include hH

/-- **Theorem D for 22 points.** -/
theorem patterns_22 (hW : Fintype.card W ≤ 22) (hP : NoPetersen H) (hs : Spans H 5) : Nonempty (H ↪g G) :=
  large hreg hcard hgirth le_rfl (by norm_num) (Or.inl le_rfl) _ hW W H rfl (.of_egirth hH) hH hP hs

/-- **Theorem E for 31 points.** If `H` has girth at least five and at most 31 points, and any `s` of its points span at most `s + 4` lines,
then `H` is an induced subgraph of `G`. -/
theorem patterns_31 (hW : Fintype.card W ≤ 31) (hs : Spans H 4) : Nonempty (H ↪g G) := by
  classical
  refine large hreg hcard hgirth (by norm_num) le_rfl (Or.inr le_rfl) _ hW W H rfl (.of_egirth hH) hH (noPetersen_of_four fun S => ?_) hs
  convert hs S
end PetersenParity.Forced
