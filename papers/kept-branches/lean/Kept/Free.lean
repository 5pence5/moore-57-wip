import Kept.Graph

/-!
# The root is found, not given

An isomorphism between the kept parts need not be told to map root to root.
-/

namespace Kept

open Finset
open scoped Classical

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
  {r : V} {r' : V'} {E : Finset V} {E' : Finset V'} {k : ℕ}

/-- A kept vertex has degree `k` in the kept part exactly when all its neighbours are kept. -/
theorem full (hG : Moore G k) (v : {v | IsKept G r E v}) :
    #{w | (G.induce {v | IsKept G r E v}).Adj v w} = k ↔ ∀ w, G.Adj v.1 w → IsKept G r E w := by
  have e : #{w | (G.induce {v | IsKept G r E v}).Adj v w} =
      #{w ∈ ({w | G.Adj v.1 w} : Finset V) | IsKept G r E w} :=
    card_bij (fun w _ => w.1) (fun w hw => by simpa using ⟨by simpa using hw, w.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun w hw => by simp at hw; exact ⟨⟨w, hw.2⟩, by simpa using hw.1, rfl⟩)
  rw [e]
  constructor
  · intro h w hw
    have h1 := eq_of_subset_of_card_le (filter_subset (IsKept G r E) ({w | G.Adj v.1 w} : Finset V))
      (by rw [h, hG.deg])
    have h2 : w ∈ ({w | G.Adj v.1 w} : Finset V) := by simpa using hw
    rw [← h1] at h2
    exact (mem_filter.1 h2).2
  · intro h
    rw [filter_true_of_mem (fun w hw => h w (by simpa using hw)), hG.deg]

/-- The vertices whose neighbours are all kept are the centres of the kept branches. -/
theorem centre (hG : Moore G k) (hE : ∀ e ∈ E, G.Adj r e) (hne : E.Nonempty)
    (v : {v | IsKept G r E v}) : (∀ w, G.Adj v.1 w → IsKept G r E w) ↔ G.Adj r v.1 := by
  obtain ⟨v, hv0⟩ := v
  change (∀ w, G.Adj v w → IsKept G r E w) ↔ G.Adj r v
  have hv0 : IsKept G r E v := hv0
  obtain ⟨e, he⟩ := hne
  have no : ∀ {e : V}, e ∈ E → ¬ IsKept G r E e := fun he h =>
    h.elim (fun h => G.loopless.irrefl r (by simpa [h] using hE _ he)) fun h => h.1 he
  constructor
  · intro h
    by_contra h1
    have hv : v ≠ r := fun h2 => no he (h e (h2 ▸ hE e he))
    have hve : v ≠ e := fun h2 => no he (h2 ▸ hv0)
    obtain ⟨w, h3, h4⟩ := hG.diam v e hve (fun h3 => no he (h e h3))
    refine (h w h3).elim (fun h5 => h1 (by rw [← h5]; exact h3.symm)) fun h5 => h5.2 e he h4.symm
  · intro h w hw
    by_cases hwr : w = r
    · exact .inl hwr
    refine .inr ⟨fun h1 => hG.tri r v w h hw (hE w h1), fun e' he' h1 => ?_⟩
    have := par_eq hG hE hwr h hw (hE e' he') h1
    exact no he' (this ▸ hv0)

/-- An isomorphism between the kept parts maps root to root. -/
theorem root_root (hG : Moore G k) (hG' : Moore G' k) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (hne : E.Nonempty) (hne' : E'.Nonempty) (h2 : #E + 2 ≤ k)
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v}) :
    (φ ⟨r, .inl rfl⟩).1 = r' := by
  have key : ∀ a : {v | IsKept G r E v}, G.Adj r a.1 → G'.Adj r' (φ a).1 := by
    intro a ha
    rw [← centre hG' hE' hne', ← full hG', ← (full hG a).2 ((centre hG hE hne a).2 ha)]
    symm
    refine card_bij (fun w _ => φ w) (fun w hw => ?_) (fun _ _ _ _ h => φ.injective h)
      fun w hw => ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    · rw [mem_filter] at hw ⊢; exact ⟨mem_univ _, φ.map_rel_iff.2 hw.2⟩
    · rw [mem_filter] at hw ⊢
      exact ⟨mem_univ _, φ.map_rel_iff.1 (by rw [φ.apply_symm_apply]; exact hw.2)⟩
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by
    rw [card_sdiff_of_subset (fun e he => by simpa using hE e he), hG.deg]; omega :
      1 < #(({a | G.Adj r a} : Finset V) \ E))
  simp only [mem_sdiff, mem_filter, mem_univ, true_and] at ha hb
  have kp : ∀ {a}, G.Adj r a → a ∉ E → IsKept G r E a := fun h1 h2 =>
    .inr ⟨h2, fun e he h => hG.tri r e _ (hE e he) h h1⟩
  have up : ∀ a : {v | IsKept G r E v}, G.Adj r a.1 → G'.Adj (φ ⟨r, .inl rfl⟩).1 (φ a).1 :=
    fun a h => by
      have h1 : (G.induce {v | IsKept G r E v}).Adj ⟨r, .inl rfl⟩ a := h
      exact φ.map_rel_iff.2 h1
  let a' : {v | IsKept G r E v} := ⟨a, kp ha.1 ha.2⟩
  let b' : {v | IsKept G r E v} := ⟨b, kp hb.1 hb.2⟩
  refine (hG'.quad _ r' (φ a').1 (φ b').1 (up a' ha.1) (key a' ha.1).symm (up b' hb.1)
    (key b' hb.1).symm).resolve_right fun h => hab ?_
  exact congrArg Subtype.val (φ.injective (Subtype.ext h) : a' = b')

/-- **Main theorem, with two hypotheses fewer.** Erase `m` whole branches at a vertex of each of two
Moore graphs of degree `k ≥ 5`, where `m + (m-1)² ≤ k`. Every isomorphism between the kept parts
extends to an isomorphism of the whole graphs. -/
theorem extends_free (hG : Moore G k) (hG' : Moore G' k) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (hc : #E = #E') (hk : 5 ≤ k) (h1 : #E + (#E - 1) ^ 2 ≤ k)
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v}) :
    ∃ ψ : G ≃g G', ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 := by
  rcases E.eq_empty_or_nonempty with h0 | hne
  · have h0' : E' = ∅ := card_eq_zero.1 (by rw [← hc, h0, card_empty])
    have a1 : ∀ v, v ∈ {v | IsKept G r E v} := fun v => by
      by_cases h : v = r
      · exact .inl h
      · exact .inr (by simp [h0])
    have a2 : ∀ v, v ∈ {v | IsKept G' r' E' v} := fun v => by
      by_cases h : v = r'
      · exact .inl h
      · exact .inr (by simp [h0'])
    refine ⟨⟨⟨fun v => (φ ⟨v, a1 v⟩).1, fun v => (φ.symm ⟨v, a2 v⟩).1, fun v => by simp, fun v => by simp⟩,
      fun {u v} => ?_⟩, fun v => rfl⟩
    exact φ.map_rel_iff (a := ⟨u, a1 u⟩) (b := ⟨v, a1 v⟩)
  · have h2 : 2 * #E < k := by
      by_contra h
      obtain h3 | h3 : #E ≤ 2 ∨ 3 ≤ #E := by omega
      · omega
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h3
        rw [hm, show 3 + m - 1 = m + 2 by omega] at h1
        rw [hm] at h
        nlinarith
    have : 0 < #E := card_pos.2 hne
    exact extends_iso hG hG' hE hE' hc (by omega) h1 h2 φ
      (root_root hG hG' hE hE' hne (card_pos.1 (by omega)) (by omega) φ)

/-- **Degree 57.** Erase at most eight branches of a Moore graph of degree 57. Every symmetry of
what is left, with no condition on the root, comes from a symmetry of the whole graph. -/
theorem extends_aut_57 (hG : Moore G 57) (hE : ∀ e ∈ E, G.Adj r e) (h : #E ≤ 8)
    (φ : G.induce {v | IsKept G r E v} ≃g G.induce {v | IsKept G r E v}) :
    ∃ ψ : G ≃g G, ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 :=
  extends_free hG hG hE hE rfl (by norm_num)
    (by have : (#E - 1) ^ 2 ≤ 7 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega) φ

end Kept
