import Kept.Facts2

/-!
# 48 branches determine a Moore graph of degree 57
-/

namespace Kept

open Finset Form
open scoped Classical

namespace Sys

variable {L X E X' E' : Type*} [Fintype L] [Fintype X] [Fintype E] [Fintype X'] [Fintype E']
  {J N : L → L → Prop}

/-- The pattern of a false trace. -/
noncomputable def pat (S : Sys L X E J N 48) (S' : Sys L X' E' J N 48) (T : S.Tight) (T' : S'.Tight)
    (hE : Fintype.card E = 9) (hE' : Fintype.card E' = 9) (hL : Fintype.card L = 2688) (b : X)
    (hn : ∀ x, S'.tr x ≠ S.tr b) : Pat X' L E' where
  I := S'.I
  br := S'.br
  b := S.tr b
  o x := #{p ∈ S.tr b | S'.I x p}
  o_eq _ := rfl
  o_le x := by
    have h := S.overlap S' (hn x)
    have h2 : S.tr b ∩ S'.tr x = {p ∈ S.tr b | S'.I x p} := by ext p; simp
    rw [h2] at h; omega
  cardE := hE'
  cardBr e := by have := S'.card_br e; omega
  size := S'.size
  cardb := S.card_tr b
  cardL := hL
  cov := S'.cover
  cov' := S'.cover_unique
  lin := S'.lin
  inb p hp := by
    have := S'.sum_meet_in hp fun q hq h => (S.joined p q).2 ⟨h.symm, b, by simpa using hp, by simpa using hq⟩
    rw [hE', S.card_tr] at this; omega
  offb p hp := by
    rw [S'.sum_meet_off hp]
    have h := S.joined_le (b := b) (p := p) (by simpa using hp) {S.br b}
      (fun y q h1 h2 h3 => S.same_br (by simpa using hp) (mem_singleton.1 h2) h1 h3)
      {q ∈ S.tr b | J p q} (fun q hq => by simpa using hq)
    rw [card_singleton] at h; omega
  miss := by
    refine le_trans (le_of_eq ?_) (S.miss T hE hL b)
    exact sum_congr rfl fun p hp => by rw [S'.sum_meet_off (mem_compl.1 hp)]
  spec := S'.spec T' hE' hL
  gram := S'.gram hE' hL (S.card_tr b) fun p hp q hq h =>
    (S.joined p q).2 ⟨h.symm, b, by simpa using hp, by simpa using hq⟩

/-- **Both completions have the same traces.** -/
theorem exists_tr48 (S : Sys L X E J N 48) (S' : Sys L X' E' J N 48) (T : S.Tight) (T' : S'.Tight)
    (hE : Fintype.card E = 9) (hE' : Fintype.card E' = 9) (hL : Fintype.card L = 2688) (b : X) :
    ∃ x, S'.tr x = S.tr b := by
  by_contra hn
  push Not at hn
  have hJ : ∀ p ∈ S.tr b, ∀ q ∈ S.tr b, q ≠ p → J p q := fun p hp q hq h =>
    (S.joined p q).2 ⟨h.symm, b, by simpa using hp, by simpa using hq⟩
  exact Pat.absurd (S := S.pat S' T T' hE hE' hL b hn)
    ⟨fun x y hx hy h => S'.meet8 hE' hL (S.card_tr b) hJ x y hx hy h,
      fun x e hx he => S'.eight8 hE' hL (S.card_tr b) hJ x e hx he⟩

end Sys

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'} {r : V} {r' : V'}
  {E : Finset V} {E' : Finset V'}

/-- **Degree 57, nine branches erased.** Let `G` and `G'` be Moore graphs of degree 57. Erase nine whole
branches at a vertex of each. Every isomorphism between the kept parts which maps root to root extends to an
isomorphism of the whole graphs. -/
theorem extends_48 (hG : Moore G 57) (hG' : Moore G' 57) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (h : #E = 9) (h' : #E' = 9)
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v})
    (hr : (φ ⟨r, .inl rfl⟩).1 = r') :
    ∃ ψ : G ≃g G', ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 := by
  have hN' : Nonempty (Leaf G r E) := leaf_nonempty hG hE (by omega) (by omega)
  have hL : Fintype.card (Leaf G r E) = 2688 := by rw [card_leaf hG hE, h]
  have ht : 57 - #E = 48 := by omega
  refine extends_of hG hG' hE hE' (h.trans h'.symm) (by omega) (by omega) ?_ φ hr
  rw [ht]
  intro S S' T T'
  have c : Fintype.card E = 9 := by simpa using h
  have c' : Fintype.card E' = 9 := by simpa using h'
  exact S.unique_of S' (c.trans c'.symm) (by omega) (S.exists_tr48 S' T T' c c' hL)
    (S'.exists_tr48 S T' T c' c hL)

/-- **48 branches determine the graph**, and so do more. -/
theorem extends_57' (hG : Moore G 57) (hG' : Moore G' 57) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (hc : #E = #E') (h : #E ≤ 9)
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v})
    (hr : (φ ⟨r, .inl rfl⟩).1 = r') :
    ∃ ψ : G ≃g G', ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 := by
  rcases h.lt_or_eq with h1 | h1
  · exact extends_57 hG hG' hE hE' hc (by omega) φ hr
  · exact extends_48 hG hG' hE hE' h1 (hc ▸ h1) φ hr

/-- **Symmetries extend.** -/
theorem extends_aut48 (hG : Moore G 57) (hE : ∀ e ∈ E, G.Adj r e) (h : #E ≤ 9)
    (φ : G.induce {v | IsKept G r E v} ≃g G.induce {v | IsKept G r E v})
    (hr : (φ ⟨r, .inl rfl⟩).1 = r) : ∃ ψ : G ≃g G, ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 :=
  extends_57' hG hG hE hE rfl h φ hr

end Kept
