import Kept.Free
import Kept.Main48

/-!
# Nine erased branches, with no condition on the root
-/

namespace Kept

open Finset
open scoped Classical

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
  {r : V} {r' : V'} {E : Finset V} {E' : Finset V'}

/-- **48 branches determine a Moore graph of degree 57.** Erase at most nine whole branches at a
vertex of each of two Moore graphs of degree 57, the same number in both. Every isomorphism between
the kept parts extends to an isomorphism of the whole graphs. -/
theorem extends_free48 (hG : Moore G 57) (hG' : Moore G' 57) (hE : ∀ e ∈ E, G.Adj r e)
    (hE' : ∀ e ∈ E', G'.Adj r' e) (hc : #E = #E') (h : #E ≤ 9)
    (φ : G.induce {v | IsKept G r E v} ≃g G'.induce {v | IsKept G' r' E' v}) :
    ∃ ψ : G ≃g G', ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 := by
  rcases h.lt_or_eq with h1 | h1
  · refine extends_free hG hG' hE hE' hc (by norm_num) ?_ φ
    have : (#E - 1) ^ 2 ≤ 7 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · exact extends_48 hG hG' hE hE' h1 (hc ▸ h1) φ
      (root_root hG hG' hE hE' (card_pos.1 (by omega)) (card_pos.1 (by omega)) (by omega) φ)

/-- **Symmetries of 48 branches extend**, with no condition on the root. -/
theorem extends_aut_48 (hG : Moore G 57) (hE : ∀ e ∈ E, G.Adj r e) (h : #E ≤ 9)
    (φ : G.induce {v | IsKept G r E v} ≃g G.induce {v | IsKept G r E v}) :
    ∃ ψ : G ≃g G, ∀ v : {v | IsKept G r E v}, ψ v.1 = (φ v).1 :=
  extends_free48 hG hG hE hE rfl h φ

end Kept
