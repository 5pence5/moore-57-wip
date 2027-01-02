import Digraph.Reach

/-! # The usual game, and small facts about it -/

open Finset

namespace Chase

/-- The moves of the usual game: stay, or go along an edge. -/
abbrev Mv {P : Type} (H : SimpleGraph P) (a b : P) : Prop := a = b ∨ H.Adj a b

section
variable {P : Type} {H : SimpleGraph P}

/-- Winning in some number of rounds, the cops to move. -/
def Wins {I : Type} (M : P → P → Prop) (c : I → P) (x : P) : Prop := ∃ t, Win M t c x

lemma Win.mono {V I : Type} {M : V → V → Prop} : ∀ {t t'} {c : I → V} {x}, (∀ a, ∃ b, M a b) → t ≤ t' →
    Win M t c x → Win M t' c x
  | 0, 0, _, _, _, _, h => h
  | 0, _ + 1, _, _, _, _, h => Or.inl h
  | t + 1, 0, _, _, _, h0, _ => absurd h0 (by omega)
  | t + 1, t' + 1, _, _, ho, h0, h => h.imp id fun ⟨c', h1, h2⟩ =>
    ⟨c', h1, h2.imp id fun h3 y hy => (h3 y hy).mono ho (by omega)⟩

lemma wins_step {I : Type} [Finite P] {c : I → P} {x : P} (c' : I → P) (h1 : ∀ i, Mv H (c i) (c' i))
    (h2 : (∃ i, c' i = x) ∨ ∀ y, Mv H x y → Wins (Mv H) c' y) : Wins (Mv H) c x := by
  rcases h2 with h2 | h2
  · exact ⟨1, Or.inr ⟨c', h1, Or.inl h2⟩⟩
  · have := Fintype.ofFinite P
    classical
    choose! t ht using h2
    exact ⟨univ.sup t + 1, Or.inr ⟨c', h1, Or.inr fun y hy =>
      (ht y hy).mono (fun a => ⟨a, Or.inl rfl⟩) (le_sup (mem_univ y))⟩⟩

lemma CopsWin.more {V I J : Type} {M : V → V → Prop} [Fintype I] [Fintype J] [Nonempty I]
    (h : CopsWin M I) (hc : Fintype.card I ≤ Fintype.card J) : CopsWin M J := by
  obtain ⟨g⟩ : Nonempty (I ↪ J) := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨c, hc⟩ := h
  exact ⟨c ∘ Function.invFun g, fun x => (hc x).imp fun t h =>
    h.reindex (Function.invFun_surjective g.injective) t⟩

end

section
variable {V : Type} {G : SimpleGraph V}

lemma toward (hG : G.Connected) (a q : V) : ∃ b, Mv G a b ∧ G.dist b q ≤ G.dist a q - 1 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a q
  cases p with
  | nil => exact ⟨a, Or.inl rfl, by simp⟩
  | cons h p =>
    refine ⟨_, Or.inr h, ?_⟩
    have := SimpleGraph.dist_le p
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

end

end Chase
