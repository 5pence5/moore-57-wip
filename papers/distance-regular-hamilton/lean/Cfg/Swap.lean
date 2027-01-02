import Cfg.Even

/-! # Configurations carried along isomorphisms, and the swap of the double cover -/

open Finset Matrix
open scoped Classical

namespace Cfg

variable {V W : Type} [Fintype V] [Fintype W] {ι : Type} {c : W → W → ι}
  {G : SimpleGraph V} {H : SimpleGraph W}

theorem Coherent.comap (hc : Coherent c) (e : V ≃ W) :
    Coherent (fun x y => c (e x) (e y)) where
  diag x y := hc.diag _ _
  off_diag x y z h := e.injective (hc.off_diag _ _ _ h)
  swap x y x' y' h := hc.swap _ _ _ _ h
  count x y x' y' h i j := by
    have key : ∀ x y : V, (univ.filter fun z => c (e x) (e z) = i ∧ c (e z) (e y) = j).card =
        (univ.filter fun z => c (e x) z = i ∧ c z (e y) = j).card := fun x y =>
      card_bij' (fun z _ => e z) (fun z _ => e.symm z) (by simp) (by simp) (by simp) (by simp)
    have fin := (key x y).trans ((hc.count _ _ _ _ h i j).trans (key x' y').symm)
    convert fin

theorem Union.comap (hU : Union c H) (e : G ≃g H) : Union (fun x y => c (e x) (e y)) G :=
  fun x y x' y' h => by rw [← e.map_adj_iff, ← e.map_adj_iff, hU _ _ _ _ h]

theorem IsUniform.comap (h : IsUniform H) (e : G ≃g H) : IsUniform G := by
  obtain ⟨ι, c, hc, hU⟩ := h
  exact ⟨ι, _, hc.comap e.toEquiv, hU.comap e⟩

theorem Rel.comap {x y x' y' : V} (e : G ≃g H) (h : Rel H (e x) (e y) (e x') (e y')) :
    Rel G x y x' y' := by
  obtain ⟨ι, c, hc, hU, eq⟩ := h
  exact ⟨ι, _, hc.comap e.toEquiv, hU.comap e, eq⟩

/-- Changing both sheets does not change the relation in the double cover. -/
theorem IsUniform.sheets (h : IsUniform G) (p q : V ⊕ V) :
    Rel G.bipartiteDoubleCover p q p.swap q.swap := by
  obtain ⟨ι, c, hc, hU⟩ := h
  refine ⟨_, dcol c, dcol_coherent hc, dcol_union hU, ?_⟩
  rcases p with p | p <;> rcases q with q | q <;> rfl

end Cfg
