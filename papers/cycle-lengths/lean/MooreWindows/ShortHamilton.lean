import MooreWindows.HamiltonSwitch
import MooreWindows.HamiltonCount

/-! # Paper 9, Proposition 6.2. The final two cycle lengths -/

namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}

namespace Route
variable (R : Route G r univ)

theorem longestAvoid (ham : Bool) :
    ∃ D : Cycle G, #D.S = (if ham then 3250 else 3249) ∧
      (ham = false → r ∉ D.S) ∧ (ham = true → ∀ i, 54 ≤ #(R.present [D] i)) := by
  obtain ⟨x,M,hs,hl,hh,hcov,hm,large⟩ := R.startRich ham
  exact R.finishTurnAvoid x ham M hs hl hh hcov hm large

/-- A qualifying order supplies a spanning cycle that identifies the
order up to reversal. -/
theorem richCycle : ∃ C : Cycle G, C.S = univ ∧ R.Rich C := by
  obtain ⟨C,hc,_,h⟩ := R.longestAvoid true
  refine ⟨C,eq_of_subset_of_card_le (subset_univ _) (by rw [hc,card_univ,G.order]; decide),?_⟩
  exact fun i => le_trans (by decide : 38 ≤ 54) (h rfl i)

include R in
theorem longest (ham : Bool) : HasCycle G (if ham then 3250 else 3249) := by
  obtain ⟨D,hd,_⟩ := R.longestAvoid ham
  exact ⟨D,hd⟩

end Route

/-- The omitted vertex may be specified in advance. The constructed
cycle is Hamiltonian in the graph after deleting that vertex. -/
theorem Moore.vertexDeleted (G : Moore V) (r : V) :
    ∃ C : Cycle G, C.S = (univ : Finset V).erase r := by
  obtain ⟨R⟩ := Route.exists_route G r (S := univ) (by rw [card_univ,Fintype.card_fin]; decide)
  obtain ⟨C,hc,h,_⟩ := R.longestAvoid false
  have sub : C.S ⊆ (univ : Finset V).erase r :=
    fun x hx => mem_erase.mpr ⟨fun he => h rfl (he ▸ hx),mem_univ x⟩
  exact ⟨C,eq_of_subset_of_card_le sub (by
    rw [hc,card_erase_of_mem (mem_univ _),card_univ,G.order]; decide)⟩

/-- All but one vertex, or all 3,250 vertices, under the same graph hypotheses. -/
theorem Moore.topTwo (G : Moore V) : HasCycle G 3249 ∧ HasCycle G 3250 := by
  obtain ⟨r,_⟩ := card_pos.mp (show 0 < #(univ : Finset V) by rw [card_univ,G.order]; decide)
  obtain ⟨R⟩ := Route.exists_route G r (S := univ) (by rw [card_univ,Fintype.card_fin]; decide)
  exact ⟨R.longest false,R.longest true⟩

/-- The oriented cycle uses every vertex of the graph. -/
theorem Moore.hamiltonian (G : Moore V) : ∃ C : Cycle G, C.S = univ := by
  obtain ⟨C,h⟩ := G.topTwo.2
  exact ⟨C,eq_of_subset_of_card_le (subset_univ _) (by rw [h,card_univ,G.order])⟩

/-- Paper 9, first remark. Count undirected edge sets, avoiding
multiple counts of the same cycle by rotations and reversals. -/
theorem Moore.manyHamilton (G : Moore V) :
    ∃ H : Finset (V → V → Prop), (∀ E ∈ H, ∃ C : Cycle G, C.S = univ ∧ E = C.uses) ∧
      17 * Nat.factorial 56 ≤ 1000 * #H ∧ Nat.factorial 56 ≤ 60 * #H := by
  obtain ⟨r,_⟩ := card_pos.mp (show 0 < #(univ : Finset V) by rw [card_univ,G.order]; decide)
  exact Route.count G r (fun R => R.richCycle)

end MooreWindows.Short
