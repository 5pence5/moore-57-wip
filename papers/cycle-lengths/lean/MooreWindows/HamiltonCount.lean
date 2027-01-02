import MooreWindows.GoodOrders
import MooreWindows.HamiltonOrders

/-!
# Counting distinct Hamilton cycles by their undirected edges

Fix an initial branch. For each good list choose one Hamilton cycle
retaining enough matching edges to recover the list up to reversal.
The map to undirected edge relations has fibres of size at most two.
-/
namespace MooreWindows.Short
open Finset Laps
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V) (r : V)

namespace Route

theorem realises (i : Branch) (l : List Branch)
    (hl : l ∈ goodOrders (G.fibres r) i (univ.erase i)) :
    ∃ R : Route G r univ, R.i = i ∧ R.l = l := by
  obtain ⟨h,good⟩ := mem_filter.mp hl
  obtain ⟨hn,he⟩ := mem_orders.mp h
  have nd : (i::l).Nodup := List.nodup_cons.mpr
    ⟨by rw [← List.mem_toFinset,he]; simp,hn⟩
  obtain ⟨σ,hσ⟩ := Runs.exists_map i nd
  exact ⟨⟨i,l,nd,by rw [List.toFinset_cons,he,insert_erase (mem_univ _)],by simp [Branch],
    σ,hσ,good⟩,rfl,rfl⟩

/-- The edge predicate `uses` is symmetric. Thus neither a change of
starting point nor a reversal increases the size of H. -/
theorem count (make : ∀ R : Route G r univ, ∃ C : Cycle G, C.S = univ ∧ R.Rich C) :
    ∃ H : Finset (V → V → Prop), (∀ E ∈ H, ∃ C : Cycle G, C.S = univ ∧ E = C.uses) ∧
      17 * Nat.factorial 56 ≤ 1000 * #H ∧ Nat.factorial 56 ≤ 60 * #H := by
  classical
  let S := goodOrders (G.fibres r) 0 (univ.erase 0)
  have ex (l : ↥S) := realises G r 0 l.val l.property
  let R (l : ↥S) := (ex l).choose
  have pos (l : ↥S) : (R l).i = 0 ∧ (R l).l = l.val := (ex l).choose_spec
  let C (l : ↥S) := (make (R l)).choose
  have spec (l : ↥S) : (C l).S = univ ∧ (R l).Rich (C l) := (make (R l)).choose_spec
  let f := fun l : ↥S => (C l).uses
  let H := S.attach.image f
  have hc : #S.attach ≤ 2 * #H := by
    apply card_le_mul_card_image S.attach 2
    intro E hE
    obtain ⟨y,_,rfl⟩ := mem_image.mp hE
    let B := S.attach.filter (fun z => f z = f y)
    have sub : B.image Subtype.val ⊆ {y.val,y.val.reverse} := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      have eq : (C x).uses = (C y).uses := (mem_filter.mp hx).2
      have h := recover (spec x).2 (spec y).2 (by rw [eq]; simp) ((pos x).1.trans (pos y).1.symm)
      rw [(pos x).2,(pos y).2] at h
      simpa only [mem_insert,mem_singleton] using h
    have b := (card_le_card sub).trans card_le_two
    rwa [card_image_of_injective _ Subtype.val_injective] at b
  rw [card_attach] at hc
  have hn : 17 * Nat.factorial 56 ≤ 500 * #S :=
    good_57 (G.fibres r) (Fintype.card_fin 57) 0
  refine ⟨H,?_,by omega,by omega⟩
  intro E hE
  obtain ⟨l,_,rfl⟩ := mem_image.mp hE
  exact ⟨C l,(spec l).1,rfl⟩

end Route
end
end MooreWindows.Short
