import MooreWindows.ShortSlots

/-!
# Choosing a switch in the original matching cycles

If a cycle occupies at most two leaves per branch, two consecutive
shortcuts cannot both return to that cycle. With only two leaves they
would form opposite edges of a square. A switch between different cycles
therefore exists as soon as there are at least 19 cycles.
-/
namespace MooreWindows.Short.Route
open Finset Laps
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}
    (R : Route G r univ) {L : List (Cycle G)} {C : Cycle G}

/-- Given a in position i, start at its second successor and take the
matching back to position i. In the notation of §6 this gives w, while
u is the first successor of a. -/
def turn (a : Label) := move (G.fibres r) (R.advance (R.advance a)) a.1

theorem turn_pos (a : Label) : (R.turn a).1 = a.1 := branch _ _ _

theorem turn_edge (a : Label) :
    G.leaf r (R.turn a) ∈ G.N (G.leaf r (R.advance (R.advance a))) := by
  apply step (G.fibres r)
  rw [R.fst,R.fst]
  exact (R.apart (mem_univ a.1)).symm

theorem turn_ne (a : Label) : R.turn a ≠ a := by
  intro h
  have he := R.turn_edge a
  rw [h] at he
  exact (G.fibres r).clean (R.adj (x := R.advance a) (mem_univ _))
    ((G.fibres r).symm (R.adj (x := a) (mem_univ _))) he

/-- Two shortcuts cannot be translates by one matching step. -/
theorem turn_distinct (a : Label) : R.turn (R.advance a) ≠ R.advance (R.turn a) := by
  intro h
  let b := R.turn a
  let t := R.advance (R.advance a)
  have ne : b ≠ R.advance t := by
    intro e
    have hh := congrArg Prod.fst e
    simp only [b,t,R.fst,R.turn_pos] at hh
    exact R.distinct (b := a.1) (mem_univ _) (j := 0) (k := 3)
      (by decide) (by simp [Branch]) hh
  have he : (G.fibres r).adj (R.advance t) (R.advance b) := by
    rw [show R.advance b = R.turn (R.advance a) from h.symm]
    exact R.turn_edge (R.advance a)
  have eq := unique (G.fibres r) b (R.advance t) (R.advance b) t ne
    (R.adj (mem_univ _)) he ((G.fibres r).symm (R.turn_edge a))
    ((G.fibres r).symm (R.adj (mem_univ _)))
  have same : b = R.advance a := R.advance_inj (mem_univ _) (mem_univ _) eq
  have hp := congrArg Prod.fst same
  rw [show b = R.turn a from rfl,R.turn_pos,R.fst] at hp
  exact R.diff (mem_univ _) hp


/-- If both shortcuts stay on C, the target position contains three
different leaves on C. -/
theorem turn_width (sys : System G (chosen G r univ) R.f L) (hc : C ∈ L)
    {a : Label} (ha : G.leaf r a ∈ C.S) (h₁ : G.leaf r (R.turn a) ∈ C.S)
    (h₂ : G.leaf r (R.turn (R.advance a)) ∈ C.S) : 3 ≤ R.laps C := by
  let i := (R.advance a).1
  let u := R.advance a
  let v := R.advance (R.turn a)
  let w := R.turn (R.advance a)
  have hv : v.1 = i := by simp only [v,i,R.fst,R.turn_pos]
  have hw : w.1 = i := R.turn_pos _
  have hn₁ : w.2 ≠ v.2 := fun he => R.turn_distinct a (Prod.ext (hw.trans hv.symm) he)
  have hn₂ : w.2 ≠ u.2 := fun he => R.turn_ne (R.advance a) (Prod.ext hw he)
  have hn₃ : v.2 ≠ u.2 := fun he => R.turn_ne a
    (R.advance_inj (mem_univ _) (mem_univ _) (Prod.ext hv he))
  have hu' : u.2 ∈ level G r i C.S := at_level.mpr (R.follow sys hc ha)
  have hv' : v.2 ∈ level G r i C.S := by
    rw [at_level,← hv,Prod.mk.eta]
    exact R.follow sys hc h₁
  have hw' : w.2 ∈ level G r i C.S := by
    rw [at_level,← hw,Prod.mk.eta]
    exact h₂
  have sub : ({w.2,v.2,u.2} : Finset (Fin 56)) ⊆ level G r i C.S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hw'
    · exact hv'
    · exact hu'
  have h := card_le_card sub
  rw [card_insert_of_notMem (by simp [hn₁,hn₂]),
    card_insert_of_notMem (by simp [hn₃]),card_singleton,R.equal_levels sys hc i (mem_univ _)] at h
  exact h

theorem turn_out (sys : System G (chosen G r univ) R.f L) (hc : C ∈ L)
    (small : R.laps C ≤ 2) : ∃ a : Label, G.leaf r a ∈ C.S ∧ G.leaf r (R.turn a) ∉ C.S := by
  obtain ⟨b,hb⟩ := R.every sys hc R.i R.start
  let a : Label := (R.i,b)
  have ha : G.leaf r a ∈ C.S := at_level.mp hb
  by_cases h : G.leaf r (R.turn a) ∈ C.S
  · refine ⟨R.advance a,R.follow sys hc ha,fun h' => ?_⟩
    have := R.turn_width sys hc ha h h'
    omega
  exact ⟨a,ha,h⟩

theorem crossTurn (sys : System G (chosen G r univ) R.f L) (hc : 19 ≤ L.length) :
    ∃ C ∈ L, ∃ a : Label, G.leaf r a ∈ C.S ∧ G.leaf r (R.turn a) ∉ C.S := by
  obtain ⟨C,hC,hn⟩ : ∃ C ∈ L, R.laps C ≤ 2 := by
    by_contra! h
    have ht := (R.partition sys).total
    have hl := Lengths.Partition.lower (L.map R.laps) 3 (by
      intro t he
      obtain ⟨D,hd,rfl⟩ := List.mem_map.mp he
      exact h D hd)
    rw [List.length_map] at hl
    omega
  exact ⟨C,hC,R.turn_out sys hC hn⟩

theorem chooseTurn (sys : System G (chosen G r univ) R.f L) :
    ∃ C ∈ L, ∃ a : Label, G.leaf r a ∈ C.S ∧
      (L.length ≤ 27 ∨ G.leaf r (R.turn a) ∉ C.S) := by
  by_cases h : 19 ≤ L.length
  · obtain ⟨D,hD,a,ha,he⟩ := R.crossTurn sys h
    exact ⟨D,hD,a,ha,.inr he⟩
  have ht : G.leaf r (R.i,0) ∈ cover L := by rw [sys.support,chosen_leaf]; simp
  obtain ⟨D,hD,ha⟩ := in_cover.mp ht
  exact ⟨D,hD,(R.i,0),ha,.inl (by omega)⟩

end
end MooreWindows.Short.Route
