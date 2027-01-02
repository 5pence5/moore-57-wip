import MooreWindows.VertexDeletion
import MooreWindows.EdgeDeletion
import MooreWindows.HamiltonHalf
import MooreWindows.EdgeCount
import MooreWindows.VertexCount

/-!
# Paper 9: deleting vertices and edges, and counting Hamilton cycles

The theorems on survival in terms of lists of vertices of the original graph, and
the number of Hamilton cycles that survive.
-/
namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

/-- List the vertices of a cycle in order. Indices are read cyclically. -/
theorem Cycle.listing (C : Cycle G) : ∃ l : List V, l.Nodup ∧ l.toFinset = C.S ∧
    ∀ i j (hi : i < l.length) (hj : j < l.length), j = (i+1) % l.length → C.uses l[i] l[j] := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #C.S by have := C.length; omega)
  obtain ⟨l,l1,l2,l3,l4,l5⟩ := C.line hx
  refine ⟨l,l1,l2,fun i j hi hj e => ?_⟩
  by_cases h : i + 1 < l.length
  · rw [Nat.mod_eq_of_lt h] at e
    subst e
    obtain ⟨h1,_,h3⟩ := (l5 _ _).mp (St_index.mpr ⟨i,h,rfl,rfl⟩)
    exact .inl ⟨h1,h3⟩
  · have e1 : i + 1 = l.length := by omega
    rw [e1,Nat.mod_self] at e
    subst e
    have a : l[i] = x := by
      rw [List.getLast?_eq_getElem?,← e1,Nat.add_sub_cancel,List.getElem?_eq_getElem hi] at l4
      exact Option.some.inj l4
    have b : l[0] = C.next x := by
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hj] at l3
      exact Option.some.inj l3
    rw [a,b]
    exact .inl ⟨hx,rfl⟩

namespace Moore
variable (G : Moore V)

/-- After any 26 vertices are deleted, the rest can be listed in cyclic order with
consecutive vertices adjacent. -/
theorem deleteVertices (S : Finset V) (hS : #S ≤ 26) :
    ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l ↔ v ∉ S) ∧
      ∀ i j (hi : i < l.length) (hj : j < l.length), j = (i+1) % l.length → l[j] ∈ G.N l[i] := by
  obtain ⟨C,hC⟩ := hamilton_delete_vertices G S hS
  obtain ⟨l,l1,l2,l3⟩ := C.listing
  exact ⟨l,l1,fun v => by rw [← List.mem_toFinset,l2,hC,mem_compl],
    fun i j hi hj e => C.uses_adj (l3 i j hi hj e)⟩

/-- After any 55 edges are deleted, all vertices can be listed in cyclic order with
consecutive vertices still adjacent. Each edge is given as a pair, in either order. -/
theorem deleteEdges (E : Finset (V × V)) (hE : #E ≤ 55) :
    ∃ l : List V, l.Nodup ∧ (∀ v, v ∈ l) ∧
      ∀ i j (hi : i < l.length) (hj : j < l.length), j = (i+1) % l.length →
        l[j] ∈ G.N l[i] ∧ (l[i],l[j]) ∉ E ∧ (l[j],l[i]) ∉ E := by
  obtain ⟨C,hC,hE⟩ := hamilton_delete_edges G E hE
  obtain ⟨l,l1,l2,l3⟩ := C.listing
  refine ⟨l,l1,fun v => by rw [← List.mem_toFinset,l2,hC]; exact mem_univ v,fun i j hi hj e => ?_⟩
  have h := l3 i j hi hj e
  exact ⟨C.uses_adj h,fun hm => hE _ hm h,fun hm => hE _ hm (Cycle.flip h)⟩

/-- At least 57!/2 Hamilton cycles, counted as sets of undirected edges. -/
theorem halfFactorial : ∃ H : Finset (V → V → Prop),
    (∀ E ∈ H, ∃ C : Cycle G, C.S = univ ∧ E = C.uses) ∧ Nat.factorial 57 ≤ 2 * #H := by
  obtain ⟨r,_⟩ := card_pos.mp (show 0 < #(univ : Finset V) by rw [card_univ,G.order]; omega)
  exact half_factorial G r

/-- With e ≤ 28 deleted edges, at least (57!/2) (56-e)(55-e)/(56*55) Hamilton cycles avoid
them. For e = 0 this is 57!/2. -/
theorem countFewEdges (E : Finset (V × V)) (hE : #E ≤ 28) : ∃ H : Finset (V → V → Prop),
    (∀ U ∈ H, ∃ C : Cycle G, C.S = univ ∧ (∀ p ∈ E, ¬ C.uses p.1 p.2) ∧ U = C.uses) ∧
      Nat.factorial 57 * ((56 - #E) * (55 - #E)) ≤ 2 * (56 * 55) * #H :=
  count_few_edges G E hE

/-- With e deleted edges, 1 ≤ e ≤ 55, at least 54! (57-e)(56-e)/2 Hamilton cycles avoid them. -/
theorem countEdges (E : Finset (V × V)) (hE : #E ≤ 55) (ne : E.Nonempty) :
    ∃ H : Finset (V → V → Prop),
      (∀ U ∈ H, ∃ C : Cycle G, C.S = univ ∧ (∀ p ∈ E, ¬ C.uses p.1 p.2) ∧ U = C.uses) ∧
      Nat.factorial 54 * ((57 - #E) * (56 - #E)) ≤ 2 * #H :=
  count_edges G E hE ne

/-- With s ≤ 26 deleted vertices, the rest has at least (55-s)!/18 Hamilton cycles. -/
theorem countVertices (S : Finset V) (hS : #S ≤ 26) : ∃ H : Finset (V → V → Prop),
    (∀ U ∈ H, ∃ C : Cycle G, C.S = Sᶜ ∧ U = C.uses) ∧ Nat.factorial (55 - #S) ≤ 18 * #H :=
  count_vertices G S hS

/-- With s ≤ 18 deleted vertices, the rest has at least 2(55-s)!/5 Hamilton cycles. -/
theorem countFewVertices (S : Finset V) (hS : #S ≤ 18) : ∃ H : Finset (V → V → Prop),
    (∀ U ∈ H, ∃ C : Cycle G, C.S = Sᶜ ∧ U = C.uses) ∧ 2 * Nat.factorial (55 - #S) ≤ 5 * #H :=
  count_few_vertices G S hS

end Moore
end MooreWindows.Short
