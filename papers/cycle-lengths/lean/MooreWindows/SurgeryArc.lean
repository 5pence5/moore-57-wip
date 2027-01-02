import MooreWindows.ShortJoin

/-!
# Shortening a cycle and closing paths

Deleting successive initial vertices of a path preserves the terminal
vertex and all remaining interior edges in their original direction.
The resulting path can be closed through one vertex, or three distinct
vertices, with no change to any other edge.
-/
namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

namespace Arc
variable (A : Arc G)

theorem endpoints (h : 2 ≤ #A.S) : A.start ≠ A.stop := by
  intro e
  have hs : A.S ⊆ {A.stop} := by
    intro x hx
    apply A.reach (· ∈ ({A.stop} : Finset V)) (by simp [e]) _ x hx
    intro t ht hm
    exact ((mem_erase.mp ht).1 (mem_singleton.mp hm)).elim
  have := card_le_card hs
  rw [card_singleton] at this
  omega

/-- Remove the initial vertex. The successor still describes the path. -/
def tail (h : 2 ≤ #A.S) : Arc G where
  S := A.S.erase A.start
  start := A.f A.start
  stop := A.stop
  f := A.f
  first := A.step _ (mem_erase.mpr ⟨A.endpoints h,A.first⟩)
  last := mem_erase.mpr ⟨(A.endpoints h).symm,A.last⟩
  step := by
    intro t ht
    obtain ⟨hne,hm⟩ := mem_erase.mp ht
    have ht' := mem_erase.mpr ⟨hne,mem_of_mem_erase hm⟩
    exact mem_erase.mpr ⟨fun e => (mem_erase.mp hm).1
      (A.inj ht' (mem_erase.mpr ⟨A.endpoints h,A.first⟩) e),A.step t ht'⟩
  edge := fun t ht => A.edge t (mem_erase.mpr
    ⟨(mem_erase.mp ht).1,mem_of_mem_erase (mem_of_mem_erase ht)⟩)
  inj := by
    intro s hs t ht
    exact A.inj (mem_erase.mpr ⟨(mem_erase.mp hs).1,mem_of_mem_erase (mem_of_mem_erase hs)⟩)
      (mem_erase.mpr ⟨(mem_erase.mp ht).1,mem_of_mem_erase (mem_of_mem_erase ht)⟩)
  reach := by
    intro P hp step t ht
    have all : ∀ u ∈ A.S, u = A.start ∨ P u := by
      apply A.reach (fun u => u = A.start ∨ P u) (Or.inl rfl)
      intro u hu hpu
      right
      by_cases e : u = A.start
      · rwa [e]
      exact step u (mem_erase.mpr ⟨(mem_erase.mp hu).1,
        mem_erase.mpr ⟨e,mem_of_mem_erase hu⟩⟩) (hpu.resolve_left e)
    exact (all t (mem_of_mem_erase ht)).resolve_left (mem_erase.mp ht).1

theorem trim (d : ℕ) (hd : d < #A.S) :
    ∃ B : Arc G, B.S ⊆ A.S ∧ #B.S + d = #A.S ∧ B.stop = A.stop ∧ B.f = A.f := by
  induction d generalizing A with
  | zero => exact ⟨A,Subset.rfl,rfl,rfl,rfl⟩
  | succ d ih =>
    have h : 2 ≤ #A.S := by omega
    have ht : #(A.tail h).S + 1 = #A.S := card_erase_add_one A.first
    obtain ⟨B,hs,hb,he,hf⟩ := ih (A.tail h) (by omega)
    exact ⟨B,hs.trans (erase_subset _ _),by omega,he,hf⟩


/-- Close a path through one unused common neighbour of its ends. -/
theorem single {a : V} (h : 2 ≤ #A.S) (ha : a ∉ A.S)
    (e₁ : a ∈ G.N A.stop) (e₂ : a ∈ G.N A.start) :
    ∃ C : Cycle G, C.S = insert a A.S ∧ A.keeps C := by
  let T := insert a A.S
  let f := fun t => if t = a then A.start else if t = A.stop then a else A.f t
  have haT : a ∈ T := mem_insert_self _ _
  have sub : A.S ⊆ T := subset_insert _ _
  have size : 3 ≤ #T := by rw [show T = _ from rfl,card_insert_of_notMem ha]; omega
  have fa : f a = A.start := by simp [f]
  have stop : f A.stop = a := by
    have ne : A.stop ≠ a := fun e => ha (e ▸ A.last)
    simp [f,ne]
  have old : ∀ t ∈ A.S.erase A.stop, f t = A.f t := by
    intro t ht
    have ne : t ≠ a := fun e => ha (e ▸ mem_of_mem_erase ht)
    simp [f,ne,(mem_erase.mp ht).1]
  have walk : ∀ t ∈ T, f t ∈ T ∧ f t ∈ G.N t := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · rw [fa]; exact ⟨sub A.first,G.symm e₂⟩
    by_cases e : t = A.stop
    · rw [e,stop]; exact ⟨haT,e₁⟩
    have hm := mem_erase.mpr ⟨e,ht⟩
    rw [old t hm]
    exact ⟨sub (mem_of_mem_erase (A.step t hm)),A.edge t hm⟩
  refine ⟨⟨T,f,size,fun t ht => (walk t ht).1,fun t ht => (walk t ht).2,?_⟩,rfl,
    fun t ht => .inl ⟨sub (mem_of_mem_erase ht),old t ht⟩⟩
  intro P hp step
  have hs : ∀ t ∈ A.S.erase A.stop, P t → P (A.f t) := by
    intro t ht hpt
    rw [← old t ht]; exact step t (sub (mem_of_mem_erase ht)) hpt
  have pa : P a := by
    obtain ⟨t,ht,hpt⟩ := hp
    rcases mem_insert.mp ht with rfl|ht
    · exact hpt
    rw [← stop]
    exact step _ (sub A.last) (A.reachesStop P ⟨t,ht,hpt⟩ hs)
  have pf : P A.start := by rw [← fa]; exact step _ haT pa
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · exact pa
  exact A.reach P pf hs t ht

def point (G : Moore V) (a : V) : Arc G where
  S := {a}
  start := a
  stop := a
  f := id
  first := mem_singleton_self _
  last := mem_singleton_self _
  step := by simp
  edge := by simp
  inj := Set.injOn_id _
  reach := by simp

/-- Close through a pair of distinct unused neighbours of a spare centre. -/
theorem triple {a y z : V} (ha : a ∉ A.S) (hy : y ∉ A.S) (hz : z ∉ A.S) (hne : y ≠ z)
    (e₁ : y ∈ G.N A.stop) (e₂ : y ∈ G.N a) (e₃ : z ∈ G.N a) (e₄ : z ∈ G.N A.start) :
    ∃ C : Cycle G, C.S = insert y (insert z (insert a A.S)) ∧
      #C.S = #A.S + 3 ∧ A.keeps C := by
  have hya := (G.edge_ne e₂).symm
  have hza := (G.edge_ne e₃).symm
  have hu : A.S ∪ (point G a).S = insert a A.S := by simp [point]
  obtain ⟨C,hC,k,_⟩ := A.chain (point G a)
    (by simp [point,ha]) hne (by rw [hu]; simp [hya,hy]) (by rw [hu]; simp [hza,hz])
    e₁ e₂ e₃ e₄
  rw [hu] at hC
  refine ⟨C,hC,?_,k⟩
  rw [hC,card_insert_of_notMem (by simp [hne,hya,hy]),
    card_insert_of_notMem (by simp [hza,hz]),card_insert_of_notMem ha]

end Arc
end MooreWindows.Short
