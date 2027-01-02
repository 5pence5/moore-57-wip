import MooreWindows.ShortDegrees

/-!
# Simple cycles and a three-edge replacement

A cycle of length n is a set of n distinct vertices with an adjacent
successor acting transitively on the set. We use the induction principle
for a single orbit. The successor is proved to be a permutation on this set.
-/

namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

structure Cycle (G : Moore V) where
  S : Finset V
  next : V → V
  length : 3 ≤ #S
  closed : ∀ x ∈ S, next x ∈ S
  edge : ∀ x ∈ S, next x ∈ G.N x
  orbit : ∀ P : V → Prop, (∃ x ∈ S, P x) →
    (∀ x ∈ S, P x → P (next x)) → ∀ x ∈ S, P x

def HasCycle (G : Moore V) (n : ℕ) := ∃ C : Cycle G, C.S.card = n

namespace Moore
variable (G : Moore V)

theorem unique {x v y z : V} (h : x ≠ v)
    (ha : y ∈ G.N x) (hb : y ∈ G.N v)
    (hc : z ∈ G.N x) (hd : z ∈ G.N v) : y = z :=
  card_le_one.mp (G.square h) y (mem_inter.mpr ⟨ha,hb⟩) z (mem_inter.mpr ⟨hc,hd⟩)

theorem apart {x v w : V} (h : w ∈ G.N x) (h' : w ∈ G.N v) : v ∉ G.N x := by
  intro e
  have hm := mem_inter.mpr ⟨h,h'⟩
  rw [G.triangle e] at hm
  exact notMem_empty _ hm

/-- If the two endpoint degrees add up to less than 58, they can be
joined by a three-edge path with both interior vertices outside S. -/
theorem detour (S : Finset V) {x w v : V} (hw : w ∈ S) (hv : v ∈ S)
    (h : x ≠ v) (ex : w ∈ G.N x) (ev : w ∈ G.N v) (low : G.d S x + G.d S v < 58) :
    ∃ y ∉ S, ∃ z ∉ S, y ≠ z ∧ y ∈ G.N x ∧ z ∈ G.N y ∧ z ∈ G.N v := by
  let A := G.N x \ S
  let B := (G.N v ∩ S).erase w
  have first : ∀ y ∈ A, ∃ z, z ∈ G.N y ∧ z ∈ G.N v := by
    intro y hy
    obtain ⟨ey,ho⟩ := mem_sdiff.mp hy
    have yv : y ≠ v := fun he => ho (he.symm ▸ hv)
    have hne : v ∉ G.N y := by
      intro e
      exact ho ((G.unique h ey (G.symm e) ex ev).symm ▸ hw)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #(G.N y ∩ G.N v) by rw [G.one yv hne]; decide)
    exact ⟨z,mem_inter.mp hz⟩
  let f : V → V := fun y => if hy : y ∈ A then (first y hy).choose else w
  have spec : ∀ y ∈ A, f y ∈ G.N y ∧ f y ∈ G.N v := by
    intro y hy
    simpa only [f, dite_eq_left hy] using (first y hy).choose_spec
  by_contra! hn
  have maps : Set.MapsTo f ↑A ↑B := by
    intro y hy
    obtain ⟨ey,ho⟩ := mem_sdiff.mp (show y ∈ A from hy)
    obtain ⟨e₁,e₂⟩ := spec y hy
    have hz : f y ∈ S := by
      by_contra ho'
      exact hn y ho (f y) ho' (G.edge_ne e₁) ey e₁ e₂
    have hzw : f y ≠ w := by
      intro he
      rw [he] at e₁
      exact G.apart ex e₁ ey
    exact mem_erase.mpr ⟨hzw,mem_inter.mpr ⟨e₂,hz⟩⟩
  have inj : Set.InjOn f ↑A := by
    intro y hy z hz eq
    obtain ⟨e₁,e₂⟩ := spec y hy
    have xne : x ≠ f y := fun he => G.apart ev ex (he.symm ▸ e₂)
    have e₃ := (spec z hz).1
    rw [← eq] at e₃
    exact G.unique xne (mem_sdiff.mp hy).1 (G.symm e₁) (mem_sdiff.mp hz).1 (G.symm e₃)
  have hc := card_le_card_of_injOn f maps inj
  have hd : #(G.N v ∩ S) = #B + 1 :=
    (card_erase_add_one (mem_inter.mpr ⟨ev,hw⟩)).symm
  have ha : #A + #(G.N x ∩ S) = 57 := (card_sdiff_add_card_inter _ _).trans (G.reg x)
  unfold d at low
  omega

end Moore

namespace Cycle
variable {G : Moore V} (C : Cycle G)

theorem image_next : C.S.image C.next = C.S := by
  have sub : C.S.image C.next ⊆ C.S := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact C.closed x hx
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #C.S by have := C.length; omega)
  refine Subset.antisymm sub ?_
  exact C.orbit (fun y => y ∈ C.S.image C.next)
    ⟨C.next x, C.closed _ hx, mem_image_of_mem _ hx⟩
    (fun y hy _ => mem_image_of_mem _ hy)

theorem inj : Set.InjOn C.next ↑C.S := card_image_iff.mp (congrArg card C.image_next)

theorem shift (f : V → ℤ) : ∑ x ∈ C.S, f (C.next x) = ∑ x ∈ C.S, f x := by
  rw [← sum_image C.inj, C.image_next]

theorem distinct {x : V} (hx : x ∈ C.S) : x ≠ C.next (C.next x) := by
  intro h
  have sub : C.S ⊆ {x,C.next x} := by
    refine C.orbit (fun y => y ∈ ({x,C.next x} : Finset V)) ⟨x,hx,by simp⟩ ?_
    intro y _ hy
    rcases mem_insert.mp hy with rfl|h'
    · simp
    · rw [mem_singleton.mp h', ← h]
      simp
  have h1 := card_le_card sub
  have h2 := card_insert_le x {C.next x}
  rw [card_singleton] at h2
  have := C.length
  omega

theorem low (h : #C.S ≤ 1429) :
    ∃ x ∈ C.S, G.d C.S x + G.d C.S (C.next (C.next x)) < 58 := by
  by_contra! hn
  have hs := sum_le_sum hn
  rw [sum_const, nsmul_eq_mul, sum_add_distrib,
    C.shift (fun x => G.d C.S (C.next x)), C.shift (G.d C.S)] at hs
  have hpos : 0 < (C.S.card : ℤ) := by have := C.length; omega
  have hmax : (C.S.card : ℤ) < 1430 := by omega
  nlinarith only [G.average C.S, hs, mul_lt_mul_of_pos_left hmax hpos]

end Cycle
end MooreWindows.Short
