import MooreWindows.ShortSlots

/-!
# Counting the edges surviving the pair construction

Track the two actual cuts, in the order of the matching even when a
cycle runs backwards along it. Pairwise disjointness of the positions
means no later operation can cut a third edge of the same matching.
-/
namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

namespace Route
variable {r : V} (R : Route G r univ) {L : List (Cycle G)}

/-- Each slot consists of a single matching. A reversed matching edge
cannot occur in any slot, since the order has no period two. -/
private theorem cuts {P : List (Slot G)} {B : Finset (V × V)}
    (allow : Branch → Prop)
    (slots : ∀ p ∈ P, ∃ i, allow i ∧ p.E = (R.present L i).image (R.link i))
    (covered : ∀ e ∈ B, ∃ p ∈ P, e ∈ p.E) (limit : ∀ p ∈ P, #(B ∩ p.E) ≤ 2)
    (D : Cycle G) (keep : ∀ C ∈ L, Cycle.keepsExcept B C D) (i : Branch) :
    #(R.present L i) ≤ #(R.present [D] i) + 2 ∧
      (¬ allow i → #(R.present L i) ≤ #(R.present [D] i)) := by
  have rev (a : Fin 56) : (G.leaf r (R.advance (i,a)),G.leaf r (i,a)) ∉ B := by
    intro h
    obtain ⟨p,hp,he⟩ := covered _ h
    obtain ⟨j,_,hj⟩ := slots _ hp
    rw [hj] at he
    obtain ⟨b,_,eq⟩ := mem_image.mp he
    have e1 : j = (R.advance (i,a)).1 :=
      congrArg Prod.fst (G.leaf_injective r (congrArg Prod.fst eq))
    have e2 : (R.advance (j,b)).1 = i :=
      congrArg Prod.fst (G.leaf_injective r (congrArg Prod.snd eq))
    rw [R.fst] at e1
    rw [R.fst,e1] at e2
    exact R.apart (mem_univ i) e2.symm
  let A := R.present L i \ R.present [D] i
  have marked (a : Fin 56) (ha : a ∈ A) : R.link i a ∈ B := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ha
    obtain ⟨C,hc,hu⟩ := R.mem_present.mp h1
    by_contra hn
    exact h2 (R.mem_present.mpr ⟨D,by simp,(keep _ hc).use hu hn (rev _)⟩)
  have bound : #A ≤ 2 ∧ (¬ allow i → #A = 0) := by
    by_cases h : A.Nonempty
    · obtain ⟨a,ha⟩ := h
      obtain ⟨p,hp,he⟩ := covered _ (marked a ha)
      obtain ⟨j,hallow,hj⟩ := slots _ hp
      rw [hj] at he
      obtain ⟨b,_,eq⟩ := mem_image.mp he
      have ji : j = i := congrArg Prod.fst (G.leaf_injective r (congrArg Prod.fst eq))
      rw [ji] at hj hallow
      refine ⟨?_,fun hn => False.elim (hn hallow)⟩
      refine (card_le_card_of_injOn (R.link i) ?_ ?_).trans (limit _ hp)
      · intro c hc
        refine mem_inter.mpr ⟨marked c hc,?_⟩
        rw [hj]
        exact mem_image_of_mem _ (mem_sdiff.mp hc).1
      · exact fun _ _ _ _ he => congrArg Prod.snd (G.leaf_injective r (congrArg Prod.fst he))
    · simp [not_nonempty_iff_eq_empty.mp h]
  have h : #A + #(R.present L i ∩ R.present [D] i) = #(R.present L i) :=
    card_sdiff_add_card_inter _ _
  have h' := card_le_card (inter_subset_right (s₁ := R.present L i) (s₂ := R.present [D] i))
  exact ⟨by omega,fun hno => by have := bound.2 hno; omega⟩

theorem pairedMany {b} (hb : b ∈ (univ : Finset Branch)) {q : ℕ}
    (hq : 2*q ≤ #(univ : Finset Branch))
    (hs : Separate L) (hc : 0 < L.length) (hl : L.length ≤ q+1)
    (ho : ∀ k < q, R.offers L (R.σ^[2*k] b))
    (hf : ∀ k < 2*q, G.centre r (R.σ^[k] b) ∉ cover L) :
    ∃ D : Cycle G, #D.S = #(cover L) + 2*q ∧
      (∀ i, #(R.present L i) ≤ #(R.present [D] i) + 2) ∧
      ∀ i, (∀ k < q, i ≠ R.σ^[2*k] b) → #(R.present L i) ≤ #(R.present [D] i) := by
  obtain ⟨P,n,sep,ready,hp⟩ := R.slots hb hq ho hf
  obtain ⟨D,B,_,k,covered,limit,keep⟩ := pairCentresMarked P L hc hs sep ready (by omega)
  let allow := fun i => ∃ j < q, i = R.σ^[2*j] b
  have slots : ∀ p ∈ P, ∃ i, allow i ∧ p.E = (R.present L i).image (R.link i) := by
    intro p h
    obtain ⟨j,hj,rfl⟩ := hp p h
    exact ⟨R.σ^[2*j] b,⟨j,hj,rfl⟩,rfl⟩
  have bound := R.cuts allow slots covered limit D keep
  refine ⟨D,by rwa [n] at k,fun i => (bound i).1,?_⟩
  intro i hi
  apply (bound i).2
  rintro ⟨j,hj,he⟩
  exact hi j hj he

end Route
end MooreWindows.Short
