import MooreWindows.ShortLaps
import MooreWindows.SurgeryArc

/-! # Closing two cuts through the root and three centres

One arc ends in position x and starts in y. The second comes from
cutting a matching edge between y and an adjacent position z. Join
the two y ends through their centre, and the other ends through the
centres of x and z and the root. Either direction of the second arc
is allowed. Exactly four new vertices are used.
-/
namespace MooreWindows.Short
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

namespace Arc
variable (A : Arc G)

/-- Extend at the terminal end without changing any internal edge. -/
theorem snoc (v : V) (hv : v ∉ A.S) (he : v ∈ G.N A.stop) :
    ∃ B : Arc G, B.S = insert v A.S ∧ B.start = A.start ∧ B.stop = v ∧
      (∀ C, B.keeps C → A.keeps C) := by
  let f := fun x => if x = A.stop then v else A.f x
  have new : f A.stop = v := by simp [f]
  have old : ∀ t ∈ A.S.erase A.stop, f t = A.f t := fun _ ht =>
    ite_eq_right (mem_erase.mp ht).1
  have move : ∀ t ∈ (insert v A.S).erase v,
      f t ∈ (insert v A.S).erase A.start ∧ f t ∈ G.N t := by
    intro t ht
    rw [erase_insert hv] at ht
    by_cases h : t = A.stop
    · subst t
      rw [new]
      exact ⟨mem_erase.mpr ⟨fun h => hv (h.symm ▸ A.first),mem_insert_self _ _⟩,he⟩
    have hm := mem_erase.mpr ⟨h,ht⟩
    rw [old t hm]
    obtain ⟨h₁,h₂⟩ := mem_erase.mp (A.step t hm)
    exact ⟨mem_erase.mpr ⟨h₁,mem_insert_of_mem h₂⟩,A.edge t hm⟩
  have inj : Set.InjOn f ↑((insert v A.S).erase v) := by
    rw [erase_insert hv]
    intro x hx y hy eq
    by_cases h : x = A.stop
    · by_cases k : y = A.stop
      · exact h.trans k.symm
      have hm := mem_erase.mpr ⟨k,hy⟩
      rw [h,new,old y hm] at eq
      exact (hv (eq.symm ▸ mem_of_mem_erase (A.step y hm))).elim
    have hm := mem_erase.mpr ⟨h,hx⟩
    rw [old x hm] at eq
    by_cases k : y = A.stop
    · rw [k,new] at eq
      exact (hv (eq ▸ mem_of_mem_erase (A.step x hm))).elim
    have hn := mem_erase.mpr ⟨k,hy⟩
    rw [old y hn] at eq
    exact A.inj hm hn eq
  have reach : ∀ P : V → Prop, P A.start →
      (∀ t ∈ (insert v A.S).erase v, P t → P (f t)) → ∀ t ∈ insert v A.S, P t := by
    intro P hp hs
    rw [erase_insert hv] at hs
    have all := A.reach P hp (fun t ht h => by rw [← old _ ht]; exact hs _ (mem_of_mem_erase ht) h)
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · rw [← new]; exact hs _ A.last (all _ A.last)
    exact all t ht
  refine ⟨⟨_,A.start,v,f,mem_insert_of_mem A.first,mem_insert_self _ _,
    fun _ h => (move _ h).1,fun _ h => (move _ h).2,inj,reach⟩,rfl,rfl,rfl,?_⟩
  intro C h t ht
  rw [← old t ht]
  exact h t (by change t ∈ (insert v A.S).erase v; rw [erase_insert hv]; exact mem_of_mem_erase ht)

theorem viaRoot (B : Arc G) {x y z r : V} (hs : Disjoint A.S B.S)
    (hx : x ∉ A.S ∪ B.S) (hy : y ∉ A.S ∪ B.S) (hz : z ∉ A.S ∪ B.S)
    (hr : r ∉ A.S ∪ B.S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ex : x ∈ G.N r) (ey : y ∈ G.N r) (ez : z ∈ G.N r)
    (e₁ : x ∈ G.N A.stop) (e₂ : y ∈ G.N A.start)
    (hB : (z ∈ G.N B.stop ∧ y ∈ G.N B.start) ∨
      (z ∈ G.N B.start ∧ y ∈ G.N B.stop)) :
    ∃ D : Cycle G, D.S = insert x (insert y (insert z (insert r (A.S ∪ B.S)))) ∧
      A.keeps D ∧ B.keeps D := by
  rw [mem_union,not_or] at hx hy hz hr
  obtain ⟨P,hP,hPs,hPt,kP⟩ := A.snoc x hx.1 e₁
  obtain ⟨Q,hQ,hQs,hQt,kQ⟩ := P.snoc r (by simp [hP,G.edge_ne ex,hr.1]) (by rw [hPt]; exact G.symm ex)
  have hdis : Disjoint Q.S B.S := by simp [hQ,hP,hr.2,hx.2,hs]
  have h1 : z ∉ Q.S ∪ B.S := by simp [hQ,hP,hz,hxz.symm,(G.edge_ne ez).symm]
  have h2 : y ∉ Q.S ∪ B.S := by simp [hQ,hP,hy,hxy.symm,(G.edge_ne ey).symm]
  have h3 : z ∈ G.N Q.stop := by rwa [hQt]
  have h4 : y ∈ G.N Q.start := by rwa [hQs,hPs]
  obtain ⟨D,hD,k₁,k₂⟩ : ∃ D : Cycle G, D.S = insert z (insert y (Q.S ∪ B.S)) ∧
      Q.keeps D ∧ B.keeps D := by
    rcases hB with h|h
    · exact Q.join B hdis hyz.symm h1 h2 h3 h.1 h4 h.2
    · exact Q.chain B hdis hyz.symm h1 h2 h3 h.1 h.2 h4
  refine ⟨D,?_,kP D (kQ D k₁),k₂⟩
  rw [hD,hQ,hP]
  ext
  simp only [mem_insert,mem_union]
  tauto

end Arc
end
end MooreWindows.Short
