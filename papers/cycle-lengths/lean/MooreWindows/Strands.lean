import MooreWindows.LayerChoice
import MooreWindows.Ring

/-!
# Disjoint paths through consecutive branches, avoiding deleted vertices

The map g follows disjoint paths covering T. Their starts are B and their
current ends are Φ. New vertices are added at the ends one at a time.
-/
namespace MooreWindows.Short
open Finset Laps
open MooreWindows.Short.Ring
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

structure Strands (G : Moore V) (B T Φ : Finset V) (g : V → V) : Prop where
  front : Φ ⊆ T
  base : B ⊆ T
  size : #Φ = 56
  step : ∀ v ∈ T, v ∉ Φ → g v ∈ T ∧ g v ∈ G.N v ∧ g v ∉ B
  inj : ∀ v ∈ T, v ∉ Φ → ∀ w ∈ T, w ∉ Φ → g v = g w → v = w
  acyclic : ∀ A ⊆ T, (∀ v ∈ A, v ∉ Φ ∧ g v ∈ A) → A = ∅

namespace Strands
variable {B T Φ : Finset V} {g : V → V}

theorem push (h : Strands G B T Φ g) {t v : V} (ht : t ∈ Φ) (hv : v ∉ T) (e : v ∈ G.N t) :
    Strands G B (insert v T) (insert v (Φ.erase t)) (Function.update g t v) := by
  have tT := h.front ht
  have vB : v ∉ B := fun hb => hv (h.base hb)
  have vt : v ≠ t := fun e => hv (e ▸ tT)
  have old {w : V} (hw : w ∈ insert v T) (hn : w ∉ insert v (Φ.erase t)) (ne : w ≠ t) :
      w ∈ T ∧ w ∉ Φ := by
    rw [mem_insert,not_or] at hn
    exact ⟨(mem_insert.mp hw).resolve_left hn.1,fun h => hn.2 (mem_erase.mpr ⟨ne,h⟩)⟩
  have upd {w : V} (ne : w ≠ t) : Function.update g t v w = g w := Function.update_of_ne ne _ _
  have upt : Function.update g t v t = v := Function.update_self _ _ _
  refine ⟨?_,h.base.trans (subset_insert _ _),?_,?_,?_,?_⟩
  · exact insert_subset_insert _ ((erase_subset _ _).trans h.front)
  · rw [card_insert_of_notMem (fun hm => hv (h.front (mem_of_mem_erase hm))),
      card_erase_of_mem ht,h.size]
  · intro w hw hn
    by_cases ne : w = t
    · subst ne
      rw [upt]
      exact ⟨mem_insert_self _ _,e,vB⟩
    · obtain ⟨h1,h2⟩ := old hw hn ne
      rw [upd ne]
      obtain ⟨a,b,c⟩ := h.step w h1 h2
      exact ⟨mem_insert_of_mem a,b,c⟩
  · intro w hw hn z hz hm eq
    by_cases nw : w = t <;> by_cases nz : z = t
    · exact nw.trans nz.symm
    · subst nw
      obtain ⟨h1,h2⟩ := old hz hm nz
      rw [upt,upd nz] at eq
      exact (hv (eq ▸ (h.step z h1 h2).1)).elim
    · subst nz
      obtain ⟨h1,h2⟩ := old hw hn nw
      rw [upt,upd nw] at eq
      exact (hv (eq ▸ (h.step w h1 h2).1)).elim
    · obtain ⟨h1,h2⟩ := old hw hn nw
      obtain ⟨h3,h4⟩ := old hz hm nz
      rw [upd nw,upd nz] at eq
      exact h.inj w h1 h2 z h3 h4 eq
  · intro A hA hs
    have noV : v ∉ A := fun hm => (hs v hm).1 (mem_insert_self _ _)
    have noT : t ∉ A := fun hm => noV (by have := (hs t hm).2; rwa [upt] at this)
    apply h.acyclic A
    · intro w hw
      exact (mem_insert.mp (hA hw)).resolve_left (fun e => noV (e ▸ hw))
    · intro w hw
      have ne : w ≠ t := fun e => noT (e ▸ hw)
      obtain ⟨h1,h2⟩ := hs w hw
      rw [upd ne] at h2
      exact ⟨(old (hA hw) h1 ne).2,h2⟩

theorem pushMany (h : Strands G B T Φ g) (P : Finset V) (n : V → V) :
    P ⊆ Φ → Set.InjOn n ↑P → (∀ t ∈ P, n t ∉ T ∧ n t ∈ G.N t) →
    ∃ g', Strands G B (T ∪ P.image n) ((Φ \ P) ∪ P.image n) g' := by
  induction P using Finset.induction_on with
  | empty =>
    intro _ _ _
    exact ⟨g,by simpa using h⟩
  | insert t P ht ih =>
    intro sub inj new
    obtain ⟨g',h'⟩ := ih ((subset_insert _ _).trans sub)
      (inj.mono (by simp)) (fun s hs => new s (mem_insert_of_mem hs))
    have tΦ := sub (mem_insert_self t P)
    obtain ⟨n1,n2⟩ := new t (mem_insert_self t P)
    have n3 : n t ∉ P.image n := by
      intro hm
      obtain ⟨s,hs,e⟩ := mem_image.mp hm
      have := inj (mem_insert_of_mem hs) (mem_insert_self t P) e
      exact ht (this ▸ hs)
    have k := h'.push (t := t) (v := n t) (mem_union_left _ (mem_sdiff.mpr ⟨tΦ,ht⟩))
      (by rw [mem_union,not_or]; exact ⟨n1,n3⟩) n2
    have e1 : insert (n t) (T ∪ P.image n) = T ∪ (insert t P).image n := by
      rw [image_insert,union_insert]
    have tim : t ∉ P.image n := by
      intro hm
      obtain ⟨s,hs,e⟩ := mem_image.mp hm
      exact (new s (mem_insert_of_mem hs)).1 (e ▸ h.front tΦ)
    have e2 : insert (n t) (((Φ \ P) ∪ P.image n).erase t) = (Φ \ insert t P) ∪ (insert t P).image n := by
      rw [image_insert,union_insert]
      congr 1
      ext v
      simp only [mem_erase,mem_union,mem_sdiff,mem_insert,not_or]
      constructor
      · rintro ⟨a,⟨b,c⟩|b⟩
        · exact .inl ⟨b,a,c⟩
        · exact .inr b
      · rintro (⟨b,a,c⟩|b)
        · exact ⟨a,.inl ⟨b,c⟩⟩
        · exact ⟨fun e => tim (e ▸ b),.inr b⟩
    rw [e1,e2] at k
    exact ⟨_,k⟩

/-- Extend one path through a centre c to another leaf u. -/
theorem link (h : Strands G B T Φ g) {a c u : V} (ha : a ∈ Φ) (hc : c ∉ T) (hu : u ∉ T)
    (e1 : c ∈ G.N a) (e2 : u ∈ G.N c) :
    ∃ g', Strands G B (insert u (insert c T)) (insert u (Φ.erase a)) g' := by
  have k := (h.push ha hc e1).push (t := c) (v := u) (mem_insert_self _ _)
    (by rw [mem_insert,not_or]; exact ⟨(G.edge_ne e2).symm,hu⟩) e2
  rw [erase_insert (fun hm => hc (h.front (mem_of_mem_erase hm)))] at k
  exact ⟨_,k⟩

end Strands

/-! ## Layers of the graph -/
variable (G) (r : V) (S : Finset V) (p : Branch)

/-- All remaining vertices in the branches J, except the centre of p. -/
@[irreducible] def region (J : Finset Branch) : Finset V := by
  classical
  exact univ.filter fun v => v ∉ S ∧
    ((∃ x : Label, x.1 ∈ J ∧ G.leaf r x = v) ∨ ∃ j ∈ J, j ≠ p ∧ G.centre r j = v)

theorem mem_region {J : Finset Branch} {v : V} : v ∈ region G r S p J ↔ v ∉ S ∧
    ((∃ x : Label, x.1 ∈ J ∧ G.leaf r x = v) ∨ ∃ j ∈ J, j ≠ p ∧ G.centre r j = v) := by
  classical
  unfold region
  rw [mem_filter]
  simp only [mem_univ,true_and]

@[irreducible] def block (j : Branch) (D : Finset (Fin 56)) : Finset Label := D.image fun b => (j,b)

theorem mem_block {j : Branch} {D : Finset (Fin 56)} {x : Label} :
    x ∈ block j D ↔ x.1 = j ∧ x.2 ∈ D := by
  unfold block
  rw [mem_image]
  constructor
  · rintro ⟨b,hb,rfl⟩; exact ⟨rfl,hb⟩
  · rintro ⟨rfl,h⟩; exact ⟨x.2,h,rfl⟩

/-- Deleted leaves of branch j. -/
@[irreducible] def gone (j : Branch) : Finset (Fin 56) := univ.filter fun b => G.leaf r (j,b) ∈ S

theorem mem_gone {j : Branch} {b : Fin 56} : b ∈ gone G r S j ↔ G.leaf r (j,b) ∈ S := by
  unfold gone; rw [mem_filter]; simp only [mem_univ,true_and]

structure State (J : Finset Branch) (Φ : Finset Label) : Prop where
  branch : ∀ x ∈ Φ, x.1 ∈ J
  path : ∃ g, Strands G ((block p univ).image (G.leaf r)) (region G r S p J) (Φ.image (G.leaf r)) g

/-- The leaf of branch j next to x. -/
def see (j : Branch) (x : Label) : Fin 56 := (move (G.fibres r) x j).2

variable {G r S p} {J : Finset Branch} {Φ : Finset Label} {j : Branch}

theorem see_eq (x : Label) : (j,see G r j x) = move (G.fibres r) x j :=
  Prod.ext (branch (G.fibres r) x j).symm rfl

theorem see_adj {x : Label} (h : x.1 ≠ j) : G.leaf r (j,see G r j x) ∈ G.N (G.leaf r x) := by
  rw [see_eq]; exact step (G.fibres r) h

theorem State.size (h : State G r S p J Φ) : #Φ = 56 := by
  obtain ⟨g,hg⟩ := h.path
  rw [← hg.size,card_image_of_injective _ (G.leaf_injective r)]

private theorem new_leaf (hj : j ∉ J) {b : Fin 56} : G.leaf r (j,b) ∉ region G r S p J := by
  rw [mem_region]
  rintro ⟨_,⟨x,hx,e⟩|⟨i,_,_,e⟩⟩
  · rw [G.leaf_injective r e] at hx; exact hj hx
  · exact G.leaf_not_centre r _ (e ▸ G.centre_mem r i)

private theorem new_centre (hj : j ∉ J) : G.centre r j ∉ region G r S p J := by
  rw [mem_region]
  rintro ⟨_,⟨x,_,e⟩|⟨i,hi,_,e⟩⟩
  · exact G.leaf_not_centre r x (e ▸ G.centre_mem r j)
  · exact hj (G.centre_injective r e ▸ hi)

/-- All strands outside W move to branch j. -/
private theorem advance (h : State G r S p J Φ) (hj : j ∉ J) {W : Finset Label} (hW : W ⊆ Φ)
    (inj : Set.InjOn (see G r j) ↑(Φ \ W)) :
    ∃ g, Strands G ((block p univ).image (G.leaf r))
      (region G r S p J ∪ (block j ((Φ \ W).image (see G r j))).image (G.leaf r))
      ((W ∪ block j ((Φ \ W).image (see G r j))).image (G.leaf r)) g := by
  obtain ⟨g,hg⟩ := h.path
  have li := G.leaf_injective r
  let n : V → V := fun v => G.leaf r (j,see G r j (Function.invFun (G.leaf r) v))
  have nl (x : Label) : n (G.leaf r x) = G.leaf r (j,see G r j x) := by
    simp only [n]; rw [Function.leftInverse_invFun li x]
  obtain ⟨g',k⟩ := hg.pushMany ((Φ \ W).image (G.leaf r)) n
    (image_subset_image sdiff_subset)
    (by
      intro v hv w hw e
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
      rw [nl,nl] at e
      have t : ((j,see G r j x) : Label) = (j,see G r j y) := li e
      have t2 : see G r j x = see G r j y := (Prod.ext_iff.mp t).2
      rw [inj hx hy t2])
    (by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      rw [nl]
      exact ⟨new_leaf hj,see_adj (fun e => hj (e ▸ h.branch x (mem_sdiff.mp hx).1))⟩)
  have e1 : ((Φ \ W).image (G.leaf r)).image n = (block j ((Φ \ W).image (see G r j))).image (G.leaf r) := by
    ext v
    simp only [mem_image,mem_block]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨(j,see G r j x),⟨rfl,x,hx,rfl⟩,(nl x).symm⟩
    · rintro ⟨⟨i,b⟩,⟨hi,x,hx,hb⟩,rfl⟩
      simp only at hi hb
      subst hi hb
      exact ⟨_,⟨x,hx,rfl⟩,nl x⟩
  have e2 : Φ.image (G.leaf r) \ (Φ \ W).image (G.leaf r) = W.image (G.leaf r) := by
    rw [← image_sdiff_of_injOn li.injOn sdiff_subset,Finset.sdiff_sdiff_eq_self hW]
  rw [e1,e2,← image_union] at k
  exact ⟨g',k⟩

/-- One layer whose centre is deleted. -/
theorem State.passGone (h : State G r S p J Φ) (hj : j ∉ J) (hc : G.centre r j ∈ S)
    {W : Finset Label} (hW : W ⊆ Φ) (inj : Set.InjOn (see G r j) ↑(Φ \ W))
    (im : ∀ y, y ∈ (Φ \ W).image (see G r j) ↔ y ∉ gone G r S j) :
    State G r S p (insert j J) (W ∪ block j (gone G r S j)ᶜ) := by
  obtain ⟨g,k⟩ := advance h hj hW inj
  have e : (Φ \ W).image (see G r j) = (gone G r S j)ᶜ := by ext y; rw [im,mem_compl]
  rw [e] at k
  have reg : region G r S p J ∪ (block j (gone G r S j)ᶜ).image (G.leaf r) =
      region G r S p (insert j J) := by
    ext v
    rw [mem_union,mem_region,mem_region]
    constructor
    · rintro (⟨a,⟨x,hx,e⟩|⟨i,hi,b,e⟩⟩|hm)
      · exact ⟨a,.inl ⟨x,mem_insert_of_mem hx,e⟩⟩
      · exact ⟨a,.inr ⟨i,mem_insert_of_mem hi,b,e⟩⟩
      · obtain ⟨⟨i,b⟩,hx,rfl⟩ := mem_image.mp hm
        obtain ⟨rfl,hb⟩ := mem_block.mp hx
        rw [mem_compl,mem_gone] at hb
        exact ⟨hb,.inl ⟨_,mem_insert_self _ _,rfl⟩⟩
    · rintro ⟨a,⟨⟨i,b⟩,hx,rfl⟩|⟨i,hi,b,rfl⟩⟩
      · rcases mem_insert.mp hx with hx|hx
        · simp only at hx
          subst hx
          exact .inr (mem_image_of_mem _ (mem_block.mpr ⟨rfl,by rw [mem_compl,mem_gone]; exact a⟩))
        · exact .inl ⟨a,.inl ⟨_,hx,rfl⟩⟩
      · rcases mem_insert.mp hi with rfl|hi
        · exact (a hc).elim
        · exact .inl ⟨a,.inr ⟨i,hi,b,rfl⟩⟩
  rw [reg] at k
  refine ⟨?_,g,k⟩
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact mem_insert_of_mem (h.branch x (hW hx))
  · exact mem_insert.mpr (.inl (mem_block.mp hx).1)

/-- One layer passed with the help of its centre. -/
theorem State.pass (h : State G r S p J Φ) (hj : j ∉ J) (pJ : p ∈ J) (hc : G.centre r j ∉ S)
    {W : Finset Label} {u a : Fin 56}
    (E : LayerChoice.Exit Φ (see G r j) (gone G r S j) W u a) :
    State G r S p (insert j J) (W ∪ block j ((gone G r S j)ᶜ.erase a)) := by
  obtain ⟨g,k⟩ := advance h hj E.sub E.inj
  have li := G.leaf_injective r
  have jW (b : Fin 56) : (j,b) ∉ W := fun hm => hj (h.branch _ (E.sub hm))
  obtain ⟨g',k⟩ := k.link (a := G.leaf r (j,a)) (c := G.centre r j) (u := G.leaf r (j,u))
    (mem_image_of_mem _ (mem_union_right _ (mem_block.mpr ⟨rfl,(E.image a).mpr ⟨E.ha,E.ne⟩⟩)))
    (by
      rw [mem_union,not_or]
      refine ⟨new_centre hj,fun hm => ?_⟩
      obtain ⟨x,_,e⟩ := mem_image.mp hm
      exact G.leaf_not_centre r x (e ▸ G.centre_mem r j))
    (by
      rw [mem_union,not_or]
      refine ⟨new_leaf hj,fun hm => ?_⟩
      obtain ⟨x,hx,e⟩ := mem_image.mp hm
      rw [li e] at hx
      exact ((E.image u).mp (mem_block.mp hx).2).2 rfl)
    (G.symm (G.leaf_mem r (j,a)).2) (G.leaf_mem r (j,u)).2
  have front : insert (G.leaf r (j,u)) (((W ∪ block j ((Φ \ W).image (see G r j))).image (G.leaf r)).erase
      (G.leaf r (j,a))) = (W ∪ block j ((gone G r S j)ᶜ.erase a)).image (G.leaf r) := by
    rw [← image_erase li,← image_insert]
    congr 1
    ext ⟨i,b⟩
    rw [mem_insert,mem_erase,mem_union,mem_union,mem_block,mem_block,E.image,mem_erase,mem_compl]
    simp only [Prod.mk.injEq,ne_eq]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨n,hb|⟨rfl,h1,h2⟩⟩)
      · exact .inr ⟨rfl,E.ne.symm,E.hu⟩
      · exact .inl hb
      · exact .inr ⟨rfl,fun e => n ⟨rfl,e⟩,h1⟩
    · rintro (hb|⟨rfl,h1,h2⟩)
      · exact .inr ⟨fun e => jW b (e.1 ▸ hb),.inl hb⟩
      · by_cases hu : b = u
        · exact .inl ⟨rfl,hu⟩
        · exact .inr ⟨fun e => h1 e.2,.inr ⟨rfl,h2,hu⟩⟩
  have reg : insert (G.leaf r (j,u)) (insert (G.centre r j) (region G r S p J ∪
      (block j ((Φ \ W).image (see G r j))).image (G.leaf r))) = region G r S p (insert j J) := by
    ext v
    rw [mem_insert,mem_insert,mem_union,mem_region,mem_region]
    constructor
    · rintro (rfl|rfl|⟨a,⟨x,hx,e⟩|⟨i,hi,b,e⟩⟩|hm)
      · exact ⟨fun h => E.hu ((mem_gone G r S).mpr h),.inl ⟨_,mem_insert_self _ _,rfl⟩⟩
      · exact ⟨hc,.inr ⟨j,mem_insert_self _ _,fun e => hj (e ▸ pJ),rfl⟩⟩
      · exact ⟨a,.inl ⟨x,mem_insert_of_mem hx,e⟩⟩
      · exact ⟨a,.inr ⟨i,mem_insert_of_mem hi,b,e⟩⟩
      · obtain ⟨⟨i,b⟩,hx,rfl⟩ := mem_image.mp hm
        obtain ⟨rfl,hb⟩ := mem_block.mp hx
        exact ⟨fun h => ((E.image b).mp hb).1 ((mem_gone G r S).mpr h),.inl ⟨_,mem_insert_self _ _,rfl⟩⟩
    · rintro ⟨a,⟨⟨i,b⟩,hx,rfl⟩|⟨i,hi,b,rfl⟩⟩
      · rcases mem_insert.mp hx with hx|hx
        · simp only at hx
          subst hx
          by_cases hu : b = u
          · exact .inl (by rw [hu])
          · exact .inr (.inr (.inr (mem_image_of_mem _ (mem_block.mpr
              ⟨rfl,(E.image b).mpr ⟨fun h => a ((mem_gone G r S).mp h),hu⟩⟩))))
        · exact .inr (.inr (.inl ⟨a,.inl ⟨_,hx,rfl⟩⟩))
      · rcases mem_insert.mp hi with rfl|hi
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl ⟨a,.inr ⟨i,hi,b,rfl⟩⟩))
  rw [front,reg] at k
  refine ⟨?_,g',k⟩
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact mem_insert_of_mem (h.branch x (E.sub hx))
  · exact mem_insert.mpr (.inl (mem_block.mp hx).1)

end
end MooreWindows.Short
