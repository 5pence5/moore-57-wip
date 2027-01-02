import MooreWindows.Strands

/-!
# Visiting all branches with deleted vertices

`Exact J` says that paths through the branches J can be chosen to enter any
prescribed new branch bijectively. `Near J` allows one missing leaf. Each kind of
branch turns one of these statements into another, and branches without
deleted vertices repair a missing leaf.
-/
namespace MooreWindows.Short
open Finset Laps
open MooreWindows.Short.Ring
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V} {S : Finset V} {p : Branch}
  {J : Finset Branch} {Φ : Finset Label} {j k : Branch}

theorem see_leaf {x : Label} {b : Fin 56} (h : (G.fibres r).adj x (j,b)) : see G r j x = b := by
  have := matchAt (G.fibres r) h
  exact (Prod.ext_iff.mp this).2

theorem see_step {x : Label} (h : x.1 ≠ j) : (G.fibres r).adj x (j,see G r j x) := see_adj h

theorem see_back {b : Fin 56} (h : j ≠ k) : see G r j (k,see G r k (j,b)) = b :=
  see_leaf ((G.fibres r).symm (see_step h))

theorem see_inj (h : j ≠ k) : Function.Injective fun b => see G r k (j,b) := by
  intro a b e
  have e : see G r k (j,a) = see G r k (j,b) := e
  rw [← see_back (G := G) (r := r) (b := a) h,e,see_back h]

/-- The next branch, seen from branch j. -/
def back (G : Moore V) (r : V) (j k : Branch) (x : Label) : Fin 56 := see G r j (k,see G r k x)

theorem back_see {x : Label} (h : j ≠ k) : see G r k (j,back G r j k x) = see G r k x :=
  see_back (G := G) (r := r) h.symm

theorem no_triangle {x : Label} (hj : x.1 ≠ j) (hk : x.1 ≠ k) (h : j ≠ k) :
    see G r j x ≠ back G r j k x := by
  intro e
  have h1 := see_step (G := G) (r := r) hj
  have h2 := see_step (G := G) (r := r) hk
  have h3 := see_step (G := G) (r := r) (x := (k,see G r k x)) (j := j) h.symm
  change (G.fibres r).adj _ (j,back G r j k x) at h3
  rw [← e] at h3
  exact (G.fibres r).clean h2 h1 h3

theorem no_square {x y : Label} (hx : x.1 ≠ j) (hy : y.1 ≠ j) (hx' : x.1 ≠ k) (hy' : y.1 ≠ k)
    (h : j ≠ k) (ne : x ≠ y) (e : see G r j x = see G r j y) : back G r j k x ≠ back G r j k y := by
  intro e'
  have s : see G r k x = see G r k y := by rw [← back_see h,e',back_see h]
  have := Laps.unique (G.fibres r) _ _ _ _ ne (see_step (G := G) (r := r) hx) (e ▸ see_step hy)
    (see_step (G := G) (r := r) hx') (s ▸ see_step hy')
  exact h (Prod.ext_iff.mp this).1

/-- Count the leaves of the next branch that the new ends reach. -/
theorem image_next (h : j ≠ k) (W : Finset Label) (D : Finset (Fin 56)) :
    #((W ∪ block j D).image (see G r k)) = #(W.image (back G r j k) ∪ D) := by
  have e : (W ∪ block j D).image (see G r k) =
      (W.image (back G r j k) ∪ D).image fun b => see G r k (j,b) := by
    ext y
    simp only [mem_image,mem_union,mem_block]
    constructor
    · rintro ⟨⟨i,b⟩,hx|⟨hi,hb⟩,rfl⟩
      · exact ⟨_,.inl ⟨_,hx,rfl⟩,back_see h⟩
      · simp only at hi hb
        subst hi
        exact ⟨b,.inr hb,rfl⟩
    · rintro ⟨b,⟨x,hx,rfl⟩|hb,rfl⟩
      · exact ⟨x,.inl hx,(back_see h).symm⟩
      · exact ⟨(j,b),.inr ⟨rfl,hb⟩,rfl⟩
  rw [e,card_image_of_injective _ (see_inj h)]

def Exact (G : Moore V) (r : V) (S : Finset V) (p : Branch) (J : Finset Branch) : Prop :=
  ∀ j, j ∉ J → ∃ Φ, State G r S p J Φ ∧ Set.InjOn (see G r j) ↑Φ ∧
    ∀ k, k ∉ J → 55 ≤ #(Φ.image (see G r k))

def Near (G : Moore V) (r : V) (S : Finset V) (p : Branch) (J : Finset Branch) : Prop :=
  ∀ j, j ∉ J → ∃ Φ, State G r S p J Φ ∧ 55 ≤ #(Φ.image (see G r j))

theorem Exact.near (h : Exact G r S p J) : Near G r S p J := fun j hj => by
  obtain ⟨Φ,h1,_,h3⟩ := h j hj
  exact ⟨Φ,h1,h3 j hj⟩

theorem State.ne (h : State G r S p J Φ) (hj : j ∉ J) {x : Label} (hx : x ∈ Φ) : x.1 ≠ j :=
  fun e => hj (e ▸ h.branch x hx)

theorem State.full (h : State G r S p J Φ) (inj : Set.InjOn (see G r j) ↑Φ) (b : Fin 56) :
    ∃ x ∈ Φ, see G r j x = b := by
  have : Φ.image (see G r j) = univ := (card_eq_iff_eq_univ _).mp
    (by rw [card_image_of_injOn inj,h.size,Fintype.card_fin])
  exact mem_image.mp (this ▸ mem_univ b)

theorem State.inj_of_image (h : State G r S p J Φ) (hc : 56 ≤ #(Φ.image (see G r j))) :
    Set.InjOn (see G r j) ↑Φ :=
  card_image_iff.mp (le_antisymm card_image_le (by rw [h.size]; exact hc))

private theorem card56 : Fintype.card (Fin 56) = 56 := Fintype.card_fin 56

/-- A branch without deleted vertices repairs a missing leaf. -/
theorem ordinary_step (h : State G r S p J Φ) (near : 55 ≤ #(Φ.image (see G r j)))
    (pJ : p ∈ J) (hj : j ∉ J) (hg : gone G r S j = ∅) (hc : G.centre r j ∉ S) :
    Exact G r S p (insert j J) := by
  intro k hk
  rw [mem_insert,not_or] at hk
  obtain ⟨w,u,a,E,e⟩ := LayerChoice.ordinary (α := see G r j) (β := back G r j k)
    (fun x hx => no_triangle (h.ne hj hx) (h.ne hk.2 hx) (Ne.symm hk.1))
    (fun x hx y hy ne => no_square (h.ne hj hx) (h.ne hj hy) (h.ne hk.2 hx) (h.ne hk.2 hy)
      (Ne.symm hk.1) ne)
    (by rw [h.size,card56]) (by rw [card56]; omega) (by rw [card56]; omega)
  rw [← hg] at E
  have n := h.pass hj pJ hc E
  have size : #((gone G r S j)ᶜ.erase a) = 55 := by
    rw [card_erase_of_mem (mem_compl.mpr E.ha),card_compl,hg,card_empty,card56]
  refine ⟨_,n,n.inj_of_image ?_,?_⟩
  · rw [image_next (Ne.symm hk.1)]
    have : univ ⊆ ({w} : Finset Label).image (back G r j k) ∪ (gone G r S j)ᶜ.erase a := by
      intro y _
      rw [hg,mem_union,mem_erase,image_singleton,mem_singleton,e]
      by_cases hy : y = a
      · exact .inl hy
      · exact .inr ⟨hy,by simp⟩
    have := card_le_card this
    rwa [card_univ,card56] at this
  · intro k' hk'
    rw [mem_insert,not_or] at hk'
    rw [image_next (Ne.symm hk'.1),← size]
    exact card_le_card subset_union_right

/-- A branch whose centre is deleted, with no deleted leaf. -/
theorem centre_step (h : Exact G r S p J) (hj : j ∉ J)
    (hg : gone G r S j = ∅) (hc : G.centre r j ∈ S) : Exact G r S p (insert j J) := by
  intro k hk
  obtain ⟨Φ,s,inj,_⟩ := h j hj
  have n := s.passGone hj hc (empty_subset _) (by rwa [sdiff_empty]) (fun y => by
    rw [sdiff_empty,hg]
    obtain ⟨x,hx,e⟩ := s.full inj y
    exact ⟨fun _ => notMem_empty _,fun _ => mem_image.mpr ⟨x,hx,e⟩⟩)
  have size (k') (hk' : k' ∉ insert j J) :
      56 ≤ #((∅ ∪ block j (gone G r S j)ᶜ).image (see G r k')) := by
    rw [mem_insert,not_or] at hk'
    rw [image_next (Ne.symm hk'.1),hg]
    simp
  exact ⟨_,n,n.inj_of_image (size k hk),fun k' hk' => by have := size k' hk'; omega⟩

/-- A branch whose centre and one leaf are deleted. -/
theorem centre_leaf_step (h : Exact G r S p J) (hj : j ∉ J) {x : Fin 56}
    (hg : gone G r S j = {x}) (hc : G.centre r j ∈ S) : Near G r S p (insert j J) := by
  intro k hk
  obtain ⟨Φ,s,inj,_⟩ := h j hj
  obtain ⟨z,hz,hzx⟩ := s.full inj x
  have n := s.passGone hj hc (singleton_subset_iff.mpr hz) (inj.mono (by simp)) (fun y => by
    rw [hg,mem_singleton]
    constructor
    · intro hy
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      obtain ⟨hw,ne⟩ := mem_sdiff.mp hw
      exact fun e => ne (mem_singleton.mpr (inj hw hz (e.trans hzx.symm)))
    · intro hy
      obtain ⟨w,hw,rfl⟩ := s.full inj y
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hw,fun e => hy (by rw [mem_singleton.mp e,hzx])⟩))
  refine ⟨_,n,?_⟩
  rw [mem_insert,not_or] at hk
  rw [image_next (Ne.symm hk.1)]
  have size : #(gone G r S j)ᶜ = 55 := by rw [card_compl,hg,card_singleton,card56]
  rw [← size]
  exact card_le_card subset_union_right

/-- A branch with one deleted leaf. -/
theorem leaf_step (h : Near G r S p J) (pJ : p ∈ J) (hj : j ∉ J) {x : Fin 56}
    (hg : gone G r S j = {x}) (hc : G.centre r j ∉ S) : Near G r S p (insert j J) := by
  intro k hk
  rw [mem_insert,not_or] at hk
  obtain ⟨Φ,s,near⟩ := h j hj
  obtain ⟨W,u,a,E,_,w,hw,e⟩ := LayerChoice.one (α := see G r j) (β := back G r j k) (x := x)
    (fun x hx => no_triangle (s.ne hj hx) (s.ne hk.2 hx) (Ne.symm hk.1))
    (fun x hx y hy ne => no_square (s.ne hj hx) (s.ne hj hy) (s.ne hk.2 hx) (s.ne hk.2 hy)
      (Ne.symm hk.1) ne)
    (by rw [s.size,card56]) (by rw [card56]; omega) (by rw [card56]; omega)
  rw [← hg] at E
  refine ⟨_,s.pass hj pJ hc E,?_⟩
  rw [image_next (Ne.symm hk.1)]
  have size : #((gone G r S j)ᶜ.erase a) = 54 := by
    rw [card_erase_of_mem (mem_compl.mpr E.ha),card_compl,hg,card_singleton,card56]
  have out : back G r j k w ∉ (gone G r S j)ᶜ.erase a := by
    rw [mem_erase,mem_compl,hg,mem_singleton]
    rcases e with e|e <;> simp [e]
  have := card_le_card (s := insert (back G r j k w) ((gone G r S j)ᶜ.erase a))
    (t := W.image (back G r j k) ∪ (gone G r S j)ᶜ.erase a)
    (insert_subset (mem_union_left _ (mem_image_of_mem _ hw)) subset_union_right)
  rwa [card_insert_of_notMem out,size] at this

/-- A branch with two deleted leaves, followed by one of two ordinary branches. -/
theorem two_leaf_step (h : Exact G r S p J) (pJ : p ∈ J) (hj : j ∉ J) {x y : Fin 56} (hxy : x ≠ y)
    (hg : gone G r S j = {x,y}) (hc : G.centre r j ∉ S) {k₁ k₂ : Branch} (ne : k₁ ≠ k₂)
    (h1 : k₁ ∉ insert j J) (h2 : k₂ ∉ insert j J) :
    ∃ Φ, ∃ k, (k = k₁ ∨ k = k₂) ∧ State G r S p (insert j J) Φ ∧ 55 ≤ #(Φ.image (see G r k)) := by
  obtain ⟨Φ,s,inj,near⟩ := h j hj
  obtain ⟨v,hv,ev⟩ := s.full inj x
  obtain ⟨w,hw,ew⟩ := s.full inj y
  have vw : v ≠ w := fun e => hxy (ev.symm.trans (e ▸ ew))
  rw [mem_insert,not_or] at h1 h2
  have pick : ∃ k, (k = k₁ ∨ k = k₂) ∧ back G r j k v ≠ back G r j k w := by
    by_contra! hn
    have e1 := hn k₁ (.inl rfl)
    have e2 := hn k₂ (.inr rfl)
    have s1 : see G r k₁ v = see G r k₁ w := by
      rw [← back_see (Ne.symm h1.1),e1,back_see (Ne.symm h1.1)]
    have s2 : see G r k₂ v = see G r k₂ w := by
      rw [← back_see (Ne.symm h2.1),e2,back_see (Ne.symm h2.1)]
    have := Laps.unique (G.fibres r) _ _ _ _ vw (see_step (G := G) (r := r) (s.ne h1.2 hv))
      (s1 ▸ see_step (s.ne h1.2 hw)) (see_step (G := G) (r := r) (s.ne h2.2 hv))
      (s2 ▸ see_step (s.ne h2.2 hw))
    exact ne (Prod.ext_iff.mp this).1
  obtain ⟨k,hk12,hne⟩ := pick
  have hk : k ≠ j ∧ k ∉ J := by rcases hk12 with rfl|rfl; exacts [h1,h2]
  have bn : 55 ≤ #(Φ.image (back G r j k)) := by
    have e : Φ.image (see G r k) = (Φ.image (back G r j k)).image fun b => see G r k (j,b) := by
      rw [image_image]
      exact image_congr (fun x _ => (back_see (Ne.symm hk.1)).symm)
    have := near k hk.2
    rwa [e,card_image_of_injective _ (see_inj (Ne.symm hk.1))] at this
  obtain ⟨W,u,a,E,_,q,hq,t,ht,nqt,q1,t1⟩ := LayerChoice.two (α := see G r j) (β := back G r j k) hxy
    (h1 := fun x hx => no_triangle (s.ne hj hx) (s.ne hk.2 hx) (Ne.symm hk.1))
    (hΦ := by rw [s.size,card56]) inj (by rw [card56]; omega) (by rw [card56]; omega)
    (fun a ha b hb e1 e2 => by
      rw [inj ha hv (e1.trans ev.symm),inj hb hw (e2.trans ew.symm)]; exact hne)
  rw [← hg] at E
  refine ⟨_,k,hk12,s.pass hj pJ hc E,?_⟩
  rw [image_next (Ne.symm hk.1)]
  have size : #((gone G r S j)ᶜ.erase a) = 53 := by
    rw [card_erase_of_mem (mem_compl.mpr E.ha),card_compl,hg,card_pair hxy,card56]
  have out {b} (hb : b ∈ ({x,y,a} : Finset (Fin 56))) : b ∉ (gone G r S j)ᶜ.erase a := by
    rw [mem_erase,mem_compl,hg]
    simp only [mem_insert,mem_singleton] at hb ⊢
    tauto
  have := card_le_card (s := insert (back G r j k q) (insert (back G r j k t) ((gone G r S j)ᶜ.erase a)))
    (t := W.image (back G r j k) ∪ (gone G r S j)ᶜ.erase a)
    (insert_subset (mem_union_left _ (mem_image_of_mem _ hq))
      (insert_subset (mem_union_left _ (mem_image_of_mem _ ht)) subset_union_right))
  rw [card_insert_of_notMem (by
    rw [mem_insert,not_or]; exact ⟨nqt,out q1⟩),card_insert_of_notMem (out t1),size] at this
  exact this

/-- Start with all leaves of one branch. -/
theorem exact_start (hg : gone G r S p = ∅) : Exact G r S p {p} := by
  have li := G.leaf_injective r
  have reg : region G r S p {p} = (block p univ).image (G.leaf r) := by
    ext v
    rw [mem_region,mem_image]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩|⟨i,hi,ne,_⟩⟩
      · exact ⟨x,mem_block.mpr ⟨mem_singleton.mp hx,mem_univ _⟩,rfl⟩
      · exact (ne (mem_singleton.mp hi)).elim
    · rintro ⟨⟨i,b⟩,hx,rfl⟩
      obtain ⟨rfl,_⟩ := mem_block.mp hx
      refine ⟨fun h => ?_,.inl ⟨_,mem_singleton_self _,rfl⟩⟩
      have := (mem_gone G r S).mpr h
      rw [hg] at this
      exact notMem_empty _ this
  have n : State G r S p {p} (∅ ∪ block p univ) := by
    rw [empty_union]
    refine ⟨fun x hx => mem_singleton.mpr (mem_block.mp hx).1,id,?_⟩
    rw [reg]
    refine ⟨subset_rfl,subset_rfl,?_,fun v h1 h2 => (h2 h1).elim,fun v h1 h2 => (h2 h1).elim,?_⟩
    · rw [card_image_of_injective _ li]
      unfold block
      rw [card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).2),card_univ,card56]
    · intro A hA h
      by_contra hne
      obtain ⟨v,hv⟩ := ne_empty_iff_nonempty.mp hne
      exact (h v hv).1 (hA hv)
  have size (k) (hk : k ∉ ({p} : Finset Branch)) : 56 ≤ #((∅ ∪ block p univ).image (see G r k)) := by
    rw [image_next (fun e => hk (mem_singleton.mpr e.symm))]
    simp
  exact fun k hk => ⟨_,n,n.inj_of_image (size k hk),fun k' hk' => by have := size k' hk'; omega⟩

end
end MooreWindows.Short
