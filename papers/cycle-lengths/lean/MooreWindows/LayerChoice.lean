import MooreWindows.ShortDegrees

/-!
# Passing one layer: the finite choices

Strand ends t in Φ see the current layer at α t and, after moving back
from the next layer, the value β t. Some strands wait (the set W). One
leaf u is reached through the centre from a leaf a. The conclusions count how
many of the gaps left in the next layer are filled by waiting strands.
-/
namespace MooreWindows.LayerChoice
open Finset
variable {ι Y : Type*} [DecidableEq ι] [Fintype Y] [DecidableEq Y]

/-- Strands outside W fill the layer except the deleted set D and u. -/
structure Exit (Φ : Finset ι) (α : ι → Y) (D : Finset Y) (W : Finset ι) (u a : Y) : Prop where
  sub : W ⊆ Φ
  hu : u ∉ D
  ha : a ∉ D
  ne : a ≠ u
  inj : Set.InjOn α ↑(Φ \ W)
  image : ∀ y, y ∈ (Φ \ W).image α ↔ y ∉ D ∧ y ≠ u

variable {Φ : Finset ι} {α β : ι → Y}

/-- One strand can be removed so that the rest are distinct. -/
theorem nearly (hΦ : #Φ = Fintype.card Y) (near : Fintype.card Y ≤ #(Φ.image α) + 1)
    (hY : 0 < Fintype.card Y) :
    ∃ s ∈ Φ, ∃ u, Set.InjOn α ↑(Φ.erase s) ∧ (∀ y, y ∈ (Φ.erase s).image α ↔ y ≠ u) ∧
      (α s = u ∨ ∃ t ∈ Φ, t ≠ s ∧ α t = α s ∧ Set.InjOn α ↑(Φ.erase t) ∧
        (∀ y, y ∈ (Φ.erase t).image α ↔ y ≠ u)) := by
  by_cases inj : Set.InjOn α ↑Φ
  · obtain ⟨s,hs⟩ := card_pos.mp (hΦ ▸ hY)
    refine ⟨s,hs,α s,inj.mono (by simp),?_,.inl rfl⟩
    have full : Φ.image α = univ := (card_eq_iff_eq_univ _).mp (by rw [card_image_of_injOn inj,hΦ])
    intro y
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (full ▸ mem_univ y)
    constructor
    · intro h
      obtain ⟨w,hw,e⟩ := mem_image.mp h
      obtain ⟨n,hw⟩ := mem_erase.mp hw
      rw [← e]
      exact fun h => n (inj hw hs h)
    · exact fun h => mem_image_of_mem _ (mem_erase.mpr ⟨fun e => h (e ▸ rfl),ht⟩)
  · have inj' := inj
    simp only [Set.InjOn,not_forall] at inj'
    obtain ⟨s,hs,t,ht,e,ne⟩ := inj'
    have part {p q : ι} (hp : p ∈ Φ) (hq : q ∈ Φ) (n : q ≠ p) (e : α q = α p) :
        (Φ.erase p).image α = Φ.image α ∧ Set.InjOn α ↑(Φ.erase p) := by
      have im : (Φ.erase p).image α = Φ.image α := by
        apply Subset.antisymm (image_subset_image (erase_subset _ _))
        intro y hy
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
        by_cases h : w = p
        · rw [h,← e]; exact mem_image_of_mem _ (mem_erase.mpr ⟨n,hq⟩)
        · exact mem_image_of_mem _ (mem_erase.mpr ⟨h,hw⟩)
      refine ⟨im,card_image_iff.mp (le_antisymm card_image_le ?_)⟩
      rw [im,card_erase_of_mem hp]
      omega
    have ps := part hs ht (Ne.symm ne) e.symm
    have pt := part ht hs ne e
    have size : #(Φ.image α) + 1 = Fintype.card Y := by
      have := card_image_of_injOn ps.2
      rw [ps.1,card_erase_of_mem hs] at this
      have := card_pos.mpr ⟨s,hs⟩
      omega
    obtain ⟨u,hu⟩ := card_eq_one.mp (show #((Φ.image α)ᶜ) = 1 by rw [card_compl]; omega)
    have im (y) : y ∈ Φ.image α ↔ y ≠ u := by
      rw [← not_iff_not,not_not,← mem_compl,hu,mem_singleton]
    exact ⟨s,hs,u,ps.2,by rw [ps.1]; exact im,
      .inr ⟨t,ht,Ne.symm ne,e.symm,pt.2,by rw [pt.1]; exact im⟩⟩

variable (h1 : ∀ t ∈ Φ, α t ≠ β t)
  (h2 : ∀ s ∈ Φ, ∀ t ∈ Φ, s ≠ t → α s = α t → β s ≠ β t)
  (hΦ : #Φ = Fintype.card Y)
include h1 h2 hΦ

/-- No deleted leaf: every gap can be filled. -/
theorem ordinary (near : Fintype.card Y ≤ #(Φ.image α) + 1) (hY : 0 < Fintype.card Y) :
    ∃ w u a, Exit Φ α ∅ {w} u a ∧ β w = a := by
  obtain ⟨s,hs,u,inj,im,h⟩ := nearly hΦ near hY
  have make {s} (hs : s ∈ Φ) (inj : Set.InjOn α ↑(Φ.erase s))
      (im : ∀ y, y ∈ (Φ.erase s).image α ↔ y ≠ u) (h : β s ≠ u) :
      ∃ w u a, Exit Φ α ∅ {w} u a ∧ β w = a :=
    ⟨s,u,β s,⟨singleton_subset_iff.mpr hs,notMem_empty _,notMem_empty _,h,
      by rwa [sdiff_singleton_eq_erase],by simpa [sdiff_singleton_eq_erase] using im⟩,rfl⟩
  by_cases hb : β s = u
  · rcases h with h|⟨t,ht,ne,e,inj',im'⟩
    · exact (h1 s hs (h.trans hb.symm)).elim
    · exact make ht inj' im' (fun h => h2 t ht s hs ne e (h.trans hb.symm))
  · exact make hs inj im hb

/-- One deleted leaf: at most one of the two gaps stays open. -/
theorem one {x : Y} (near : Fintype.card Y ≤ #(Φ.image α) + 1) (hY : 3 ≤ Fintype.card Y) :
    ∃ W u a, Exit Φ α {x} W u a ∧ #W = 2 ∧ ∃ w ∈ W, β w = x ∨ β w = a := by
  have other (p q : Y) : ∃ y, y ≠ p ∧ y ≠ q := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(({p,q} : Finset Y)ᶜ) by
      rw [card_compl]; have := card_le_two (a := p) (b := q); omega)
    exact ⟨y,by simpa using hy⟩
  obtain ⟨s,hs,u,inj,im,h⟩ := nearly hΦ near (by omega)
  by_cases hux : u = x
  · subst hux
    obtain ⟨y,hy,_⟩ := other u u
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ((im y).mpr hy)
    obtain ⟨zs,zΦ⟩ := mem_erase.mp hz
    have set : Φ \ {s,z} = (Φ.erase s).erase z := by ext; simp; tauto
    have ex {a} (ha : a ≠ u) (ne : a ≠ α z) : Exit Φ α {u} {s,z} (α z) a := by
      refine ⟨by simp [insert_subset_iff,hs,zΦ],by simpa using hy,by simpa using ha,ne,?_,?_⟩
      · rw [set]; exact inj.mono (by simp)
      · intro y
        rw [set,mem_singleton]
        change _ ↔ y ≠ u ∧ y ≠ α z
        rw [← im y]
        constructor
        · intro h
          obtain ⟨w,hw,rfl⟩ := mem_image.mp h
          obtain ⟨n,hw⟩ := mem_erase.mp hw
          exact ⟨mem_image_of_mem _ hw,fun e => n (inj hw hz e)⟩
        · rintro ⟨h,n⟩
          obtain ⟨w,hw,rfl⟩ := mem_image.mp h
          exact mem_image_of_mem _ (mem_erase.mpr ⟨fun e => n (e ▸ rfl),hw⟩)
    by_cases hb : β z = u
    · obtain ⟨a,ha,ne⟩ := other u (α z)
      exact ⟨_,_,a,ex ha ne,card_pair (Ne.symm zs),z,by simp,.inl hb⟩
    · exact ⟨_,_,β z,ex hb (h1 z zΦ).symm,card_pair (Ne.symm zs),z,by simp,.inr rfl⟩
  have make {s} (hs : s ∈ Φ) (inj : Set.InjOn α ↑(Φ.erase s))
      (im : ∀ y, y ∈ (Φ.erase s).image α ↔ y ≠ u)
      (good : ∀ z ∈ Φ, z ≠ s → α z = x → β z = u → β s ≠ u) :
      ∃ W u a, Exit Φ α {x} W u a ∧ #W = 2 ∧ ∃ w ∈ W, β w = x ∨ β w = a := by
    obtain ⟨z,hz,hzx⟩ := mem_image.mp ((im x).mpr (Ne.symm hux))
    obtain ⟨zs,zΦ⟩ := mem_erase.mp hz
    have set : Φ \ {s,z} = (Φ.erase s).erase z := by ext; simp; tauto
    have ex {a} (ha : a ≠ x) (ne : a ≠ u) : Exit Φ α {x} {s,z} u a := by
      refine ⟨by simp [insert_subset_iff,hs,zΦ],by simpa using hux,by simpa using ha,ne,?_,?_⟩
      · rw [set]; exact inj.mono (by simp)
      · intro y
        rw [set,mem_singleton,and_comm,← im y]
        constructor
        · intro h
          obtain ⟨w,hw,rfl⟩ := mem_image.mp h
          obtain ⟨n,hw⟩ := mem_erase.mp hw
          exact ⟨mem_image_of_mem _ hw,fun e => n (inj hw hz (e.trans hzx.symm))⟩
        · rintro ⟨h,n⟩
          obtain ⟨w,hw,rfl⟩ := mem_image.mp h
          exact mem_image_of_mem _ (mem_erase.mpr ⟨fun e => n (e ▸ hzx),hw⟩)
    have hzx' : β z ≠ x := hzx ▸ (h1 z zΦ).symm
    by_cases hb : β z = u
    · by_cases hsx : β s = x
      · obtain ⟨a,ha,ne⟩ := other x u
        exact ⟨_,_,a,ex ha ne,card_pair (Ne.symm zs),s,by simp,.inl hsx⟩
      · exact ⟨_,_,β s,ex hsx (good z zΦ zs hzx hb),card_pair (Ne.symm zs),s,by simp,.inr rfl⟩
    · exact ⟨_,_,β z,ex hzx' hb,card_pair (Ne.symm zs),z,by simp,.inr rfl⟩
  rcases h with h|⟨t,ht,ne,e,inj',im'⟩
  · exact make hs inj im (fun _ _ _ _ _ h' => h1 s hs (h.trans h'.symm))
  by_cases hb : β s = u
  · exact make ht inj' im' (fun _ _ _ _ _ h' => h2 t ht s hs ne e (h'.trans hb.symm))
  · exact make hs inj im (fun _ _ _ _ _ h' => hb h')

omit h2 in
/-- Two deleted leaves: at most one of the three gaps stays open. -/
theorem two {x y : Y} (hxy : x ≠ y) (inj : Set.InjOn α ↑Φ)
    (near : Fintype.card Y ≤ #(Φ.image β) + 1) (hY : 4 ≤ Fintype.card Y)
    (apart : ∀ s ∈ Φ, ∀ t ∈ Φ, α s = x → α t = y → β s ≠ β t) :
    ∃ W u a, Exit Φ α {x,y} W u a ∧ #W = 3 ∧
      ∃ v ∈ W, ∃ w ∈ W, β v ≠ β w ∧ β v ∈ ({x,y,a} : Finset Y) ∧ β w ∈ ({x,y,a} : Finset Y) := by
  have full : Φ.image α = univ := (card_eq_iff_eq_univ _).mp (by rw [card_image_of_injOn inj,hΦ])
  have other (p q r : Y) : ∃ y, y ≠ p ∧ y ≠ q ∧ y ≠ r := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(({p,q,r} : Finset Y)ᶜ) by
      rw [card_compl]; have := card_le_three (a := p) (b := q) (c := r); omega)
    exact ⟨y,by simpa using hy⟩
  have at' (y : Y) : ∃ s ∈ Φ, α s = y := mem_image.mp (full ▸ mem_univ y)
  -- the exit for given waiting strands
  have ex {x y : Y} (hxy : x ≠ y) {p q s : ι} (hp : p ∈ Φ) (hq : q ∈ Φ) (hs : s ∈ Φ)
      (ep : α p = x) (eq : α q = y) (sx : α s ≠ x) (sy : α s ≠ y) {a : Y}
      (ax : a ≠ x) (ay : a ≠ y) (as : a ≠ α s) :
      Exit Φ α {x,y} {p,q,s} (α s) a ∧ #({p,q,s} : Finset ι) = 3 := by
    have pq : p ≠ q := fun h => hxy (ep.symm.trans (h ▸ eq))
    have ps : p ≠ s := fun h => sx (h ▸ ep)
    have qs : q ≠ s := fun h => sy (h ▸ eq)
    refine ⟨⟨by simp [insert_subset_iff,hp,hq,hs],by simp [sx,sy],by simp [ax,ay],as,
      inj.mono (by simp),?_⟩,card_eq_three.mpr ⟨p,q,s,pq,ps,qs,rfl⟩⟩
    intro v
    simp only [mem_insert,mem_singleton,not_or]
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hw
      obtain ⟨hw,n1,n2,n3⟩ := hw
      exact ⟨⟨fun h => n1 (inj hw hp (h.trans ep.symm)),fun h => n2 (inj hw hq (h.trans eq.symm))⟩,
        fun h => n3 (inj hw hs h)⟩
    · rintro ⟨⟨n1,n2⟩,n3⟩
      obtain ⟨w,hw,rfl⟩ := at' v
      refine mem_image_of_mem _ ?_
      simp only [mem_sdiff,mem_insert,mem_singleton,not_or]
      exact ⟨hw,fun h => n1 (h ▸ ep),fun h => n2 (h ▸ eq),fun h => n3 (h ▸ rfl)⟩
  -- a strand seen at one of the two deleted leaves from the next layer
  have core {x y : Y} (hxy : x ≠ y)
      (apart : ∀ s ∈ Φ, ∀ t ∈ Φ, α s = x → α t = y → β s ≠ β t)
      {s : ι} (hs : s ∈ Φ) (hsx : β s = x) :
      ∃ W u a, Exit Φ α {x,y} W u a ∧ #W = 3 ∧
        ∃ v ∈ W, ∃ w ∈ W, β v ≠ β w ∧ β v ∈ ({x,y,a} : Finset Y) ∧ β w ∈ ({x,y,a} : Finset Y) := by
    obtain ⟨p,hp,ep⟩ := at' x
    obtain ⟨q,hq,eq⟩ := at' y
    have bp : β p ≠ x := ep ▸ (h1 p hp).symm
    have bq : β q ≠ y := eq ▸ (h1 q hq).symm
    have bpq := apart p hp q hq ep eq
    by_cases hqx : β q = x
    · obtain ⟨v,v1,v2,v3⟩ := other x y (β p)
      obtain ⟨t,ht,rfl⟩ := at' v
      by_cases hpy : β p = y
      · obtain ⟨a,a1,a2,a3⟩ := other x y (α t)
        obtain ⟨E,c⟩ := ex hxy hp hq ht ep eq v1 v2 a1 a2 a3
        exact ⟨_,_,a,E,c,p,by simp,q,by simp,bpq,by simp [hpy],by simp [hqx]⟩
      · obtain ⟨E,c⟩ := ex hxy hp hq ht ep eq v1 v2 bp hpy (Ne.symm v3)
        exact ⟨_,_,_,E,c,p,by simp,q,by simp,bpq,by simp,by simp [hqx]⟩
    · have sx : α s ≠ x := hsx ▸ h1 s hs
      have sy : α s ≠ y := fun h => hqx (by rw [← inj hs hq (h.trans eq.symm)]; exact hsx)
      by_cases hpy : β p = y
      · obtain ⟨a,a1,a2,a3⟩ := other x y (α s)
        obtain ⟨E,c⟩ := ex hxy hp hq hs ep eq sx sy a1 a2 a3
        exact ⟨_,_,a,E,c,s,by simp,p,by simp,by rw [hsx,hpy]; exact hxy,by simp [hsx],by simp [hpy]⟩
      by_cases hps : β p = α s
      · have hqs : β q ≠ α s := fun h => bpq (hps.trans h.symm)
        obtain ⟨E,c⟩ := ex hxy hp hq hs ep eq sx sy hqx bq hqs
        exact ⟨_,_,_,E,c,s,by simp,q,by simp,by rw [hsx]; exact Ne.symm hqx,by simp [hsx],by simp⟩
      · obtain ⟨E,c⟩ := ex hxy hp hq hs ep eq sx sy bp hpy hps
        exact ⟨_,_,_,E,c,s,by simp,p,by simp,by rw [hsx]; exact Ne.symm bp,by simp [hsx],by simp⟩
  have hit : ∃ s ∈ Φ, β s = x ∨ β s = y := by
    by_contra! h
    have sub : Φ.image β ⊆ ({x,y} : Finset Y)ᶜ := by
      intro v hv
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
      simpa using h s hs
    have := card_le_card sub
    rw [card_compl,card_pair hxy] at this
    omega
  obtain ⟨s,hs,h|h⟩ := hit
  · exact core hxy apart hs h
  · obtain ⟨W,u,a,E,c,v,hv,w,hw,ne,h1,h2⟩ := core (Ne.symm hxy)
      (fun s hs t ht es et => (apart t ht s hs et es).symm) hs h
    have e1 : ({y,x} : Finset Y) = {x,y} := pair_comm _ _
    have e2 : ({y,x,a} : Finset Y) = {x,y,a} := insert_comm _ _ _
    rw [e1] at E
    rw [e2] at h1 h2
    exact ⟨W,u,a,E,c,v,hv,w,hw,ne,h1,h2⟩

end MooreWindows.LayerChoice
