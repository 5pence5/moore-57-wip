import MooreWindows.StrandPlan

/-!
# Passing a branch with three deleted vertices

An ordinary branch i is passed first. Its centre lets one path wait for a place
that would otherwise stay open two layers later. Then three deleted leaves, or a
deleted centre and two deleted leaves, leave at most one place open.
-/
namespace MooreWindows.Short
open Finset Laps
open MooreWindows.Short.Ring
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V} {S : Finset V} {p : Branch}
variable {J : Finset Branch} {i j k : Branch}

private theorem c56 : Fintype.card (Fin 56) = 56 := Fintype.card_fin 56

private theorem at_most_one {x y : Label} (ne : x ≠ y) {k₁ k₂ : Branch}
    (x1 : x.1 ≠ k₁) (y1 : y.1 ≠ k₁) (x2 : x.1 ≠ k₂) (y2 : y.1 ≠ k₂)
    (e1 : see G r k₁ x = see G r k₁ y) (e2 : see G r k₂ x = see G r k₂ y) : k₁ = k₂ := by
  have := Laps.unique (G.fibres r) _ _ _ _ ne (see_step x1) (e1 ▸ see_step y1)
    (see_step x2) (e2 ▸ see_step y2)
  exact (Prod.ext_iff.mp this).1

/-- Pass branch i so that one path w waits for the place of a deleted leaf of j. -/
theorem prepare (h : Exact G r S p J) (pJ : p ∈ J) (hi : i ∉ J) (hj : j ∉ J) (hk : k ∉ J)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (gi : gone G r S i = ∅) (ci : G.centre r i ∉ S)
    {D : Finset (Fin 56)} (hD : 2 ≤ #D) :
    ∃ w : Label, ∃ x ∈ D, w.1 ∈ J ∧ see G r k w = see G r k (j,x) ∧
      State G r S p (insert i J) ({w} ∪ block i (univ.erase (see G r i (j,x)))) := by
  obtain ⟨Φ,s,inj,near⟩ := h i hi
  have hit : ∃ x ∈ D, see G r k (j,x) ∈ Φ.image (see G r k) := by
    by_contra! hn
    have sub : Φ.image (see G r k) ⊆ (D.image fun x => see G r k (j,x))ᶜ := by
      intro v hv
      rw [mem_compl,mem_image]
      rintro ⟨x,hx,rfl⟩
      exact hn x hx hv
    have a := card_le_card sub
    rw [card_compl,card_image_of_injective _ (see_inj jk),c56] at a
    have := near k hk
    omega
  obtain ⟨x,hx,hm⟩ := hit
  obtain ⟨w,hw,e⟩ := mem_image.mp hm
  have wJ := s.branch w hw
  have ne : see G r i (j,x) ≠ see G r i w := by
    intro h
    have wj : ((j,x) : Label) ≠ w := fun h => hj (by rw [← h] at wJ; exact wJ)
    exact ik (at_most_one (G := G) (r := r) wj (Ne.symm ij) (s.ne hi hw) jk (s.ne hk hw) h e.symm)
  have E : LayerChoice.Exit Φ (see G r i) (gone G r S i) {w} (see G r i w) (see G r i (j,x)) := by
    rw [gi]
    refine ⟨singleton_subset_iff.mpr hw,notMem_empty _,notMem_empty _,ne,inj.mono (by simp),?_⟩
    intro y
    constructor
    · intro hy
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      obtain ⟨hv,n⟩ := mem_sdiff.mp hv
      exact ⟨notMem_empty _,fun h => n (mem_singleton.mpr (inj hv hw h))⟩
    · rintro ⟨_,n⟩
      obtain ⟨v,hv,rfl⟩ := s.full inj y
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hv,fun h => n (by rw [mem_singleton.mp h])⟩)
  have n := s.pass hi pJ ci E
  rw [gi,compl_empty] at n
  exact ⟨w,x,hx,wJ,e,n⟩

/-- A deleted centre and two deleted leaves. -/
theorem centre_two_step (h : Exact G r S p J) (pJ : p ∈ J) (hi : i ∉ J) (hj : j ∉ J) (hk : k ∉ J)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (gi : gone G r S i = ∅) (ci : G.centre r i ∉ S)
    (hg : #(gone G r S j) = 2) (hc : G.centre r j ∈ S) :
    ∃ Φ, State G r S p (insert j (insert i J)) Φ ∧ 55 ≤ #(Φ.image (see G r k)) := by
  obtain ⟨w,x,hx,wJ,e,s⟩ := prepare h pJ hi hj hk ij ik jk gi ci (D := gone G r S j) hg.ge
  obtain ⟨y,hy⟩ := card_eq_one.mp (show #((gone G r S j).erase x) = 1 by
    rw [card_erase_of_mem hx,hg])
  have memD (v) : v ∈ gone G r S j ↔ v = x ∨ v = y := by
    rw [← insert_erase hx,hy]; simp
  have xy : y ≠ x := (mem_erase.mp (hy ▸ mem_singleton_self y)).1
  have wi (b) : w ≠ (i,b) := fun h => hi (by rw [h] at wJ; exact wJ)
  have back' (b) : see G r j (i,see G r i (j,b)) = b := see_back (Ne.symm ij)
  have fwd (b) : see G r i (j,see G r j (i,b)) = b := see_back ij
  let A : Label := (i,see G r i (j,y))
  have aT : A ∈ ({w} ∪ block i (univ.erase (see G r i (j,x))) : Finset Label) :=
    mem_union_right _ (mem_block.mpr ⟨rfl,mem_erase.mpr
      ⟨fun h => xy (see_inj (Ne.symm ij) h),mem_univ _⟩⟩)
  have rest {v : Label} : v ∈ ({w} ∪ block i (univ.erase (see G r i (j,x)))) \ {w,A} ↔
      v.1 = i ∧ v.2 ≠ see G r i (j,x) ∧ v.2 ≠ see G r i (j,y) := by
    obtain ⟨a,b⟩ := v
    simp only [mem_sdiff,mem_union,mem_singleton,mem_block,mem_erase,mem_univ,and_true,mem_insert,not_or,A,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h|⟨rfl,h⟩,n1,n2⟩
      · exact (n1 h).elim
      · exact ⟨rfl,h,fun e => n2 ⟨rfl,e⟩⟩
    · rintro ⟨rfl,h1,h2⟩
      exact ⟨.inr ⟨rfl,h1⟩,(wi b).symm,fun e => h2 e.2⟩
  have jn : j ∉ insert i J := by rw [mem_insert,not_or]; exact ⟨Ne.symm ij,hj⟩
  have n := s.passGone jn hc (W := {w,A})
    (insert_subset (mem_union_left _ (mem_singleton_self _)) (singleton_subset_iff.mpr aT))
    (by
      intro u hu v hv huv
      obtain ⟨u1,-⟩ := rest.mp hu
      obtain ⟨v1,-⟩ := rest.mp hv
      obtain ⟨a,b⟩ := u
      obtain ⟨c,d⟩ := v
      simp only at u1 v1
      subst u1 v1
      rw [see_inj ij huv])
    (by
      intro v
      rw [memD,not_or]
      constructor
      · intro hv
        obtain ⟨⟨a,b⟩,hu,rfl⟩ := mem_image.mp hv
        obtain ⟨u1,u2,u3⟩ := rest.mp hu
        simp only at u1 u2 u3
        subst u1
        exact ⟨fun h => u2 (by rw [← h,fwd]),fun h => u3 (by rw [← h,fwd])⟩
      · rintro ⟨h1,h2⟩
        exact mem_image.mpr ⟨(i,see G r i (j,v)),rest.mpr ⟨rfl,
          fun h => h1 (see_inj (Ne.symm ij) h),fun h => h2 (see_inj (Ne.symm ij) h)⟩,back' v⟩)
  refine ⟨_,n,?_⟩
  rw [image_next jk]
  have out : x ∉ (gone G r S j)ᶜ := fun h => mem_compl.mp h hx
  have bw : back G r j k w = x := by unfold back; rw [e,see_back jk]
  have size : #(gone G r S j)ᶜ = 54 := by rw [card_compl,hg,c56]
  have := card_le_card (s := insert x (gone G r S j)ᶜ)
    (t := ({w,A} : Finset Label).image (back G r j k) ∪ (gone G r S j)ᶜ)
    (insert_subset (mem_union_left _ (bw ▸ mem_image_of_mem _ (mem_insert_self _ _))) subset_union_right)
  rwa [card_insert_of_notMem out,size] at this

/-- Three deleted leaves. Six branches at most are unsuitable as the next one. -/
theorem three_leaf_step (h : Exact G r S p J) (pJ : p ∈ J) (hi : i ∉ J) (hj : j ∉ J)
    (ij : i ≠ j) (gi : gone G r S i = ∅) (ci : G.centre r i ∉ S)
    (hg : #(gone G r S j) = 3) (hc : G.centre r j ∉ S) {K : Finset Branch} (hK : 7 ≤ #K)
    (out : ∀ k ∈ K, k ∉ J ∧ i ≠ k ∧ j ≠ k) :
    ∃ Φ, ∃ k ∈ K, State G r S p (insert j (insert i J)) Φ ∧ 55 ≤ #(Φ.image (see G r k)) := by
  classical
  -- a next branch for which the six short coincidences do not occur
  obtain ⟨k,kK,good⟩ : ∃ k ∈ K, ∀ x ∈ gone G r S j, ∀ y ∈ gone G r S j, x ≠ y →
      see G r k (i,see G r i (j,x)) ≠ see G r k (j,y) := by
    by_contra! hn
    let B : Fin 56 × Fin 56 → Finset Branch := fun q =>
      K.filter fun k => see G r k (i,see G r i (j,q.1)) = see G r k (j,q.2)
    have sub : K ⊆ (gone G r S j).offDiag.biUnion B := by
      intro k hk
      obtain ⟨x,hx,y,hy,ne,e⟩ := hn k hk
      exact mem_biUnion.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,mem_filter.mpr ⟨hk,e⟩⟩
    have one : ∀ q ∈ (gone G r S j).offDiag, #(B q) ≤ 1 := by
      intro q _
      refine card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨a1,a2⟩ := mem_filter.mp ha
      obtain ⟨b1,b2⟩ := mem_filter.mp hb
      exact at_most_one (G := G) (r := r) (x := (i,see G r i (j,q.1))) (y := (j,q.2))
        (fun h => ij (Prod.ext_iff.mp h).1) (out a a1).2.1 (out a a1).2.2 (out b b1).2.1 (out b b1).2.2 a2 b2
    have a := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ 1 one)
    rw [offDiag_card,hg] at a
    omega
  obtain ⟨hk,ik,jk⟩ := out k kK
  obtain ⟨w,x,hx,wJ,e,s⟩ := prepare h pJ hi hj hk ij ik jk gi ci (D := gone G r S j) (by omega)
  obtain ⟨y,z,yz,hyz⟩ := card_eq_two.mp (show #((gone G r S j).erase x) = 2 by
    rw [card_erase_of_mem hx,hg])
  have memD (v) : v ∈ gone G r S j ↔ v = x ∨ v = y ∨ v = z := by
    rw [← insert_erase hx,hyz]; simp
  have yx : y ≠ x := (mem_erase.mp (hyz ▸ mem_insert_self y _)).1
  have zx : z ≠ x := (mem_erase.mp (hyz ▸ mem_insert_of_mem (mem_singleton_self z))).1
  have hy := (memD y).mpr (.inr (.inl rfl))
  have hz := (memD z).mpr (.inr (.inr rfl))
  have wi (b) : w ≠ (i,b) := fun h => hi (by rw [h] at wJ; exact wJ)
  have ji := Ne.symm ij
  have back' (b) : see G r j (i,see G r i (j,b)) = b := see_back ji
  have fwd (b) : see G r i (j,see G r j (i,b)) = b := see_back ij
  let A := fun v : Fin 56 => see G r i (j,v)
  have Ainj : Function.Injective A := see_inj ji
  -- the leaf of i next to the place of y in branch k
  let c := see G r i (k,see G r k (j,y))
  have ck : see G r k (i,c) = see G r k (j,y) := see_back (Ne.symm ik)
  have cA : ∀ v ∈ gone G r S j, c ≠ A v := by
    intro v hv h
    by_cases e : v = y
    · subst e
      have := no_triangle (G := G) (r := r) (x := (j,v)) (j := i) (k := k) ji jk ik
      exact this h.symm
    · exact good v hv y hy e (by rw [← ck,h])
  let u := see G r j (i,c)
  have uD : u ∉ gone G r S j := fun h => cA u h (fwd c).symm
  let q := fun v => see G r j (k,see G r k (i,A v))
  have qk (v) : see G r k (j,q v) = see G r k (i,A v) := see_back (Ne.symm jk)
  have qD : ∀ v ∈ gone G r S j, q v ∉ gone G r S j := by
    intro v hv h
    by_cases e : q v = v
    · have := no_triangle (G := G) (r := r) (x := (i,A v)) (j := j) (k := k) ij ik jk
      exact this ((back' v).trans e.symm)
    · exact good v hv (q v) h (Ne.symm e) (qk v).symm
  have qyz : q y ≠ q z := by
    intro h
    have h1 := (qk y).symm.trans ((congrArg (fun b => see G r k (j,b)) h).trans (qk z))
    exact yz (Ainj (see_inj ik h1))
  obtain ⟨v,hv,vu⟩ : ∃ v, (v = y ∨ v = z) ∧ q v ≠ u := by
    by_cases h : q y = u
    · exact ⟨z,.inr rfl,fun h' => qyz (h.trans h'.symm)⟩
    · exact ⟨y,.inl rfl,h⟩
  have vD : v ∈ gone G r S j := (memD v).mpr (.inr hv)
  let T : Finset Label := {w} ∪ block i (univ.erase (A x))
  let W : Finset Label := {w,(i,A y),(i,A z),(i,c)}
  have inT {b} (hb : b ≠ A x) : ((i,b) : Label) ∈ T :=
    mem_union_right _ (mem_block.mpr ⟨rfl,mem_erase.mpr ⟨hb,mem_univ _⟩⟩)
  have rest {t : Label} : t ∈ T \ W ↔
      t.1 = i ∧ t.2 ≠ A x ∧ t.2 ≠ A y ∧ t.2 ≠ A z ∧ t.2 ≠ c := by
    obtain ⟨a,b⟩ := t
    simp only [T,W,mem_sdiff,mem_union,mem_singleton,mem_block,mem_erase,mem_univ,and_true,mem_insert,not_or,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h|⟨rfl,h⟩,n1,n2,n3,n4⟩
      · exact (n1 h).elim
      · exact ⟨rfl,h,fun e => n2 ⟨rfl,e⟩,fun e => n3 ⟨rfl,e⟩,fun e => n4 ⟨rfl,e⟩⟩
    · rintro ⟨rfl,h1,h2,h3,h4⟩
      exact ⟨.inr ⟨rfl,h1⟩,(wi b).symm,fun e => h2 e.2,fun e => h3 e.2,fun e => h4 e.2⟩
  have jn : j ∉ insert i J := by rw [mem_insert,not_or]; exact ⟨ji,hj⟩
  have E : LayerChoice.Exit T (see G r j) (gone G r S j) W u (q v) := by
    refine ⟨?_,uD,qD v vD,vu,?_,?_⟩
    · intro t ht
      simp only [W,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl
      · exact mem_union_left _ (mem_singleton_self _)
      · exact inT (fun h => yx (Ainj h))
      · exact inT (fun h => zx (Ainj h))
      · exact inT (cA x hx)
    · intro a ha b hb hab
      obtain ⟨a1,-⟩ := rest.mp ha
      obtain ⟨b1,-⟩ := rest.mp hb
      obtain ⟨a,a'⟩ := a
      obtain ⟨b,b'⟩ := b
      simp only at a1 b1
      subst a1 b1
      rw [see_inj ij hab]
    · intro t
      rw [memD,not_or,not_or]
      constructor
      · intro ht
        obtain ⟨⟨a,b⟩,hb,rfl⟩ := mem_image.mp ht
        obtain ⟨b1,b2,b3,b4,b5⟩ := rest.mp hb
        simp only at b1 b2 b3 b4 b5
        subst b1
        exact ⟨⟨fun h => b2 (by rw [← h]; exact (fwd b).symm),fun h => b3 (by rw [← h]; exact (fwd b).symm),
          fun h => b4 (by rw [← h]; exact (fwd b).symm)⟩,fun h => b5 (see_inj ij h)⟩
      · rintro ⟨⟨h1,h2,h3⟩,h4⟩
        exact mem_image.mpr ⟨(i,A t),rest.mpr ⟨rfl,fun h => h1 (Ainj h),fun h => h2 (Ainj h),
          fun h => h3 (Ainj h),fun h => h4 (by rw [← back' t]; exact congrArg (fun b => see G r j (i,b)) h)⟩,
          back' t⟩
  have n := s.pass jn (mem_insert_of_mem pJ) hc E
  refine ⟨_,k,kK,n,?_⟩
  rw [image_next jk]
  have b1 : back G r j k w = x := by unfold back; rw [e,see_back jk]
  have b2 : back G r j k (i,c) = y := by unfold back; rw [ck,see_back jk]
  have b3 : back G r j k (i,A v) = q v := rfl
  have vW : ((i,A v) : Label) ∈ W := by rcases hv with rfl|rfl <;> simp [W]
  let D' := (gone G r S j)ᶜ.erase (q v)
  have size : #D' = 52 := by
    rw [card_erase_of_mem (mem_compl.mpr (qD v vD)),card_compl,hg,c56]
  have o1 {t} (ht : t ∈ gone G r S j) : t ∉ D' := fun h => mem_compl.mp (mem_of_mem_erase h) ht
  have o2 {t} (ht : t ∈ gone G r S j) : t ≠ q v := fun h => qD v vD (h ▸ ht)
  have := card_le_card (s := insert x (insert y (insert (q v) D')))
    (t := W.image (back G r j k) ∪ D')
    (insert_subset (mem_union_left _ (b1 ▸ mem_image_of_mem _ (by simp [W])))
      (insert_subset (mem_union_left _ (b2 ▸ mem_image_of_mem _ (by simp [W])))
        (insert_subset (mem_union_left _ (b3 ▸ mem_image_of_mem _ vW)) subset_union_right)))
  rw [card_insert_of_notMem (by
      simp only [mem_insert,not_or]; exact ⟨Ne.symm yx,o2 hx,o1 hx⟩),
    card_insert_of_notMem (by simp only [mem_insert,not_or]; exact ⟨o2 hy,o1 hy⟩),
    card_insert_of_notMem (notMem_erase _ _),size] at this
  exact this

end
end MooreWindows.Short
