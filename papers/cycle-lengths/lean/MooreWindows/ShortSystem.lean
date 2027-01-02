import MooreWindows.ShortPairs

/-! # Decomposing a finite successor map into disjoint cycles -/
namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

structure System (G : Moore V) (S : Finset V) (f : V → V) (L : List (Cycle G)) : Prop where
  sep : Separate L
  support : cover L = S
  edges : ∀ C ∈ L, ∀ x ∈ C.S, C.next x = f x

theorem apart_cover {C : Cycle G} {L : List (Cycle G)}
    (hs : Separate (C::L)) : Disjoint C.S (cover L) := by
  refine disjoint_left.mpr ?_
  intro x hx h
  obtain ⟨D,hd,hm⟩ := in_cover.mp h
  exact disjoint_left.mp ((List.pairwise_cons.mp hs).1 D hd) hx hm

omit [Fintype V] in
private theorem closedImage {S : Finset V} {f : V → V} (hi : Set.InjOn f ↑S)
    (h : ∀ x ∈ S, f x ∈ S) : S.image f = S := by
  apply eq_of_subset_of_card_le _ (card_image_iff.mpr hi).ge
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact h y hy

private theorem extract (G : Moore V) {S : Finset V} (f : V → V)
    (hc : ∀ x ∈ S, f x ∈ S) (he : ∀ x ∈ S, f x ∈ G.N x)
    (hi : Set.InjOn f ↑S) (hn : ∀ x ∈ S, x ≠ f (f x)) (x : V) (hx : x ∈ S) :
    ∃ C : Cycle G, C.S ⊆ S ∧ C.next = f := by
  classical
  let R := S.filter (fun t => ∀ P : V → Prop, P x → (∀ u ∈ S, P u → P (f u)) → P t)
  have sub : R ⊆ S := filter_subset _ _
  have first : x ∈ R := mem_filter.mpr ⟨hx,fun _ p _ => p⟩
  have step : ∀ t ∈ R, f t ∈ R := fun t ht =>
    mem_filter.mpr ⟨hc _ (sub ht),fun P p h => h t (sub ht) ((mem_filter.mp ht).2 P p h)⟩
  have reach : ∀ P : V → Prop, P x → (∀ u ∈ R, P u → P (f u)) → ∀ t ∈ R, P t := by
    intro P hp hs t ht
    exact ((mem_filter.mp ht).2 (fun v => v ∈ R ∧ P v) ⟨first,hp⟩
      (fun _ _ h => ⟨step _ h.1,hs _ h.1 h.2⟩)).2
  have len : 3 ≤ #R := by
    have lt : ({x, f x, f (f x)} : Finset V) ⊆ R := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · exact first
      · exact step _ first
      · exact step _ (step _ first)
    have := card_le_card lt
    simpa [G.edge_ne (he x hx),G.edge_ne (he _ (hc _ hx)),hn x hx] using this
  refine ⟨⟨R,f,len,step,fun t ht => he _ (sub ht),?_⟩,sub,rfl⟩
  intro P hp hs
  refine reach P ?_ hs
  by_contra hno
  let Q := R.filter P
  have qs : Q ⊆ R := filter_subset _ _
  have qf : Q.image f = Q := by
    apply closedImage (fun _ ha _ hb => hi (sub (qs ha)) (sub (qs hb)))
    intro y hy
    exact mem_filter.mpr ⟨step _ (qs hy),hs _ (qs hy) (mem_filter.mp hy).2⟩
  obtain ⟨t,ht,pt⟩ := hp
  refine reach (fun u => ¬P u) hno ?_ t ht pt
  intro u hu hnu hpf
  have hm : f u ∈ Q := mem_filter.mpr ⟨step _ hu,hpf⟩
  rw [← qf] at hm
  obtain ⟨z,hz,hzu⟩ := mem_image.mp hm
  have heq : z = u := hi (sub (qs hz)) (sub hu) hzu
  exact hnu (heq ▸ (mem_filter.mp hz).2)


theorem decompose (G : Moore V) (S : Finset V) (f : V → V)
    (hc : ∀ x ∈ S, f x ∈ S) (he : ∀ x ∈ S, f x ∈ G.N x)
    (hi : Set.InjOn f ↑S) (hn : ∀ x ∈ S, x ≠ f (f x)) :
    ∃ L, System G S f L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨x,hx⟩ := hs
      obtain ⟨C,sub,hf⟩ := extract G f hc he hi hn x hx
      have cl : ∀ t ∈ C.S, f t ∈ C.S := by rw [← hf]; exact C.closed
      have onto := closedImage (S := C.S) (f := f)
        (fun _ ha _ hb => hi (sub ha) (sub hb)) cl
      have stable : ∀ t ∈ S \ C.S, f t ∈ S \ C.S := by
        intro t ht
        obtain ⟨hm,ho⟩ := mem_sdiff.mp ht
        refine mem_sdiff.mpr ⟨hc _ hm,fun hh => ?_⟩
        rw [← onto] at hh
        obtain ⟨u,hu,heq⟩ := mem_image.mp hh
        exact ho ((hi (sub hu) hm heq) ▸ hu)
      have smaller : S \ C.S ⊂ S := by
        apply (ssubset_iff_of_subset sdiff_subset).mpr
        obtain ⟨t,ht⟩ := card_pos.mp (show 0 < #C.S by have := C.length; omega)
        exact ⟨t,sub ht,fun h => (mem_sdiff.mp h).2 ht⟩
      obtain ⟨L,hL⟩ := ih _ smaller stable (fun _ ht => he _ (mem_sdiff.mp ht).1)
        (fun _ ha _ hb => hi (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1)
        (fun _ ht => hn _ (mem_sdiff.mp ht).1)
      refine ⟨C::L, List.pairwise_cons.mpr ⟨?_,hL.sep⟩,
        by rw [cover,hL.support,union_sdiff_of_subset sub],?_⟩
      · intro D hD
        apply disjoint_right.mpr
        intro t ht
        have h := in_cover.mpr ⟨D,hD,ht⟩
        rw [hL.support] at h
        exact (mem_sdiff.mp h).2
      · intro D hD
        rcases List.mem_cons.mp hD with rfl|h
        · simp [hf]
        · exact hL.edges D h
    · rw [not_nonempty_iff_eq_empty.mp hs]
      exact ⟨[],by simp [Separate],rfl,by simp⟩

end MooreWindows.Short
