import MooreWindows.ShortLaps

/-! # Selecting consecutive pairs at any starting position -/
namespace MooreWindows.Short
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}
  {S : Finset Branch} {L : List (Cycle G)} {C : Cycle G}

namespace Route
variable (R : Route G r S)

theorem offset {b} (hb : b ∈ S) (k : ℕ) : R.σ^[k] b ∈ S := by
  induction k with
  | zero => exact hb
  | succ k ih => rw [Function.iterate_succ_apply']; exact R.next ih

theorem distinct {b} (hb : b ∈ S) {j k : ℕ} (h : j < k) (hk : k < #S) :
    R.σ^[j] b ≠ R.σ^[k] b := by
  intro he
  let T := (range k).image fun i => R.σ^[i] b
  have sub : S ⊆ T := by
    have m : b ∈ T := mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩
    refine R.orbit (fun t => t ∈ T) ⟨b,hb,m⟩ ?_
    intro t _ ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    rw [← Function.iterate_succ_apply' R.σ]
    by_cases hn : i.succ = k
    · exact mem_image.mpr ⟨j,mem_range.mpr h,by rwa [hn]⟩
    have := mem_range.mp hi
    exact mem_image.mpr ⟨i.succ,mem_range.mpr (by omega),rfl⟩
  have hh := (card_le_card sub).trans card_image_le
  rw [card_range] at hh
  omega

theorem different {b} (hb : b ∈ S) {j k : ℕ} (hj : j < #S) (hk : k < #S) (hn : j ≠ k) :
    R.σ^[j] b ≠ R.σ^[k] b := by
  rcases lt_or_gt_of_ne hn with h|h
  · exact R.distinct hb h hk
  · exact (R.distinct hb h hj).symm

def link (i : Branch) (a : Fin 56) := (G.leaf r (i,a), G.leaf r (R.advance (i,a)))

def present (L : List (Cycle G)) (i : Branch) : Finset (Fin 56) := by
  classical
  exact univ.filter fun a => ∃ C ∈ L, C.uses (G.leaf r (i,a)) (G.leaf r (R.advance (i,a)))

theorem mem_present {i a} : a ∈ R.present L i ↔
    ∃ C ∈ L, C.uses (G.leaf r (i,a)) (G.leaf r (R.advance (i,a))) := by
  classical
  simp [present]

def offers (L : List (Cycle G)) (i : Branch) : Prop :=
  3 ≤ #(R.present L i) ∧ ∀ C ∈ L, ∃ a : Fin 56,
    C.uses (G.leaf r (i,a)) (G.leaf r (R.advance (i,a)))

theorem all_offered (sys : System G (chosen G r S) R.f L) {i} (hi : i ∈ S) : R.offers L i := by
  have edge (C : Cycle G) (hc : C ∈ L) (a : Fin 56) (ha : G.leaf r (i,a) ∈ C.S) :
      C.uses (G.leaf r (i,a)) (G.leaf r (R.advance (i,a))) :=
    .inl ⟨ha,(sys.edges C hc _ ha).trans (R.f_leaf _)⟩
  constructor
  · have h : R.present L i = univ := by
      apply eq_univ_of_forall
      intro a
      have h : G.leaf r (i,a) ∈ cover L := by rw [sys.support,chosen_leaf]; exact hi
      obtain ⟨D,hd,ha⟩ := in_cover.mp h
      exact R.mem_present.mpr ⟨D,hd,edge D hd a ha⟩
    rw [h,card_univ,Fintype.card_fin]; decide
  · intro C hc
    obtain ⟨a,ha⟩ := R.every sys hc i hi
    exact ⟨a,edge C hc a (at_level.mp ha)⟩

def slot (i : Branch) (hi : i ∈ S) (ho : R.offers L i) : Slot G where
  a := G.centre r i
  b := G.centre r (R.σ i)
  diff := (G.centre_injective r).ne (R.diff hi)
  E := (R.present L i).image (R.link i)
  size := by
    have inj : Function.Injective (R.link i) := fun _ _ he =>
      congrArg Prod.snd (G.leaf_injective r (congrArg Prod.fst he))
    rw [card_image_of_injective _ inj]; exact ho.1
  joins := by
    intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    refine ⟨G.symm (G.leaf_mem r (i,a)).2,?_⟩
    have h := G.symm (G.leaf_mem r (R.advance (i,a))).2
    rw [R.fst] at h
    exact h

theorem isReady {i} (hi : i ∈ S) (ho : R.offers L i)
    (ha : G.centre r i ∉ cover L) (hb : G.centre r (R.σ i) ∉ cover L) :
    (R.slot i hi ho).Ready L := by
  refine ⟨ha,hb,?_,?_⟩
  · intro C hc
    obtain ⟨a,e⟩ := ho.2 C hc
    exact ⟨R.link i a,mem_image_of_mem _ (R.mem_present.mpr ⟨C,hc,e⟩),e⟩
  · intro e he
    obtain ⟨a,ha',rfl⟩ := mem_image.mp he
    exact R.mem_present.mp ha'

theorem site {i} (hi : i ∈ S) (ho : R.offers L i) {v} (h : v ∈ (R.slot i hi ho).sites) :
    ∃ x, G.leaf r x = v ∧ (x.1 = i ∨ x.1 = R.σ i) := by
  obtain ⟨e,he,hv⟩ := mem_biUnion.mp h
  obtain ⟨a,_,rfl⟩ := mem_image.mp he
  rcases mem_insert.mp hv with h|h
  · exact ⟨(i,a),h.symm,.inl rfl⟩
  · exact ⟨R.advance (i,a),(mem_singleton.mp h).symm,.inr (R.fst _)⟩


theorem independent {i j} (hi : i ∈ S) (hj : j ∈ S) (oi : R.offers L i) (oj : R.offers L j)
    (h₁ : j ≠ i) (h₂ : j ≠ R.σ i) (h₃ : R.σ j ≠ i) (h₄ : R.σ j ≠ R.σ i) :
    (R.slot i hi oi).apart (R.slot j hj oj) := by
  have inj := G.centre_injective r
  refine ⟨inj.ne h₁,inj.ne h₂,inj.ne h₃,inj.ne h₄,disjoint_left.mpr ?_⟩
  intro t ht ht'
  obtain ⟨x,hx,hj'⟩ := R.site hj oj ht
  obtain ⟨y,hy,hi'⟩ := R.site hi oi ht'
  have he := G.leaf_injective r (hx.trans hy.symm)
  rw [he] at hj'
  rcases hj' with h|h <;> rcases hi' with g|g
  · exact h₁ (h.symm.trans g)
  · exact h₂ (h.symm.trans g)
  · exact h₃ (h.symm.trans g)
  · exact h₄ (h.symm.trans g)

theorem slots {b} (hb : b ∈ S) {q : ℕ} (hq : 2*q ≤ #S)
    (ho : ∀ k < q, R.offers L (R.σ^[2*k] b))
    (hf : ∀ k < 2*q, G.centre r (R.σ^[k] b) ∉ cover L) :
    ∃ P : List (Slot G), P.length = q ∧ P.Pairwise Slot.apart ∧
      (∀ p ∈ P, p.Ready L) ∧
      (∀ p ∈ P, ∃ k, ∃ hk : k < q, p = R.slot (R.σ^[2*k] b) (R.offset hb _) (ho k hk)) := by
  let s := fun k : Fin q => R.slot (R.σ^[2*k.val] b) (R.offset hb _) (ho _ k.isLt)
  refine ⟨(List.finRange q).map s,by simp,?_,?_,?_⟩
  · rw [List.pairwise_map]
    refine (List.nodup_finRange _).pairwise_of_forall_ne ?_
    intro i _ j _ hn
    have hne : i.val ≠ j.val := fun h => hn (Fin.ext h)
    apply R.independent
    · exact R.different hb (by omega) (by omega) (by omega)
    · rw [← Function.iterate_succ_apply' R.σ]
      exact R.different hb (by omega) (by omega) (by omega)
    · rw [← Function.iterate_succ_apply' R.σ]
      exact R.different hb (by omega) (by omega) (by omega)
    · exact fun h => R.different hb (by omega) (by omega) (by omega)
        (R.inj (R.offset hb _) (R.offset hb _) h)
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact R.isReady (R.offset hb _) (ho _ i.isLt) (hf _ (by omega))
      (by rw [← Function.iterate_succ_apply' R.σ]; exact hf _ (by omega))
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨i.val,i.isLt,rfl⟩

theorem paired {b} (hb : b ∈ S) {q : ℕ} (hq : 2*q ≤ #S)
    (hs : Separate L) (hc : 0 < L.length) (hl : L.length ≤ q+1)
    (ho : ∀ k < q, R.offers L (R.σ^[2*k] b))
    (hf : ∀ k < 2*q, G.centre r (R.σ^[k] b) ∉ cover L) :
    ∃ D : Cycle G, #D.S = #(cover L) + 2*q ∧
      ∀ v ∈ D.S, v ∈ cover L ∨ ∃ i ∈ S, G.centre r i = v := by
  obtain ⟨P,n,sep,ready,hp⟩ := R.slots hb hq ho hf
  obtain ⟨D,hD,k⟩ := pairCentres P L hc hs sep ready (by omega)
  refine ⟨D,by rwa [n] at k,?_⟩
  rw [hD]
  have bound (P : List (Slot G)) (ht : ∀ p ∈ P,
      (∃ i ∈ S, G.centre r i = p.a) ∧ (∃ i ∈ S, G.centre r i = p.b))
      (T : Finset V) : ∀ v ∈ adjoin P T, v ∈ T ∨ ∃ i ∈ S, G.centre r i = v := by
    induction P generalizing T with
    | nil => exact fun _ h => .inl h
    | cons p P ih =>
      intro v hv
      have h := ht p (by simp)
      rcases ih (fun z hz => ht z (List.mem_cons_of_mem _ hz))
        (insert p.a (insert p.b T)) v hv with h'|h'
      · rcases mem_insert.mp h' with rfl|h'
        · exact .inr h.1
        rcases mem_insert.mp h' with rfl|h'
        · exact .inr h.2
        · exact .inl h'
      · exact .inr h'
  apply bound P
  intro p h
  obtain ⟨j,hj,rfl⟩ := hp p h
  exact ⟨⟨_,R.offset hb (2*j),rfl⟩,⟨_,R.next (R.offset hb (2*j)),rfl⟩⟩

end Route
end
end MooreWindows.Short
