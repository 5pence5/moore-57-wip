import MooreWindows.ThreeLeaves
import MooreWindows.RootChoice

/-!
# A short detour through every deleted vertex

At a good root, paths through at most 2 + |S| branches contain all
branches with a deleted vertex and leave them bijectively. A branch with three
deleted vertices is passed together with the ordinary branches before and after it.
-/
namespace MooreWindows.Short
open Finset Laps
open MooreWindows.Short.Ring
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V} {S : Finset V}

/-- Number of deleted vertices in a branch, counting its centre. -/
def load (G : Moore V) (r : V) (S : Finset V) (j : Branch) : ℕ :=
  #(gone G r S j) + if G.centre r j ∈ S then 1 else 0

theorem load_sum (Q : Finset Branch) : ∑ j ∈ Q, load G r S j ≤ #S := by
  let P : Branch → Finset V := fun j => (gone G r S j).image (fun b => G.leaf r (j,b)) ∪
    if G.centre r j ∈ S then {G.centre r j} else ∅
  have li := G.leaf_injective r
  have memP {j : Branch} {v : V} (h : v ∈ P j) :
      v ∈ S ∧ ((∃ b, G.leaf r (j,b) = v) ∨ G.centre r j = v) := by
    rcases mem_union.mp h with h|h
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact ⟨(mem_gone G r S).mp hb,.inl ⟨b,rfl⟩⟩
    · split at h
      next hc => rw [mem_singleton.mp h]; exact ⟨hc,.inr rfl⟩
      next => exact (notMem_empty _ h).elim
  have size (j) : #(P j) = load G r S j := by
    unfold P load
    rw [card_union_of_disjoint,card_image_of_injective _
      (fun a b h => (Prod.ext_iff.mp (li h)).2)]
    · congr 1
      split <;> simp
    · rw [disjoint_left]
      intro v h1 h2
      obtain ⟨b,_,rfl⟩ := mem_image.mp h1
      split at h2
      · exact G.leaf_not_centre r _ (mem_singleton.mp h2 ▸ G.centre_mem r j)
      · exact notMem_empty _ h2
  simp_rw [← size]
  rw [← card_biUnion]
  · refine card_le_card fun v hv => ?_
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hv
    exact (memP h).1
  · intro i _ j _ ne
    change Disjoint (P i) (P j)
    rw [disjoint_left]
    intro v h1 h2
    rcases (memP h1).2 with ⟨b,rfl⟩|rfl <;> rcases (memP h2).2 with ⟨a,e⟩|e
    · exact ne (Prod.ext_iff.mp (li e)).1.symm
    · exact G.leaf_not_centre r _ (e ▸ G.centre_mem r j)
    · exact G.leaf_not_centre r _ (e ▸ G.centre_mem r i)
    · exact ne (G.centre_injective r e).symm

theorem gone_le (j : Branch) : #(gone G r S j) ≤ #(G.N (G.centre r j) ∩ S) := by
  refine card_le_card_of_injOn (fun b => G.leaf r (j,b)) ?_ ?_
  · intro b hb
    exact mem_inter.mpr ⟨(G.leaf_mem r (j,b)).2,(mem_gone G r S).mp hb⟩
  · exact fun a _ b _ h => (Prod.ext_iff.mp (G.leaf_injective r h)).2

theorem exists_detour (hS : #S ≤ 26)
    (h1 : ∀ j, G.centre r j ∉ S → #(gone G r S j) ≤ 3)
    (h2 : ∀ j, G.centre r j ∈ S → #(gone G r S j) ≤ 2) :
    ∃ p J, p ∈ J ∧ Exact G r S p J ∧ #J ≤ 2 + #S ∧ load G r S p = 0 ∧
      ∀ j, j ∉ J → load G r S j = 0 := by
  classical
  let Sp : Finset Branch := univ.filter fun j => load G r S j ≠ 0
  have memSp {j} : j ∈ Sp ↔ load G r S j ≠ 0 := by simp [Sp]
  have cSp : #Sp ≤ 26 := by
    have h := load_sum (G := G) (r := r) (S := S) Sp
    have : ∑ j ∈ Sp, 1 ≤ ∑ j ∈ Sp, load G r S j :=
      sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.mpr (memSp.mp hj)
    rw [← card_eq_sum_ones] at this
    omega
  have zero {j} (h : load G r S j = 0) : gone G r S j = ∅ ∧ G.centre r j ∉ S := by
    unfold load at h
    split at h
    · omega
    · exact ⟨card_eq_zero.mp (by omega),by assumption⟩
  have fresh (A : Finset Branch) (hA : #(A ∪ Sp) ≤ 56) : ∃ k, k ∉ A ∧ k ∉ Sp := by
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < #((A ∪ Sp)ᶜ) by
      rw [card_compl,Fintype.card_fin]; omega)
    exact ⟨k,not_or.mp (fun h => mem_compl.mp hk (mem_union.mpr h))⟩
  have good {k} (h : k ∉ Sp) : load G r S k = 0 := by
    by_contra hn; exact h (memSp.mpr hn)
  obtain ⟨p,_,hp⟩ := fresh ∅ (by rw [empty_union]; omega)
  let Heavy := Sp.filter fun j => G.centre r j ∈ S ∨ 2 ≤ #(gone G r S j)
  have sumLe (Q : Finset Branch) := load_sum (G := G) (r := r) (S := S) Q
  have room (J Q : Finset Branch) (hQ : Q ⊆ Sp) (QJ : Q ⊆ J)
      (size : #J ≤ 1 + ∑ j ∈ Q, load G r S j) : #(J ∪ Sp) ≤ 27 := by
    have e : J ∪ Sp = J ∪ (Sp \ Q) := by
      ext a
      rw [mem_union,mem_union,mem_sdiff]
      have := @QJ a
      tauto
    have a := card_union_le J (Sp \ Q)
    have b : #(Sp \ Q) ≤ ∑ j ∈ Sp \ Q, load G r S j := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.mpr (memSp.mp (mem_sdiff.mp hj).1)
    have c : ∑ j ∈ Sp \ Q, load G r S j + ∑ j ∈ Q, load G r S j = ∑ j ∈ Sp, load G r S j :=
      sum_sdiff hQ
    have d := sumLe Sp
    rw [e]
    omega
  have stageA (Q : Finset Branch) : Q ⊆ Heavy → ∃ J, p ∈ J ∧ Exact G r S p J ∧ Q ⊆ J ∧
      (∀ j ∈ J, j ∈ Sp → j ∈ Q) ∧ #J ≤ 1 + ∑ j ∈ Q, load G r S j := by
    induction Q using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨{p},mem_singleton_self _,exact_start (zero (good hp)).1,empty_subset _,
        fun j hj h => (hp (mem_singleton.mp hj ▸ h)).elim,by simp⟩
    | insert j Q hjQ ih =>
      intro sub
      obtain ⟨J,pJ,E,QJ,only,size⟩ := ih ((subset_insert _ _).trans sub)
      obtain ⟨jSp,hj⟩ := mem_filter.mp (sub (mem_insert_self j Q))
      have jJ : j ∉ J := fun h => hjQ (only j h jSp)
      have bound := sumLe (insert j Q)
      rw [sum_insert hjQ] at bound ⊢
      have only' : ∀ i ∈ insert j J, i ∈ Sp → i ∈ insert j Q := by
        intro i hi hs
        rcases mem_insert.mp hi with rfl|hi
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (only i hi hs)
      have rJ := room J Q (fun a ha => (mem_filter.mp (sub (mem_insert_of_mem ha))).1) QJ size
      have cJ : #(insert j J) = #J + 1 := card_insert_of_notMem jJ
      have grow (A : Finset Branch) : #(insert j J ∪ A ∪ Sp) ≤ 27 + #A := by
        have e : insert j J ∪ A ∪ Sp = (J ∪ Sp) ∪ A := by
          ext a
          simp only [mem_union,mem_insert]
          have : a = j → a ∈ Sp := fun h => h ▸ jSp
          tauto
        rw [e]
        have := card_union_le (J ∪ Sp) A
        omega
      -- one ordinary branch k repairs the last place
      have repair {J' : Finset Branch} {Φ : Finset Label} {k : Branch} (sub' : insert j J ⊆ J')
          (only3 : ∀ i ∈ J', i ∈ Sp → i ∈ insert j Q) (k1 : k ∉ J') (k2 : k ∉ Sp)
          (s : State G r S p J' Φ) (n : 55 ≤ #(Φ.image (see G r k)))
          (c : #J' + 1 ≤ #J + load G r S j) :
          ∃ J, p ∈ J ∧ Exact G r S p J ∧ insert j Q ⊆ J ∧ (∀ i ∈ J, i ∈ Sp → i ∈ insert j Q) ∧
            #J ≤ 1 + (load G r S j + ∑ i ∈ Q, load G r S i) := by
        obtain ⟨z1,z2⟩ := zero (good k2)
        have pJ' : p ∈ J' := sub' (mem_insert_of_mem pJ)
        refine ⟨insert k J',mem_insert_of_mem pJ',ordinary_step s n pJ' k1 z1 z2,
          ((insert_subset_insert _ QJ).trans sub').trans (subset_insert _ _),?_,?_⟩
        · intro i hi hs
          rcases mem_insert.mp hi with rfl|hi
          · exact (k2 hs).elim
          · exact only3 i hi hs
        · rw [card_insert_of_notMem k1]; omega
      -- an ordinary branch i to pass before j
      have before : ∃ i, i ∉ J ∧ i ∉ Sp ∧ i ≠ j := by
        obtain ⟨i,i1,i2⟩ := fresh (insert j J ∪ ∅) (by have := grow ∅; rw [card_empty] at this; omega)
        rw [union_empty,mem_insert,not_or] at i1
        exact ⟨i,i1.2,i2,i1.1⟩
      have only2 {i} (hi : i ∉ Sp) : ∀ a ∈ insert j (insert i J), a ∈ Sp → a ∈ insert j Q := by
        intro a ha hs
        rcases mem_insert.mp ha with rfl|ha
        · exact mem_insert_self _ _
        rcases mem_insert.mp ha with rfl|ha
        · exact (hi hs).elim
        · exact mem_insert_of_mem (only a ha hs)
      have up {i} : insert j J ⊆ insert j (insert i J) :=
        insert_subset_insert _ (subset_insert _ _)
      have size2 {i} (i1 : i ∉ J) (ij : i ≠ j) : #(insert j (insert i J)) = #J + 2 := by
        rw [card_insert_of_notMem (by rw [mem_insert,not_or]; exact ⟨Ne.symm ij,jJ⟩),
          card_insert_of_notMem i1]
      by_cases hc : G.centre r j ∈ S
      · have hl : load G r S j = #(gone G r S j) + 1 := by unfold load; rw [ite_eq_left hc]
        have hg := h2 j hc
        by_cases g0 : #(gone G r S j) = 0
        · refine ⟨insert j J,mem_insert_of_mem pJ,centre_step E jJ (card_eq_zero.mp g0) hc,
            insert_subset_insert _ QJ,only',by omega⟩
        by_cases g1 : #(gone G r S j) = 1
        · obtain ⟨x,hx⟩ := card_eq_one.mp g1
          have N := centre_leaf_step E jJ hx hc
          obtain ⟨k,k1,k2⟩ := fresh (insert j J ∪ ∅) (by have := grow ∅; rw [card_empty] at this; omega)
          rw [union_empty] at k1
          obtain ⟨Φ,s,n⟩ := N k k1
          exact repair subset_rfl only' k1 k2 s n (by omega)
        · obtain ⟨i,i1,i2,ij⟩ := before
          obtain ⟨k,k1,k2⟩ := fresh (insert j J ∪ {i}) (by have := grow {i}; rw [card_singleton] at this; omega)
          rw [mem_union,mem_insert,mem_singleton,not_or,not_or] at k1
          obtain ⟨z1,z2⟩ := zero (good i2)
          obtain ⟨Φ,s,n⟩ := centre_two_step E pJ i1 jJ k1.1.2 ij (Ne.symm k1.2) (Ne.symm k1.1.1)
            z1 z2 (by omega) hc
          refine repair up (only2 i2) ?_ k2 s n (by rw [size2 i1 ij]; omega)
          rw [mem_insert,mem_insert,not_or,not_or]
          exact ⟨k1.1.1,k1.2,k1.1.2⟩
      · have g2 := hj.resolve_left hc
        have hl : load G r S j = #(gone G r S j) := by unfold load; rw [ite_eq_right hc,add_zero]
        have hg := h1 j hc
        by_cases g3 : #(gone G r S j) = 2
        · obtain ⟨x,y,hxy,hx⟩ := card_eq_two.mp g3
          obtain ⟨k₁,k1,k2⟩ := fresh (insert j J ∪ ∅) (by have := grow ∅; rw [card_empty] at this; omega)
          obtain ⟨k₂,k3,k4⟩ := fresh (insert j J ∪ {k₁}) (by have := grow {k₁}; rw [card_singleton] at this; omega)
          rw [union_empty] at k1
          rw [mem_union,mem_singleton,not_or] at k3
          obtain ⟨Φ,k,hk,s,n⟩ := two_leaf_step E pJ jJ hxy hx hc (Ne.symm k3.2) k1 k3.1
          have kn : k ∉ insert j J ∧ k ∉ Sp := by
            rcases hk with rfl|rfl
            · exact ⟨k1,k2⟩
            · exact ⟨k3.1,k4⟩
          exact repair subset_rfl only' kn.1 kn.2 s n (by omega)
        · obtain ⟨i,i1,i2,ij⟩ := before
          obtain ⟨z1,z2⟩ := zero (good i2)
          obtain ⟨Φ,k,kK,s,n⟩ := three_leaf_step E pJ i1 jJ ij z1 z2 (by omega) hc
            (K := (insert j J ∪ {i} ∪ Sp)ᶜ) (by
              rw [card_compl,Fintype.card_fin]
              have := grow {i}; rw [card_singleton] at this; omega) (by
              intro k hk
              simp only [mem_compl,mem_union,mem_insert,mem_singleton,not_or] at hk
              exact ⟨hk.1.1.2,Ne.symm hk.1.2,Ne.symm hk.1.1.1⟩)
          simp only [mem_compl,mem_union,mem_insert,mem_singleton,not_or] at kK
          refine repair up (only2 i2) ?_ kK.2 s n (by rw [size2 i1 ij]; omega)
          rw [mem_insert,mem_insert,not_or,not_or]
          exact ⟨kK.1.1.1,kK.1.2,kK.1.1.2⟩
  obtain ⟨J₀,p0,E0,H0,only0,size0⟩ := stageA Heavy subset_rfl
  have stageB (Q : Finset Branch) : Q ⊆ Sp \ Heavy → p ∈ J₀ ∪ Q ∧ Near G r S p (J₀ ∪ Q) := by
    induction Q using Finset.induction_on with
    | empty => intro _; rw [union_empty]; exact ⟨p0,E0.near⟩
    | insert j Q hjQ ih =>
      intro sub
      obtain ⟨pJ,N⟩ := ih ((subset_insert _ _).trans sub)
      obtain ⟨jSp,jH⟩ := mem_sdiff.mp (sub (mem_insert_self j Q))
      have no : ¬ (G.centre r j ∈ S ∨ 2 ≤ #(gone G r S j)) := fun h => jH (mem_filter.mpr ⟨jSp,h⟩)
      rw [not_or] at no
      have g1 : #(gone G r S j) = 1 := by
        have a := h1 j no.1
        have b := memSp.mp jSp
        unfold load at b
        rw [ite_eq_right no.1] at b
        omega
      obtain ⟨x,hx⟩ := card_eq_one.mp g1
      have jJ : j ∉ J₀ ∪ Q := by
        rw [mem_union,not_or]
        exact ⟨fun h => jH (only0 j h jSp),hjQ⟩
      rw [union_insert]
      exact ⟨mem_insert_of_mem pJ,leaf_step N pJ jJ hx no.1⟩
  obtain ⟨p1,N1⟩ := stageB _ subset_rfl
  have size1 : #(J₀ ∪ (Sp \ Heavy)) ≤ 1 + #S := by
    have a := card_union_le J₀ (Sp \ Heavy)
    have b : #(Sp \ Heavy) ≤ ∑ j ∈ Sp \ Heavy, load G r S j := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.mpr (memSp.mp (mem_sdiff.mp hj).1)
    have c : ∑ j ∈ Sp \ Heavy, load G r S j + ∑ j ∈ Heavy, load G r S j = ∑ j ∈ Sp, load G r S j :=
      sum_sdiff (filter_subset _ Sp)
    have d := sumLe Sp
    have e : #J₀ ≤ 1 + ∑ j ∈ Heavy, load G r S j := by exact size0
    clear size0
    clear_value Heavy
    omega
  obtain ⟨k,k1,k2⟩ := fresh (J₀ ∪ (Sp \ Heavy)) (by
    have e : J₀ ∪ (Sp \ Heavy) ∪ Sp = J₀ ∪ Sp := by
      rw [union_assoc,union_eq_right.mpr sdiff_subset]
    have := room J₀ Heavy (filter_subset _ _) H0 size0
    rw [e]; omega)
  obtain ⟨Φ,s,n⟩ := N1 k k1
  obtain ⟨z1,z2⟩ := zero (good k2)
  refine ⟨p,insert k (J₀ ∪ (Sp \ Heavy)),mem_insert_of_mem p1,ordinary_step s n p1 k1 z1 z2,?_,
    good hp,fun j hj => good fun hs => hj (mem_insert_of_mem ?_)⟩
  · rw [card_insert_of_notMem k1]; omega
  · by_cases h : j ∈ Heavy
    · exact mem_union_left _ (H0 h)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hs,h⟩)

end
end MooreWindows.Short
