import MooreWindows.StrandPlan
import MooreWindows.RootChoice

/-!
# A short detour through every deleted vertex

At a good root, paths through at most 2 + |S| branches contain all
branches with a deleted vertex and leave them bijectively.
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

theorem exists_detour (hS : #S ≤ 18)
    (h1 : ∀ j, G.centre r j ∉ S → #(gone G r S j) ≤ 2)
    (h2 : ∀ j, G.centre r j ∈ S → #(gone G r S j) ≤ 1) :
    ∃ p J, p ∈ J ∧ Exact G r S p J ∧ #J ≤ 2 + #S ∧ load G r S p = 0 ∧
      ∀ j, j ∉ J → load G r S j = 0 := by
  classical
  let Sp : Finset Branch := univ.filter fun j => load G r S j ≠ 0
  have memSp {j} : j ∈ Sp ↔ load G r S j ≠ 0 := by simp [Sp]
  have cSp : #Sp ≤ 18 := by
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
  have fresh (A : Finset Branch) (hA : #A ≤ 38) : ∃ k, k ∉ A ∧ k ∉ Sp := by
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < #((A ∪ Sp)ᶜ) by
      rw [card_compl,Fintype.card_fin]
      have := card_union_le A Sp
      omega)
    exact ⟨k,not_or.mp (fun h => mem_compl.mp hk (mem_union.mpr h))⟩
  have good {k} (h : k ∉ Sp) : load G r S k = 0 := by
    by_contra hn; exact h (memSp.mpr hn)
  obtain ⟨p,_,hp⟩ := fresh ∅ (by simp)
  let Heavy := Sp.filter fun j => G.centre r j ∈ S ∨ #(gone G r S j) = 2
  have sumLe (Q : Finset Branch) := load_sum (G := G) (r := r) (S := S) Q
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
      have only'' {k} (hk : k ∉ Sp) : ∀ i ∈ insert k (insert j J), i ∈ Sp → i ∈ insert j Q := by
        intro i hi hs
        rcases mem_insert.mp hi with rfl|hi
        · exact (hk hs).elim
        · exact only' i hi hs
      have cJ : #(insert j J) = #J + 1 := card_insert_of_notMem jJ
      by_cases hc : G.centre r j ∈ S
      · have hl : load G r S j = #(gone G r S j) + 1 := by unfold load; rw [ite_eq_left hc]
        have hg := h2 j hc
        by_cases g0 : #(gone G r S j) = 0
        · refine ⟨insert j J,mem_insert_of_mem pJ,centre_step E jJ (card_eq_zero.mp g0) hc,
            insert_subset_insert _ QJ,only',by omega⟩
        · obtain ⟨x,hx⟩ := card_eq_one.mp (show #(gone G r S j) = 1 by omega)
          have N := centre_leaf_step E jJ hx hc
          obtain ⟨k,k1,k2⟩ := fresh (insert j J) (by omega)
          obtain ⟨Φ,s,n⟩ := N k k1
          obtain ⟨z1,z2⟩ := zero (good k2)
          refine ⟨insert k (insert j J),by simp [pJ],ordinary_step s n (mem_insert_of_mem pJ) k1 z1 z2,
            (insert_subset_insert _ QJ).trans (subset_insert _ _),only'' k2,?_⟩
          rw [card_insert_of_notMem k1]
          omega
      · have g2 := hj.resolve_left hc
        have hl : load G r S j = 2 := by unfold load; rw [ite_eq_right hc,g2]
        obtain ⟨x,y,hxy,hx⟩ := card_eq_two.mp g2
        obtain ⟨k₁,k1,k2⟩ := fresh (insert j J) (by omega)
        obtain ⟨k₂,k3,k4⟩ := fresh (insert k₁ (insert j J)) (by rw [card_insert_of_notMem k1]; omega)
        rw [mem_insert,not_or] at k3
        obtain ⟨Φ,k,hk,s,n⟩ := two_leaf_step E pJ jJ hxy hx hc (Ne.symm k3.1) k1 k3.2
        have kn : k ∉ insert j J ∧ k ∉ Sp := by
          rcases hk with rfl|rfl
          · exact ⟨k1,k2⟩
          · exact ⟨k3.2,k4⟩
        obtain ⟨z1,z2⟩ := zero (good kn.2)
        refine ⟨insert k (insert j J),by simp [pJ],
          ordinary_step s n (mem_insert_of_mem pJ) kn.1 z1 z2,
          (insert_subset_insert _ QJ).trans (subset_insert _ _),only'' kn.2,?_⟩
        rw [card_insert_of_notMem kn.1]
        omega
  obtain ⟨J₀,p0,E0,H0,only0,size0⟩ := stageA Heavy subset_rfl
  have stageB (Q : Finset Branch) : Q ⊆ Sp \ Heavy → p ∈ J₀ ∪ Q ∧ Near G r S p (J₀ ∪ Q) := by
    induction Q using Finset.induction_on with
    | empty => intro _; rw [union_empty]; exact ⟨p0,E0.near⟩
    | insert j Q hjQ ih =>
      intro sub
      obtain ⟨pJ,N⟩ := ih ((subset_insert _ _).trans sub)
      obtain ⟨jSp,jH⟩ := mem_sdiff.mp (sub (mem_insert_self j Q))
      have no : ¬ (G.centre r j ∈ S ∨ #(gone G r S j) = 2) := fun h => jH (mem_filter.mpr ⟨jSp,h⟩)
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
  obtain ⟨k,k1,k2⟩ := fresh (J₀ ∪ (Sp \ Heavy)) (by omega)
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
