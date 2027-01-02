import MooreWindows.TopSlots
import MooreWindows.SurgeryTrim

/-!
# All but the last two lengths when there is just one lap cycle

Remove d consecutive leaves. Close the remaining path using its two
centres and the root. Twenty-seven disjoint pairs avoid those two
centres, and every required matching still has at least 55 edges.
-/
namespace MooreWindows.Short.Route
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}
    (R : Route G r univ)

private theorem unused {S : Finset Branch} {T W : Finset V}
    (hs : T ⊆ W) (h : W = chosen G r S) :
    r ∉ T ∧ ∀ i : Branch, G.centre r i ∉ T := by
  subst W
  have within (v : V) (hv : v ∈ T) : v ∈ chosen G r S := hs hv
  constructor
  · intro hr
    obtain ⟨u,_,hu⟩ := chosen_mem.mp (within _ hr)
    exact (G.leaf_mem r u).1 hu
  · exact fun i h => free i (within _ h)

theorem topSingle {C : Cycle G} (sys : System G (chosen G r univ) R.f [C])
    (n : ℕ) (lo : 3196 ≤ n) (hi : n ≤ 3248) : HasCycle G n := by
  let d := 3249-n
  have hlo : 1 ≤ d := by omega
  have hhi : d ≤ 54 := by omega
  have hc : C ∈ [C] := by simp
  have hfull : C.S = chosen G r univ := by simpa [cover] using sys.support
  have hsz : #C.S = 3192 := by rw [hfull,chosen_size,card_univ,Fintype.card_fin]
  obtain ⟨A,x,a,b,hsub,hsize,hf,hstop,hstart,loss⟩ := R.trim sys hc d hlo hhi
  let y := R.σ^[d+1] x
  obtain ⟨hxy,z,_,_,_,P,hP,hind,hout⟩ := R.pairIndices x d hlo hhi
  obtain ⟨hroot,hfree⟩ := unused hsub hfull
  obtain ⟨F,hF,hcard,keep⟩ := A.triple hroot (hfree x) (hfree y)
    ((G.centre_injective r).ne hxy)
    (by rw [hstop]; exact G.symm (G.leaf_mem r (x,a)).2)
    (G.centre_mem r x) (G.centre_mem r y)
    (by rw [hstart]; exact G.symm (G.leaf_mem r (y,b)).2)
  have off : ∀ i ∈ P, R.offers [F] i := by
    intro i hi
    have hix : i ≠ x := fun e => (hout i hi).1 (mem_insert.mpr (.inl e))
    have plenty : 55 ≤ #(level G r i A.S) := by
      have all : level G r i C.S = univ := by
        ext k
        rw [at_level,hfull,chosen_leaf]
        simp
      have h := loss i
      rw [all,card_univ,Fintype.card_fin] at h
      omega
    have uses : ∀ w ∈ level G r i A.S,
        F.uses (G.leaf r (i,w)) (G.leaf r (R.advance (i,w))) :=
      fun w hw => R.arcEdge sys hc hsub hf keep
        (fun e => hix (congrArg Prod.fst (G.leaf_injective r (e.trans hstop)))) hw
    constructor
    · have sub' : level G r i A.S ⊆ R.present [F] i :=
        fun w hw => R.mem_present.mpr ⟨F,by simp,uses w hw⟩
      exact le_trans (by omega) (card_le_card sub')
    · intro D hD
      rw [List.mem_singleton.mp hD]
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #(level G r i A.S) by omega)
      exact ⟨w,uses w hw⟩
  have reserve (i : Branch) (h : i ∉ ({x,y,z} : Finset Branch)) :
      G.centre r i ∉ cover [F] := by
    have hx : i ≠ x := fun e => h (by simp [e])
    have hy : i ≠ y := fun e => h (by simp [e])
    have hr := (G.edge_ne (G.centre_mem r i)).symm
    simp [cover,hF,(G.centre_injective r).ne hx,(G.centre_injective r).ne hy,hr,hfree]
  have hpair := R.finishPairs P hP hind (L := [F]) (by simp [Separate])
    (by simp) (by simp) off (fun i hi => ⟨reserve i (hout i hi).1,reserve _ (hout i hi).2⟩)
  have hn : #(cover [F]) + 54 = n := by
    simp only [cover,union_empty]
    omega
  rwa [hn] at hpair

end MooreWindows.Short.Route
