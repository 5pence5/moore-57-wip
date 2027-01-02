import MooreWindows.ShortCycle

/-!
# Paper 9, Proposition 2.1

The proof actually extends *each* cycle of length at most 1429.
The graph axioms, the average-degree estimate and the cycle convention
are in ShortDegrees and ShortCycle.
-/

namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

namespace Cycle

theorem replace (C : Cycle G) {x y z : V} (hx : x ∈ C.S) (hy : y ∉ C.S) (hz : z ∉ C.S)
    (hneq : y ≠ z) (exy : y ∈ G.N x) (eyz : z ∈ G.N y)
    (evz : z ∈ G.N (C.next (C.next x))) : HasCycle G (#C.S + 1) := by
  let w := C.next x
  let v := C.next w
  have hw : w ∈ C.S := C.closed _ hx
  have hv : v ∈ C.S := C.closed _ hw
  have hvw : v ≠ w := (G.edge_ne (C.edge w hw)).symm
  let T := insert y (insert z (C.S.erase w))
  let lift := fun t => if t = w then y else t
  let f := fun t => if t = y then z else if t = z then v else lift (C.next t)
  have hT : #T = #C.S + 1 := by
    have h1 : z ∉ C.S.erase w := fun h => hz (mem_erase.mp h).2
    have h2 : y ∉ insert z (C.S.erase w) := by
      intro h
      rcases mem_insert.mp h with he|hm
      · exact hneq he
      · exact hy (mem_erase.mp hm).2
    have := card_erase_add_one hw
    unfold T
    rw [card_insert_of_notMem h2, card_insert_of_notMem h1]
    omega
  have memLift : ∀ t ∈ C.S, lift t ∈ T := by
    intro t ht
    by_cases he : t = w
    · simp [lift,he,T]
    · simp [lift,he,T,ht]
  have old : ∀ t ∈ C.S, f t = lift (C.next t) := by
    intro t ht
    have hty : t ≠ y := fun h => hy (h ▸ ht)
    have htz : t ≠ z := fun h => hz (h ▸ ht)
    simp [f,hty,htz]
  have fy : f y = z := by simp [f]
  have fz : f z = v := by simp [f,hneq.symm]
  have my : y ∈ T := by simp [T]
  have mz : z ∈ T := by simp [T]
  have mv : v ∈ T := by simpa [lift,hvw] using memLift v hv
  have closed : ∀ t ∈ T, f t ∈ T := by
    intro t ht
    rcases mem_insert.mp ht with rfl|h'
    · rwa [fy]
    rcases mem_insert.mp h' with rfl|h''
    · rwa [fz]
    rw [old t (mem_erase.mp h'').2]
    exact memLift _ (C.closed _ (mem_erase.mp h'').2)
  have edge : ∀ t ∈ T, f t ∈ G.N t := by
    intro t ht
    rcases mem_insert.mp ht with rfl|h'
    · rwa [fy]
    rcases mem_insert.mp h' with rfl|h''
    · rw [fz]; exact G.symm evz
    have hm := (mem_erase.mp h'').2
    rw [old t hm]
    by_cases he : C.next t = w
    · have ht' : t = x := C.inj hm hx he
      rw [show lift (C.next t) = y by simp [lift,he], ht']
      exact exy
    · simpa [lift,he] using C.edge t hm
  refine ⟨⟨T, f, by have := C.length; omega, closed, edge, ?_⟩, hT⟩
  intro P hP step
  have start : ∃ t ∈ C.S, P (lift t) := by
    obtain ⟨t,ht,pt⟩ := hP
    rcases mem_insert.mp ht with rfl|h'
    · exact ⟨w,hw,by simpa [lift] using pt⟩
    rcases mem_insert.mp h' with rfl|h''
    · exact ⟨v,hv,by simpa [lift,hvw,fz] using step _ mz pt⟩
    · exact ⟨t,(mem_erase.mp h'').2,by simpa [lift,(mem_erase.mp h'').1] using pt⟩
  have stable : ∀ t ∈ C.S, P (lift t) → P (lift (C.next t)) := by
    intro t ht pt
    by_cases he : t = w
    · subst t
      have py : P y := by simpa [lift] using pt
      have pz : P z := by simpa [fy] using step y my py
      change P (lift v)
      simpa [lift,hvw,fz] using step z mz pz
    · have pp := step _ (memLift t ht) pt
      rwa [show lift t = t by simp [lift,he], old t ht] at pp
  have all := C.orbit (fun t => P (lift t)) start stable
  have py : P y := by simpa [lift] using all w hw
  intro t ht
  rcases mem_insert.mp ht with rfl|h'
  · exact py
  rcases mem_insert.mp h' with rfl|h''
  · simpa [fy] using step _ my py
  · simpa [lift,(mem_erase.mp h'').1] using all t (mem_erase.mp h'').2

theorem extend (C : Cycle G) (h : #C.S ≤ 1429) : HasCycle G (#C.S + 1) := by
  obtain ⟨x,hx,low⟩ := C.low h
  have hw := C.closed _ hx
  have hv := C.closed _ hw
  obtain ⟨y,hy,z,hz,hne,exy,eyz,evz⟩ :=
    G.detour C.S hw hv (C.distinct hx) (C.edge _ hx) (G.symm (C.edge _ hw)) low
  exact C.replace hx hy hz hne exy eyz evz

end Cycle


namespace Moore
variable (G : Moore V)

/-- A two-edge path and a three-edge detour give the initial pentagon. -/
theorem pentagon : HasCycle G 5 := by
  obtain ⟨w,_⟩ := card_pos.mp (show 0 < #(univ : Finset V) by rw [card_univ, G.order]; decide)
  obtain ⟨x,hx,v,hv,hne⟩ := one_lt_card.mp (show 1 < #(G.N w) by rw [G.reg]; decide)
  let R : Finset V := {x,w,v}
  have xw := (G.edge_ne hx).symm
  have wv := G.edge_ne hv
  have rc : #R = 3 := by simp [R, xw, hne, wv]
  have low : G.d R x + G.d R v < 58 := by
    have h1 := card_le_card (inter_subset_right : G.N x ∩ R ⊆ R)
    have h2 := card_le_card (inter_subset_right : G.N v ∩ R ⊆ R)
    unfold d
    omega
  obtain ⟨y,hy,z,hz,hyz,exy,eyz,evz⟩ :=
    G.detour R (w := w) (by simp [R]) (by simp [R]) hne (G.symm hx) (G.symm hv) low
  let T := insert y (insert z R)
  let f := fun t => if t = y then z else if t = z then v else
    if t = v then w else if t = w then x else y
  have ht : #T = 5 := by simp [T, hyz, hy, hz, rc]
  have fy : f y = z := by simp [f]
  have fz : f z = v := by simp [f,hyz.symm]
  have fv : f v = w := by
    have hvy : v ≠ y := fun he => hy (by simp [R,← he])
    have hvz : v ≠ z := fun he => hz (by simp [R,← he])
    simp [f,hvy,hvz]
  have fw : f w = x := by
    have hwy : w ≠ y := fun he => hy (by simp [R,← he])
    have hwz : w ≠ z := fun he => hz (by simp [R,← he])
    simp [f,hwy,hwz,wv]
  have fx : f x = y := by
    have hxy : x ≠ y := fun he => hy (by simp [R,← he])
    have hxz : x ≠ z := fun he => hz (by simp [R,← he])
    simp [f,hxy,hxz,hne,xw]
  have mem (t : V) : t ∈ T ↔ t = y ∨ t = z ∨ t = x ∨ t = w ∨ t = v := by simp [T,R]
  have closed : ∀ t ∈ T, f t ∈ T := by
    intro t hm
    rcases (mem t).mp hm with rfl|rfl|rfl|rfl|rfl <;> simp [mem,fy,fz,fx,fw,fv]
  have edge : ∀ t ∈ T, f t ∈ G.N t := by
    intro t hm
    rcases (mem t).mp hm with rfl|rfl|rfl|rfl|rfl
    · rwa [fy]
    · rw [fz]; exact G.symm evz
    · rwa [fx]
    · rwa [fw]
    · rw [fv]; exact G.symm hv
  refine ⟨⟨T,f,by omega,closed,edge,?_⟩,ht⟩
  intro P hp step
  have sy (h : P y) : P z := by rw [← fy]; exact step y (by simp [mem]) h
  have sz (h : P z) : P v := by rw [← fz]; exact step z (by simp [mem]) h
  have sv (h : P v) : P w := by rw [← fv]; exact step v (by simp [mem]) h
  have sw (h : P w) : P x := by rw [← fw]; exact step w (by simp [mem]) h
  have sx (h : P x) : P y := by rw [← fx]; exact step x (by simp [mem]) h
  have py : P y := by
    obtain ⟨t,hm,hp⟩ := hp
    rcases (mem t).mp hm with rfl|rfl|rfl|rfl|rfl
    · exact hp
    · exact sx (sw (sv (sz hp)))
    · exact sx hp
    · exact sx (sw hp)
    · exact sx (sw (sv hp))
  intro t hm
  rcases (mem t).mp hm with rfl|rfl|rfl|rfl|rfl
  · exact py
  · exact sy py
  · exact sw (sv (sz (sy py)))
  · exact sv (sz (sy py))
  · exact sz (sy py)

/-- Paper 9, Proposition 2.1. Only regularity, order, simplicity and
the two forbidden short cycle lengths enter as graph hypotheses. -/
theorem shortCycles (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 1430) : HasCycle G n := by
  induction n, lo using Nat.le_induction with
  | base => exact G.pentagon
  | succ n _ ih =>
    obtain ⟨C,hc⟩ := ih (by omega)
    rw [← hc]
    exact C.extend (by omega)

end Moore
end MooreWindows.Short

