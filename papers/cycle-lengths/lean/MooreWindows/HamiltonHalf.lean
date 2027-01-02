import MooreWindows.Ring

/-!
# At least 57!/2 Hamilton cycles

For every cyclic order of the branches at a root and every edge of its
consecutive matchings, take a Hamilton cycle avoiding that edge. The cycle
determines the order up to starting point and direction, and it
misses only 56 of the 3,192 matching edges. Double counting gives 57!/2.
-/
namespace MooreWindows.Short
open Finset Laps
open MooreWindows.Short.Ring
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V} {r : V}

private theorem inFilter {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p] {x : α} :
    x ∈ univ.filter p ↔ p x := by simp

private theorem outside {α : Type*} [Fintype α] [DecidableEq α] {p : α → Prop} [DecidablePred p]
    {S : Finset α} (h : ∀ x ∈ S, ¬ p x) : S ⊆ (univ.filter p)ᶜ :=
  fun x hx => mem_compl.mpr (fun hh => h x hx (inFilter.mp hh))

/-- All edges of D between leaves belong to the consecutive matchings of e. -/
structure Fits (G : Moore V) (r : V) (e : Equiv.Perm Branch) (D : Cycle G) : Prop where
  full : D.S = univ
  edge : ∀ x y, D.uses (G.leaf r x) (G.leaf r y) → y = adv G r e x ∨ x = adv G r e y

theorem exists_fit (G : Moore V) (r : V) (e : Equiv.Perm Branch) (x : Label) :
    ∃ D : Cycle G, Fits G r e D ∧ ¬ D.uses (G.leaf r x) (G.leaf r (adv G r e x)) := by
  let A : V → Prop := fun v => v = r ∨ v ∈ G.N r
  let Q : V → V → Prop := fun u v => (A u ∨ A v) ∨
    ∃ y, y ≠ x ∧ P2 (G.leaf r y) (G.leaf r (adv G r e y)) u v
  have notA (y : Label) : ¬ A (G.leaf r y) := fun h =>
    h.elim (G.leaf_mem r y).1 (G.leaf_not_centre r y)
  let e' := turn e (e.symm x.1)
  have same (y) : adv G r e' y = adv G r e y := by rw [adv,adv,after_turn]
  obtain ⟨D,hD,hQ⟩ := hamilton (G := G) (r := r) e' (Q := Q) (u₀ := r)
    (by
      rintro u v (h|⟨y,hy,h⟩)
      · exact .inl h.symm
      · exact .inr ⟨y,hy,h.symm⟩)
    (fun _ => .inl (.inl (.inl rfl)))
    (fun y _ => .inl (.inl (.inr (G.centre_mem r _)))) x
    (by change _ = e (0 + e.symm x.1); rw [zero_add,e.apply_symm_apply])
    (.inl ⟨rfl,fun y hy => .inr ⟨y,hy,by rw [same]; exact .inl ⟨rfl,rfl⟩⟩⟩)
  refine ⟨D,⟨hD,?_⟩,?_⟩
  · intro y z h
    rcases hQ _ _ h with (h|h)|⟨w,_,⟨h1,h2⟩|⟨h1,h2⟩⟩
    · exact (notA _ h).elim
    · exact (notA _ h).elim
    · exact .inl (by rw [G.leaf_injective r h1]; exact G.leaf_injective r h2)
    · exact .inr (by rw [G.leaf_injective r h2]; exact G.leaf_injective r h1)
  · intro h
    rcases hQ _ _ h with (h|h)|⟨w,hw,⟨h1,_⟩|⟨h1,h2⟩⟩
    · exact notA _ h
    · exact notA _ h
    · exact hw (G.leaf_injective r h1).symm
    · have h1 := G.leaf_injective r h1
      have h2 := congrArg Prod.fst (G.leaf_injective r h2)
      rw [h1,adv_fst,adv_fst] at h2
      exact after_two e w.1 h2.symm

namespace Fits
variable {e d : Equiv.Perm Branch} {C D : Cycle G}

open Classical in
/-- The matching edges on the cycle, given by their first leaves. -/
@[irreducible] def used (G : Moore V) (r : V) (e : Equiv.Perm Branch) (D : Cycle G) : Finset Label :=
  univ.filter fun x => D.uses (G.leaf r x) (G.leaf r (adv G r e x))

open Classical in
theorem mem_used {x : Label} :
    x ∈ used G r e D ↔ D.uses (G.leaf r x) (G.leaf r (adv G r e x)) := by
  unfold used; exact inFilter

/-- Only 56 matching edges are missing. -/
theorem missing (h : Fits G r e D) :
    3136 ≤ #(used G r e D) := by
  have mem (v : V) : v ∈ D.S := h.full ▸ mem_univ v
  let A : Finset V := insert r (G.N r)
  have cA : #A = 58 := by rw [card_insert_of_notMem (G.loopless r),G.reg]
  let B : Finset V := univ.filter fun v => D.next v ∈ A
  have inj : Function.Injective D.next := fun a b e => D.inj (mem a) (mem b) e
  have cB : #B ≤ 58 := by
    rw [← cA]
    exact card_le_card_of_injOn D.next (fun v hv => (mem_filter.mp hv).2) inj.injOn
  obtain ⟨p,_,hp⟩ := mem_image.mp (D.image_next ▸ mem r)
  have both : 2 ≤ #(A ∩ B) := by
    have ne : r ≠ p := by
      intro e
      have := D.edge r (mem r)
      rw [e] at this hp
      rw [hp] at this
      exact G.loopless p this
    have sub : ({r,p} : Finset V) ⊆ A ∩ B := by
      intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact mem_inter.mpr ⟨mem_insert_self _ _,
          mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem (D.edge _ (mem _))⟩⟩
      · rw [mem_singleton.mp hv]
        exact mem_inter.mpr ⟨mem_insert_of_mem (G.symm (hp ▸ D.edge p (mem p))),
          mem_filter.mpr ⟨mem_univ _,by rw [hp]; exact mem_insert_self _ _⟩⟩
    have := card_le_card sub
    rwa [card_pair ne] at this
  have cU := card_union_add_card_inter A B
  have rest : 3136 ≤ #((univ : Finset V) \ (A ∪ B)) := by
    have := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
    rw [card_univ,G.order] at this
    omega
  have isLeaf {v : V} (hv : v ∉ A) : ∃ x, G.leaf r x = v :=
    (G.leaf_image r).mpr (not_or.mp (fun h => hv (mem_insert.mpr h)))
  have get (v : V) (hv : v ∈ univ \ (A ∪ B)) : ∃ x ∈ used G r e D,
      (G.leaf r x = v ∧ G.leaf r (adv G r e x) = D.next v) ∨
      (G.leaf r x = D.next v ∧ G.leaf r (adv G r e x) = v) := by
    obtain ⟨_,hn⟩ := mem_sdiff.mp hv
    rw [mem_union,not_or] at hn
    obtain ⟨x,hx⟩ := isLeaf hn.1
    obtain ⟨y,hy⟩ := isLeaf (fun h => hn.2 (mem_filter.mpr ⟨mem_univ _,h⟩))
    have u : D.uses (G.leaf r x) (G.leaf r y) := by rw [hx,hy]; exact .inl ⟨mem v,rfl⟩
    rcases h.edge x y u with hh|hh
    · exact ⟨x,mem_used.mpr (hh ▸ u),.inl ⟨hx,hh ▸ hy⟩⟩
    · exact ⟨y,mem_used.mpr (hh ▸ Cycle.flip u),.inr ⟨hy,hh ▸ hx⟩⟩
  choose! g hg hs using get
  have many : #((univ : Finset V) \ (A ∪ B)) ≤ #(used G r e D) := by
    refine card_le_card_of_injOn g hg ?_
    intro v hv w hw hvw
    rcases hs v hv with ⟨a1,a2⟩|⟨a1,a2⟩ <;> rcases hs w hw with ⟨b1,b2⟩|⟨b1,b2⟩ <;>
      rw [hvw] at a1 a2
    · exact a1.symm.trans b1
    · exact (D.distinct (mem w) (by rw [← b1,a1,← a2,b2])).elim
    · exact (D.distinct (mem v) (by rw [← a1,b1,← b2,a2])).elim
    · exact a2.symm.trans b2
  exact rest.trans many

/-- At some leaf of each branch both cycle edges go to the neighbouring branches. -/
theorem steps (h : Fits G r e C) (k : Fits G r d D) (eq : C.uses = D.uses) (j : Branch) :
    after d j = after e j ∨ after e (after d j) = j := by
  have mem (v : V) : v ∈ D.S := k.full ▸ mem_univ v
  have inj : Function.Injective D.next := fun a b e => D.inj (mem a) (mem b) e
  let c := G.centre r j
  obtain ⟨p,_,hp⟩ := mem_image.mp (D.image_next ▸ mem c)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #((univ : Finset (Fin 56)) \
      (univ.filter fun a => G.leaf r (j,a) = p ∨ G.leaf r (j,a) = D.next c)) by
    have small : #(univ.filter fun a : Fin 56 => G.leaf r (j,a) = p ∨ G.leaf r (j,a) = D.next c) ≤ 2 := by
      refine (card_le_card_of_injOn (t := {p,D.next c}) (fun a => G.leaf r (j,a)) ?_ ?_).trans card_le_two
      · intro a ha
        simpa using (mem_filter.mp ha).2
      · intro a _ b _ h
        exact congrArg Prod.snd (G.leaf_injective r h)
    have := card_sdiff_add_card_eq_card (subset_univ
      (univ.filter fun a : Fin 56 => G.leaf r (j,a) = p ∨ G.leaf r (j,a) = D.next c))
    rw [card_univ,Fintype.card_fin] at this
    omega)
  have hn : ¬ (G.leaf r (j,a) = p ∨ G.leaf r (j,a) = D.next c) :=
    fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  let x : Label := (j,a)
  -- a cycle neighbour of this leaf is a leaf
  have isLeaf {v : V} (hv : D.uses (G.leaf r x) v) : ∃ y, G.leaf r y = v := by
    have adj := D.uses_adj hv
    refine (G.leaf_image r).mpr ⟨?_,?_⟩
    · rintro rfl
      exact G.leaf_not_centre _ x (G.symm adj)
    · intro hc
      obtain ⟨i,rfl⟩ := G.centre_image r hc
      have hi : x.1 = i := G.leaf_position r (G.symm adj)
      subst hi
      rcases hv with ⟨_,hv⟩|⟨_,hv⟩
      · exact hn (.inl (inj (hv.trans hp.symm)))
      · exact hn (.inr hv.symm)
  obtain ⟨q,_,hq⟩ := mem_image.mp (D.image_next ▸ mem (G.leaf r x))
  have u1 : D.uses (G.leaf r x) (D.next (G.leaf r x)) := .inl ⟨mem _,rfl⟩
  have u2 : D.uses (G.leaf r x) q := .inr ⟨mem _,hq⟩
  obtain ⟨y,hy⟩ := isLeaf u1
  obtain ⟨z,hz⟩ := isLeaf u2
  have ne : y ≠ z := by
    intro h
    apply D.distinct (mem q)
    rw [hq,← hy,← hz,h]
  rw [← hy] at u1
  rw [← hz] at u2
  have v1 : C.uses (G.leaf r x) (G.leaf r y) := eq ▸ u1
  have v2 : C.uses (G.leaf r x) (G.leaf r z) := eq ▸ u2
  -- one of the two neighbours is the next leaf for d
  have pick : ∃ w, D.uses (G.leaf r x) (G.leaf r w) ∧ w = adv G r d x := by
    rcases k.edge x y u1 with h1|h1
    · exact ⟨y,u1,h1⟩
    rcases k.edge x z u2 with h2|h2
    · exact ⟨z,u2,h2⟩
    · exact (ne (adv_inj G r d (h1.symm.trans h2))).elim
  obtain ⟨w,hw,ew⟩ := pick
  have bw : w.1 = after d j := by rw [ew,adv_fst]
  rcases h.edge x w (eq ▸ hw) with h1|h1
  · left; rw [← bw,h1,adv_fst]
  · right; rw [← bw,← adv_fst G r,← h1]

end Fits

/-- Two cyclic successor maps that agree locally up to direction are
equal or inverse. -/
theorem direction {e d : Equiv.Perm Branch}
    (h : ∀ j, after d j = after e j ∨ after e (after d j) = j) :
    after d = after e ∨ ∀ j, after e (after d j) = j := by
  by_cases hh : ∃ j, after d j = after e j
  · left
    obtain ⟨j,hj⟩ := hh
    have all := cyclic (P := fun p => after d (d p) = after e (d p))
      ⟨d.symm j,by rwa [d.apply_symm_apply]⟩
      (by
        intro p hp
        rw [← after_e]
        apply (h _).resolve_right
        intro back
        rw [hp] at back
        have h1 := after_inj e back
        rw [← hp] at h1
        exact after_two d _ h1.symm)
    funext i
    have := all (d.symm i)
    rwa [d.apply_symm_apply] at this
  · right
    exact fun j => (h j).resolve_left (fun h => hh ⟨j,h⟩)

theorem after_determines {e d : Equiv.Perm Branch} (h : after e = after d) (h0 : e 0 = d 0) : e = d := by
  apply Equiv.ext
  exact cyclic (P := fun p => e p = d p) ⟨0,h0⟩ (fun p hp => by
    rw [← after_e,← after_e,h]; exact congrArg _ hp)

/-- Count pairs by the value of f: few first entries, then few second ones. -/
private theorem double {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (f : α × β → γ) (m n : ℕ)
    (hm : ∀ p, #(univ.filter fun a => ∃ b, f (a,b) = f p) ≤ m)
    (hn : ∀ p, #(univ.filter fun b => f (p.1,b) = f p) ≤ n) :
    ∃ H : Finset γ, (∀ c ∈ H, ∃ p, f p = c) ∧
      Fintype.card α * Fintype.card β ≤ n * m * #H := by
  refine ⟨univ.image f,fun c hc => by simpa using hc,?_⟩
  rw [← Fintype.card_prod,← card_univ]
  apply card_le_mul_card_image
  intro c hc
  obtain ⟨p,_,rfl⟩ := mem_image.mp hc
  let K := univ.filter fun q => f q = f p
  have firsts : #(K.image Prod.fst) ≤ m := by
    refine (card_le_card ?_).trans (hm p)
    intro a ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,q.2,(mem_filter.mp hq).2⟩
  have each : #K ≤ n * #(K.image Prod.fst) := by
    apply card_le_mul_card_image
    intro a ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    have eq : f q = f p := (mem_filter.mp hq).2
    refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_) (hn q)
    · intro z hz
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [← h]
      exact (mem_filter.mp hz).2.trans eq.symm
    · intro z hz w hw h
      exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) h
  exact each.trans (Nat.mul_le_mul_left _ firsts)

/-- At least half of 57! distinct Hamilton cycles, as undirected edge relations. -/
theorem half_factorial (G : Moore V) (r : V) :
    ∃ H : Finset (V → V → Prop), (∀ E ∈ H, ∃ C : Cycle G, C.S = univ ∧ E = C.uses) ∧
      Nat.factorial 57 ≤ 2 * #H := by
  classical
  choose C fit avoids using exists_fit G r
  let f : Equiv.Perm Branch × Label → (V → V → Prop) := fun p => (C p.1 p.2).uses
  obtain ⟨H,hH,bound⟩ := double f 114 56
    (by
      intro p
      have sub : (univ.filter fun e => ∃ x, f (e,x) = f p) ⊆
          (univ.filter fun e => after e = after p.1) ∪
          univ.filter fun e => ∀ j, after p.1 (after e j) = j := by
        intro e he
        obtain ⟨x,hx⟩ := (mem_filter.mp he).2
        rcases direction ((fit p.1 p.2).steps (fit e x) hx.symm) with h|h
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      have part (S : Finset (Equiv.Perm Branch))
          (h : ∀ a ∈ S, ∀ b ∈ S, after a = after b) : #S ≤ 57 := by
        have := card_le_card_of_injOn (s := S) (t := univ) (fun e => e 0) (fun _ _ => mem_univ _)
          (fun a ha b hb h0 => after_determines (h a ha b hb) h0)
        rwa [card_univ,Fintype.card_fin] at this
      have h1 := part (univ.filter fun e => after e = after p.1) (fun a ha b hb =>
        (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
      have h2 := part (univ.filter fun e => ∀ j, after p.1 (after e j) = j) (fun a ha b hb =>
        funext fun j => after_inj p.1 (((mem_filter.mp ha).2 j).trans ((mem_filter.mp hb).2 j).symm))
      have := (card_le_card sub).trans (card_union_le _ _)
      omega)
    (by
      intro p
      have sub : Fits.used G r p.1 (C p.1 p.2) ⊆ (univ.filter fun x => f (p.1,x) = f p)ᶜ := by
        refine outside fun x hx h => ?_
        have same : (C p.1 x).uses = (C p.1 p.2).uses := h
        exact avoids p.1 x (same ▸ Fits.mem_used.mp hx)
      have h1 := (fit p.1 p.2).missing.trans (card_le_card sub)
      have h2 := card_add_card_compl (univ.filter fun x => f (p.1,x) = f p)
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h2
      omega)
  refine ⟨H,?_,?_⟩
  · intro E hE
    obtain ⟨p,rfl⟩ := hH E hE
    exact ⟨C p.1 p.2,(fit p.1 p.2).full,rfl⟩
  · rw [Fintype.card_perm,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at bound
    generalize Nat.factorial 57 = N at *
    omega

end
end MooreWindows.Short
