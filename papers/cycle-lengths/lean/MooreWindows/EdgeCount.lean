import MooreWindows.EdgeDeletion
import MooreWindows.HamiltonHalf
import MooreWindows.OrderCount

/-!
# How many Hamilton cycles survive the deletion of e edges

* e at most 28: at least 57!/2 * (56-e)(55-e)/(56*55). Some root has no deleted edge
  at it or at its neighbours, and a cyclic order avoiding the deleted edges
  gives 57 Hamilton cycles on average, as with no deleted edge.
* e from 1 to 55: at least 54! * (57-e)(56-e)/2. Some root has at most one such
  edge, and every order avoiding the other e-1 gives a Hamilton cycle.
-/
namespace MooreWindows.Short
open Finset Laps
open MooreWindows.Short.Ring
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V)

variable {G} in
/-- A Hamilton cycle fits at most 114 orders: the starting point and the direction are free. -/
theorem fits_few {r : V} (K : Finset (Equiv.Perm Branch)) (U : V → V → Prop)
    (h : ∀ e ∈ K, ∃ D : Cycle G, Fits G r e D ∧ D.uses = U) : #K ≤ 114 := by
  classical
  rcases K.eq_empty_or_nonempty with rfl|⟨d,hd⟩
  · simp
  obtain ⟨D,fD,uD⟩ := h d hd
  have sub : K ⊆ (univ.filter fun e => after e = after d) ∪
      univ.filter fun e => ∀ j, after d (after e j) = j := by
    intro e he
    obtain ⟨C,fC,uC⟩ := h e he
    rcases direction (fD.steps fC (uD.trans uC.symm)) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have part (S : Finset (Equiv.Perm Branch))
      (h : ∀ a ∈ S, ∀ b ∈ S, after a = after b) : #S ≤ 57 := by
    have := card_le_card_of_injOn (s := S) (t := univ) (fun e => e 0) (fun _ _ => mem_univ _)
      (fun a ha b hb h0 => after_determines (h a ha b hb) h0)
    rwa [card_univ,Fintype.card_fin] at this
  have h1 := part (univ.filter fun e => after e = after d) (fun a ha b hb =>
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have h2 := part (univ.filter fun e => ∀ j, after d (after e j) = j) (fun a ha b hb =>
    funext fun j => after_inj d (((mem_filter.mp ha).2 j).trans ((mem_filter.mp hb).2 j).symm))
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- The pairs of branches joined by given edges between leaves. -/
def branchPairs (r : V) (F : Finset (V × V)) : Finset (Branch × Branch) :=
  F.image fun p => (br G r p.1,br G r p.2)

theorem avoids_pairs (r : V) (F : Finset (V × V)) {e : Equiv.Perm Branch}
    (he : e ∈ avoiding (branchPairs G r F)) (x : Label) :
    (G.leaf r x,G.leaf r (adv G r e x)) ∉ F ∧ (G.leaf r (adv G r e x),G.leaf r x) ∉ F := by
  have he := mem_avoiding.mp he x.1
  refine ⟨fun h => he.1 ?_,fun h => he.2 ?_⟩
  · exact mem_image.mpr ⟨_,h,by simp only [br_leaf,adv_fst]⟩
  · exact mem_image.mpr ⟨_,h,by simp only [br_leaf,adv_fst]⟩

/-- With at least one deleted edge and at most 55, a suitable root turns every order avoiding
the other deleted edges into a Hamilton cycle. -/
theorem every_order (E : Finset (V × V)) (hE : #E ≤ 55) (ne : E.Nonempty) :
    ∃ r, ∃ p ∈ E, ∀ e ∈ avoiding (branchPairs G r (E.erase p)),
      ∃ C : Cycle G, Fits G r e C ∧ ∀ q ∈ E, ¬ C.uses q.1 q.2 := by
  classical
  obtain ⟨r,hr⟩ := goodRoot G E hE
  have each {p} (hp : p ∈ E) : rootWeight G p r ≤ 1 :=
    (single_le_sum (f := fun p => rootWeight G p r) (fun _ _ => Nat.zero_le _) hp).trans hr
  have pair {p q} (hp : p ∈ E) (hq : q ∈ E) (wp : 1 ≤ rootWeight G p r) (wq : 1 ≤ rootWeight G q r) :
      p = q := by
    by_contra hne
    have := sum_le_sum_of_subset (f := fun p => rootWeight G p r)
      (show {p,q} ⊆ E by intro z hz; rcases mem_insert.mp hz with rfl|hz
                         · exact hp
                         · exact (mem_singleton.mp hz) ▸ hq)
    rw [sum_pair hne] at this
    omega
  let A : V → Prop := fun v => v = r ∨ v ∈ G.N r
  have notA (y : Label) : ¬ A (G.leaf r y) := fun h =>
    h.elim (G.leaf_mem r y).1 (G.leaf_not_centre r y)
  let Q : V → V → Prop := fun u v => (u,v) ∉ E ∧ (v,u) ∉ E
  let M : Equiv.Perm Branch → V → V → Prop := fun e u v =>
    (A u ∨ A v) ∨ ∃ y, P2 (G.leaf r y) (G.leaf r (adv G r e y)) u v
  have symm (e) : ∀ u v, Q u v ∧ M e u v → Q v u ∧ M e v u := by
    rintro u v ⟨h,h'⟩
    refine ⟨⟨h.2,h.1⟩,?_⟩
    rcases h' with h'|⟨y,h'⟩
    · exact .inl h'.symm
    · exact .inr ⟨y,h'.symm⟩
  have root (e) (i) : Q r (G.centre r i) ∧ M e r (G.centre r i) := by
    have hm := G.centre_mem r i
    refine ⟨?_,.inl (.inl (.inl rfl))⟩
    constructor <;> intro h
    · have := each h
      simp only [rootWeight,hm,ite_true] at this
      split at this <;> omega
    · have := each h
      simp only [rootWeight,hm,ite_true] at this
      split at this <;> omega
  have touch (e) (x : Label) : M e (G.centre r x.1) (G.leaf r x) :=
    .inl (.inl (.inr (G.centre_mem r _)))
  have along (e) (x : Label) : M e (G.leaf r x) (G.leaf r (adv G r e x)) :=
    .inr ⟨x,.inl ⟨rfl,rfl⟩⟩
  have done (e) (h : ∃ C : Cycle G, C.S = univ ∧ ∀ u v, C.uses u v → Q u v ∧ M e u v) :
      ∃ C : Cycle G, Fits G r e C ∧ ∀ q ∈ E, ¬ C.uses q.1 q.2 := by
    obtain ⟨C,hC,h⟩ := h
    refine ⟨C,⟨hC,fun x y u => ?_⟩,fun p hp hu => (h _ _ hu).1.1 hp⟩
    rcases (h _ _ u).2 with (h|h)|⟨w,⟨h1,h2⟩|⟨h1,h2⟩⟩
    · exact (notA _ h).elim
    · exact (notA _ h).elim
    · exact .inl (by rw [G.leaf_injective r h1]; exact G.leaf_injective r h2)
    · exact .inr (by rw [G.leaf_injective r h2]; exact G.leaf_injective r h1)
  have w1 {i : Branch} {v : V} : 1 ≤ rootWeight G (G.centre r i,v) r := by
    simp only [rootWeight,G.centre_mem r i,ite_true]; omega
  have w2 {i : Branch} {v : V} : 1 ≤ rootWeight G (v,G.centre r i) r := by
    simp only [rootWeight,G.centre_mem r i,ite_true]; omega
  refine ⟨r,?_⟩
  by_cases hx : ∃ x : Label, ¬ Q (G.centre r x.1) (G.leaf r x)
  · -- one edge from a centre to a leaf
    obtain ⟨x,hx⟩ := hx
    obtain ⟨p,hp,wp,hpx⟩ : ∃ p ∈ E, 1 ≤ rootWeight G p r ∧
        (p = (G.centre r x.1,G.leaf r x) ∨ p = (G.leaf r x,G.centre r x.1)) := by
      rcases not_and_or.mp hx with h|h
      · exact ⟨_,not_not.mp h,w1,.inl rfl⟩
      · exact ⟨_,not_not.mp h,w2,.inr rfl⟩
    refine ⟨p,hp,fun e h => done e ?_⟩
    have he := avoids_pairs G r _ h
    have leafOnly (a b : Label) (h : (G.leaf r a,G.leaf r b) = p) : False := by
      rcases hpx with h'|h'
      · have := (Prod.ext_iff.mp (h.trans h')).1
        exact G.leaf_not_centre r a (by change G.leaf r a = _ at this; rw [this]; exact G.centre_mem r _)
      · have := (Prod.ext_iff.mp (h.trans h')).2
        exact G.leaf_not_centre r b (by change G.leaf r b = _ at this; rw [this]; exact G.centre_mem r _)
    let e' := turn e (e.symm x.1 - 56)
    have last : e' 56 = x.1 := by
      change e (56 + (e.symm x.1 - 56)) = _
      rw [add_sub_cancel,e.apply_symm_apply]
    refine hamilton (G := G) (r := r) e' (Q := fun u v => Q u v ∧ M e u v) (u₀ := G.leaf r x)
      (symm e) (root e) ?_ (e' 0,0) rfl (.inr ?_)
    · intro y hy
      refine ⟨?_,touch e y⟩
      by_contra hn
      obtain ⟨q,hq,wq,hqy⟩ : ∃ q ∈ E, 1 ≤ rootWeight G q r ∧
          (q = (G.centre r y.1,G.leaf r y) ∨ q = (G.leaf r y,G.centre r y.1)) := by
        rcases not_and_or.mp hn with h|h
        · exact ⟨_,not_not.mp h,w1,.inl rfl⟩
        · exact ⟨_,not_not.mp h,w2,.inr rfl⟩
      have epq := pair hp hq wp wq
      have same : G.leaf r y = G.leaf r x := by
        rw [epq] at hpx
        rcases hpx with h|h <;> rcases hqy with h'|h' <;> have t := Prod.ext_iff.mp (h'.symm.trans h)
        · exact t.2
        · exact (G.leaf_not_centre r y (by
            have := t.1; change G.leaf r y = _ at this; rw [this]; exact G.centre_mem r _)).elim
        · exact (G.leaf_not_centre r x (by
            have := t.1; change _ = G.leaf r x at this; rw [← this]; exact G.centre_mem r _)).elim
        · exact t.1
      have hyx := G.leaf_injective r same
      exact hy (by rw [hyx,last]) same
    · intro y
      rw [adv_turn]
      refine ⟨⟨fun h => (he y).1 (mem_erase.mpr ⟨fun hh => leafOnly _ _ hh,h⟩),
        fun h => (he y).2 (mem_erase.mpr ⟨fun hh => leafOnly _ _ hh,h⟩)⟩,along e y⟩
  · -- no deleted edge from a centre to a leaf
    push Not at hx
    obtain ⟨p,hp⟩ := ne
    refine ⟨p,hp,fun e h => done e ?_⟩
    have he := avoids_pairs G r _ h
    have use (e' : Equiv.Perm Branch) (x : Label) (_ : x.1 = e' 56 → G.leaf r x ≠ r) :
        Q (G.centre r x.1) (G.leaf r x) ∧ M e (G.centre r x.1) (G.leaf r x) := ⟨hx x,touch e x⟩
    by_cases hb : ∃ x, (G.leaf r x,G.leaf r (adv G r e x)) = p ∨ (G.leaf r (adv G r e x),G.leaf r x) = p
    · obtain ⟨x,hxp⟩ := hb
      let e' := turn e (e.symm x.1)
      have first : x.1 = e' 0 := by
        change _ = e (0 + e.symm x.1)
        rw [zero_add,e.apply_symm_apply]
      refine hamilton (G := G) (r := r) e' (Q := fun u v => Q u v ∧ M e u v)
        (symm e) (root e) (use e') x first (.inl ⟨rfl,?_⟩)
      intro y hy
      rw [adv_turn]
      -- another leaf would repeat the pair, or go back two branches
      have key (h : (G.leaf r y,G.leaf r (adv G r e y)) = p ∨ (G.leaf r (adv G r e y),G.leaf r y) = p) :
          False := by
        have two (a b : Label) (h1 : G.leaf r a = G.leaf r (adv G r e b))
            (h2 : G.leaf r (adv G r e a) = G.leaf r b) : False := by
          have h1 := G.leaf_injective r h1
          have h2 := congrArg Prod.fst (G.leaf_injective r h2)
          rw [h1,adv_fst,adv_fst] at h2
          exact after_two e b.1 h2.symm
        rcases h with h|h <;> rcases hxp with h'|h' <;> have t := Prod.ext_iff.mp (h.trans h'.symm)
        · exact hy (G.leaf_injective r t.1)
        · exact two y x t.1 t.2
        · exact two y x t.2 t.1
        · exact hy (G.leaf_injective r t.2)
      exact ⟨⟨fun h => (he y).1 (mem_erase.mpr ⟨fun hh => key (.inl hh),h⟩),
        fun h => (he y).2 (mem_erase.mpr ⟨fun hh => key (.inr hh),h⟩)⟩,along e y⟩
    · refine hamilton (G := G) (r := r) e (Q := fun u v => Q u v ∧ M e u v)
        (symm e) (root e) (use e) (e 0,0) rfl (.inr fun y => ?_)
      exact ⟨⟨fun h => (he y).1 (mem_erase.mpr ⟨fun hh => hb ⟨y,.inl hh⟩,h⟩),
        fun h => (he y).2 (mem_erase.mpr ⟨fun hh => hb ⟨y,.inr hh⟩,h⟩)⟩,along e y⟩

/-- After e deleted edges, 1 ≤ e ≤ 55, at least 54! (57-e)(56-e)/2 Hamilton cycles remain. -/
theorem count_edges (E : Finset (V × V)) (hE : #E ≤ 55) (ne : E.Nonempty) :
    ∃ H : Finset (V → V → Prop),
      (∀ U ∈ H, ∃ C : Cycle G, C.S = univ ∧ (∀ q ∈ E, ¬ C.uses q.1 q.2) ∧ U = C.uses) ∧
      Nat.factorial 54 * ((57 - #E) * (56 - #E)) ≤ 2 * #H := by
  classical
  obtain ⟨r,p,hp,h⟩ := every_order G E hE ne
  let B := branchPairs G r (E.erase p)
  have hB : #B ≤ #E - 1 := card_image_le.trans (card_erase_of_mem hp).le
  have pos := card_pos.mpr ne
  have : Nonempty (Cycle G) := ⟨(exists_fit G r 1 (0,0)).choose⟩
  choose! C fit avoid using h
  refine ⟨(avoiding B).image fun e => (C e).uses,?_,?_⟩
  · intro U hU
    obtain ⟨e,he,rfl⟩ := mem_image.mp hU
    exact ⟨C e,(fit e he).full,avoid e he,rfl⟩
  · have a := card_le_mul_card_image (s := avoiding B) (f := fun e => (C e).uses) (n := 114) (by
      intro U _
      refine fits_few (G := G) (r := r) _ U fun e he => ?_
      obtain ⟨he,hu⟩ := mem_filter.mp he
      exact ⟨C e,fit e he,hu⟩)
    have b := many_avoid B (by omega)
    have c : (57 - #E) * (56 - #E) ≤ (56 - #B) * (55 - #B) :=
      Nat.mul_le_mul (by omega) (by omega)
    have d := (Nat.mul_le_mul_left (Nat.factorial 57) c).trans b
    have f : Nat.factorial 57 = 175560 * Nat.factorial 54 := by
      rw [Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]; ring
    rw [f,mul_assoc] at d
    generalize Nat.factorial 54 * ((57 - #E) * (56 - #E)) = N at *
    omega

/-- With at most 28 deleted edges, at least 57!/2 (56-e)(55-e)/(56*55) Hamilton cycles remain. -/
theorem count_few_edges (E : Finset (V × V)) (hE : #E ≤ 28) :
    ∃ H : Finset (V → V → Prop),
      (∀ U ∈ H, ∃ C : Cycle G, C.S = univ ∧ (∀ q ∈ E, ¬ C.uses q.1 q.2) ∧ U = C.uses) ∧
      Nat.factorial 57 * ((56 - #E) * (55 - #E)) ≤ 2 * (56 * 55) * #H := by
  classical
  obtain ⟨r,hr⟩ : ∃ r, ∑ p ∈ E, rootWeight G p r = 0 := by
    by_contra! h
    have h1 : ∑ r : V, 1 ≤ ∑ r, ∑ p ∈ E, rootWeight G p r :=
      sum_le_sum fun r _ => Nat.one_le_iff_ne_zero.mpr (h r)
    rw [sum_comm] at h1
    simp only [rootWeight_sum,sum_const,card_univ,G.order,smul_eq_mul] at h1
    omega
  have zero := sum_eq_zero_iff.mp hr
  let B := branchPairs G r E
  have hB : #B ≤ #E := card_image_le
  choose C fit miss using exists_fit G r
  -- cycles for suitable orders contain no deleted edge
  have clean (e) (he : e ∈ avoiding B) (x) : ∀ q ∈ E, ¬ (C e x).uses q.1 q.2 := by
    rintro ⟨u,v⟩ hq hu
    have w := zero _ hq
    simp only [rootWeight] at w
    have leaf (z : V) (h1 : z ∉ G.N r) (h2 : z ≠ r) : ∃ y, G.leaf r y = z :=
      (G.leaf_image r).mpr ⟨h2,h1⟩
    obtain ⟨a,rfl⟩ := leaf u (by intro h; simp [h] at w) (by intro h; simp [h] at w)
    obtain ⟨b,rfl⟩ := leaf v (by intro h; simp [h] at w) (by intro h; simp [h] at w)
    rcases (fit e x).edge a b hu with h|h
    · exact (avoids_pairs G r E he a).1 (h ▸ hq)
    · exact (avoids_pairs G r E he b).2 (h ▸ hq)
  let f : {e // e ∈ avoiding B} × Label → (V → V → Prop) := fun p => (C p.1 p.2).uses
  obtain ⟨H,hH,bound⟩ := double f 114 56
    (by
      intro p
      rw [← card_image_of_injective _ Subtype.val_injective]
      refine fits_few (G := G) (r := r) _ (f p) fun e he => ?_
      obtain ⟨e',h',rfl⟩ := mem_image.mp he
      obtain ⟨x,hx⟩ := (mem_filter.mp h').2
      exact ⟨C e' x,fit e' x,hx⟩)
    (by
      intro p
      have sub : Fits.used G r p.1 (C p.1 p.2) ⊆ (univ.filter fun x => f (p.1,x) = f p)ᶜ := by
        refine outside_filter fun x hx h => ?_
        have same : (C p.1 x).uses = (C p.1 p.2).uses := h
        exact miss p.1 x (same ▸ Fits.mem_used.mp hx)
      have h1 := (fit p.1 p.2).missing.trans (card_le_card sub)
      have h2 := card_add_card_compl (univ.filter fun x => f (p.1,x) = f p)
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h2
      omega)
  refine ⟨H,?_,?_⟩
  · intro U hU
    obtain ⟨p,rfl⟩ := hH U hU
    exact ⟨C p.1 p.2,(fit p.1 p.2).full,clean _ p.1.2 _,rfl⟩
  · rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at bound
    have b := many_avoid B (by omega)
    have c : (56 - #E) * (55 - #E) ≤ (56 - #B) * (55 - #B) :=
      Nat.mul_le_mul (by omega) (by omega)
    have d := (Nat.mul_le_mul_left (Nat.factorial 57) c).trans b
    generalize Nat.factorial 57 * ((56 - #E) * (55 - #E)) = N at *
    omega

end
end MooreWindows.Short
