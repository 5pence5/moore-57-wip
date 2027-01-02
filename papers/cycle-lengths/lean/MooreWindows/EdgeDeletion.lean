import MooreWindows.OrderAvoid

/-!
# Any 55 edges can be deleted

The 55 edges are given as pairs of vertices in either order. Choose a root at
which at most one of them has an end among the 57 neighbours. If there is
such an edge, its centre is put last in the cyclic order; otherwise one
of the 55 edges may lie in a consecutive matching and is the one that is cut.
The number 55 is best possible: deleting 56 edges at a vertex
leaves a vertex of degree one.
-/
namespace MooreWindows.Short
open Finset Laps
open MooreWindows.Short.Ring
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (G : Moore V)

/-- How often the pair p meets the neighbours of r, or r itself. -/
def rootWeight (p : V × V) (r : V) : ℕ :=
  (if p.1 ∈ G.N r then 1 else 0) + (if p.2 ∈ G.N r then 1 else 0) +
  ((if p.1 = r then 1 else 0) + if p.2 = r then 1 else 0)

theorem rootWeight_sum (p : V × V) : ∑ r, rootWeight G p r = 116 := by
  have one (x : V) : ∑ r, (if x ∈ G.N r then 1 else 0) = 57 := by
    rw [← card_filter,← G.reg x]
    congr 1
    ext r
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨G.symm,G.symm⟩
  simp only [rootWeight,sum_add_distrib,one,sum_ite_eq,mem_univ,ite_true]
  norm_num

theorem goodRoot (E : Finset (V × V)) (hE : #E ≤ 55) : ∃ r, ∑ p ∈ E, rootWeight G p r ≤ 1 := by
  by_contra! h
  have h1 : ∑ r : V, 2 ≤ ∑ r, ∑ p ∈ E, rootWeight G p r := sum_le_sum fun r _ => h r
  rw [sum_comm] at h1
  simp only [rootWeight_sum,sum_const,card_univ,G.order,smul_eq_mul] at h1
  omega

/-- The branch of a leaf; any value elsewhere. -/
def br (r v : V) : Branch := (Function.invFun (G.leaf r) v).1

theorem br_leaf (r : V) (x : Label) : br G r (G.leaf r x) = x.1 := by
  rw [br,Function.leftInverse_invFun (G.leaf_injective r) x]

/-- An order whose consecutive matchings avoid 54 given pairs of leaves. -/
private theorem orderFor (r : V) (F : Finset (V × V)) (hF : #F ≤ 54) :
    ∃ e, ∀ x, (G.leaf r x,G.leaf r (adv G r e x)) ∉ F ∧ (G.leaf r (adv G r e x),G.leaf r x) ∉ F := by
  classical
  obtain ⟨e,he⟩ := avoid (F.image fun p => (br G r p.1,br G r p.2)) (card_image_le.trans hF)
  refine ⟨e,fun x => ⟨fun h => (he x.1).1 ?_,fun h => (he x.1).2 ?_⟩⟩
  · exact mem_image.mpr ⟨_,h,by simp only [br_leaf,adv_fst]⟩
  · exact mem_image.mpr ⟨_,h,by simp only [br_leaf,adv_fst]⟩

theorem adv_turn (r : V) (e : Equiv.Perm Branch) (s : Fin 57) (x : Label) :
    adv G r (turn e s) x = adv G r e x := by rw [adv,adv,after_turn]

/-- A Moore graph of degree 57 has a Hamilton cycle after any 55 edges
are deleted. -/
theorem hamilton_delete_edges (E : Finset (V × V)) (hE : #E ≤ 55) :
    ∃ C : Cycle G, C.S = univ ∧ ∀ p ∈ E, ¬ C.uses p.1 p.2 := by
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
  let Q : V → V → Prop := fun u v => (u,v) ∉ E ∧ (v,u) ∉ E
  have symm : ∀ u v, Q u v → Q v u := fun _ _ h => ⟨h.2,h.1⟩
  have root (i) : Q r (G.centre r i) := by
    have hm := G.centre_mem r i
    constructor <;> intro h
    · have := each h
      simp only [rootWeight,hm,ite_true] at this
      split at this <;> omega
    · have := each h
      simp only [rootWeight,hm,ite_true] at this
      split at this <;> omega
  suffices h : ∃ C : Cycle G, C.S = univ ∧ ∀ u v, C.uses u v → Q u v by
    obtain ⟨C,hC,h⟩ := h
    exact ⟨C,hC,fun p hp hu => (h _ _ hu).1 hp⟩
  have w1 {i : Branch} {v : V} : 1 ≤ rootWeight G (G.centre r i,v) r := by
    simp only [rootWeight,G.centre_mem r i,ite_true]; omega
  have w2 {i : Branch} {v : V} : 1 ≤ rootWeight G (v,G.centre r i) r := by
    simp only [rootWeight,G.centre_mem r i,ite_true]; omega
  by_cases hx : ∃ x : Label, ¬ Q (G.centre r x.1) (G.leaf r x)
  · -- one edge from a centre to a leaf
    obtain ⟨x,hx⟩ := hx
    obtain ⟨p,hp,wp,hpx⟩ : ∃ p ∈ E, 1 ≤ rootWeight G p r ∧
        (p = (G.centre r x.1,G.leaf r x) ∨ p = (G.leaf r x,G.centre r x.1)) := by
      rcases not_and_or.mp hx with h|h
      · exact ⟨_,not_not.mp h,w1,.inl rfl⟩
      · exact ⟨_,not_not.mp h,w2,.inr rfl⟩
    obtain ⟨e,he⟩ := orderFor G r (E.erase p) (by rw [card_erase_of_mem hp]; omega)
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
    refine hamilton (G := G) (r := r) e' (Q := Q) (u₀ := G.leaf r x) symm root ?_ (e' 0,0) rfl (.inr ?_)
    · intro y hy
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
      refine ⟨fun h => (he y).1 (mem_erase.mpr ⟨fun hh => leafOnly _ _ hh,h⟩),
        fun h => (he y).2 (mem_erase.mpr ⟨fun hh => leafOnly _ _ hh,h⟩)⟩
  · -- no deleted edge from a centre to a leaf
    push Not at hx
    have use (e : Equiv.Perm Branch) (x : Label) (_ : x.1 = e 56 → G.leaf r x ≠ r) :
        Q (G.centre r x.1) (G.leaf r x) := hx x
    by_cases h54 : #E ≤ 54
    · obtain ⟨e,he⟩ := orderFor G r E h54
      exact hamilton (G := G) (r := r) e symm root (use e) (e 0,0) rfl (.inr he)
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < #E by omega)
    obtain ⟨e,he⟩ := orderFor G r (E.erase p) (by rw [card_erase_of_mem hp]; omega)
    by_cases hb : ∃ x, (G.leaf r x,G.leaf r (adv G r e x)) = p ∨ (G.leaf r (adv G r e x),G.leaf r x) = p
    · obtain ⟨x,hxp⟩ := hb
      let e' := turn e (e.symm x.1)
      have first : x.1 = e' 0 := by
        change _ = e (0 + e.symm x.1)
        rw [zero_add,e.apply_symm_apply]
      refine hamilton (G := G) (r := r) e' symm root (use e') x first (.inl ⟨rfl,?_⟩)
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
      exact ⟨fun h => (he y).1 (mem_erase.mpr ⟨fun hh => key (.inl hh),h⟩),
        fun h => (he y).2 (mem_erase.mpr ⟨fun hh => key (.inr hh),h⟩)⟩
    · refine hamilton (G := G) (r := r) e symm root (use e) (e 0,0) rfl (.inr fun y => ?_)
      exact ⟨fun h => (he y).1 (mem_erase.mpr ⟨fun hh => hb ⟨y,.inl hh⟩,h⟩),
        fun h => (he y).2 (mem_erase.mpr ⟨fun hh => hb ⟨y,.inr hh⟩,h⟩)⟩

/-- Every vertex on a cycle has two different neighbours along it, so 56 deleted
edges at one vertex prevent a Hamilton cycle. Thus 55 cannot be improved. -/
theorem no_hamilton_delete_star (x y : V) :
    ¬ ∃ C : Cycle G, C.S = univ ∧ ∀ z ∈ (G.N x).erase y, ¬ C.uses x z := by
  rintro ⟨C,hC,h⟩
  have hx : x ∈ C.S := hC ▸ mem_univ x
  have next : C.next x = y := by
    by_contra hne
    exact h _ (mem_erase.mpr ⟨hne,C.edge x hx⟩) (.inl ⟨hx,rfl⟩)
  obtain ⟨z,hz,hzx⟩ := mem_image.mp (C.image_next ▸ hx)
  have prev : z = y := by
    by_contra hne
    exact h _ (mem_erase.mpr ⟨hne,hzx ▸ G.symm (C.edge z hz)⟩) (.inr ⟨hz,hzx⟩)
  exact C.distinct hx (by rw [next,← prev,hzx])

end
end MooreWindows.Short
