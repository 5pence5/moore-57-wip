import MooreWindows.ShortJoin

/-!
# Paper 9, Lemma 4.1 – pairs of centres

A list of slots specifies the present matching edges for every future
pair of centres. We preserve those edges through the intermediate joins.
The edges need not exhaust a matching. Having three per slot, at least
one on every cycle, is sufficient.
-/
namespace MooreWindows.Short
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : Moore V}

def cover : List (Cycle G) → Finset V
  | [] => ∅
  | C :: L => C.S ∪ cover L

def adjoin : List (Slot G) → Finset V → Finset V
  | [], S => S
  | p :: tail, S => adjoin tail (insert p.a (insert p.b S))

def Separate (L : List (Cycle G)) := L.Pairwise (fun C D => Disjoint C.S D.S)

namespace Slot

/-- The two pairs use different centres and have disjoint sets of
matching endpoints. -/
def apart (p q : Slot G) :=
  q.a ≠ p.a ∧ q.a ≠ p.b ∧ q.b ≠ p.a ∧ q.b ≠ p.b ∧ Disjoint q.sites p.sites

/-- The centres are unused, every cycle offers an edge, and all the
specified edges occur in the system. -/
structure Ready (p : Slot G) (L : List (Cycle G)) : Prop where
  freeA : p.a ∉ cover L
  freeB : p.b ∉ cover L
  each : ∀ C ∈ L, ∃ e ∈ p.E, C.uses e.1 e.2
  all : ∀ e ∈ p.E, ∃ C ∈ L, C.uses e.1 e.2

structure Change (p : Slot G) (L M : List (Cycle G)) : Prop where
  support : cover M = insert p.a (insert p.b (cover L))
  forward : ∀ C ∈ L, ∃ D ∈ M, p.retains C D
  back : ∀ D ∈ M, ∃ C ∈ L, p.retains C D

variable {p q : Slot G} {L M : List (Cycle G)}

theorem transfer (hr : q.Ready L) (ha : p.apart q) (hc : p.Change L M) : q.Ready M := by
  obtain ⟨haa,hab,hba,hbb,hd⟩ := ha
  have keep {C D : Cycle G} (h : p.retains C D) {e} (he : e ∈ q.E)
      (huse : C.uses e.1 e.2) : D.uses e.1 e.2 := by
    rcases huse with ⟨ht,eq⟩|⟨ht,eq⟩
    · rw [← eq]
      exact h _ ht (disjoint_left.mp hd (q.ends he).1)
    · rw [← eq]
      exact Cycle.flip (h _ ht (disjoint_left.mp hd (q.ends he).2))
  constructor
  · simp [hc.support,haa,hab,hr.freeA]
  · simp [hc.support,hba,hbb,hr.freeB]
  · intro D hD
    obtain ⟨C,hC,h⟩ := hc.back D hD
    obtain ⟨e,he,hu⟩ := hr.each C hC
    exact ⟨e,he,keep h he hu⟩
  · intro e he
    obtain ⟨C,hC,hu⟩ := hr.all e he
    obtain ⟨D,hD,h⟩ := hc.forward C hC
    exact ⟨D,hD,keep h he hu⟩

end Slot

theorem in_cover {x : V} {L : List (Cycle G)} :
    x ∈ cover L ↔ ∃ C ∈ L, x ∈ C.S := by
  induction L with
  | nil => simp [cover]
  | cons C L ih => simp [cover,ih]

namespace Cycle
variable {B : Finset (V × V)} {C D : Cycle G}

/-- All old edges outside B survive, up to reversal. -/
def keepsExcept (B : Finset (V × V)) (C D : Cycle G) :=
  ∀ t ∈ C.S, (t,C.next t) ∉ B → (C.next t,t) ∉ B → D.uses t (C.next t)

theorem keepsExcept.use (h : keepsExcept B C D) {x y : V}
    (hu : C.uses x y) (hn : (x,y) ∉ B) (hr : (y,x) ∉ B) : D.uses x y := by
  rcases hu with ⟨hx,rfl⟩|⟨hy,rfl⟩
  · exact h _ hx hn hr
  · exact Cycle.flip (h _ hy hr hn)

theorem keepsExcept.retains {p : Slot G} (h : keepsExcept B C D) (hs : B ⊆ p.E) :
    p.retains C D := by
  intro t ht hn
  exact h _ ht (fun he => hn (p.ends (hs he)).1) (fun he => hn (p.ends (hs he)).2)

theorem markCut (C : Cycle G) {x y : V} (hu : C.uses x y) (hc : (x,y) ∈ B) :
    ∃ A : Arc G, A.S = C.S ∧ A.stop = x ∧ A.start = y ∧
      ∀ D, A.keeps D → keepsExcept B C D := by
  rcases hu with ⟨hx,rfl⟩|⟨hy,rfl⟩
  · refine ⟨C.cut x hx,rfl,rfl,rfl,fun D h t ht hn _ => ?_⟩
    exact h _ (mem_erase.mpr ⟨fun he => hn (he.symm ▸ hc),ht⟩)
  · refine ⟨(C.cut y hy).reverse,rfl,rfl,rfl,fun D h t ht _ hn => ?_⟩
    exact (C.cut y hy).keeps_rev h _ (mem_erase.mpr ⟨fun he => hn (he.symm ▸ hc),ht⟩)

end Cycle

namespace Slot
open Cycle
variable (p : Slot G)

theorem mergeMarked (C D : Cycle G) (hd : Disjoint C.S D.S)
    (ha : p.a ∉ C.S ∪ D.S) (hb : p.b ∉ C.S ∪ D.S)
    (hc : ∃ e ∈ p.E, C.uses e.1 e.2) (hd' : ∃ e ∈ p.E, D.uses e.1 e.2) :
    ∃ (F : Cycle G) (B : Finset (V × V)), B ⊆ p.E ∧ #B ≤ 2 ∧
      F.S = insert p.a (insert p.b (C.S ∪ D.S)) ∧ keepsExcept B C F ∧ keepsExcept B D F := by
  obtain ⟨e,he,hce⟩ := hc
  obtain ⟨g,hg,hdg⟩ := hd'
  let B : Finset (V × V) := {e,g}
  obtain ⟨U,hU,ut,us,presU⟩ := C.markCut hce (B := B) (by simp [B])
  obtain ⟨W,hW,wt,ws,presW⟩ := D.markCut hdg (B := B) (by simp [B])
  obtain ⟨F,hF,ku,kw⟩ := U.join W (by rwa [hU,hW]) p.diff
    (by rwa [hU,hW]) (by rwa [hU,hW])
    (by rw [ut]; exact (p.joins e he).1) (by rw [wt]; exact (p.joins g hg).1)
    (by rw [us]; exact (p.joins e he).2) (by rw [ws]; exact (p.joins g hg).2)
  exact ⟨F,B,insert_subset he (singleton_subset_iff.mpr hg),card_le_two,by rwa [hU,hW] at hF,presU _ ku,presW _ kw⟩

theorem insertMarked (C : Cycle G) (ha : p.a ∉ C.S) (hb : p.b ∉ C.S)
    (edges : ∀ e ∈ p.E, C.uses e.1 e.2) :
    ∃ (D : Cycle G) (B : Finset (V × V)), B ⊆ p.E ∧ #B ≤ 2 ∧
      D.S = insert p.a (insert p.b C.S) ∧ keepsExcept B C D := by
  let R := fun e : V × V => e.1 ∈ C.S ∧ C.next e.1 = e.2
  by_cases h : 1 < #(p.E.filter R)
  · obtain ⟨e,he,g,hg,hne⟩ := one_lt_card.mp h
    obtain ⟨hme,hxe,hee⟩ := mem_filter.mp he
    obtain ⟨hmg,hxg,heg⟩ := mem_filter.mp hg
    have hd : e.1 ≠ g.1 := by
      intro heq
      exact hne (Prod.ext heq (hee.symm.trans ((congrArg C.next heq).trans heg)))
    obtain ⟨D,hD,hk⟩ := C.sameDirection hxe hxg hd p.diff ha hb
      (p.joins e hme).1 (p.joins g hmg).1 (by rw [hee]; exact (p.joins e hme).2)
      (by rw [heg]; exact (p.joins g hmg).2)
    refine ⟨D,{e,g},insert_subset hme (singleton_subset_iff.mpr hmg),card_le_two,hD,?_⟩
    intro t ht hn _
    apply hk _ ht
    · intro eq; apply hn; rw [eq,hee]; simp
    · intro eq; apply hn; rw [eq,heg]; simp
  · have hcount := card_filter_add_card_filter_not (s := p.E) R
    have hh : 1 < #(p.E.filter fun e => ¬R e) := by have := p.size; omega
    obtain ⟨e,he,g,hg,hne⟩ := one_lt_card.mp hh
    obtain ⟨hme,hre⟩ := mem_filter.mp he
    obtain ⟨hmg,hrg⟩ := mem_filter.mp hg
    obtain ⟨hxe,hee⟩ := (edges e hme).resolve_left hre
    obtain ⟨hxg,heg⟩ := (edges g hmg).resolve_left hrg
    have hd : e.2 ≠ g.2 := by
      intro heq
      exact hne (Prod.ext (hee.symm.trans ((congrArg C.next heq).trans heg)) heq)
    obtain ⟨D,hD,hk⟩ := C.sameDirection hxe hxg hd p.diff.symm hb ha
      (p.joins e hme).2 (p.joins g hmg).2 (by rw [hee]; exact (p.joins e hme).1)
      (by rw [heg]; exact (p.joins g hmg).1)
    rw [insert_comm] at hD
    refine ⟨D,{e,g},insert_subset hme (singleton_subset_iff.mpr hmg),card_le_two,hD,?_⟩
    intro t ht _ hn
    apply hk _ ht
    · intro eq; apply hn; rw [eq,hee]; simp
    · intro eq; apply hn; rw [eq,heg]; simp

structure Marked (L M : List (Cycle G)) (B : Finset (V × V)) : Prop where
  sub : B ⊆ p.E
  limit : #B ≤ 2
  support : cover M = insert p.a (insert p.b (cover L))
  forward : ∀ C ∈ L, ∃ D ∈ M, keepsExcept B C D
  back : ∀ D ∈ M, ∃ C ∈ L, keepsExcept B C D

variable {p : Slot G} {L M : List (Cycle G)} {B : Finset (V × V)}

theorem Marked.change (h : p.Marked L M B) : p.Change L M := by
  refine ⟨h.support,?_,?_⟩
  · intro C hc
    obtain ⟨D,hd,keep⟩ := h.forward _ hc
    exact ⟨D,hd,keep.retains h.sub⟩
  · intro D hd
    obtain ⟨C,hc,keep⟩ := h.back _ hd
    exact ⟨C,hc,keep.retains h.sub⟩

theorem moveMarked (hl : 0 < L.length) (hs : Separate L) (hr : p.Ready L) :
    ∃ M B, Separate M ∧ p.Marked L M B ∧ M.length = max 1 (L.length-1) := by
  match L with
  | [] => simp at hl
  | [C] =>
    have edges : ∀ e ∈ p.E, C.uses e.1 e.2 := by
      intro e he
      obtain ⟨D,hD,hu⟩ := hr.all e he
      simpa [List.mem_singleton.mp hD] using hu
    obtain ⟨D,B,sub,k,hD,h⟩ := p.insertMarked C (by simpa [cover] using hr.freeA)
      (by simpa [cover] using hr.freeB) edges
    refine ⟨[D],B,by simp [Separate],⟨sub,k,by simp [cover,hD],?_,?_⟩,rfl⟩
    · intro C' hm
      rw [List.mem_singleton.mp hm]
      exact ⟨D,by simp,h⟩
    · intro D' hm
      rw [List.mem_singleton.mp hm]
      exact ⟨C,by simp,h⟩
  | C :: D :: T =>
    obtain ⟨sc,sr⟩ := List.pairwise_cons.mp hs
    obtain ⟨sd,st⟩ := List.pairwise_cons.mp sr
    have hf (x : V) (h : x ∉ cover (C::D::T)) : x ∉ C.S ∪ D.S ∧ x ∉ cover T := by
      simpa [cover,and_assoc] using h
    obtain ⟨fa,ta⟩ := hf _ hr.freeA
    obtain ⟨fb,tb⟩ := hf _ hr.freeB
    obtain ⟨F,B,sub,k,hF,hc,hd⟩ := p.mergeMarked C D (sc D (by simp)) fa fb
      (hr.each C (by simp)) (hr.each D (by simp))
    have unchanged (E : Cycle G) : keepsExcept B E E := fun _ h _ _ => .inl ⟨h,rfl⟩
    refine ⟨F::T,B,List.pairwise_cons.mpr ⟨?_,st⟩,⟨sub,k,?_,?_,?_⟩,by simp⟩
    · intro E hE
      rw [hF,disjoint_insert_left,disjoint_insert_left,disjoint_union_left]
      exact ⟨fun h => ta (in_cover.mpr ⟨_,hE,h⟩),fun h => tb (in_cover.mpr ⟨_,hE,h⟩),
        sc E (List.mem_cons_of_mem _ hE),sd E hE⟩
    · ext x
      simp only [cover,hF,mem_union,mem_insert]
      tauto
    · intro E hE
      rcases List.mem_cons.mp hE with rfl|hE
      · exact ⟨F,by simp,hc⟩
      rcases List.mem_cons.mp hE with rfl|hE
      · exact ⟨F,by simp,hd⟩
      exact ⟨E,List.mem_cons_of_mem _ hE,unchanged E⟩
    · intro E hE
      rcases List.mem_cons.mp hE with rfl|hE
      · exact ⟨C,by simp,hc⟩
      exact ⟨E,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hE),unchanged E⟩

end Slot

/-- Record each cut in its slot orientation. Each slot loses at most two edges,
and every initial edge which was never cut survives the construction. -/
theorem pairCentresMarked (P : List (Slot G)) (L : List (Cycle G))
    (hl : 0 < L.length) (hs : Separate L) (hp : P.Pairwise Slot.apart)
    (hr : ∀ p ∈ P, p.Ready L) (hc : L.length ≤ P.length + 1) :
    ∃ (D : Cycle G) (B : Finset (V × V)), D.S = adjoin P (cover L) ∧
      #D.S = #(cover L) + 2*P.length ∧
      (∀ e ∈ B, ∃ p ∈ P, e ∈ p.E) ∧ (∀ p ∈ P, #(B ∩ p.E) ≤ 2) ∧
      ∀ C ∈ L, Cycle.keepsExcept B C D := by
  induction P generalizing L with
  | nil =>
    match L with
    | [] => simp at hl
    | [C] =>
      refine ⟨C,∅,by simp [cover,adjoin],by simp [cover],by simp,by simp,?_⟩
      intro D hd
      rw [List.mem_singleton.mp hd]
      exact fun _ h _ _ => .inl ⟨h,rfl⟩
    | _::_::_ => simp at hc
  | cons p P ih =>
    obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hp
    have ready := hr p (by simp)
    obtain ⟨M,A,hm,change,n⟩ := Slot.moveMarked hl hs ready
    have future : ∀ q ∈ P, q.Ready M := fun q hq =>
      Slot.transfer (hr q (List.mem_cons_of_mem _ hq)) (ha q hq) change.change
    rw [List.length_cons] at hc
    obtain ⟨D,B,hD,k,covered,limit,keep⟩ := ih M (by omega) hm ht future (by omega)
    have sep (q : Slot G) (hq : q ∈ P) {e} (he : e ∈ q.E) : e ∉ p.E :=
      fun h => disjoint_left.mp (ha q hq).2.2.2.2 (q.ends he).1 (p.ends h).1
    refine ⟨D,A ∪ B,by rw [hD,change.support,adjoin],?_,?_,?_,?_⟩
    · have free : p.a ∉ insert p.b (cover L) := by simp [p.diff,ready.freeA]
      rw [k,change.support,card_insert_of_notMem free,card_insert_of_notMem ready.freeB,
        List.length_cons]
      omega
    · intro e he
      rcases mem_union.mp he with h|h
      · exact ⟨p,by simp,change.sub h⟩
      obtain ⟨q,hq,heq⟩ := covered e h
      exact ⟨q,List.mem_cons_of_mem _ hq,heq⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · refine (card_le_card ?_).trans change.limit
        intro e he
        obtain ⟨he,hp⟩ := mem_inter.mp he
        rcases mem_union.mp he with h|h
        · exact h
        obtain ⟨s,hs,hse⟩ := covered e h
        exact (sep _ hs hse hp).elim
      · refine (card_le_card ?_).trans (limit _ hq)
        intro e he
        obtain ⟨he,hq'⟩ := mem_inter.mp he
        exact mem_inter.mpr ⟨(mem_union.mp he).resolve_left (fun h => sep _ hq hq' (change.sub h)),hq'⟩
    · intro C hC t ht hn hr'
      obtain ⟨E,hE,he⟩ := change.forward _ hC
      exact (keep _ hE).use (he t ht (fun h => hn (mem_union_left _ h))
        (fun h => hr' (mem_union_left _ h))) (fun h => hn (mem_union_right _ h))
        (fun h => hr' (mem_union_right _ h))

/-- Add all pairs, merging cycles whenever there are two left to merge.
The result includes precisely the specified vertices. -/
theorem pairCentres (P : List (Slot G)) (L : List (Cycle G))
    (hl : 0 < L.length) (hs : Separate L) (hp : P.Pairwise Slot.apart)
    (hr : ∀ p ∈ P, p.Ready L) (hc : L.length ≤ P.length + 1) :
    ∃ D : Cycle G, D.S = adjoin P (cover L) ∧ #D.S = #(cover L) + 2*P.length := by
  obtain ⟨D,_,hsup,hsize,_⟩ := pairCentresMarked P L hl hs hp hr hc
  exact ⟨D,hsup,hsize⟩

end MooreWindows.Short
