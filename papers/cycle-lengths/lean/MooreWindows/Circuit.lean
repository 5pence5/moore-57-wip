import MooreWindows.Detour

/-!
# Closing the detour through the other branches

The remaining branches are visited in the order q, l, p. Together with the paths
through J this gives a permutation of all remaining leaves and the centres in J.
Every closed set of vertices meets every layer, which gives
disjoint cycles, each visiting every ordinary branch.
-/
namespace MooreWindows.Short
open Finset Laps
open MooreWindows.Short.Ring
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The fixed data: paths through J from branch p, ending before branch q. -/
structure Detour (G : Moore V) (r : V) (S : Finset V) where
  p : Branch
  J : Finset Branch
  Φ : Finset Label
  g : V → V
  q : Branch
  pJ : p ∈ J
  qJ : q ∉ J
  branch : ∀ x ∈ Φ, x.1 ∈ J
  path : Strands G ((block p univ).image (G.leaf r)) (region G r S p J) (Φ.image (G.leaf r)) g
  enter : Set.InjOn (see G r q) ↑Φ
  clean : ∀ j, j ∉ J ∨ j = p → gone G r S j = ∅ ∧ G.centre r j ∉ S

namespace Detour
variable {G : Moore V} {r : V} {S : Finset V} (D : Detour G r S)

abbrev T := region G r S D.p D.J
abbrev ends := D.Φ.image (G.leaf r)

/-- An order of the other branches, starting at q and ending at p. -/
structure Rest (l : List Branch) where
  m : ℕ
  σ : Branch → Branch
  b : ℕ → Branch
  three : 3 ≤ m
  size : m + #D.J = 58
  first : b 0 = D.q
  last : b (m-1) = D.p
  inj : ∀ i < m, ∀ j < m, b i = b j → i = j
  next : ∀ i, i + 1 < m → σ (b i) = b (i+1)
  onto : ∀ j, j ∉ D.J → ∃ i, i + 1 < m ∧ b i = j
  out : ∀ i, i + 1 < m → b i ∉ D.J
  run : Runs σ D.p D.q l

private theorem runs_get {σ : Branch → Branch} {z : Branch} : ∀ {l : List Branch} {i : Branch},
    Runs σ z i l → ∀ k, k ≤ l.length →
      σ ((i::(l ++ [z])).getD k z) = (i::(l ++ [z])).getD (k+1) z := by
  intro l
  induction l with
  | nil =>
    intro i h k hk
    have : k = 0 := by simpa using hk
    subst this
    exact h
  | cons j l ih =>
    intro i h k hk
    rw [Runs] at h
    cases k with
    | zero => exact h.1
    | succ k =>
      have := ih h.2 k (by simpa using hk)
      simpa using this

theorem exists_rest {l : List Branch} (hl : l ∈ orders (D.Jᶜ.erase D.q)) (h2 : #D.J ≤ 55) :
    Nonempty (D.Rest l) := by
  obtain ⟨nl,fl⟩ := mem_orders.mp hl
  have ml (j) : j ∈ l ↔ j ≠ D.q ∧ j ∉ D.J := by
    rw [← List.mem_toFinset,fl,mem_erase,mem_compl]
  have len := order_length hl
  rw [card_erase_of_mem (mem_compl.mpr D.qJ),card_compl,Fintype.card_fin] at len
  have pq : D.p ≠ D.q := fun h => D.qJ (h ▸ D.pJ)
  have nq : (D.q::l).Nodup := List.nodup_cons.mpr ⟨fun h => ((ml _).mp h).1 rfl,nl⟩
  obtain ⟨σ,hσ⟩ := Runs.exists_map D.p nq
  let L := D.q::(l ++ [D.p])
  have nL : L.Nodup := by
    have : L = (D.q::l) ++ [D.p] := rfl
    rw [this,List.nodup_append]
    refine ⟨nq,by simp,?_⟩
    intro a ha b hb e
    rw [List.mem_singleton.mp hb] at e
    subst e
    rcases List.mem_cons.mp ha with h|h
    · exact pq h
    · exact ((ml _).mp h).2 D.pJ
  have lenL : L.length = l.length + 2 := by simp [L]
  have get (i) (hi : i < L.length) : L.getD i D.p = L[i] := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; rfl
  have part (i) (hi : i + 1 < L.length) : L.getD i D.p ∈ D.q::l := by
    rw [get i (by omega)]
    have : L[i] = (D.q::l)[i]'(by simp; omega) := by
      have e : L = (D.q::l) ++ [D.p] := rfl
      simp only [e]
      exact List.getElem_append_left _
    rw [this]; exact List.getElem_mem _
  refine ⟨⟨L.length,σ,fun i => L.getD i D.p,by omega,by omega,rfl,?_,?_,?_,?_,?_,hσ⟩⟩
  · rw [get _ (by omega)]
    have e : L = (D.q::l) ++ [D.p] := rfl
    have : L[L.length-1]'(by omega) = L.getLast (by simp [L]) := (List.getLast_eq_getElem _).symm
    rw [this]
    simp [e]
  · intro i hi j hj h
    change L.getD i D.p = L.getD j D.p at h
    rw [get i hi,get j hj] at h
    exact (nL.getElem_inj_iff).mp h
  · intro i hi
    exact runs_get hσ i (by omega)
  · intro j hj
    have hm : j ∈ D.q::l := by
      by_cases h : j = D.q
      · simp [h]
      · exact List.mem_cons_of_mem _ ((ml j).mpr ⟨h,hj⟩)
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem hm
    have hi' : i < l.length + 1 := by simpa using hi
    refine ⟨i,by omega,?_⟩
    rw [get i (by omega),← e]
    have e : L = (D.q::l) ++ [D.p] := rfl
    simp only [e]
    exact List.getElem_append_left _
  · intro i hi
    rcases List.mem_cons.mp (part i hi) with h|h
    · rw [h]; exact D.qJ
    · exact ((ml _).mp h).2

variable {l : List Branch} (R : D.Rest l)

/-- The complete successor map. -/
def whole (v : V) : V := by
  classical
  exact if h : ∃ x : Label, G.leaf r x = v ∧ x.1 ∉ D.J then
      G.leaf r (move (G.fibres r) h.choose (R.σ h.choose.1))
    else if h : ∃ x ∈ D.Φ, G.leaf r x = v then G.leaf r (D.q,see G r D.q h.choose)
    else D.g v

theorem whole_out {x : Label} (h : x.1 ∉ D.J) :
    D.whole R (G.leaf r x) = G.leaf r (move (G.fibres r) x (R.σ x.1)) := by
  have ex : ∃ y : Label, G.leaf r y = G.leaf r x ∧ y.1 ∉ D.J := ⟨x,rfl,h⟩
  unfold whole
  rw [dite_eq_left ex]
  have e : ex.choose = x := G.leaf_injective r ex.choose_spec.1
  simp only [e]

theorem whole_end {x : Label} (h : x ∈ D.Φ) :
    D.whole R (G.leaf r x) = G.leaf r (D.q,see G r D.q x) := by
  have no : ¬ ∃ y : Label, G.leaf r y = G.leaf r x ∧ y.1 ∉ D.J := by
    rintro ⟨y,e,hy⟩
    rw [G.leaf_injective r e] at hy
    exact hy (D.branch x h)
  have ex : ∃ y ∈ D.Φ, G.leaf r y = G.leaf r x := ⟨x,h,rfl⟩
  unfold whole
  rw [dite_eq_right no,dite_eq_left ex]
  have e : ex.choose = x := G.leaf_injective r ex.choose_spec.2
  simp only [e]

theorem leaf_out {x : Label} (h : x.1 ∉ D.J) : G.leaf r x ∉ D.T := by
  rw [mem_region]
  rintro ⟨_,⟨y,hy,e⟩|⟨i,_,_,e⟩⟩
  · rw [G.leaf_injective r e] at hy; exact h hy
  · exact G.leaf_not_centre r _ (e ▸ G.centre_mem r i)

theorem whole_in {v : V} (h : v ∈ D.T) (hn : v ∉ D.ends) : D.whole R v = D.g v := by
  have no : ¬ ∃ y : Label, G.leaf r y = v ∧ y.1 ∉ D.J := by
    rintro ⟨y,rfl,hy⟩
    exact D.leaf_out hy h
  have no' : ¬ ∃ y ∈ D.Φ, G.leaf r y = v := fun ⟨y,hy,e⟩ => hn (mem_image.mpr ⟨y,hy,e⟩)
  unfold whole
  rw [dite_eq_right no,dite_eq_right no']

/-- All vertices covered by the circuit. -/
@[irreducible] def total : Finset V := by
  classical
  exact D.T ∪ univ.filter fun v => ∃ x : Label, x.1 ∉ D.J ∧ G.leaf r x = v

theorem mem_total {v : V} : v ∈ D.total ↔ v ∈ D.T ∨ ∃ x : Label, x.1 ∉ D.J ∧ G.leaf r x = v := by
  classical
  unfold total
  rw [mem_union,mem_filter]
  simp only [mem_univ,true_and]

theorem out_total {x : Label} (h : x.1 ∉ D.J) : G.leaf r x ∈ D.total :=
  D.mem_total.mpr (.inr ⟨x,h,rfl⟩)

theorem p_mem (b : Fin 56) : G.leaf r (D.p,b) ∈ D.T := by
  apply D.path.base
  exact mem_image_of_mem _ (mem_block.mpr ⟨rfl,mem_univ _⟩)

include R in
theorem σ_cases {j : Branch} (h : j ∉ D.J) : R.σ j ≠ D.q ∧ (R.σ j ∉ D.J ∨ R.σ j = D.p) ∧ j ≠ R.σ j := by
  obtain ⟨i,hi,rfl⟩ := R.onto j h
  rw [R.next i hi]
  refine ⟨?_,?_,?_⟩
  · rw [← R.first]
    intro e
    exact absurd (R.inj _ hi 0 (by omega) e) (by omega)
  · by_cases h' : i + 1 + 1 < R.m
    · exact .inl (R.out _ h')
    · right
      rw [← R.last]
      congr 1
      omega
  · intro e
    exact absurd (R.inj _ (by omega) _ hi e) (by omega)

theorem whole_total {v : V} (h : v ∈ D.total) : D.whole R v ∈ D.total ∧ D.whole R v ∈ G.N v := by
  rcases D.mem_total.mp h with h|⟨x,hx,rfl⟩
  · by_cases he : v ∈ D.ends
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      rw [D.whole_end R hx]
      exact ⟨D.out_total D.qJ,see_adj (fun e => D.qJ (e ▸ D.branch x hx))⟩
    · rw [D.whole_in R h he]
      obtain ⟨a,b,_⟩ := D.path.step v h he
      exact ⟨D.mem_total.mpr (.inl a),b⟩
  · rw [D.whole_out R hx]
    obtain ⟨_,c,ne⟩ := D.σ_cases R hx
    refine ⟨?_,step (G.fibres r) ne⟩
    have b := Laps.branch (G.fibres r) x (R.σ x.1)
    rcases c with c|c
    · exact D.out_total (by rw [b]; exact c)
    · refine D.mem_total.mpr (.inl ?_)
      have := D.p_mem (move (G.fibres r) x (R.σ x.1)).2
      rwa [show ((D.p,(move (G.fibres r) x (R.σ x.1)).2) : Label) = move (G.fibres r) x (R.σ x.1)
        from Prod.ext (c.symm.trans b.symm) rfl] at this

theorem whole_inj : Set.InjOn (D.whole R) ↑D.total := by
  have li := G.leaf_injective r
  -- the three kinds of values
  have inside {v} (h : v ∈ D.T) (hn : v ∉ D.ends) :
      D.whole R v ∈ D.T ∧ ∀ b, D.whole R v ≠ G.leaf r (D.p,b) := by
    rw [D.whole_in R h hn]
    obtain ⟨a,_,c⟩ := D.path.step v h hn
    exact ⟨a,fun b e => c (e ▸ mem_image_of_mem _ (mem_block.mpr ⟨rfl,mem_univ _⟩))⟩
  have io {v} (h : v ∈ D.T) (hn : v ∉ D.ends) {x : Label} (hx : x.1 ∉ D.J) :
      D.whole R v ≠ D.whole R (G.leaf r x) := by
    obtain ⟨a,b⟩ := inside h hn
    intro e
    rw [D.whole_out R hx] at e
    have bb := Laps.branch (G.fibres r) x (R.σ x.1)
    rcases (D.σ_cases R hx).2.1 with c|c
    · exact D.leaf_out (by rw [bb]; exact c) (e ▸ a)
    · exact b (move (G.fibres r) x (R.σ x.1)).2 (by
        rw [e]; exact congrArg (G.leaf r) (Prod.ext (bb.trans c) rfl))
  have ie {v} (h : v ∈ D.T) (hn : v ∉ D.ends) {x : Label} (hx : x ∈ D.Φ) :
      D.whole R v ≠ D.whole R (G.leaf r x) := by
    intro e
    rw [D.whole_end R hx] at e
    exact D.leaf_out (x := (D.q,see G r D.q x)) D.qJ (e ▸ (inside h hn).1)
  have eo {y : Label} (hy : y ∈ D.Φ) {x : Label} (hx : x.1 ∉ D.J) :
      D.whole R (G.leaf r y) ≠ D.whole R (G.leaf r x) := by
    intro e
    rw [D.whole_end R hy,D.whole_out R hx] at e
    have := (Prod.ext_iff.mp (li e)).1
    rw [Laps.branch] at this
    exact (D.σ_cases R hx).1 this.symm
  intro v hv w hw e
  rcases D.mem_total.mp hv with hv|⟨x,hx,rfl⟩ <;> rcases D.mem_total.mp hw with hw|⟨y,hy,rfl⟩
  · by_cases a : v ∈ D.ends <;> by_cases b : w ∈ D.ends
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      obtain ⟨y,hy,rfl⟩ := mem_image.mp b
      rw [D.whole_end R hx,D.whole_end R hy] at e
      have t : see G r D.q x = see G r D.q y := (Prod.ext_iff.mp (li e)).2
      rw [D.enter hx hy t]
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      exact (ie hw b hx e.symm).elim
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp b
      exact (ie hv a hy e).elim
    · rw [D.whole_in R hv a,D.whole_in R hw b] at e
      exact D.path.inj v hv a w hw b e
  · by_cases a : v ∈ D.ends
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      exact (eo hx hy e).elim
    · exact (io hv a hy e).elim
  · by_cases a : w ∈ D.ends
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp a
      exact (eo hy hx e.symm).elim
    · exact (io hw a hx e.symm).elim
  · rw [D.whole_out R hx,D.whole_out R hy] at e
    have e := li e
    have same : x.1 = y.1 := by
      obtain ⟨i,hi,ei⟩ := R.onto _ hx
      obtain ⟨j,hj,ej⟩ := R.onto _ hy
      have := (Prod.ext_iff.mp e).1
      rw [Laps.branch,Laps.branch,← ei,← ej,R.next i hi,R.next j hj] at this
      have := R.inj _ hi _ hj this
      rw [← ei,← ej]
      congr 1
      omega
    have h1 := matchAt (G.fibres r) ((G.fibres r).symm (step (G.fibres r) (D.σ_cases R hx).2.2))
    have h2 := matchAt (G.fibres r) ((G.fibres r).symm (step (G.fibres r) (D.σ_cases R hy).2.2))
    rw [← h1,← h2,e,same]

/-- A nonempty closed set meets every layer. -/
theorem meets {A : Finset V} (hA : A ⊆ D.total) (ne : A.Nonempty)
    (closed : ∀ v ∈ A, D.whole R v ∈ A) : ∀ i < R.m, ∃ a, G.leaf r (R.b i,a) ∈ A := by
  have m3 := R.three
  have up (i : ℕ) (hi : i + 1 < R.m) (h : ∃ a, G.leaf r (R.b i,a) ∈ A) :
      ∃ a, G.leaf r (R.b (i+1),a) ∈ A := by
    obtain ⟨a,ha⟩ := h
    have := closed _ ha
    rw [D.whole_out R (R.out i hi)] at this
    refine ⟨(move (G.fibres r) (R.b i,a) (R.σ (R.b i))).2,?_⟩
    rwa [show ((R.b (i+1),(move (G.fibres r) (R.b i,a) (R.σ (R.b i))).2) : Label) =
      move (G.fibres r) (R.b i,a) (R.σ (R.b i)) from
        Prod.ext (by rw [Laps.branch,R.next i hi]) rfl]
  have climb (i k : ℕ) (hk : i + k < R.m) (h : ∃ a, G.leaf r (R.b i,a) ∈ A) :
      ∃ a, G.leaf r (R.b (i+k),a) ∈ A := by
    induction k with
    | zero => exact h
    | succ k ih => exact up (i+k) (by omega) (ih (by omega))
  have start (h : (A ∩ D.T).Nonempty) : ∃ a, G.leaf r (R.b 0,a) ∈ A := by
    by_contra hno
    have noEnd : ∀ v ∈ A, v ∉ D.ends := by
      intro v hv he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      have := closed _ hv
      rw [D.whole_end R hx] at this
      exact hno ⟨_,by rw [R.first]; exact this⟩
    have := D.path.acyclic (A ∩ D.T) inter_subset_right (by
      intro v hv
      obtain ⟨v1,v2⟩ := mem_inter.mp hv
      have h1 := noEnd v v1
      have h2 := closed v v1
      rw [D.whole_in R v2 h1] at h2
      exact ⟨h1,mem_inter.mpr ⟨h2,(D.path.step v v2 h1).1⟩⟩)
    rw [this] at h
    exact not_nonempty_empty h
  have zero : ∃ a, G.leaf r (R.b 0,a) ∈ A := by
    obtain ⟨v,hv⟩ := ne
    rcases D.mem_total.mp (hA hv) with h|⟨⟨j,a⟩,hx,rfl⟩
    · exact start ⟨v,mem_inter.mpr ⟨hv,h⟩⟩
    · obtain ⟨i,hi,rfl⟩ := R.onto j hx
      obtain ⟨b,hb⟩ := climb i (R.m-1-i) (by omega) ⟨a,hv⟩
      rw [show i + (R.m-1-i) = R.m-1 by omega,R.last] at hb
      exact start ⟨_,mem_inter.mpr ⟨hb,D.p_mem b⟩⟩
  intro i hi
  have := climb 0 i (by omega) zero
  rwa [zero_add] at this

theorem cycles : ∃ L, System G D.total (D.whole R) L := by
  apply decompose
  · exact fun v hv => (D.whole_total R hv).1
  · exact fun v hv => (D.whole_total R hv).2
  · exact D.whole_inj R
  · intro v hv e
    have m3 := R.three
    have hs := D.meets R (A := {v,D.whole R v})
      (by
        intro w hw
        rcases mem_insert.mp hw with rfl|hw
        · exact hv
        · rw [mem_singleton.mp hw]; exact (D.whole_total R hv).1)
      ⟨v,mem_insert_self _ _⟩
      (by
        intro w hw
        rcases mem_insert.mp hw with rfl|hw
        · simp
        · rw [mem_singleton.mp hw,← e]; exact mem_insert_self _ _)
    obtain ⟨a,ha⟩ := hs 0 (by omega)
    obtain ⟨b,hb⟩ := hs 1 (by omega)
    obtain ⟨c,hc⟩ := hs 2 (by omega)
    have ne (i j : ℕ) (hi : i < R.m) (hj : j < R.m) (n : i ≠ j) (a b : Fin 56) :
        G.leaf r (R.b i,a) ≠ G.leaf r (R.b j,b) :=
      fun e => n (R.inj i hi j hj (Prod.ext_iff.mp (G.leaf_injective r e)).1)
    have three : #({G.leaf r (R.b 0,a),G.leaf r (R.b 1,b),G.leaf r (R.b 2,c)} : Finset V) = 3 :=
      card_eq_three.mpr ⟨_,_,_,ne 0 1 (by omega) (by omega) (by omega) a b,
        ne 0 2 (by omega) (by omega) (by omega) a c,ne 1 2 (by omega) (by omega) (by omega) b c,rfl⟩
    have sub : ({G.leaf r (R.b 0,a),G.leaf r (R.b 1,b),G.leaf r (R.b 2,c)} : Finset V) ⊆
        {v,D.whole R v} := by
      intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl <;> assumption
    have := card_le_card sub
    have := card_le_two (a := v) (b := D.whole R v)
    omega

end Detour
end
end MooreWindows.Short
