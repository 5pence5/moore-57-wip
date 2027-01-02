import MetricDimension.Moore

/-! The localization number of a Moore graph of diameter two and degree `k ≥ 5` is `k - 1`.

A robber moves on the graph. In each round we probe a set of vertices and learn the distance from
the robber to each of them. Then the robber stays or moves to a neighbour. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {V : Type*} [Fintype V] [DecidableEq V]

section Game
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The places in `Y` that give the same answers as `v` when `P` is probed. -/
noncomputable def cls (Y P : Finset V) (v : V) : Finset V :=
  Y.filter fun u => ∀ p ∈ P, G.dist u p = G.dist v p

/-- The places where the robber can be after one move from a place in `A`. -/
def cl (A : Finset V) : Finset V := univ.filter fun v => ∃ a ∈ A, v = a ∨ G.Adj v a

/-- `Win m Y`: a robber known to be in `Y` can be located with `m` probes in each round. There is a
probe set `P` such that, for every position `v` in `Y`, the answers leave one place, or the places
left and their neighbours are again a winning set. -/
inductive Win (m : ℕ) : Finset V → Prop
  | probe (Y P : Finset V) (hP : P.card ≤ m)
      (h : ∀ v ∈ Y, 1 < (cls G Y P v).card → Win m (cl G (cls G Y P v))) : Win m Y

/-- The numbers of probes with which a robber is always found. The localization number is the least. -/
def probeNumbers : Set ℕ := {m | Win G m univ}

end Game

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ}

lemma mem_cl {A : Finset V} {v : V} : v ∈ cl G A ↔ ∃ a ∈ A, v = a ∨ G.Adj v a := by simp [cl]

lemma cl_mono {A B : Finset V} (h : A ⊆ B) : cl G A ⊆ cl G B := fun v hv => by
  obtain ⟨a, ha, hv⟩ := mem_cl.mp hv
  exact mem_cl.mpr ⟨a, h ha, hv⟩

lemma cls_mono {Y Z P : Finset V} (h : Z ⊆ Y) (v : V) : cls G Z P v ⊆ cls G Y P v :=
  Finset.filter_subset_filter _ h

lemma Win.mono {Y : Finset V} (h : Win G m Y) : ∀ Z ⊆ Y, Win G m Z := by
  induction h with
  | probe Y P hP _ ih =>
    intro Z hZ
    refine .probe Z P hP fun v hv hc => ?_
    exact ih v (hZ hv) (hc.trans_le (Finset.card_le_card (cls_mono hZ v))) _ (cl_mono (cls_mono hZ v))

/-- Nothing is left to do for `A`, or the next round wins. -/
def Good (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (A : Finset V) : Prop :=
  1 < A.card → Win G m (cl G A)

lemma Good.mono {A B : Finset V} (h : Good G m B) (hAB : A ⊆ B) : Good G m A := fun hc =>
  (h (hc.trans_le (Finset.card_le_card hAB))).mono _ (cl_mono hAB)

lemma good_one {A : Finset V} (h : A.card ≤ 1) : Good G m A := fun hc => by omega

lemma good_sub {A : Finset V} {v : V} (h : ∀ u ∈ A, u = v) : Good G m A :=
  good_one (Finset.card_le_one.mpr fun a ha b hb => (h a ha).trans (h b hb).symm)

namespace IsMoore
variable (h : IsMoore G k)
include h

lemma nbr_card (v : V) : (G.neighborFinset v).card = k := by
  rw [G.card_neighborFinset_eq_degree]; exact h.regular v

lemma dist_pos {a b : V} (hab : a ≠ b) : G.dist a b ≠ 0 := by
  by_cases e : G.Adj a b
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr e]; omega
  · rw [dist_eq_two h.diamTwo hab e]; omega

lemma cls_mem {Y P : Finset V} {u v : V} (hu : u ∈ cls G Y P v) (hv : v ∈ P) : u = v := by
  by_contra hne
  have := (mem_filter.mp hu).2 v hv
  rw [SimpleGraph.dist_self] at this
  exact h.dist_pos hne this

lemma cls_mem' {Y P : Finset V} {u v : V} (hu : u ∈ cls G Y P v) (hv : u ∈ P) : u = v := by
  by_contra hne
  have := (mem_filter.mp hu).2 u hv
  rw [SimpleGraph.dist_self] at this
  exact h.dist_pos (Ne.symm hne) this.symm

omit h in
lemma cls_adj {Y P : Finset V} {u v p : V} (hu : u ∈ cls G Y P v) (hp : p ∈ P) :
    G.Adj u p ↔ G.Adj v p := by
  rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, (mem_filter.mp hu).2 p hp]

/-- Each member of `B` is equal or adjacent to at most one neighbour of `q`. -/
lemma few {q : V} {A B : Finset V} (hq : q ∉ B)
    (hA : ∀ u ∈ A, G.Adj u q ∧ ∃ x ∈ B, u = x ∨ G.Adj u x) : A.card ≤ B.card := by
  have : ∀ u ∈ A, ∃ x, x ∈ B ∧ (u = x ∨ G.Adj u x) := fun u hu => (hA u hu).2
  choose! f f1 f2 using this
  refine Finset.card_le_card_of_injOn f (fun u hu => f1 u hu) fun u hu v hv e => ?_
  have a := (hA u hu).1
  have b := (hA v hv).1
  have hne : f u ≠ q := fun k => hq (k ▸ f1 u hu)
  have e1 := f2 u hu
  have e2 := f2 v hv
  rw [← e] at e2
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  · rw [e1, ← e2]
  · exact (h.tri e2 b (e1 ▸ a)).elim
  · exact (h.tri e1 a (e2 ▸ b)).elim
  · exact h.uniq hne e1.symm a.symm e2.symm b.symm

/-- Probing all neighbours of `y` except `c`. -/
lemma hub (hk : 3 ≤ k) {y c : V} (hc : G.Adj y c) {Y : Finset V}
    (H1 : ∀ q, G.Adj y q → q ≠ c → Good G (k - 1) (((G.neighborFinset q).erase y) ∩ Y))
    (H2 : Good G (k - 1) (insert c (((G.neighborFinset c).erase y) ∩ Y))) : Win G (k - 1) Y := by
  let P := (G.neighborFinset y).erase c
  have hP : ∀ p, p ∈ P ↔ p ≠ c ∧ G.Adj y p := fun p => by simp [P]
  have cP : P.card = k - 1 := by
    rw [Finset.card_erase_of_mem (by simpa using hc), h.nbr_card]
  obtain ⟨p1, hp1, p2, hp2, hpp⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have isy : ∀ v, G.Adj v p1 → G.Adj v p2 → v = y := fun v h1 h2 =>
    h.uniq hpp h1.symm h2.symm ((hP _).mp hp1).2.symm ((hP _).mp hp2).2.symm
  refine .probe Y P cP.le fun v hv => ?_
  change Good G (k - 1) _
  by_cases vP : v ∈ P
  · exact good_sub fun u hu => h.cls_mem hu vP
  by_cases vy : v = y
  · refine good_sub (v := y) fun u hu => isy u ?_ ?_
    · rw [cls_adj hu hp1, vy]; exact ((hP _).mp hp1).2
    · rw [cls_adj hu hp2, vy]; exact ((hP _).mp hp2).2
  have uy : ∀ u ∈ cls G Y P v, u ≠ y := fun u hu e => vy (isy v
    (by rw [← cls_adj hu hp1, e]; exact ((hP _).mp hp1).2)
    (by rw [← cls_adj hu hp2, e]; exact ((hP _).mp hp2).2))
  by_cases hq : ∃ q ∈ P, G.Adj v q
  · obtain ⟨q, qP, vq⟩ := hq
    refine (H1 q ((hP q).mp qP).2 ((hP q).mp qP).1).mono fun u hu => ?_
    have := (cls_adj hu qP).mpr vq
    simp only [mem_inter, mem_erase, SimpleGraph.mem_neighborFinset]
    exact ⟨⟨uy u hu, this.symm⟩, (mem_filter.mp hu).1⟩
  · push Not at hq
    refine H2.mono fun u hu => ?_
    have no : ∀ q, G.Adj y q → G.Adj u q → q = c := fun q yq uq => by
      by_contra hne
      have qP := (hP q).mpr ⟨hne, yq⟩
      exact hq q qP ((cls_adj hu qP).mp uq)
    have uP : u ∉ P := fun k => vP (h.cls_mem' hu k ▸ k)
    by_cases uc : u = c
    · simp [uc]
    have yu : ¬ G.Adj y u := fun k => uP ((hP u).mpr ⟨uc, k⟩)
    obtain ⟨q, q1, q2⟩ := h.diamTwo y u (Ne.symm (uy u hu)) yu
    have := no q q1 q2
    subst this
    simp only [mem_insert, mem_inter, mem_erase, SimpleGraph.mem_neighborFinset]
    exact .inr ⟨⟨uy u hu, q2.symm⟩, (mem_filter.mp hu).1⟩

/-- Two places at distance two are decided in one round. -/
lemma two (hk : 5 ≤ k) {a b w : V} (hab : a ≠ b) (aw : G.Adj a w) (bw : G.Adj b w) :
    Good G (k - 1) {a, b} := by
  intro _
  have nab : ¬ G.Adj a b := fun e => h.tri e aw bw
  have cA : ((G.neighborFinset a).erase w).card = k - 1 := by
    rw [Finset.card_erase_of_mem (by simpa using aw), h.nbr_card]
  have cB : ((G.neighborFinset b).erase w).card = k - 1 := by
    rw [Finset.card_erase_of_mem (by simpa using bw), h.nbr_card]
  obtain ⟨x1, hx1, x2, hx2, hxx⟩ := Finset.one_lt_card.mp
    (by omega : 1 < ((G.neighborFinset a).erase w).card)
  simp only [mem_erase, SimpleGraph.mem_neighborFinset] at hx1 hx2
  -- a neighbour of `a` other than `w` has a partner next to `b`
  have mate : ∀ x, x ≠ w → G.Adj a x → ∃ y, G.Adj x y ∧ G.Adj b y ∧ y ≠ w ∧ y ≠ a := by
    intro x xw ax
    have xb : x ≠ b := fun e => nab (e ▸ ax)
    have nxb : ¬ G.Adj x b := fun e => xw (h.uniq hab ax e.symm aw bw)
    obtain ⟨y, h1, h2⟩ := h.diamTwo x b xb nxb
    exact ⟨y, h1, h2, fun e => h.tri ax aw (e ▸ h1), fun e => nab (e ▸ h2).symm⟩
  obtain ⟨y1, xy1, by1, yw1, ya1⟩ := mate x1 hx1.1 hx1.2
  obtain ⟨y2, xy2, by2, yw2, ya2⟩ := mate x2 hx2.1 hx2.2
  have sep : ∀ x x' y, G.Adj a x → G.Adj a x' → y ≠ a → G.Adj x y → G.Adj x' y → x = x' :=
    fun x x' y h1 h2 h3 h4 h5 => h.uniq (Ne.symm h3) h1 h4.symm h2 h5.symm
  have yy : y1 ≠ y2 := fun e => hxx (sep x1 x2 y1 hx1.2 hx2.2 ya1 xy1 (e ▸ xy2))
  let R := (((G.neighborFinset b).erase w).erase y1).erase y2
  have hR : ∀ y, y ∈ R ↔ y ≠ y2 ∧ y ≠ y1 ∧ y ≠ w ∧ G.Adj b y := fun y => by simp [R]
  have cR : R.card = k - 1 - 1 - 1 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, cB]
    · simp [yw1, by1]
    · simp [yy.symm, yw2, by2]
  obtain ⟨r1, hr1, r2, hr2, hrr⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
  let P := insert x1 (insert x2 R)
  have cP : P.card ≤ k - 1 := by
    have := Finset.card_insert_le x1 (insert x2 R)
    have := Finset.card_insert_le x2 R
    simp only [P]; omega
  have p1 : x1 ∈ P := by simp [P]
  have p2 : x2 ∈ P := by simp [P]
  have pR : ∀ r ∈ R, r ∈ P := fun r hr => by simp [P, hr]
  have isa : ∀ v, G.Adj v x1 → G.Adj v x2 → v = a := fun v e1 e2 =>
    h.uniq hxx e1.symm e2.symm hx1.2.symm hx2.2.symm
  have isb : ∀ v, G.Adj v r1 → G.Adj v r2 → v = b := fun v e1 e2 =>
    h.uniq hrr e1.symm e2.symm ((hR _).mp hr1).2.2.2.symm ((hR _).mp hr2).2.2.2.symm
  have bR : ∀ r ∈ R, G.Adj b r := fun r hr => ((hR r).mp hr).2.2.2
  refine .probe _ P cP fun v hv => ?_
  change Good G (k - 1) _
  refine good_one (Finset.card_le_one.mpr ?_)
  -- it is enough to recognise each place from its answers
  have key : ∀ v ∈ cl G {a, b}, ∀ u ∈ cl G {a, b}, (∀ p ∈ P, (G.Adj u p ↔ G.Adj v p)) →
      v ∉ P → u ∉ P → u = v := by
    intro v hv u hu e vP uP
    by_cases va : v = a
    · subst va; exact isa u ((e x1 p1).mpr hx1.2) ((e x2 p2).mpr hx2.2)
    by_cases vb : v = b
    · subst vb; exact isb u ((e r1 (pR _ hr1)).mpr (bR _ hr1)) ((e r2 (pR _ hr2)).mpr (bR _ hr2))
    by_cases ua : u = a
    · subst ua; exact (isa v ((e x1 p1).mp hx1.2) ((e x2 p2).mp hx2.2)).symm
    by_cases ub : u = b
    · subst ub
      exact (isb v ((e r1 (pR _ hr1)).mp (bR _ hr1)) ((e r2 (pR _ hr2)).mp (bR _ hr2))).symm
    -- the remaining places: each has its own code
    have kind : ∀ z ∈ cl G {a, b}, z ∉ P → z ≠ a → z ≠ b → (z = w ∧ ∀ p ∈ P, ¬ G.Adj z p) ∨
        (G.Adj a z ∧ ∃ r ∈ R, G.Adj z r) ∨ (z = y1 ∧ G.Adj z x1) ∨ (z = y2 ∧ G.Adj z x2) := by
      intro z hz zP za zb
      obtain ⟨t, ht, hzt⟩ := mem_cl.mp hz
      have wno : ∀ p ∈ P, ¬ G.Adj w p := fun p hp wp => by
        simp only [P, mem_insert] at hp
        rcases hp with rfl | rfl | hp
        · exact h.tri aw hx1.2 wp
        · exact h.tri aw hx2.2 wp
        · exact h.tri bw (bR p hp) wp
      by_cases zw : z = w
      · exact .inl ⟨zw, fun p hp => zw ▸ wno p hp⟩
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · have az : G.Adj t z := (hzt.resolve_left za).symm
        obtain ⟨y, zy, by', yw, ya⟩ := mate z zw az
        refine .inr (.inl ⟨az, y, (hR y).mpr ⟨fun k => ?_, fun k => ?_, yw, by'⟩, zy⟩)
        · subst k; exact zP (sep z x2 y az hx2.2 ya zy xy2 ▸ p2)
        · subst k; exact zP (sep z x1 y az hx1.2 ya zy xy1 ▸ p1)
      · have bz : G.Adj t z := (hzt.resolve_left zb).symm
        by_cases e1 : z = y1
        · exact .inr (.inr (.inl ⟨e1, e1 ▸ xy1.symm⟩))
        by_cases e2 : z = y2
        · exact .inr (.inr (.inr ⟨e2, e2 ▸ xy2.symm⟩))
        exact (zP (pR z ((hR z).mpr ⟨e2, e1, zw, bz⟩))).elim
    have cross : ∀ r ∈ R, ∀ y, G.Adj b y → ¬ G.Adj y r := fun r hr y by' yr => h.tri by' (bR r hr) yr
    have x12 : ¬ G.Adj y1 x2 := fun e' => hxx (sep x1 x2 y1 hx1.2 hx2.2 ya1 xy1 e'.symm)
    have x21 : ¬ G.Adj y2 x1 := fun e' => hxx (sep x1 x2 y2 hx1.2 hx2.2 ya2 e'.symm xy2)
    rcases kind v hv vP va vb with ⟨v1, v2⟩ | ⟨v1, r, v2, v3⟩ | ⟨v1, v2⟩ | ⟨v1, v2⟩ <;>
    rcases kind u hu uP ua ub with ⟨u1, u2⟩ | ⟨u1, r', u2, u3⟩ | ⟨u1, u2⟩ | ⟨u1, u2⟩
    · rw [v1, u1]
    · exact (v2 r' (pR _ u2) ((e r' (pR _ u2)).mp u3)).elim
    · exact (v2 x1 p1 ((e x1 p1).mp u2)).elim
    · exact (v2 x2 p2 ((e x2 p2).mp u2)).elim
    · exact (u2 r (pR _ v2) ((e r (pR _ v2)).mpr v3)).elim
    · exact sep u v r u1 v1 (fun k => nab (k ▸ bR r v2).symm) ((e r (pR _ v2)).mpr v3) v3
    · exact (cross r v2 u (u1 ▸ by1) ((e r (pR _ v2)).mpr v3)).elim
    · exact (cross r v2 u (u1 ▸ by2) ((e r (pR _ v2)).mpr v3)).elim
    · exact (u2 x1 p1 ((e x1 p1).mpr v2)).elim
    · exact (cross r' u2 v (v1 ▸ by1) ((e r' (pR _ u2)).mp u3)).elim
    · rw [v1, u1]
    · exact (x12 (v1 ▸ (e x2 p2).mp u2)).elim
    · exact (u2 x2 p2 ((e x2 p2).mpr v2)).elim
    · exact (cross r' u2 v (v1 ▸ by2) ((e r' (pR _ u2)).mp u3)).elim
    · exact (x21 (v1 ▸ (e x1 p1).mp u2)).elim
    · rw [v1, u1]
  have all : ∀ u ∈ cls G (cl G {a, b}) P v, u = v := fun u hu => by
    by_cases vP : v ∈ P
    · exact h.cls_mem hu vP
    by_cases uP : u ∈ P
    · exact h.cls_mem' hu uP
    exact key v hv u (mem_filter.mp hu).1 (fun p hp => cls_adj hu hp) vP uP
  exact fun s hs t ht => (all s hs).trans (all t ht).symm

/-- A set of neighbours of `c`, and at most one further place. -/
def StarGood (G : SimpleGraph V) [DecidableRel G.Adj] (k r : ℕ) : Prop :=
  ∀ (c : V) (L U : Finset V), (∀ l ∈ L, G.Adj c l) → U.card ≤ 1 → L.card + U.card ≤ r →
    (∀ u ∈ U, u ≠ c ∧ ¬ G.Adj c u ∧ ∀ l ∈ L, ¬ G.Adj l u) → Good G (k - 1) (L ∪ U)

/-- A vertex and at most `r` of its neighbours. -/
def CentreGood (G : SimpleGraph V) [DecidableRel G.Adj] (k r : ℕ) : Prop :=
  ∀ (p : V) (X : Finset V), (∀ x ∈ X, G.Adj p x) → X.card ≤ r → Good G (k - 1) (insert p X)

omit h in
lemma star_only {r : ℕ} (H : StarGood G k r) {c : V} {L : Finset V} (hL : ∀ l ∈ L, G.Adj c l)
    (hr : L.card ≤ r) : Good G (k - 1) L := by
  have := H c L ∅ hL (by simp) (by simpa using hr) (by simp)
  rwa [Finset.union_empty] at this

lemma star_step (hk : 3 ≤ k) {r : ℕ} (HS : StarGood G k r) (HC : CentreGood G k r) :
    StarGood G k (r + 1) := by
  intro c L U hL hU hr hu
  rcases L.eq_empty_or_nonempty with rfl | ⟨y, yL⟩
  · exact good_one (by simpa using hU)
  intro _
  have cy := hL y yL
  have yB : y ∈ L ∪ U := mem_union_left _ yL
  have cB : ((L ∪ U).erase y).card ≤ r := by
    rw [Finset.card_erase_of_mem yB]
    have := Finset.card_union_le L U; omega
  have own : ∀ q z, G.Adj y q → z ∈ ((G.neighborFinset q).erase y) ∩ cl G (L ∪ U) →
      G.Adj z q ∧ ∃ x ∈ (L ∪ U).erase y, z = x ∨ G.Adj z x := by
    intro q z yq hz
    simp only [mem_inter, mem_erase, SimpleGraph.mem_neighborFinset] at hz
    obtain ⟨⟨zy, qz⟩, hz⟩ := hz
    obtain ⟨x, hx, hzx⟩ := mem_cl.mp hz
    refine ⟨qz.symm, x, mem_erase.mpr ⟨fun e => ?_, hx⟩, hzx⟩
    subst e
    exact h.tri (hzx.resolve_left zy) qz.symm yq
  refine h.hub hk cy.symm (fun q yq qc => ?_) ?_
  · refine star_only HS (c := q) (fun l hl => ((own q l yq hl).1).symm) ((h.few ?_ (own q · yq)).trans cB)
    intro hq
    rcases mem_union.mp (Finset.mem_of_mem_erase hq) with e | e
    · exact h.tri cy (hL q e) yq
    · exact (hu q e).2.2 y yL yq
  · refine HC c _ (fun l hl => ((own c l cy.symm hl).1).symm) ((h.few ?_ (own c · cy.symm)).trans cB)
    intro hq
    rcases mem_union.mp (Finset.mem_of_mem_erase hq) with e | e
    · exact (hL c e).ne rfl
    · exact (hu c e).1 rfl

lemma centre_step (hk : 5 ≤ k) {r : ℕ} (hr : r + 1 ≤ k) (HS : StarGood G k r) :
    CentreGood G k r := by
  intro p X hX cX
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, xX⟩
  · exact good_one (by simp)
  intro _
  have px := hX x xX
  obtain ⟨u, hu, uX⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by rw [h.nbr_card]; omega : X.card < (G.neighborFinset p).card)
  have pu : G.Adj p u := by simpa using hu
  obtain ⟨w, hw, wp⟩ := Finset.exists_mem_ne
    (by rw [h.nbr_card]; omega : 1 < (G.neighborFinset u).card) p
  have uw : G.Adj u w := by simpa using hw
  have ux : u ≠ x := fun e => uX (e ▸ xX)
  have npw : ¬ G.Adj p w := fun e => h.tri e pu uw.symm
  have hub_u : ∀ z, G.Adj p z → G.Adj w z → z = u := fun z h1 h2 => h.uniq (Ne.symm wp) h1 h2 pu uw.symm
  have nwx : ¬ G.Adj w x := fun e => ux (hub_u x px e).symm
  have wx : w ≠ x := fun e => npw (e ▸ px)
  obtain ⟨q1, wq, xq⟩ := h.diamTwo w x wx nwx
  have uq : u ≠ q1 := fun e => h.tri px pu (e ▸ xq)
  have pq : p ≠ q1 := fun e => npw (e ▸ wq).symm
  have npq : ¬ G.Adj p q1 := fun e => h.tri px e xq
  let N := ((G.neighborFinset w).erase u).erase q1
  have hN : ∀ q, q ∈ N ↔ q ≠ q1 ∧ q ≠ u ∧ G.Adj w q := fun q => by simp [N]
  have cN : N.card = k - 1 - 1 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, h.nbr_card]
    · simpa using uw.symm
    · simp [uq.symm, wq]
  have cP : (insert x N).card ≤ k - 1 := by
    have := Finset.card_insert_le x N; omega
  have xP : x ∈ insert x N := Finset.mem_insert_self _ _
  have cE : ((insert p X).erase x).card ≤ r := by
    rw [Finset.card_erase_of_mem (by simp [xX])]
    have := Finset.card_insert_le p X; omega
  set Y := cl G (insert p X) with hY
  have wY : w ∉ Y := fun k => by
    obtain ⟨t, ht, e⟩ := mem_cl.mp k
    rcases mem_insert.mp ht with rfl | ht
    · exact e.elim wp fun e => npw e.symm
    · rcases e with rfl | e
      · exact npw (hX _ ht)
      · exact uX (hub_u t (hX t ht) e ▸ ht)
  -- a place next to `u` is next to `x`
  have next_u : ∀ z ∈ Y, G.Adj z u → G.Adj z x := fun z hz zu => by
    obtain ⟨t, ht, e⟩ := mem_cl.mp hz
    rcases mem_insert.mp ht with rfl | ht
    · rcases e with rfl | e
      · exact px
      · exact (h.tri e zu pu).elim
    · rcases e with rfl | e
      · exact (h.tri (hX z ht) pu zu).elim
      · have tu : t ≠ u := fun e => uX (e ▸ ht)
        rw [h.uniq tu e.symm zu.symm (hX t ht).symm pu.symm]; exact px
  refine .probe Y (insert x N) cP fun v hv => ?_
  change Good G (k - 1) _
  by_cases vP : v ∈ insert x N
  · exact good_sub fun z hz => h.cls_mem hz vP
  have out : ∀ z ∈ cls G Y (insert x N) v, z ∉ insert x N := fun z hz k =>
    vP (h.cls_mem' hz k ▸ k)
  have inY : ∀ z ∈ cls G Y (insert x N) v, z ∈ Y := fun z hz => (mem_filter.mp hz).1
  by_cases hq : ∃ q ∈ N, G.Adj v q
  · obtain ⟨q, qN, vq⟩ := hq
    have hqN := (hN q).mp qN
    have qP : q ∈ insert x N := mem_insert_of_mem qN
    have xq' : x ≠ q := fun e => nwx (e ▸ hqN.2.2)
    by_cases vx : G.Adj v x
    · exact good_sub fun z hz => h.uniq xq' ((cls_adj hz xP).mpr vx).symm
        ((cls_adj hz qP).mpr vq).symm vx.symm vq.symm
    · have own : ∀ z ∈ cls G Y (insert x N) v, G.Adj z q ∧
          ∃ t ∈ (insert p X).erase x, z = t ∨ G.Adj z t := fun z hz => by
        refine ⟨(cls_adj hz qP).mpr vq, ?_⟩
        obtain ⟨t, ht, e⟩ := mem_cl.mp (inY z hz)
        refine ⟨t, mem_erase.mpr ⟨fun k => ?_, ht⟩, e⟩
        subst k
        rcases e with rfl | e
        · exact out _ hz xP
        · exact vx ((cls_adj hz xP).mp e)
      refine star_only HS (c := q) (fun l hl => (own l hl).1.symm) ((h.few ?_ own).trans cE)
      intro hq
      rcases mem_insert.mp (Finset.mem_of_mem_erase hq) with rfl | hq
      · exact npw hqN.2.2.symm
      · exact hqN.2.1 (hub_u q (hX q hq) hqN.2.2)
  · push Not at hq
    have no : ∀ z ∈ cls G Y (insert x N) v, ∀ q, G.Adj w q → G.Adj z q → q = q1 ∨ q = u := by
      intro z hz q wq' zq
      by_contra hh
      push Not at hh
      have qN := (hN q).mpr ⟨hh.1, hh.2, wq'⟩
      exact hq q qN ((cls_adj hz (mem_insert_of_mem qN)).mp zq)
    have shape : ∀ z ∈ cls G Y (insert x N) v, z = q1 ∨ z = u ∨ G.Adj z q1 ∨ G.Adj z u := by
      intro z hz
      by_cases wz : G.Adj w z
      · by_contra hh
        push Not at hh
        exact out z hz (mem_insert_of_mem ((hN z).mpr ⟨hh.1, hh.2.1, wz⟩))
      · obtain ⟨q, e1, e2⟩ := h.diamTwo w z (fun e => wY (e ▸ inY z hz)) wz
        rcases no z hz q e1 e2 with rfl | rfl
        · exact .inr (.inr (.inl e2))
        · exact .inr (.inr (.inr e2))
    by_cases vx : G.Adj v x
    · refine (h.two hk pq px xq.symm).mono fun z hz => ?_
      have zx := (cls_adj hz xP).mpr vx
      rw [mem_insert, mem_singleton]
      rcases shape z hz with e | e | e | e
      · exact .inr e
      · exact (h.tri pu px (e ▸ zx)).elim
      · exact (h.tri zx e xq).elim
      · exact .inl (h.uniq ux e.symm zx.symm pu.symm px.symm)
    · have nx : ∀ z ∈ cls G Y (insert x N) v, ¬ G.Adj z x := fun z hz e => vx ((cls_adj hz xP).mp e)
      let L := (cls G Y (insert x N) v).filter fun z => G.Adj z q1
      have own : ∀ z ∈ L, G.Adj z q1 ∧ ∃ t ∈ X.erase x, z = t ∨ G.Adj z t := fun z hz => by
        obtain ⟨hz, zq⟩ := mem_filter.mp hz
        refine ⟨zq, ?_⟩
        obtain ⟨t, ht, e⟩ := mem_cl.mp (inY z hz)
        have tx : t ≠ x := fun k => by
          subst k
          rcases e with rfl | e
          · exact out _ hz xP
          · exact nx z hz e
        rcases mem_insert.mp ht with rfl | ht
        · rcases e with rfl | e
          · exact (nx _ hz px).elim
          · exact (out z hz (h.uniq pq e.symm zq.symm px xq.symm ▸ xP)).elim
        · exact ⟨t, mem_erase.mpr ⟨tx, ht⟩, e⟩
      have cL : L.card + 1 ≤ r := by
        have := h.few (fun k => npq (hX _ (Finset.mem_of_mem_erase k))) own
        rw [Finset.card_erase_of_mem xX] at this
        have : 0 < X.card := Finset.card_pos.mpr ⟨x, xX⟩
        omega
      refine (HS q1 L {u} (fun l hl => (own l hl).1.symm) (by simp) (by simpa using cL) ?_).mono ?_
      · intro z hz
        rw [mem_singleton] at hz
        subst hz
        refine ⟨uq, fun e => h.tri wq uw.symm e, fun l hl e => ?_⟩
        have hl := (mem_filter.mp hl).1
        exact nx l hl (next_u l (inY l hl) e)
      · intro z hz
        rcases shape z hz with e | e | e | e
        · exact (nx z hz (e ▸ xq.symm)).elim
        · simp [e]
        · exact mem_union_left _ (mem_filter.mpr ⟨hz, e⟩)
        · exact (nx z hz (next_u z (inY z hz) e)).elim

lemma all_good (hk : 5 ≤ k) : ∀ r, r + 1 ≤ k → StarGood G k r ∧ CentreGood G k r
  | 0, hr => by
    have S0 : StarGood G k 0 := fun c L U _ _ hr _ => good_one (by
      have := Finset.card_union_le L U; omega)
    exact ⟨S0, h.centre_step hk hr S0⟩
  | r + 1, hr => by
    obtain ⟨a, b⟩ := all_good hk r (by omega)
    have S1 := h.star_step (by omega) a b
    exact ⟨S1, h.centre_step hk hr S1⟩

/-- **The strategy.** With `k - 1` probes in each round the robber is always found. -/
theorem win (hk : 5 ≤ k) : Win G (k - 1) univ := by
  obtain ⟨HS, HC⟩ := h.all_good hk (k - 1) (by omega)
  have ne : 0 < Fintype.card V := by rw [h.card]; positivity
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp ne
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [h.nbr_card]; omega : 0 < (G.neighborFinset y).card)
  have yc : G.Adj y c := by simpa using hc
  have size : ∀ q, G.Adj y q → (((G.neighborFinset q).erase y) ∩ univ).card ≤ k - 1 := fun q yq => by
    rw [Finset.inter_univ, Finset.card_erase_of_mem (by simpa using yq.symm), h.nbr_card]
  exact h.hub (by omega) yc
    (fun q yq _ => star_only HS (c := q) (fun l hl => by simp at hl; exact hl.2) (size q yq))
    (HC c _ (fun l hl => by simp at hl; exact hl.2) (size c yc))

/-- With at most `k - 2` probes the robber always has two places that look the same. -/
theorem evade (hm : m + 2 ≤ k) {Y : Finset V} (hw : Win G m Y) : ∀ a, cl G {a} ⊆ Y → False := by
  induction hw with
  | probe Y P hP _ ih =>
    intro a ha
    let K := (G.neighborFinset a).filter fun u => ∃ p ∈ P.erase a, u = p ∨ G.Adj u p
    have cK : K.card ≤ m := by
      have := h.few (q := a) (A := K) (B := P.erase a) (by simp) fun u hu => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hu
        have h1 : G.Adj a u := by simpa using h1
        exact ⟨h1.symm, h2⟩
      exact this.trans ((Finset.card_le_card (Finset.erase_subset _ _)).trans hP)
    have e : (G.neighborFinset a \ K).card + K.card = (G.neighborFinset a).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    rw [h.nbr_card] at e
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (G.neighborFinset a \ K).card)
    have val : ∀ z ∈ G.neighborFinset a \ K, ∀ p ∈ P, G.dist z p = if p = a then 1 else 2 := by
      intro z hz p hp
      obtain ⟨z1, z2⟩ := mem_sdiff.mp hz
      have az : G.Adj a z := by simpa using z1
      by_cases pa : p = a
      · subst pa; simpa using az.symm
      · rw [ite_eq_right pa]
        have := fun k => z2 (mem_filter.mpr ⟨z1, p, mem_erase.mpr ⟨pa, hp⟩, k⟩)
        exact dist_eq_two h.diamTwo (fun e => this (.inl e)) fun e => this (.inr e)
    have inY : ∀ z ∈ G.neighborFinset a \ K, z ∈ Y := fun z hz => ha (mem_cl.mpr ⟨a, by simp,
      .inr (by have := (mem_sdiff.mp hz).1; simp at this; exact this.symm)⟩)
    have mem : ∀ z ∈ G.neighborFinset a \ K, z ∈ cls G Y P v := fun z hz =>
      mem_filter.mpr ⟨inY z hz, fun p hp => by rw [val z hz p hp, val v hv p hp]⟩
    exact ih v (inY v hv) (Finset.one_lt_card.mpr ⟨u, mem u hu, v, mem v hv, huv⟩) v
      (cl_mono (Finset.singleton_subset_iff.mpr (mem v hv)))

/-- **Theorem.** The localization number of a Moore graph of diameter two and degree `k ≥ 5` is
`k - 1`. -/
theorem localization (hk : 5 ≤ k) : IsLeast (probeNumbers G) (k - 1) := by
  refine ⟨h.win hk, fun m hm => ?_⟩
  by_contra hlt
  have ne : 0 < Fintype.card V := by rw [h.card]; positivity
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp ne
  exact h.evade (m := m) (by omega) hm y (Finset.subset_univ _)

end IsMoore

/-- The Hoffman-Singleton graph: every Moore graph of degree 7 has localization number 6. -/
theorem localization_7 (h : IsMoore G 7) : IsLeast (probeNumbers G) 6 := h.localization (by norm_num)

/-- A Moore graph of degree 57 would have localization number 56. -/
theorem localization_57 (h : IsMoore G 57) : IsLeast (probeNumbers G) 56 :=
  h.localization (by norm_num)

end MetricDimension
