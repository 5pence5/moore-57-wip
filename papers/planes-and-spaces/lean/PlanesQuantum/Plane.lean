import PlanesQuantum.Magic
import PlanesQuantum.Rows

/-! Moving quadruples through perspectivities, and commutation of all entries. -/

open Finset

variable {V V' : Type*} [Fintype V] [Fintype V'] [DecidableEq V] [DecidableEq V']
variable {A : Type*} [CStarAlgebra A]

/-- `G` looks like the incidence graph of a projective plane: two colours, every edge joins
different colours, two vertices of one colour have exactly one common neighbour. -/
structure PlaneGraph (G : SimpleGraph V) where
  col : V → Bool
  bip : ∀ x y, G.Adj x y → col x ≠ col y
  ex : ∀ x y, x ≠ y → col x = col y → ∃ z, G.Adj z x ∧ G.Adj z y
  uniq : ∀ x y z w, x ≠ y → G.Adj z x → G.Adj z y → G.Adj w x → G.Adj w y → z = w

/-- One perspectivity on quadruples: `v` and `o` have different colours and are not adjacent,
and the `i`-th neighbour of `v` is sent to the neighbour of `o` adjacent to it. -/
def PlaneGraph.Step {G : SimpleGraph V} (P : PlaneGraph G) (s t : V × (Fin 4 → V)) : Prop :=
  ¬ G.Adj s.1 t.1 ∧ P.col s.1 ≠ P.col t.1 ∧
    ∀ i, G.Adj (s.2 i) s.1 ∧ G.Adj (t.2 i) t.1 ∧ G.Adj (t.2 i) (s.2 i)

namespace PlaneGraph
variable {G : SimpleGraph V} (P : PlaneGraph G)

open Classical in
/-- The common neighbour of two vertices of one colour. -/
noncomputable def meet (x y : V) : V :=
  if h : x ≠ y ∧ P.col x = P.col y then (P.ex x y h.1 h.2).choose else x

theorem meet_spec {x y : V} (h : x ≠ y) (hc : P.col x = P.col y) :
    G.Adj (P.meet x y) x ∧ G.Adj (P.meet x y) y := by
  have hh : x ≠ y ∧ P.col x = P.col y := ⟨h, hc⟩
  rw [meet, dif_pos hh]; exact (P.ex x y hh.1 hh.2).choose_spec

theorem col_eq {x y z : V} (h1 : G.Adj x z) (h2 : P.col z ≠ P.col y) : P.col x = P.col y := by
  have := P.bip _ _ h1
  revert this h2
  cases P.col x <;> cases P.col y <;> cases P.col z <;> simp
end PlaneGraph

/-- Every vertex has a neighbour outside any two given vertices. -/
def PlaneGraph.Thick {G : SimpleGraph V} (_ : PlaneGraph G) : Prop :=
  ∀ v x y, ∃ z, G.Adj z v ∧ z ≠ x ∧ z ≠ y

/-- The neighbour `x` of `v` is sent to the neighbour `y` of `o`. -/
def Sends (G : SimpleGraph V) (v o x y : V) : Prop := G.Adj x v ∧ G.Adj y o ∧ G.Adj y x

namespace PlaneGraph
variable {G : SimpleGraph V} (P : PlaneGraph G)

/-- The two vertices of a perspectivity: different colours, not adjacent. -/
def Far (v o : V) : Prop := ¬ G.Adj v o ∧ P.col v ≠ P.col o

theorem Far.step {P : PlaneGraph G} {v o x1 x2 x3 x4 y1 y2 y3 y4 : V} (h : P.Far v o)
    (h1 : Sends G v o x1 y1) (h2 : Sends G v o x2 y2) (h3 : Sends G v o x3 y3)
    (h4 : Sends G v o x4 y4) : P.Step (v, ![x1, x2, x3, x4]) (o, ![y1, y2, y3, y4]) := by
  refine ⟨h.1, h.2, ?_⟩
  intro t; fin_cases t
  exacts [h1, h2, h3, h4]

/-- **Three-point lemma.** Four perspectivities fix the neighbours `i`, `m` of `v` and send
`j` to `j'`. -/
theorem three (ht : P.Thick) {v i m j j' : V} (hi : G.Adj i v) (hm : G.Adj m v) (hj : G.Adj j v)
    (hj' : G.Adj j' v) (ji : j ≠ i) (jm : j ≠ m) (ji' : j' ≠ i) (jm' : j' ≠ m) :
    ∃ o k o' a a' b n c q c', P.Far v o ∧ P.Far o k ∧ P.Far k o' ∧ P.Far o' v ∧
      (Sends G v o i a ∧ Sends G o k a i ∧ Sends G k o' i a' ∧ Sends G o' v a' i) ∧
      (Sends G v o m b ∧ Sends G o k b n ∧ Sends G k o' n b ∧ Sends G o' v b m) ∧
      (Sends G v o j c ∧ Sends G o k c q ∧ Sends G k o' q c' ∧ Sends G o' v c' j') := by
  have op : ∀ {x y}, G.Adj x y → P.col x = !P.col y := by
    intro x y h
    have := P.bip _ _ h
    revert this; cases P.col x <;> cases P.col y <;> simp
  -- two vertices with two common neighbours are equal
  have U : ∀ {x y z w}, G.Adj z x → G.Adj z y → G.Adj w x → G.Adj w y → z ≠ w → x = y := by
    intro x y z w h1 h2 h3 h4 h5
    by_contra h; exact h5 (P.uniq x y z w h h1 h2 h3 h4)
  obtain ⟨k, hk, kv, -⟩ := ht i v v
  obtain ⟨a0, ha0, a0i, -⟩ := ht v i i
  obtain ⟨b0, hb0, b0i, -⟩ := ht k i i
  have offk : ∀ {x}, G.Adj x v → x ≠ i → ¬ G.Adj x k := fun h1 h2 h3 =>
    kv (U h3 h1 hk.symm hi h2)
  have ab0 : a0 ≠ b0 := fun h => offk ha0 a0i (h ▸ hb0)
  obtain ⟨l, l1, l2⟩ := P.ex a0 b0 ab0 (by rw [op ha0, op hb0, op hk, op hi.symm])
  obtain ⟨o, ho, oa, ob⟩ := ht l a0 b0
  have lv : l ≠ v := by
    rintro rfl
    exact kv (U hb0 l2.symm hk.symm hi b0i)
  have lk : l ≠ k := by
    rintro rfl
    exact offk ha0 a0i l1.symm
  have ov : ¬ G.Adj o v := fun h => lv (U ho h l1.symm ha0 oa)
  have ok : ¬ G.Adj o k := fun h => lk (U ho h l2.symm hb0 ob)
  have cl : P.col l = P.col v := by rw [op l1, op ha0, Bool.not_not]
  have ck : P.col k = P.col v := by rw [op hk, op hi, Bool.not_not]
  have co : P.col o = !P.col v := by rw [op ho, cl]
  have offo : ∀ {x}, G.Adj x v → o ≠ x := fun h h1 => ov (h1 ▸ h)
  obtain ⟨a, a1, a2⟩ := P.ex o i (offo hi) (by rw [co, op hi])
  obtain ⟨b, b1, b2⟩ := P.ex o m (offo hm) (by rw [co, op hm])
  obtain ⟨c, c1, c2⟩ := P.ex o j (offo hj) (by rw [co, op hj])
  have nv : ∀ {x}, G.Adj x o → x ≠ v := fun h h1 => ov (h1 ▸ h.symm)
  have nk : ∀ {x}, G.Adj x o → x ≠ k := fun h h1 => ok (h1 ▸ h.symm)
  have cn : ∀ {x}, G.Adj x o → P.col x = P.col k := fun h => by rw [op h, co, ck, Bool.not_not]
  obtain ⟨n, n1, n2⟩ := P.ex b k (nk b1) (cn b1)
  obtain ⟨q, q1, q2⟩ := P.ex c k (nk c1) (cn c1)
  have qj : q ≠ j' := fun h => offk hj' ji' (h ▸ q2)
  obtain ⟨c', d1, d2⟩ := P.ex q j' qj (by rw [op q2, op hj', ck])
  have bc' : b ≠ c' := by
    rintro rfl
    exact nv b1 (U b2.symm hm d2.symm hj' (Ne.symm jm'))
  obtain ⟨o', e1, e2⟩ := P.ex b c' bc' (by rw [cn b1, ck, op d2, op hj', Bool.not_not])
  have ov' : ¬ G.Adj o' v := by
    intro h
    have om : o' = m := by
      by_contra hh; exact nv b1 (U e1 h b2.symm hm hh)
    have cv : c' = v := U e2 h d2.symm hj' (om ▸ Ne.symm jm')
    have qi : q = i := by
      by_contra hh; exact offk (cv ▸ d1.symm) hh q2
    exact nv c1 (U c2.symm hj q1 (cv ▸ d1.symm) (qi ▸ ji))
  have ok' : ¬ G.Adj o' k := by
    intro h
    have oq : o' = q := by
      by_contra hh
      have : c' = k := U e2 h d1.symm q2 hh
      exact offk hj' ji' (this ▸ d2.symm)
    have bc : b = c := U b1.symm c1.symm (oq ▸ e1) q1 (fun hh => ok (hh ▸ q2))
    exact nv b1 (U b2.symm hm (bc ▸ c2.symm) hj (Ne.symm jm))
  have co' : P.col o' = !P.col v := by rw [op e1, cn b1, ck]
  obtain ⟨a', f1, f2⟩ := P.ex o' i (fun h => ov' (h ▸ hi)) (by rw [co', op hi])
  refine ⟨o, k, o', a, a', b, n, c, q, c', ⟨fun h => ov h.symm, by simp [co]⟩, ⟨ok, by simp [co, ck]⟩,
    ⟨fun h => ok' h.symm, by simp [co', ck]⟩, ⟨ov', by simp [co']⟩,
    ⟨⟨hi, a1, a2⟩, ⟨a1, hk.symm, a2.symm⟩, ⟨hk.symm, f1, f2⟩, ⟨f1, hi, f2.symm⟩⟩,
    ⟨⟨hm, b1, b2⟩, ⟨b1, n2, n1⟩, ⟨n2, e1.symm, n1.symm⟩, ⟨e1.symm, hm, b2.symm⟩⟩,
    ⟨⟨hj, c1, c2⟩, ⟨c1, q2, q1⟩, ⟨q2, e2.symm, d1⟩, ⟨e2.symm, hj', d2.symm⟩⟩⟩

theorem chain (ht : P.Thick) {v i m j j' : V} (hi : G.Adj i v) (hm : G.Adj m v) (hj : G.Adj j v)
    (hj' : G.Adj j' v) (ji : j ≠ i) (jm : j ≠ m) (ji' : j' ≠ i) (jm' : j' ≠ m) :
    Relation.ReflTransGen P.Step (v, ![i, j, m, i]) (v, ![i, j', m, i]) ∧
    Relation.ReflTransGen P.Step (v, ![i, j, i, m]) (v, ![i, j', i, m]) := by
  obtain ⟨o, k, o', a, a', b, n, c, q, c', g1, g2, g3, g4, ⟨i1, i2, i3, i4⟩, ⟨m1, m2, m3, m4⟩,
    ⟨j1, j2, j3, j4⟩⟩ := P.three ht hi hm hj hj' ji jm ji' jm'
  exact ⟨(((Relation.ReflTransGen.single (g1.step i1 j1 m1 i1)).tail (g2.step i2 j2 m2 i2)).tail
      (g3.step i3 j3 m3 i3)).tail (g4.step i4 j4 m4 i4),
    (((Relation.ReflTransGen.single (g1.step i1 j1 i1 m1)).tail (g2.step i2 j2 i2 m2)).tail
      (g3.step i3 j3 i3 m3)).tail (g4.step i4 j4 i4 m4)⟩
end PlaneGraph

theorem vec_all {X : Type*} {p : X → Prop} {i j s m : X} (h1 : p i) (h2 : p j) (h3 : p s)
    (h4 : p m) : ∀ t, p (![i, j, s, m] t) := by
  intro t; fin_cases t
  exacts [h1, h2, h3, h4]

namespace QIso
variable {G : SimpleGraph V} {G' : SimpleGraph V'} [DecidableRel G.Adj] [DecidableRel G'.Adj]
variable (Q : QIso G G' A) (P : PlaneGraph G) (P' : PlaneGraph G')

include P' in
/-- Insert a common neighbour. -/
theorem insert {c v x : V} {c' v' x' : V'} (h1 : G.Adj c v) (h2 : G.Adj c x) (hne : v' ≠ x')
    (h1' : G'.Adj c' v') (h2' : G'.Adj c' x') :
    Q.u v v' * Q.u x x' = Q.u v v' * Q.u c c' * Q.u x x' := by
  have e : Q.u v v' * Q.u x x' = ∑ w', Q.u v v' * Q.u c w' * Q.u x x' := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Q.row, mul_one]
  rw [e, Finset.sum_eq_single c']
  · intro w' _ hw
    by_cases a1 : G'.Adj v' w'
    · by_cases a2 : G'.Adj w' x'
      · exact absurd (P'.uniq v' x' w' c' hne a1.symm a2 h1' h2') hw
      · rw [mul_assoc, Q.adj_left h2 a2, mul_zero]
    · rw [Q.adj_left h1.symm a1, zero_mul]
  · intro hc; exact absurd (mem_univ c') hc

include P' in
/-- Entries at two flags commute. -/
theorem flag_comm {x v : V} {x' v' : V'} (h : G.Adj x v) (h' : G'.Adj x' v') :
    Q.u x x' * Q.u v v' = Q.u v v' * Q.u x x' := by
  have e : Q.u x x' * Q.u v v' = Q.u x x' * Q.u v v' * Q.u x x' := by
    have e1 : Q.u x x' * Q.u v v' = ∑ y', Q.u x x' * Q.u v v' * Q.u x y' := by
      rw [← Finset.mul_sum, Q.row, mul_one]
    rw [Finset.sum_eq_single x'] at e1
    · exact e1
    · intro y' _ hy
      by_cases a : G'.Adj v' y'
      · rw [← Q.insert P' h.symm h.symm hy.symm h'.symm a, Q.row_orth x hy.symm]
      · rw [mul_assoc, Q.adj_left h.symm a, mul_zero]
    · intro hc; exact absurd (mem_univ x') hc
  have e2 := congrArg star e
  simp only [star_mul, Q.star_u] at e2
  rw [e, e2, mul_assoc]

include P P' in
/-- Entries at vertices of equal and of different colours have product zero. -/
theorem col_zero {w o : V} {v' o' : V'} (hc : P.col w = P.col o) (hc' : P'.col v' ≠ P'.col o') :
    Q.u w v' * Q.u o o' = 0 := by
  by_cases hw : w = o
  · exact Q.eq_zero (by
      intro hh
      have := hh.1 hw
      exact hc' (by rw [this]))
  obtain ⟨z, z1, z2⟩ := P.ex w o hw hc
  have e : Q.u w v' * Q.u o o' = ∑ z', Q.u w v' * Q.u z z' * Q.u o o' := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, Q.row, mul_one]
  rw [e, Finset.sum_eq_zero]
  intro z' _
  by_cases a1 : G'.Adj v' z'
  · have a2 : ¬ G'.Adj z' o' := by
      intro a2
      have b1 := P'.bip _ _ a1
      have b2 := P'.bip _ _ a2
      revert b1 b2 hc'
      cases P'.col v' <;> cases P'.col z' <;> cases P'.col o' <;> simp
    rw [mul_assoc, Q.adj_left z2 a2, mul_zero]
  · rw [Q.adj_left z1.symm a1, zero_mul]

include P' in
/-- One strand through a perspectivity. -/
theorem strand {v o x m : V} {v' o' x' m' : V'} (hxv : G.Adj x v) (hmx : G.Adj m x)
    (hmo : G.Adj m o) (hvo' : ¬ G'.Adj v' o') (hxv' : G'.Adj x' v') (hmx' : G'.Adj m' x')
    (hmo' : G'.Adj m' o') :
    Q.u v v' * Q.u x x' * Q.u o o' = Q.u v v' * Q.u o o' * Q.u m m' := by
  have h1 : x' ≠ o' := by rintro rfl; exact hvo' hxv'.symm
  have h2 : v' ≠ m' := by rintro rfl; exact hvo' hmo'
  rw [mul_assoc, Q.insert P' hmx hmo h1 hmx' hmo', ← mul_assoc, ← mul_assoc,
    ← Q.insert P' hxv hmx.symm h2 hxv' hmx'.symm, mul_assoc, Q.flag_comm P' hmo hmo', mul_assoc]

/-- The sum over all `w` and all pairs `c, d` of neighbours of `w`. -/
noncomputable def gsum (s : V' × (Fin 4 → V')) : A :=
  ∑ w, ∑ c with G.Adj c w, ∑ d with G.Adj d w,
    Q.u w s.1 * (Q.u c (s.2 0) * Q.u d (s.2 1) * Q.u c (s.2 2) * Q.u d (s.2 3))

theorem push {w o X x M m : A} (h1 : w * X = X * w) (h2 : w * X * o = w * o * M)
    (h3 : w * x * o = w * o * m) : w * (X * x) * o = w * o * (M * m) := by
  calc w * (X * x) * o = X * (w * x * o) := by rw [← mul_assoc, h1]; simp only [mul_assoc]
    _ = (w * X * o) * m := by rw [h3, h1]; simp only [mul_assoc]
    _ = _ := by rw [h2]; simp only [mul_assoc]

include P in
theorem gsum_step {s t : V' × (Fin 4 → V')} (h : P'.Step s t) : Q.gsum s = Q.gsum t := by
  obtain ⟨v', y⟩ := s
  obtain ⟨o', m⟩ := t
  obtain ⟨hn, hc', hi⟩ := h
  simp only at hn hc' hi
  let F : V → V → (Fin 4 → V') → A := fun c d y =>
    Q.u c (y 0) * Q.u d (y 1) * Q.u c (y 2) * Q.u d (y 3)
  have claim : ∀ w o, (∑ c with G.Adj c w, ∑ d with G.Adj d w, Q.u w v' * F c d y * Q.u o o')
      = ∑ c with G.Adj c o, ∑ d with G.Adj d o, Q.u w v' * (Q.u o o' * F c d m) := by
    intro w o
    have wF : ∀ c d, G.Adj c w → G.Adj d w → Q.u w v' * F c d y = F c d y * Q.u w v' := by
      intro c d hcw hdw
      have cc : ∀ i, Q.u w v' * Q.u c (y i) = Q.u c (y i) * Q.u w v' := fun i =>
        (Q.flag_comm P' hcw (hi i).1).symm
      have cd : ∀ i, Q.u w v' * Q.u d (y i) = Q.u d (y i) * Q.u w v' := fun i =>
        (Q.flag_comm P' hdw (hi i).1).symm
      simp only [F]
      have C1 : Commute (Q.u w v') (Q.u c (y 0)) := cc 0
      have C2 : Commute (Q.u w v') (Q.u d (y 1)) := cd 1
      have C3 : Commute (Q.u w v') (Q.u c (y 2)) := cc 2
      have C4 : Commute (Q.u w v') (Q.u d (y 3)) := cd 3
      exact ((C1.mul_right C2).mul_right C3).mul_right C4
    by_cases good : ¬ G.Adj w o ∧ P.col w ≠ P.col o
    · obtain ⟨hwo, hcol⟩ := good
      have p1 : ∀ c, G.Adj c w → G.Adj (P.meet c o) c ∧ G.Adj (P.meet c o) o := by
        intro c hcw
        apply P.meet_spec
        · rintro rfl; exact hwo hcw.symm
        · exact P.col_eq hcw hcol
      have p2 : ∀ d, G.Adj d o → G.Adj (P.meet d w) d ∧ G.Adj (P.meet d w) w := by
        intro d hdo
        apply P.meet_spec
        · rintro rfl; exact hwo hdo
        · exact P.col_eq hdo hcol.symm
      have i1 : ∀ c, G.Adj c w → P.meet (P.meet c o) w = c := by
        intro c hcw
        have q := p1 c hcw
        have q2 := p2 _ q.2
        exact P.uniq (P.meet c o) w _ _ (by intro hh; exact hwo (hh ▸ q.2)) q2.1 q2.2 q.1.symm hcw
      have i2 : ∀ d, G.Adj d o → P.meet (P.meet d w) o = d := by
        intro d hdo
        have q := p2 d hdo
        have q2 := p1 _ q.2
        exact P.uniq (P.meet d w) o _ _ (by intro hh; exact hwo (hh ▸ q.2).symm) q2.1 q2.2
          q.1.symm hdo
      refine Finset.sum_nbij' (fun c => P.meet c o) (fun d => P.meet d w) ?_ ?_ ?_ ?_ ?_
      · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact (p1 c hc).2
      · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact (p2 c hc).2
      · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc; exact i1 c hc
      · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc; exact i2 c hc
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      refine Finset.sum_nbij' (fun c => P.meet c o) (fun d => P.meet d w) ?_ ?_ ?_ ?_ ?_
      · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact (p1 c hc).2
      · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact (p2 c hc).2
      · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc; exact i1 c hc
      · intro c hc; simp only [mem_filter, mem_univ, true_and] at hc; exact i2 c hc
      intro d hd
      simp only [mem_filter, mem_univ, true_and] at hd
      have sc : ∀ i, Q.u w v' * Q.u c (y i) * Q.u o o' = Q.u w v' * Q.u o o' * Q.u (P.meet c o) (m i) :=
        fun i => Q.strand P' hc (p1 c hc).1 (p1 c hc).2 hn (hi i).1 (hi i).2.2 (hi i).2.1
      have sd : ∀ i, Q.u w v' * Q.u d (y i) * Q.u o o' = Q.u w v' * Q.u o o' * Q.u (P.meet d o) (m i) :=
        fun i => Q.strand P' hd (p1 d hd).1 (p1 d hd).2 hn (hi i).1 (hi i).2.2 (hi i).2.1
      have C1 : Commute (Q.u w v') (Q.u c (y 0)) := (Q.flag_comm P' hc (hi 0).1).symm
      have C2 : Commute (Q.u w v') (Q.u d (y 1)) := (Q.flag_comm P' hd (hi 1).1).symm
      have C3 : Commute (Q.u w v') (Q.u c (y 2)) := (Q.flag_comm P' hc (hi 2).1).symm
      rw [← mul_assoc (Q.u w v') (Q.u o o')]
      exact push ((C1.mul_right C2).mul_right C3) (push (C1.mul_right C2) (push C1 (sc 0) (sd 1)) (sc 2)) (sd 3)
    · have z : Q.u w v' * Q.u o o' = 0 := by
        by_cases a : G.Adj w o
        · exact Q.adj_left a hn
        · exact Q.col_zero P P' (by by_contra hh; exact good ⟨a, hh⟩) hc'
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro c _; apply Finset.sum_eq_zero; intro d _; rw [← mul_assoc, z, zero_mul]
      · intro c hc; apply Finset.sum_eq_zero; intro d hd
        simp only [mem_filter, mem_univ, true_and] at hc hd
        rw [wF c d hc hd, mul_assoc, z, mul_zero]
  calc Q.gsum (v', y)
      = ∑ w, ∑ o, ∑ c with G.Adj c w, ∑ d with G.Adj d w, Q.u w v' * F c d y * Q.u o o' := by
        unfold gsum
        refine Finset.sum_congr rfl fun w _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum, Q.col, mul_one]
    _ = ∑ w, ∑ o, ∑ c with G.Adj c o, ∑ d with G.Adj d o, Q.u w v' * (Q.u o o' * F c d m) :=
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun o _ => claim w o
    _ = Q.gsum (o', m) := by
        rw [Finset.sum_comm]
        unfold gsum
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul, Q.col, one_mul]

include P in
theorem gsum_chain {s t : V' × (Fin 4 → V')} (h : Relation.ReflTransGen P'.Step s t) :
    Q.gsum s = Q.gsum t := by
  induction h with
  | refl => rfl
  | tail _ h2 ih => rw [ih, Q.gsum_step P P' h2]

include P' in
/-- Reading off one product from `gsum`. -/
theorem gsum_read {v a b : V} {v' : V'} (ha : G.Adj a v) (hb : G.Adj b v) (y : Fin 4 → V')
    (hy : ∀ i, G'.Adj (y i) v') :
    Q.u v v' * (Q.u a (y 0) * Q.gsum (v', y) * Q.u b (y 3))
      = Q.u v v' * (Q.u a (y 0) * Q.u b (y 1) * Q.u a (y 2) * Q.u b (y 3)) := by
  have Ca : Q.u a (y 0) * Q.u v v' = Q.u v v' * Q.u a (y 0) := Q.flag_comm P' ha (hy 0)
  unfold gsum
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single v, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · calc _ = Q.u v v' * (Q.u a (y 0) * Q.u v v') * (Q.u a (y 0) * Q.u b (y 1) * Q.u a (y 2)
            * (Q.u b (y 3) * Q.u b (y 3))) := by simp only [mul_assoc]
      _ = (Q.u v v' * Q.u v v') * (Q.u a (y 0) * Q.u a (y 0)) * (Q.u b (y 1) * Q.u a (y 2)
            * Q.u b (y 3)) := by rw [Ca, Q.idem b]; simp only [mul_assoc]
      _ = _ := by rw [Q.idem, Q.idem]; simp only [mul_assoc]
  · intro d _ hd
    have : Q.u d (y 3) * Q.u b (y 3) = 0 := Q.col_orth _ hd
    simp only [mul_assoc, this, mul_zero]
  · intro hh; exact absurd (by simpa using hb) hh
  · intro c _ hc
    apply Finset.sum_eq_zero; intro d _
    have : Q.u a (y 0) * Q.u c (y 0) = 0 := Q.col_orth _ hc.symm
    calc _ = Q.u v v' * (Q.u a (y 0) * Q.u v v') * Q.u c (y 0) * (Q.u d (y 1) * Q.u c (y 2)
            * Q.u d (y 3) * Q.u b (y 3)) := by simp only [mul_assoc]
      _ = Q.u v v' * Q.u v v' * (Q.u a (y 0) * Q.u c (y 0)) * (Q.u d (y 1) * Q.u c (y 2)
            * Q.u d (y 3) * Q.u b (y 3)) := by rw [Ca]; simp only [mul_assoc]
      _ = 0 := by rw [this]; simp
  · intro hh; exact absurd (by simpa using ha) hh
  · intro w _ hw
    apply Finset.sum_eq_zero; intro c _; apply Finset.sum_eq_zero; intro d _
    have : Q.u v v' * Q.u w v' = 0 := Q.col_orth _ hw.symm
    calc _ = (Q.u v v' * Q.u a (y 0)) * Q.u w v' * (Q.u c (y 0) * Q.u d (y 1) * Q.u c (y 2)
            * Q.u d (y 3) * Q.u b (y 3)) := by simp only [mul_assoc]
      _ = Q.u a (y 0) * (Q.u v v' * Q.u w v') * (Q.u c (y 0) * Q.u d (y 1) * Q.u c (y 2)
            * Q.u d (y 3) * Q.u b (y 3)) := by rw [← Ca]; simp only [mul_assoc]
      _ = 0 := by rw [this]; simp
  · intro hh; exact absurd (mem_univ v) hh

include P in
/-- Inside one pencil everything commutes. -/
theorem pencil_comm (ht : P'.Thick) {v : V} {v' : V'}
    (hcard : 3 ≤ Fintype.card {x' // G'.Adj x' v'}) {a b : V} (ha : G.Adj a v) (hb : G.Adj b v)
    {i m : V'} (hi : G'.Adj i v') (hm : G'.Adj m v') :
    (Q.u v v' * Q.u a i) * (Q.u v v' * Q.u b m) = (Q.u v v' * Q.u b m) * (Q.u v v' * Q.u a i) := by
  have fl : ∀ {c : V} (_ : G.Adj c v) (x : {x' // G'.Adj x' v'}),
      Q.u c x * Q.u v v' = Q.u v v' * Q.u c x := fun hc x => Q.flag_comm P' hc x.2
  have pr : ∀ {c d : V} (_ : G.Adj c v) (_ : G.Adj d v) (x y : {x' // G'.Adj x' v'}),
      (Q.u v v' * Q.u c x) * (Q.u v v' * Q.u d y) = Q.u v v' * (Q.u c x * Q.u d y) := by
    intro c d hc hd x y
    calc _ = Q.u v v' * (Q.u c x * Q.u v v') * Q.u d y := by simp only [mul_assoc]
      _ = (Q.u v v' * Q.u v v') * (Q.u c x * Q.u d y) := by rw [fl hc]; simp only [mul_assoc]
      _ = _ := by rw [Q.idem]
  have sumrow : ∀ {c : V} (_ : G.Adj c v), ∑ x : {x' // G'.Adj x' v'}, Q.u v v' * Q.u c x = Q.u v v' := by
    intro c hc
    have h1 : ∑ x', Q.u v v' * Q.u c x' = Q.u v v' := by rw [← Finset.mul_sum, Q.row, mul_one]
    rw [← Finset.sum_subtype (univ.filter (fun x' => G'.Adj x' v')) (by simp)
      (fun x' => Q.u v v' * Q.u c x'), Finset.sum_filter_of_ne, h1]
    intro x' _ hne
    by_contra hh
    exact hne (Q.adj_left hc.symm (fun h2 => hh h2.symm))
  by_cases hab : a = b
  · subst hab
    have := pr ha ha ⟨i, hi⟩ ⟨m, hm⟩
    have := pr ha ha ⟨m, hm⟩ ⟨i, hi⟩
    by_cases him : i = m
    · subst him; rfl
    · simp_all [Q.row_orth a him, Q.row_orth a (Ne.symm him)]
  have four : ∀ i j s m : {x' // G'.Adj x' v'},
      (Q.u v v' * Q.u a i) * (Q.u v v' * Q.u b j) * (Q.u v v' * Q.u a s) * (Q.u v v' * Q.u b m)
      = Q.u v v' * (Q.u a i * Q.gsum (v', ![i, j, s, m]) * Q.u b m) := by
    intro i j s m
    have r := Q.gsum_read P' ha hb ![(i : V'), j, s, m] (vec_all (p := fun x => G'.Adj x v') i.2 j.2 s.2 m.2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at r
    rw [r, pr ha hb, mul_assoc, pr ha hb]
    have C : Commute (Q.u v v') (Q.u a i * Q.u b j) :=
      Commute.mul_right (fl ha i).symm (fl hb j).symm
    calc _ = Q.u v v' * ((Q.u a i * Q.u b j) * Q.u v v') * (Q.u a s * Q.u b m) := by
          simp only [mul_assoc]
      _ = (Q.u v v' * Q.u v v') * (Q.u a i * Q.u b j) * (Q.u a s * Q.u b m) := by
          rw [← C.eq]; simp only [mul_assoc]
      _ = _ := by rw [Q.idem]; simp only [mul_assoc]
  have e : ∀ {x y : {x' // G'.Adj x' v'}}, x ≠ y → (x : V') ≠ y := fun h hh => h (Subtype.ext hh)
  have T : Rows (fun x : {x' // G'.Adj x' v'} => Q.u v v' * Q.u a x)
      (fun x => Q.u v v' * Q.u b x) (Q.u v v') := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, sumrow ha, sumrow hb, ?_, ?_, hcard, ?_, ?_⟩
    · intro x; simp only [star_mul, Q.star_u]; exact fl ha x
    · intro x; simp only [star_mul, Q.star_u]; exact fl hb x
    · intro x; rw [pr ha ha, Q.idem]
    · intro x; rw [pr hb hb, Q.idem]
    · intro x y hxy; rw [pr ha ha, Q.row_orth a (fun h => hxy (Subtype.ext h)), mul_zero]
    · intro x; rw [pr ha hb, Q.col_orth _ hab, mul_zero]
    · intro x; rw [pr hb ha, Q.col_orth _ (Ne.symm hab), mul_zero]
    · intro x; rw [mul_assoc, fl ha, ← mul_assoc, Q.idem]
    · intro x; rw [← mul_assoc, Q.idem]
    · intro i m j j' _ ji jm ji' jm'
      rw [four, four, Q.gsum_chain P P' (P'.chain ht i.2 m.2 j.2 j'.2 (e ji) (e jm) (e ji') (e jm')).1]
    · intro i m j j' _ ji jm ji' jm'
      rw [four, four, Q.gsum_chain P P' (P'.chain ht i.2 m.2 j.2 j'.2 (e ji) (e jm) (e ji') (e jm')).2]
  exact T.comm ⟨i, hi⟩ ⟨m, hm⟩

include P in
/-- All entries commute. -/
theorem all_comm (ht : P'.Thick) (hcard : ∀ v', 3 ≤ Fintype.card {x' // G'.Adj x' v'})
    (h2 : ∀ v, ∃ a b, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) (x y : V) (x' y' : V') :
    Q.u x x' * Q.u y y' = Q.u y y' * Q.u x x' := by
  have same : ∀ x y x' y', P.col x = P.col y → Q.u x x' * Q.u y y' = Q.u y y' * Q.u x x' := by
    intro x y x' y' hc
    by_cases hxy : x = y
    · subst hxy
      by_cases h' : x' = y'
      · rw [h']
      · rw [Q.row_orth x h', Q.row_orth x (Ne.symm h')]
    by_cases h' : x' = y'
    · subst h'; rw [Q.col_orth x' hxy, Q.col_orth x' (Ne.symm hxy)]
    by_cases hc' : P'.col x' = P'.col y'
    · obtain ⟨v, v1, v2⟩ := P.ex x y hxy hc
      obtain ⟨v', w1, w2⟩ := P'.ex x' y' h' hc'
      have k := Q.pencil_comm P P' ht (hcard v') v1.symm v2.symm w1.symm w2.symm
      have fx := Q.flag_comm P' v1.symm w1.symm
      have fy := Q.flag_comm P' v2.symm w2.symm
      rw [Q.insert P' v1 v2 h' w1 w2, Q.insert P' v2 v1 (Ne.symm h') w2 w1]
      calc _ = Q.u x x' * (Q.u v v' * Q.u v v') * Q.u y y' := by rw [Q.idem]
        _ = (Q.u v v' * Q.u x x') * (Q.u v v' * Q.u y y') := by rw [← fx]; simp only [mul_assoc]
        _ = (Q.u v v' * Q.u y y') * (Q.u v v' * Q.u x x') := k
        _ = Q.u y y' * (Q.u v v' * Q.u v v') * Q.u x x' := by rw [← fy]; simp only [mul_assoc]
        _ = _ := by rw [Q.idem]
    · rw [Q.col_zero P P' hc hc', Q.col_zero P P' hc.symm (Ne.symm hc')]
  by_cases hc : P.col x = P.col y
  · exact same x y x' y' hc
  obtain ⟨a, b, hab, ha, hb⟩ := h2 y
  have e : Q.u y y' = ∑ p, ∑ q, if p = q then 0 else if G'.Adj p y' ∧ G'.Adj q y' then
      Q.u a p * Q.u b q else 0 := by
    calc Q.u y y' = ∑ p, ∑ q, Q.u a p * Q.u y y' * Q.u b q := by
          simp only [← Finset.mul_sum, Q.row, mul_one, ← Finset.sum_mul, one_mul]
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          split_ifs with h1 h3
          · subst h1
            by_cases h3 : G'.Adj p y'
            · rw [Q.flag_comm P' ha h3, mul_assoc, Q.col_orth p hab, mul_zero]
            · rw [Q.adj_left ha h3, zero_mul]
          · exact (Q.insert P' ha.symm hb.symm h1 h3.1.symm h3.2.symm).symm
          · by_cases h5 : G'.Adj p y'
            · rw [mul_assoc, Q.adj_left hb.symm (fun h6 => h3 ⟨h5, h6.symm⟩), mul_zero]
            · rw [Q.adj_left ha h5, zero_mul]
  have ca : P.col x = P.col a := (P.col_eq ha (Ne.symm hc)).symm
  have cb : P.col x = P.col b := (P.col_eq hb (Ne.symm hc)).symm
  rw [e]
  have : Commute (Q.u x x') (∑ p, ∑ q, if p = q then 0 else if G'.Adj p y' ∧ G'.Adj q y' then
      Q.u a p * Q.u b q else 0) := by
    refine Commute.sum_right _ _ _ fun p _ => Commute.sum_right _ _ _ fun q _ => ?_
    split_ifs
    · exact Commute.zero_right _
    · exact Commute.mul_right (same _ _ _ _ ca) (same _ _ _ _ cb)
    · exact Commute.zero_right _
  exact this

end QIso
