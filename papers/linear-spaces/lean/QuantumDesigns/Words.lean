import QuantumDesigns.Space

/-! Words of length four, summed over a line or over the lines on a point, do not change under a
perspectivity. This gives the main theorem for linear spaces. -/

open Finset

variable {A : Type*} [CStarAlgebra A]

namespace QSys

variable {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
  {I : P → L → Prop} {I' : P' → L' → Prop} (Q : QSys I I' A)

/-- The word `c ↦ y 0, d ↦ y 1, c ↦ y 2, d ↦ y 3`. -/
def word {X Y : Type*} (u : X → Y → A) (c d : X) (y : Fin 4 → Y) : A :=
  u c (y 0) * u d (y 1) * u c (y 2) * u d (y 3)

open Classical in
noncomputable def gl (C : L') (y : Fin 4 → P') : A :=
  ∑ B, ∑ c with I c B, ∑ d with I d B, Q.bl.u B C * word Q.pt.u c d y

open Classical in
noncomputable def gp (o : P') (m : Fin 4 → L') : A :=
  ∑ p, ∑ c with I p c, ∑ d with I p d, Q.pt.u p o * word Q.bl.u c d m

theorem push {w o X x M m : A} (h1 : w * X = X * w) (h2 : w * X * o = w * o * M)
    (h3 : w * x * o = w * o * m) : w * (X * x) * o = w * o * (M * m) := by
  calc w * (X * x) * o = X * (w * x * o) := by rw [← mul_assoc, h1]; simp only [mul_assoc]
    _ = (w * X * o) * m := by rw [h3, h1]; simp only [mul_assoc]
    _ = _ := by rw [h2]; simp only [mul_assoc]

theorem strand (hI' : Linear I') {B C p o c D y m} (hc : I c B) (hcD : I c D) (hp : I p D)
    (ho : ¬ I' o C) (hy : I' y C) (hym : I' y m) (hom : I' o m) :
    Q.bl.u B C * Q.pt.u c y * Q.pt.u p o = Q.bl.u B C * Q.pt.u p o * Q.bl.u D m := by
  have h1 : y ≠ o := by rintro rfl; exact ho hy
  have h2 : C ≠ m := by rintro rfl; exact ho hom
  rw [mul_assoc, Q.insert_block hI' h1 hcD hp hym hom, ← mul_assoc, ← mul_assoc,
    ← Q.insert_pt hI' hc hcD h2 hy hym, mul_assoc, ← Q.flag_comm hI' hp hom, mul_assoc]

theorem gl_eq_gp (S : LinSpace I) (S' : LinSpace I') {C : L'} {o : P'} {y : Fin 4 → P'}
    {m : Fin 4 → L'} (ho : ¬ I' o C) (hy : ∀ i, I' (y i) C) (hm : ∀ i, I' (y i) (m i))
    (hom : ∀ i, I' o (m i)) : Q.gl C y = Q.gp o m := by
  classical
  have claim : ∀ B p, (∑ c with I c B, ∑ d with I d B, Q.bl.u B C * word Q.pt.u c d y * Q.pt.u p o)
      = ∑ c with I p c, ∑ d with I p d, Q.bl.u B C * (Q.pt.u p o * word Q.bl.u c d m) := by
    intro B p
    have comB : ∀ c, I c B → ∀ i, Commute (Q.bl.u B C) (Q.pt.u c (y i)) := fun c hc i =>
      (Q.flag_comm S'.lin hc (hy i)).symm
    have comp : ∀ c, I p c → ∀ i, Commute (Q.pt.u p o) (Q.bl.u c (m i)) := fun c hc i =>
      Q.flag_comm S'.lin hc (hom i)
    have comW : ∀ c d, I c B → I d B → Commute (Q.bl.u B C) (word Q.pt.u c d y) := fun c d hc hd =>
      (((comB c hc 0).mul_right (comB d hd 1)).mul_right (comB c hc 2)).mul_right (comB d hd 3)
    by_cases hpB : I p B
    · have z : Q.bl.u B C * Q.pt.u p o = 0 := Q.compat' (by simp [hpB, ho])
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro c _; apply Finset.sum_eq_zero; intro d _; rw [← mul_assoc, z, zero_mul]
      · intro c hc; apply Finset.sum_eq_zero; intro d hd
        rw [(comW c d (mem_filter.1 hc).2 (mem_filter.1 hd).2).eq, mul_assoc, z, mul_zero]
    have hj : ∀ c, ∃ D, I c B → I c D ∧ I p D := by
      intro c
      by_cases hc : I c B
      · obtain ⟨D, h⟩ := S.join c p (by rintro rfl; exact hpB hc)
        exact ⟨D, fun _ => h⟩
      · exact ⟨B, fun h => absurd h hc⟩
    choose J hJ using hj
    have hinj : Set.InjOn J ((({c | I c B} : Finset P)) : Set P) := by
      intro c hc d hd e
      have hc : I c B := by simpa using hc
      have hd : I d B := by simpa using hd
      by_contra hn
      have := S.lin c d B (J c) hn hc hd (hJ c hc).1 (e ▸ (hJ d hd).1)
      exact hpB (this ▸ (hJ c hc).2)
    have hmaps : Set.MapsTo J ((({c | I c B} : Finset P)) : Set P) (({D | I p D} : Finset L) : Set L) := by
      intro c hc
      have hc : I c B := by simpa using hc
      simpa using (hJ c hc).2
    have hmiss : ∀ D, I p D → D ∉ J '' ((({c | I c B} : Finset P)) : Set P) → ¬ Mt I B D := by
      rintro D hD h ⟨c, c1, c2⟩
      exact h ⟨c, by simpa using c1, S.lin c p _ _ (by rintro rfl; exact hpB c1) (hJ c c1).1
        (hJ c c1).2 c2 hD⟩
    have st : ∀ c, I c B → ∀ i, Q.bl.u B C * Q.pt.u c (y i) * Q.pt.u p o
        = Q.bl.u B C * Q.pt.u p o * Q.bl.u (J c) (m i) := fun c hc i =>
      Q.strand S'.lin hc (hJ c hc).1 (hJ c hc).2 ho (hy i) (hm i) (hom i)
    have miss : ∀ D, ¬ Mt I B D → ∀ i, Q.bl.u B C * Q.bl.u D (m i) = 0 := by
      intro D h i
      by_contra hn
      exact h (Q.meet_left hn ⟨y i, hy i, hm i⟩)
    refine Finset.sum_of_injOn J hinj hmaps ?_ ?_
    · intro D hD hD'
      have hD : I p D := (mem_filter.1 hD).2
      apply Finset.sum_eq_zero; intro d _
      have e0 := miss D (hmiss D hD hD') 0
      unfold word
      simp only [← mul_assoc]
      rw [mul_assoc (Q.bl.u B C), (comp D hD 0).eq, ← mul_assoc, e0]; simp
    · intro c hc
      have hc : I c B := (mem_filter.1 hc).2
      refine Finset.sum_of_injOn J hinj hmaps ?_ ?_
      · intro D hD hD'
        have hD : I p D := (mem_filter.1 hD).2
        have e0 := miss D (hmiss D hD hD') 1
        unfold word
        simp only [← mul_assoc]
        rw [← st c hc 0, (comB c hc 0).eq, mul_assoc (Q.pt.u c (y 0) * _), (comp D hD 1).eq,
          mul_assoc (Q.pt.u c (y 0)), ← mul_assoc (Q.bl.u B C), e0]; simp
      · intro d hd
        have hd : I d B := (mem_filter.1 hd).2
        rw [← mul_assoc (Q.bl.u B C) (Q.pt.u p o)]
        unfold word
        exact push (((comB c hc 0).mul_right (comB d hd 1)).mul_right (comB c hc 2))
          (push ((comB c hc 0).mul_right (comB d hd 1)) (push (comB c hc 0) (st c hc 0) (st d hd 1))
            (st c hc 2)) (st d hd 3)
  calc Q.gl C y
      = ∑ B, ∑ p, ∑ c with I c B, ∑ d with I d B, Q.bl.u B C * word Q.pt.u c d y * Q.pt.u p o := by
        unfold gl
        refine Finset.sum_congr rfl fun w _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.mul_sum, Q.pt.col, mul_one]
    _ = ∑ B, ∑ p, ∑ c with I p c, ∑ d with I p d, Q.bl.u B C * (Q.pt.u p o * word Q.bl.u c d m) :=
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun o _ => claim w o
    _ = Q.gp o m := by
        rw [Finset.sum_comm]
        unfold gp
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_mul, Q.bl.col, one_mul]

theorem gl_read (S : LinSpace I) (S' : LinSpace I') {a b : P} (hab : a ≠ b) {C : L'}
    {y : Fin 4 → P'} (hy : ∀ i, I' (y i) C) (h01 : y 0 ≠ y 1) :
    Q.pt.u a (y 0) * Q.gl C y * Q.pt.u b (y 3) = word Q.pt.u a b y := by
  classical
  obtain ⟨B, ha, hb⟩ := S.join a b hab
  unfold gl
  simp only [Finset.mul_sum, Finset.sum_mul]
  have fl : ∀ B c i, I c B → Q.pt.u c (y i) * Q.bl.u B C = Q.bl.u B C * Q.pt.u c (y i) :=
    fun B c i hc => Q.flag_comm S'.lin hc (hy i)
  have zc : ∀ B c d, I c B → c ≠ a →
      Q.pt.u a (y 0) * (Q.bl.u B C * word Q.pt.u c d y) * Q.pt.u b (y 3) = 0 := by
    intro B c d hc hca
    unfold word
    calc _ = Q.pt.u a (y 0) * (Q.bl.u B C * Q.pt.u c (y 0)) * (Q.pt.u d (y 1) * Q.pt.u c (y 2) *
          Q.pt.u d (y 3) * Q.pt.u b (y 3)) := by simp only [mul_assoc]
      _ = Q.pt.u a (y 0) * Q.pt.u c (y 0) * (Q.bl.u B C * (Q.pt.u d (y 1) * Q.pt.u c (y 2) *
          Q.pt.u d (y 3) * Q.pt.u b (y 3))) := by rw [← fl B c 0 hc]; simp only [mul_assoc]
      _ = 0 := by rw [Q.pt.col_orth _ hca.symm, zero_mul]
  have zd : ∀ B c d, d ≠ b →
      Q.pt.u a (y 0) * (Q.bl.u B C * word Q.pt.u c d y) * Q.pt.u b (y 3) = 0 := by
    intro B c d hdb
    unfold word
    simp only [mul_assoc, Q.pt.col_orth _ hdb, mul_zero]
  rw [Finset.sum_eq_single B, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · unfold word
    calc _ = Q.pt.u a (y 0) * (Q.bl.u B C * Q.pt.u a (y 0)) * (Q.pt.u b (y 1) * Q.pt.u a (y 2)
            * (Q.pt.u b (y 3) * Q.pt.u b (y 3))) := by simp only [mul_assoc]
      _ = (Q.pt.u a (y 0) * Q.pt.u a (y 0)) * Q.bl.u B C * Q.pt.u b (y 1) * (Q.pt.u a (y 2)
            * Q.pt.u b (y 3)) := by rw [← fl B a 0 ha, Q.pt.idem b]; simp only [mul_assoc]
      _ = _ := by
          rw [Q.pt.idem, ← Q.insert_block S'.lin h01 ha hb (hy 0) (hy 1)]; simp only [mul_assoc]
  · intro d _ hd; exact zd _ _ _ hd
  · intro hh; exact absurd (mem_filter (p := fun c => I c B) |>.2 ⟨mem_univ _, hb⟩) hh
  · intro c hc hca
    exact Finset.sum_eq_zero fun d _ => zc _ _ _ (mem_filter.1 hc).2 hca
  · intro hh; exact absurd (mem_filter (p := fun c => I c B) |>.2 ⟨mem_univ _, ha⟩) hh
  · intro D _ hD
    refine Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun d hd => ?_
    have hc := (mem_filter.1 hc).2
    have hd := (mem_filter.1 hd).2
    by_cases hca : c = a
    · by_cases hdb : d = b
      · subst hca hdb
        exact absurd (S.lin c d D B hab hc hd ha hb) hD
      · exact zd _ _ _ hdb
    · exact zc _ _ _ hc hca
  · intro hh; exact absurd (mem_univ _) hh

/-- Words on a line do not change when one position moves along a good triple. -/
theorem gl_move (S : LinSpace I) (S' : LinSpace I') {i m j j' : P'} (h : Tri I' i m j)
    (h' : Tri I' i m j') {C : L'} (hi : I' i C) (hm : I' m C) (σ : Fin 4 → Fin 3) :
    Q.gl C (fun x => ![i, m, j] (σ x)) = Q.gl C (fun x => ![i, m, j'] (σ x)) := by
  by_cases hjj : j = j'
  · rw [hjj]
  have hj : I' j C := by
    obtain ⟨him, -, -, D, d1, d2, d3, -⟩ := h
    exact S'.lin i m _ _ him d1 d2 hi hm ▸ d3
  have hj' : I' j' C := by
    obtain ⟨him, -, -, D, d1, d2, d3, -⟩ := h'
    exact S'.lin i m _ _ him d1 d2 hi hm ▸ d3
  obtain ⟨o, o', n, r, k, a, b, c, a', b', c', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := Tri.persp S' h h' hjj hi hm
  have V : ∀ {p : P' → Prop} {x y z : P'}, p x → p y → p z →
      ∀ t, p (![x, y, z] (σ t)) := by
    intro p x y z p0 p1 p2 t
    generalize σ t = s
    fin_cases s <;> assumption
  have U : ∀ {p : L' → Prop} {x y z : L'}, p x → p y → p z →
      ∀ t, p (![x, y, z] (σ t)) := by
    intro p x y z p0 p1 p2 t
    generalize σ t = s
    fin_cases s <;> assumption
  have W : ∀ {x y z : P'} {x' y' z' : L'}, I' x x' → I' y y' → I' z z' →
      ∀ t, I' (![x, y, z] (σ t)) (![x', y', z'] (σ t)) := by
    intro x y z x' y' z' p0 p1 p2 t
    generalize σ t = s
    fin_cases s <;> assumption
  have e1 := Q.gl_eq_gp S S' (y := fun x => ![i, m, j] (σ x)) (m := fun x => ![a, b, c] (σ x)) h1
      (V (p := fun x => I' x C) hi hm hj) (W h14 h15 h16) (U (p := I' o) h8 h9 h10)
  have e2 := Q.gl_eq_gp S S' (y := fun x => ![i, n, r] (σ x)) (m := fun x => ![a, b, c] (σ x)) h2
      (V (p := fun x => I' x k) h5 h6 h7) (W h14 h17 h18) (U (p := I' o) h8 h9 h10)
  have e3 := Q.gl_eq_gp S S' (y := fun x => ![i, n, r] (σ x)) (m := fun x => ![a', b', c'] (σ x)) h3
      (V (p := fun x => I' x k) h5 h6 h7) (W h19 h20 h21) (U (p := I' o') h11 h12 h13)
  have e4 := Q.gl_eq_gp S S' (y := fun x => ![i, m, j'] (σ x)) (m := fun x => ![a', b', c'] (σ x)) h4
      (V (p := fun x => I' x C) hi hm hj') (W h19 h22 h23) (U (p := I' o') h11 h12 h13)
  exact e1.trans (e2.symm.trans (e3.trans e4.symm))

theorem tri_of_ne (S : LinSpace I) (S' : LinSpace I') {a b : P} (hab : a ≠ b) {i j l : P'}
    (hil : i ≠ l) (h : Q.pt.u a i * Q.pt.u b j * Q.pt.u a l ≠ 0) : Tri I' i j l := by
  obtain ⟨hij, hjl, C, hi, hj, hl, g⟩ := Q.good_of_ne S S' hab hil h
  have hs : Q.pt.u a l * Q.pt.u b j * Q.pt.u a i ≠ 0 := by
    intro h0
    apply h
    have := congrArg star h0
    simpa only [star_mul, Q.pt.star_u, star_zero, mul_assoc] using this
  obtain ⟨-, -, D, d1, d2, d3, g'⟩ := Q.good_of_ne S S' hab hil.symm hs
  obtain rfl := S'.lin i l D C hil d3 d1 hi hl
  obtain ⟨j', hj', hjj⟩ : ∃ j', j ≠ j' ∧ Q.pt.u b j * Q.pt.u a l * Q.pt.u b j' ≠ 0 := by
    by_contra hn
    push Not at hn
    apply h
    have e : Q.pt.u b j * Q.pt.u a l = Q.pt.u b j * Q.pt.u a l * Q.pt.u b j := by
      calc _ = ∑ x, Q.pt.u b j * Q.pt.u a l * Q.pt.u b x := by
            rw [← Finset.mul_sum, Q.pt.row, mul_one]
        _ = _ := Finset.sum_eq_single j (fun x _ hx => hn x hx.symm) (by simp)
    rw [mul_assoc, comm_of_triple (Q.pt.star_u _ _) (Q.pt.star_u _ _) e, ← mul_assoc,
      Q.pt.row_orth _ hil, zero_mul]
  have hs' : Q.pt.u b j' * Q.pt.u a l * Q.pt.u b j ≠ 0 := by
    intro h0
    apply hjj
    have := congrArg star h0
    simpa only [star_mul, Q.pt.star_u, star_zero, mul_assoc] using this
  obtain ⟨n1, n2, E, e1, e2, e3, g2⟩ := Q.good_of_ne S S' hab.symm hj'.symm hs'
  obtain rfl := S'.lin l j E D n2 e2 e3 hl hj
  exact Tri.mk' S' hij hjl hil hi hj hl g
    (S'.le_of_good hjl hij.symm hj hl hi g'.swap)
    (S'.le_of_good n1 hj'.symm e1 e2 e3 g2)

theorem space_comm (S : LinSpace I) (S' : LinSpace I') (a b : P) (x y : P') :
    Q.pt.u a x * Q.pt.u b y = Q.pt.u b y * Q.pt.u a x := by
  by_cases hab : a = b
  · subst hab
    by_cases hxy : x = y
    · rw [hxy]
    · rw [Q.pt.row_orth a hxy, Q.pt.row_orth a (Ne.symm hxy)]
  have R : RowsT (Tri I') (Q.pt.u a) (Q.pt.u b) :=
    { sa := Q.pt.star_u a
      sb := Q.pt.star_u b
      ia := Q.pt.idem a
      ib := Q.pt.idem b
      oa := fun _ _ h => Q.pt.row_orth a h
      ob := fun _ _ h => Q.pt.row_orth b h
      ab := fun i => Q.pt.col_orth i hab
      ba := fun i => Q.pt.col_orth i (Ne.symm hab)
      suma := Q.pt.row a
      sumb := Q.pt.row b
      ne := fun h => ⟨h.1, h.2.1, h.2.2.1⟩
      s1 := fun h => h.s1 S'
      s2 := fun h => h.s2 S'
      tr := fun h h' hn => h.tr S' h' hn
      z := fun hil h => Q.tri_of_ne S S' hab hil h
      c1 := by
        intro i m j j' t t'
        have hc : ∃ C, I' i C ∧ I' m C ∧ I' j C ∧ I' j' C := by
          obtain ⟨him, -, -, C, c1, c2, c3, -⟩ := t
          obtain ⟨-, -, -, C', c1', c2', c3', -⟩ := t'
          obtain rfl := S'.lin i m C C' him c1 c2 c1' c2'
          exact ⟨C, c1, c2, c3, c3'⟩
        obtain ⟨C, c1, c2, c3, c3'⟩ := hc
        have r1 := Q.gl_read S S' hab (C := C) (y := fun x => ![i, m, j] (![0, 2, 1, 0] x))
          (by intro x; fin_cases x <;> assumption) t.2.2.1
        have r2 := Q.gl_read S S' hab (C := C) (y := fun x => ![i, m, j'] (![0, 2, 1, 0] x))
          (by intro x; fin_cases x <;> assumption) t'.2.2.1
        rw [Q.gl_move S S' t t' c1 c2] at r1
        exact r1.symm.trans r2
      c2 := by
        intro i m j j' t t'
        have hc : ∃ C, I' i C ∧ I' m C ∧ I' j C ∧ I' j' C := by
          obtain ⟨him, -, -, C, c1, c2, c3, -⟩ := t
          obtain ⟨-, -, -, C', c1', c2', c3', -⟩ := t'
          obtain rfl := S'.lin i m C C' him c1 c2 c1' c2'
          exact ⟨C, c1, c2, c3, c3'⟩
        obtain ⟨C, c1, c2, c3, c3'⟩ := hc
        have r1 := Q.gl_read S S' hab (C := C) (y := fun x => ![i, m, j] (![0, 2, 0, 1] x))
          (by intro x; fin_cases x <;> assumption) t.2.2.1
        have r2 := Q.gl_read S S' hab (C := C) (y := fun x => ![i, m, j'] (![0, 2, 0, 1] x))
          (by intro x; fin_cases x <;> assumption) t'.2.2.1
        rw [Q.gl_move S S' t t' c1 c2] at r1
        exact r1.symm.trans r2 }
  exact R.comm x y

end QSys

/-- **Linear spaces.** Let any two points lie on exactly one line, with at least three points on
every line and not all points on one line. Then there is no quantum symmetry, and quantum
isomorphic implies isomorphic. -/
theorem space_rigid {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
    {I : P → L → Prop} {I' : P' → L' → Prop} (S : LinSpace I) (S' : LinSpace I')
    (Q : QSys I I' A) :
    (∀ p x q y, Q.pt.u p x * Q.pt.u q y = Q.pt.u q y * Q.pt.u p x) ∧
      (Nontrivial A → QSys.SysIso I I') := by
  have h := Q.space_comm S S'
  refine ⟨fun p x q y => h p q x y, fun _ => Q.iso_of_comm S'.lin (fun p x q y => h p q x y) ?_⟩
  intro B
  obtain ⟨p, hp⟩ := S.off B
  obtain ⟨a, ha, -, -⟩ := S.three B p p
  obtain ⟨b, hb, hba, -⟩ := S.three B a a
  exact ⟨a, b, hba.symm, ha, hb⟩
