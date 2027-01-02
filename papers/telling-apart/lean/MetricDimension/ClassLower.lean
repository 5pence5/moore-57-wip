import MetricDimension.ProbeLatin

/-! A lower bound for the localization number of a Latin square whose lines fall into classes, as for
the multiplication table of a group with a quotient `(ℤ/2)^r`.

The lines in each direction have a class in a finite group `E` of exponent two, each class has `s`
lines, and the classes of the three lines of a cell have sum zero. Apart from this the square is
assumed to be well mixed. Then the target can always be kept on one known line, with its second line
spread over many lines of a single class. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : Type*} [AddCommGroup E] [Fintype E] [DecidableEq E]

/-- Classes of lines: `s` lines in each class, and sum zero on each cell. -/
structure IsClassing (L : I → I → I) (κ : Fin 3 → I → E) (s : ℕ) : Prop where
  two : ∀ p : E, p + p = 0
  size : ∀ d p, (univ.filter fun i => κ d i = p).card = s
  zero : ∀ x : I × I, κ 0 (lab L 0 x) + κ 1 (lab L 1 x) + κ 2 (lab L 2 x) = 0

/-- **The condition.** If three sets of lines lie in single classes with sum zero, one of them has `a`
members and the other two have at least `δ`, then their box has more than `a (a - 1)` cells. -/
def ClassMixing (L : I → I → I) (κ : Fin 3 → I → E) (a δ : ℕ) : Prop :=
  ∀ (d : Fin 3) (U : Fin 3 → Finset I) (p : Fin 3 → E), (∀ e, ∀ i ∈ U e, κ e i = p e) →
    p 0 + p 1 + p 2 = 0 → (U d).card = a → (∀ e, e ≠ d → δ ≤ (U e).card) →
    a * (a - 1) < (box L U).card

lemma IsClassing.sum {L : I → I → I} {κ : Fin 3 → I → E} {s : ℕ} (h : IsClassing L κ s)
    {d e f : Fin 3} (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f) (x : I × I) :
    κ d (lab L d x) + κ e (lab L e x) + κ f (lab L f x) = 0 := by
  have := h.zero x
  fin_cases d <;> fin_cases e <;> fin_cases f <;> simp at de df ef <;> rw [← this] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> abel

lemma sum_perm {p : Fin 3 → E} {d e f : Fin 3} (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f)
    (h : p d + p e + p f = 0) : p 0 + p 1 + p 2 = 0 := by
  rw [← h]
  fin_cases d <;> fin_cases e <;> fin_cases f <;> simp at de df ef <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> abel

lemma fin3_all : ∀ {d e f : Fin 3}, d ≠ e → d ≠ f → e ≠ f → ∀ g, g = d ∨ g = e ∨ g = f := by decide

lemma fin3_third : ∀ {d e : Fin 3}, d ≠ e → ∃ f : Fin 3, d ≠ f ∧ e ≠ f := by decide

/-- Cells of one line whose other two lines have no probe are not told apart. -/
lemma same_answers {L : I → I → I} (h : IsLatin L) {P : Finset (I × I)} {d e f : Fin 3}
    (de : d ≠ e) (df : d ≠ f) (ef : e ≠ f) {x y : I × I} (xy : lab L d x = lab L d y)
    (hx : ∀ p ∈ P, lab L e x ≠ lab L e p ∧ lab L f x ≠ lab L f p)
    (hy : ∀ p ∈ P, lab L e y ≠ lab L e p ∧ lab L f y ≠ lab L f p) {p : I × I} (hp : p ∈ P) :
    (latinGraph L).dist x p = (latinGraph L).dist y p := by
  have adj : ∀ z : I × I, (∀ p ∈ P, lab L e z ≠ lab L e p ∧ lab L f z ≠ lab L f p) →
      z ≠ p ∧ ((latinGraph L).Adj z p ↔ lab L d z = lab L d p) := fun z hz => by
    have ne : z ≠ p := fun q => (hz p hp).1 (by rw [q])
    refine ⟨ne, latin_adj.trans ⟨fun ⟨_, g, hg⟩ => ?_, fun q => ⟨ne, d, q⟩⟩⟩
    have := hz p hp
    rcases fin3_all de df ef g with rfl | rfl | rfl
    · exact hg
    · exact absurd hg (hz p hp).1
    · exact absurd hg (hz p hp).2
  obtain ⟨nx, ax⟩ := adj x hx
  obtain ⟨ny, ay⟩ := adj y hy
  by_cases q : lab L d x = lab L d p
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr (ax.mpr q),
      SimpleGraph.dist_eq_one_iff_adj.mpr (ay.mpr (xy ▸ q))]
  · rw [dist_eq_two h.diamTwo nx fun k => q (ax.mp k),
      dist_eq_two h.diamTwo ny fun k => q (xy.trans (ay.mp k))]

theorem class_evade {L : I → I → I} (h : IsLatin L) {κ : Fin 3 → I → E} {s a δ m k : ℕ}
    (hκ : IsClassing L κ s) (a2 : 2 ≤ a) (mix : ClassMixing L κ a δ)
    (h1 : k * s + Fintype.card E * δ + m < Fintype.card I + s)
    (h2 : Fintype.card E * (a + 2 * δ) + Fintype.card E * s + 2 * m
      < 2 * Fintype.card I + k * s)
    {Y : Finset (I × I)} (hw : Win (latinGraph L) m Y) :
    ∀ (d e : Fin 3) (j : I) (q : E) (B : Finset (I × I)), d ≠ e → B.card = a →
      (∀ x ∈ B, lab L d x = j ∧ κ e (lab L e x) = q) →
      (∀ x ∈ B, ∀ g y, lab L g y = lab L g x → y ∈ Y) → False := by
  induction hw with
  | probe Y P hP _ ih =>
    intro d e j q B de cB hB hY
    set n := Fintype.card I with hn
    set N := Fintype.card E with hN
    let F : Fin 3 → Finset I := fun g => univ \ P.image (lab L g)
    have cF : ∀ g, n ≤ (F g).card + m := fun g => by
      have h1 : (P.image (lab L g)).card ≤ m := Finset.card_image_le.trans hP
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (P.image (lab L g)))
      rw [Finset.card_univ] at h2
      change _ ≤ (univ \ P.image (lab L g)).card + m
      omega
    have memF : ∀ {g i}, i ∈ F g → ∀ p ∈ P, i ≠ lab L g p := fun {g i} hi p hp q =>
      (mem_sdiff.mp hi).2 (mem_image.mpr ⟨p, hp, q.symm⟩)
    -- a new position of the same kind
    have renew : ∀ (d e f : Fin 3) (j : I) (q : E) (C : Finset (I × I)), d ≠ e → d ≠ f → e ≠ f →
        a ≤ C.card → (∀ x ∈ C, lab L d x = j ∧ κ e (lab L e x) = q ∧ lab L e x ∈ F e ∧
          lab L f x ∈ F f ∧ x ∈ Y) → False := by
      intro d e f j q C de df ef cC hC
      obtain ⟨D, DC, cD⟩ := Finset.exists_subset_card_eq cC
      obtain ⟨v, hv⟩ : D.Nonempty := Finset.card_pos.mp (by omega)
      have hv' := hC v (DC hv)
      have sub : D ⊆ cls (latinGraph L) Y P v := fun x hx => by
        have hx' := hC x (DC hx)
        exact mem_filter.mpr ⟨hx'.2.2.2.2, fun p hp => same_answers h de df ef
          (hx'.1.trans hv'.1.symm) (fun p hp => ⟨memF hx'.2.2.1 p hp, memF hx'.2.2.2.1 p hp⟩)
          (fun p hp => ⟨memF hv'.2.2.1 p hp, memF hv'.2.2.2.1 p hp⟩) hp⟩
      refine ih v hv'.2.2.2.2 (by have := card_le_card sub; omega) d e j q D de cD
        (fun x hx => ⟨(hC x (DC hx)).1, (hC x (DC hx)).2.1⟩) fun x hx g y hy => ?_
      refine mem_cl.mpr ⟨x, sub hx, ?_⟩
      by_cases yx : y = x
      · exact .inl yx
      · exact .inr (latin_adj.mpr ⟨yx, g, hy⟩)
    obtain ⟨f, df, ef⟩ : ∃ f : Fin 3, d ≠ f ∧ e ≠ f := fin3_third de
    -- a box with one side through `B`
    have cross : ∀ (e f : Fin 3) (q : E), d ≠ e → d ≠ f → e ≠ f →
        (∀ x ∈ B, κ e (lab L e x) = q) → ∀ p : E,
        δ ≤ ((F d).filter fun i => κ d i = p).card →
        δ ≤ ((F f).filter fun i => κ f i = p + q).card → False := by
      intro e f q de df ef hq p c1 c2
      let U : Fin 3 → Finset I := fun g => if g = d then (F d).filter fun i => κ d i = p
        else if g = e then B.image (lab L e) else (F f).filter fun i => κ f i = p + q
      let r : Fin 3 → E := fun g => if g = d then p else if g = e then q else p + q
      have Ud : U d = (F d).filter fun i => κ d i = p := by simp [U]
      have Ue : U e = B.image (lab L e) := by simp [U, de.symm]
      have Uf : U f = (F f).filter fun i => κ f i = p + q := by simp [U, df.symm, ef.symm]
      have all : ∀ g, g = d ∨ g = e ∨ g = f := fin3_all de df ef
      have cU : (U e).card = a := by
        rw [Ue, ← cB]
        exact Finset.card_image_of_injOn fun x hx y hy k =>
          h.lab_inj de ((hB x hx).1.trans (hB y hy).1.symm) k
      have big := mix e U r
        (fun g i hi => by
          rcases all g with rfl | rfl | rfl
          · rw [Ud] at hi; simpa [r] using (mem_filter.mp hi).2
          · rw [Ue] at hi
            obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
            simpa [r, de.symm] using hq x hx
          · rw [Uf] at hi; simpa [r, df.symm, ef.symm] using (mem_filter.mp hi).2)
        (sum_perm de df ef (by
          simp only [r, ite_true, de.symm, df.symm, ef.symm, ite_false]; exact hκ.two _))
        cU
        (fun g hg => by
          rcases all g with rfl | rfl | rfl
          · rwa [Ud]
          · exact absurd rfl hg
          · rwa [Uf])
      obtain ⟨y, hy, hC⟩ : ∃ y ∈ U e, a - 1 < ((box L U).filter fun x => lab L e x = y).card :=
        Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
          (fun x hx => (mem_filter.mp hx).2 e) (by rw [cU]; exact big)
      refine renew e d f y p ((box L U).filter fun x => lab L e x = y) de.symm ef df (by omega)
        fun x hx => ?_
      obtain ⟨hx, xy⟩ := mem_filter.mp hx
      have hx := (mem_filter.mp hx).2
      have xd := hx d; have xf := hx f
      rw [Ud] at xd; rw [Uf] at xf; rw [Ue] at hy
      obtain ⟨b, hb, by'⟩ := mem_image.mp hy
      exact ⟨xy, (mem_filter.mp xd).2, (mem_filter.mp xd).1, (mem_filter.mp xf).1,
        hY b hb e x (xy.trans by'.symm)⟩
    have hq' : ∀ x ∈ B, κ f (lab L f x) = κ d j + q := fun x hx => by
      have := hκ.sum de df ef x
      rw [(hB x hx).1, (hB x hx).2] at this
      rw [← zero_add (κ d j + q), ← hκ.two (κ f (lab L f x)), add_assoc,
        add_comm (κ f (lab L f x)) (κ d j + q), this, add_zero]
    -- the classes with many rows left free
    let A : Finset E := univ.filter fun p => δ ≤ ((F d).filter fun i => κ d i = p).card
    have cA : k ≤ A.card := by
      have c1 : ((F d).filter fun i => κ d i ∈ A).card ≤ s * A.card :=
        Finset.card_le_mul_card_image_of_maps_to (f := κ d) (fun i hi => (mem_filter.mp hi).2) _
          fun p _ => (card_le_card fun i hi => mem_filter.mpr
            ⟨mem_univ _, (mem_filter.mp hi).2⟩).trans (hκ.size d p).le
      have c2 : ((F d).filter fun i => ¬ κ d i ∈ A).card ≤ δ * (univ : Finset E).card :=
        Finset.card_le_mul_card_image_of_maps_to (f := κ d) (fun i _ => mem_univ _) _ fun p _ => by
          by_cases hp : p ∈ A
          · rw [Finset.card_eq_zero.mpr]; · exact Nat.zero_le _
            refine Finset.filter_eq_empty_iff.mpr fun i hi e => (mem_filter.mp hi).2 (by rwa [e])
          · have : ((F d).filter fun i => κ d i = p).card < δ := by simpa [A] using hp
            exact (card_le_card fun i hi => mem_filter.mpr
              ⟨(mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩).trans this.le
      have c3 := Finset.card_filter_add_card_filter_not (s := F d) (fun i => κ d i ∈ A)
      rw [Finset.card_univ, ← hN] at c2
      have := cF d
      by_contra lt
      push Not at lt
      have c4 : s * A.card + s ≤ k * s := by
        calc s * A.card + s = (A.card + 1) * s := by ring
          _ ≤ k * s := Nat.mul_le_mul_right _ lt
      rw [mul_comm δ N] at c2
      omega
    -- otherwise many cells of the old line are left
    let W : Finset (I × I) := univ.filter fun x => lab L d x = j
    have inj : ∀ g, d ≠ g → Set.InjOn (lab L g) W := fun g dg x hx y hy k =>
      h.lab_inj dg ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) k
    have cW : ∀ g, d ≠ g → ∀ S : Finset I, (W.filter fun x => lab L g x ∈ S).card = S.card :=
      fun g dg S => by
        refine Finset.card_nbij (lab L g) (fun x hx => (mem_filter.mp hx).2)
          ((inj g dg).mono fun x hx => (mem_filter.mp hx).1) fun i hi => ?_
        obtain ⟨x, x1, x2⟩ := h.meet dg j i
        exact ⟨x, mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, x1⟩, x2 ▸ hi⟩), x2⟩
    let t : I × I → Prop := fun x => κ e (lab L e x) + (κ d j + q) ∈ A
    have hS : ∀ g, d ≠ g → (∀ p ∈ A, ∀ x ∈ W, κ e (lab L e x) + (κ d j + q) = p →
          ((F g).filter fun i => κ g i = κ g (lab L g x)).card < δ) →
        ((W.filter fun x => lab L g x ∈ F g).filter t).card ≤ δ * N := fun g dg hg => by
      refine (Finset.card_le_mul_card_image_of_maps_to (t := univ)
        (f := fun x => κ e (lab L e x) + (κ d j + q)) (fun _ _ => mem_univ _) δ fun p _ => ?_)
      rcases Finset.eq_empty_or_nonempty (((W.filter fun x => lab L g x ∈ F g).filter t).filter
        fun x => κ e (lab L e x) + (κ d j + q) = p) with e0 | ⟨z, hz⟩
      · rw [e0]; exact Nat.zero_le _
      obtain ⟨hz, zp⟩ := mem_filter.mp hz
      obtain ⟨hz, zt⟩ := mem_filter.mp hz
      have zW := (mem_filter.mp hz).1
      refine le_trans ?_ (hg p (zp ▸ zt) z zW zp).le
      refine Finset.card_le_card_of_injOn (lab L g) (fun x hx => ?_)
        ((inj g dg).mono fun x hx => (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1)
      obtain ⟨hx, xp⟩ := mem_filter.mp hx
      obtain ⟨hx, _⟩ := mem_filter.mp hx
      obtain ⟨xW, xF⟩ := mem_filter.mp hx
      refine mem_coe.mpr (mem_filter.mpr ⟨xF, ?_⟩)
      have exz : κ e (lab L e x) = κ e (lab L e z) := add_right_cancel (xp.trans zp.symm)
      by_cases ge : g = e
      · rw [ge, exz]
      · have gf : g = f := ((fin3_all de df ef g).resolve_left dg.symm).resolve_left ge
        subst gf
        have s1 := hκ.sum de dg ef x
        have s2 := hκ.sum de dg ef z
        rw [(mem_filter.mp xW).2, exz] at s1
        rw [(mem_filter.mp zW).2] at s2
        exact add_left_cancel (s1.trans s2.symm)
    have hSf := hS f df fun p hp x hx xp => by
      by_contra c
      push Not at c
      refine cross e f q de df ef (fun x hx => (hB x hx).2) p (mem_filter.mp hp).2 ?_
      have s1 := hκ.sum de df ef x
      rw [(mem_filter.mp hx).2] at s1
      have : κ f (lab L f x) = p + q := by
        have e1 : κ f (lab L f x) = κ d j + κ e (lab L e x) := by
          rw [← add_zero (κ f (lab L f x)), ← hκ.two (κ d j + κ e (lab L e x)), ← add_assoc,
            add_comm (κ f (lab L f x)), s1, zero_add]
        rw [e1, ← xp, add_assoc, add_assoc, hκ.two q, add_zero, add_comm]
      rwa [this] at c
    have hSe := hS e de fun p hp x hx xp => by
      by_contra c
      push Not at c
      refine cross f e (κ d j + q) df de ef.symm hq' p (mem_filter.mp hp).2 ?_
      have : κ e (lab L e x) = p + (κ d j + q) := by
        rw [← xp, add_assoc, hκ.two, add_zero]
      rwa [this] at c
    have cT : (W.filter fun x => ¬ t x).card + k * s ≤ N * s := by
      have c1 : (W.filter t).card = A.card * s := by
        refine (Finset.card_eq_sum_card_fiberwise (f := fun x => κ e (lab L e x) + (κ d j + q))
          (t := A) fun x hx => (mem_filter.mp hx).2).trans (Finset.sum_const_nat fun p hp => ?_)
        rw [← hκ.size e (p + (κ d j + q)), ← cW e de]
        congr 1
        ext x
        simp only [mem_filter, mem_univ, true_and]
        have : κ e (lab L e x) + (κ d j + q) = p ↔ κ e (lab L e x) = p + (κ d j + q) :=
          ⟨fun h => by rw [← h, add_assoc, hκ.two, add_zero],
            fun h => by rw [h, add_assoc, hκ.two, add_zero]⟩
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, this.mp h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [this.mpr h3]; exact hp⟩, this.mpr h3⟩
      have c2 : W.card = N * s := by
        have := cW e de univ
        simp only [mem_univ, filter_true] at this
        rw [this, Finset.card_eq_sum_card_fiberwise (f := κ e) (t := univ) fun _ _ => mem_univ _,
          Finset.sum_const_nat fun p _ => hκ.size e p, Finset.card_univ]
      have c3 := Finset.card_filter_add_card_filter_not (s := W) t
      have c4 : k * s ≤ A.card * s := Nat.mul_le_mul_right _ cA
      omega
    let Se := W.filter fun x => lab L e x ∈ F e
    let Sf := W.filter fun x => lab L f x ∈ F f
    have big : (univ : Finset E).card * (a - 1) < (Se ∩ Sf).card := by
      have u1 := Finset.card_union_add_card_inter Se Sf
      have u2 : (Se ∪ Sf).card ≤ (W.filter fun x => ¬ t x).card + (Se.filter t).card
          + (Sf.filter t).card := by
        refine (card_le_card (t := (W.filter fun x => ¬ t x) ∪ Se.filter t ∪ Sf.filter t)
          fun x hx => ?_).trans ((card_union_le _ _).trans
            (Nat.add_le_add_right (card_union_le _ _) _))
        by_cases tx : t x
        · rcases mem_union.mp hx with hx | hx
          · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, tx⟩))
          · exact mem_union_right _ (mem_filter.mpr ⟨hx, tx⟩)
        · refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨?_, tx⟩))
          rcases mem_union.mp hx with hx | hx <;> exact (mem_filter.mp hx).1
      have u3 : Se.card = (F e).card := cW e de _
      have u4 : Sf.card = (F f).card := cW f df _
      have f1 := cF e
      have f2 := cF f
      change (Se.filter t).card ≤ _ at hSe
      change (Sf.filter t).card ≤ _ at hSf
      rw [Finset.card_univ, ← hN]
      have e1 : N * (a + 2 * δ) = N * a + 2 * (δ * N) := by ring
      have e2 : N * (a - 1) ≤ N * a := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    obtain ⟨p, _, hp⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := fun x => κ e (lab L e x)) (fun _ _ => mem_univ _) big
    refine renew d e f j p ((Se ∩ Sf).filter fun x => κ e (lab L e x) = p) de df ef (by omega)
      fun x hx => ?_
    obtain ⟨hx, xp⟩ := mem_filter.mp hx
    obtain ⟨x1, x2⟩ := mem_inter.mp hx
    obtain ⟨b, hb⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
    have xj := (mem_filter.mp (mem_filter.mp x1).1).2
    exact ⟨xj, xp, (mem_filter.mp x1).2, (mem_filter.mp x2).2,
      hY b hb d x (xj.trans (hB b hb).1.symm)⟩

/-- **The bound.** If there are `2 ^ r` classes, the target cannot be found with fewer than about
`(2/3 + 1/(3·4^⌈r/2⌉)) n` probes. -/
theorem class_lower {L : I → I → I} (h : IsLatin L) {κ : Fin 3 → I → E} {s a δ m r : ℕ}
    (hκ : IsClassing L κ s) (cE : Fintype.card E = 2 ^ r) (a2 : 2 ≤ a)
    (mix : ClassMixing L κ a δ) (aI : 2 ^ r * a ≤ Fintype.card I)
    (hm : m ∈ probeNumbers (latinGraph L)) :
    (2 / 3 + 1 / (3 * 4 ^ ((r + 1) / 2)) : ℝ) * Fintype.card I ≤ m + 2 ^ r * (a + 2 * δ) := by
  have cI : Fintype.card I = 2 ^ r * s := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := κ 0) (t := univ)
      fun _ _ => mem_univ _, Finset.sum_const_nat fun p _ => hκ.size 0 p, Finset.card_univ, cE]
  have pos : 0 < 2 ^ r := by positivity
  have as : a ≤ s := by rw [cI] at aI; exact Nat.le_of_mul_le_mul_left aI pos
  -- start: some class of cells on one row
  have start : ∀ k : ℕ, k * s + 2 ^ r * δ + m < 2 ^ r * s + s →
      2 ^ r * (a + 2 * δ) + 2 ^ r * s + 2 * m < 2 * (2 ^ r * s) + k * s → False := by
    intro k h1 h2
    have sz := hκ.size 1 0
    obtain ⟨T, hT, cT⟩ := Finset.exists_subset_card_eq (sz ▸ as)
    have : Nonempty I := by
      obtain ⟨i, -⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨i⟩
    obtain ⟨j⟩ := this
    refine class_evade h hκ a2 mix (k := k) (by rwa [cE, cI]) (by rwa [cE, cI]) hm 0 1 j 0
      (T.image fun c => (j, c)) (by decide)
      (by rw [Finset.card_image_of_injective _ fun _ _ e => (Prod.ext_iff.mp e).2, cT])
      (fun x hx => ?_) fun _ _ _ _ _ => mem_univ _
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
    exact ⟨rfl, (mem_filter.mp (hT hc)).2⟩
  by_contra lt
  push Not at lt
  rw [cI] at lt
  push_cast at lt
  have p4 : ∀ j : ℕ, ∃ t : ℕ, 4 ^ j = 3 * t + 1 := fun j => by
    induction j with
    | zero => exact ⟨0, rfl⟩
    | succ j ih => obtain ⟨t, ht⟩ := ih; exact ⟨4 * t + 1, by rw [pow_succ, ht]; ring⟩
  have s0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have d0 : (0 : ℝ) ≤ 2 ^ r * δ := by positivity
  have a0 : (0 : ℝ) ≤ 2 ^ r * a := by positivity
  rcases Nat.even_or_odd' r with ⟨j, hj | hj⟩
  · obtain ⟨t, ht⟩ := p4 j
    have e1 : 2 ^ r = 3 * t + 1 := by rw [hj, pow_mul]; exact ht
    have e2 : (2 : ℝ) ^ r = 3 * t + 1 := by exact_mod_cast e1
    have e3 : (4 : ℝ) ^ ((r + 1) / 2) = 3 * t + 1 := by
      rw [show (r + 1) / 2 = j by omega]; exact_mod_cast ht
    have t0 : (0 : ℝ) < 3 * t + 1 := by positivity
    have key : (2 / 3 + 1 / (3 * (3 * t + 1)) : ℝ) * ((3 * t + 1) * s) = (2 * t + 1) * s := by
      field_simp; ring
    rw [e3, e2, key] at lt
    rw [e2] at d0 a0
    refine start (t + 1) ?_ ?_ <;> rw [e1] <;> rify <;> nlinarith
  · obtain ⟨t, ht⟩ := p4 (j + 1)
    have e0 : 2 * 2 ^ r = 3 * t + 1 := by
      rw [← ht, hj, ← pow_succ', show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]; norm_num
    obtain ⟨u, hu⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
    subst hu
    have e1 : 2 ^ r = 3 * u + 2 := by omega
    have e2 : (2 : ℝ) ^ r = 3 * u + 2 := by exact_mod_cast e1
    have e3 : (4 : ℝ) ^ ((r + 1) / 2) = 2 * (3 * u + 2) := by
      rw [show (r + 1) / 2 = j + 1 by omega]
      have : (4 : ℝ) ^ (j + 1) = 3 * (2 * u + 1) + 1 := by exact_mod_cast ht
      rw [this]; ring
    have t0 : (0 : ℝ) < 3 * u + 2 := by positivity
    have key : (2 / 3 + 1 / (3 * (2 * (3 * u + 2))) : ℝ) * ((3 * u + 2) * s)
        = (2 * u + 3 / 2) * s := by
      field_simp; ring
    rw [e3, e2, key] at lt
    rw [e2] at d0 a0
    refine start (u + 1) ?_ ?_ <;> rw [e1] <;> rify <;> nlinarith

/-- The multiplication table of a group is a Latin square. -/
lemma isLatin_mul (G : Type*) [Group G] : IsLatin fun x y : G => x * y :=
  ⟨fun r => (Equiv.mulLeft r).bijective, fun c => (Equiv.mulRight c).bijective⟩

/-- **Groups.** Let `φ` map a group `G` of order `n` onto `(ℤ/2)^r`, or any group `E` of exponent two
and order `2 ^ r`. Suppose that three sets in cosets of its kernel with sum zero, one with `a` members
and two with at least `δ`, always have more than `a (a - 1)` products. Then the localization number of
the table is at least `(2/3 + 1/(3·4^⌈r/2⌉)) n - 2^r (a + 2 δ)`. -/
theorem group_lower {G : Type*} [Group G] [Fintype G] [DecidableEq G] {φ : G → E} {r a δ m : ℕ}
    (hφ : ∀ x y, φ (x * y) = φ x + φ y) (sur : Function.Surjective φ) (two : ∀ p : E, p + p = 0)
    (cE : Fintype.card E = 2 ^ r) (a2 : 2 ≤ a) (aG : 2 ^ r * a ≤ Fintype.card G)
    (mix : ClassMixing (fun x y : G => x * y) (fun _ => φ) a δ)
    (hm : m ∈ probeNumbers (latinGraph fun x y : G => x * y)) :
    (2 / 3 + 1 / (3 * 4 ^ ((r + 1) / 2)) : ℝ) * Fintype.card G ≤ m + 2 ^ r * (a + 2 * δ) := by
  refine class_lower (isLatin_mul G) (s := (univ.filter fun x => φ x = 0).card)
    ⟨two, fun _ p => ?_, fun x => ?_⟩ cE a2 mix aG hm
  · obtain ⟨g, rfl⟩ := sur p
    have one : φ (1 : G) = 0 := by simpa using hφ 1 1
    have inv : φ g⁻¹ = φ g := by
      have e : φ g⁻¹ + φ g = 0 := by rw [← hφ, inv_mul_cancel, one]
      exact add_right_cancel (e.trans (two (φ g)).symm)
    refine Finset.card_nbij' (fun x => g⁻¹ * x) (fun x => g * x) ?_ ?_ ?_ ?_
    all_goals intro x hx
    all_goals simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at *
    · rw [hφ, hx, inv, two]
    · rw [hφ, hx, add_zero]
    · simp
    · simp
  · change φ x.1 + φ x.2 + φ (x.1 * x.2) = 0
    rw [hφ, two]

end MetricDimension
