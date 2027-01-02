import MetricDimension.Probe
import MetricDimension.Polarity

/-! The localization number of a polarity graph of a projective plane of order `q`: at most `q + 1`,
and more than `q + 1 - 2w` whenever `q ≤ w ^ 2`. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {V : Type*} [Fintype V] [DecidableEq V] {r : V → V → Prop} [DecidableRel r] {q m : ℕ}

namespace Polar
variable (h : Polar r q)
include h

lemma dist_pos {a b : V} (hab : a ≠ b) : (relGraph r h.symm).dist a b ≠ 0 := by
  by_cases e : (relGraph r h.symm).Adj a b
  · rw [SimpleGraph.dist_eq_one_iff_adj.mpr e]; omega
  · rw [dist_eq_two h.diamTwo hab e]; omega

lemma cls_mem {Y P : Finset V} {u v : V} (hu : u ∈ cls (relGraph r h.symm) Y P v) (hv : v ∈ P) :
    u = v := by
  by_contra hne
  have := (mem_filter.mp hu).2 v hv
  rw [SimpleGraph.dist_self] at this
  exact h.dist_pos hne this

lemma cls_mem' {Y P : Finset V} {u v : V} (hu : u ∈ cls (relGraph r h.symm) Y P v) (hv : u ∈ P) :
    u = v := by
  by_contra hne
  have := (mem_filter.mp hu).2 u hv
  rw [SimpleGraph.dist_self] at this
  exact h.dist_pos (Ne.symm hne) this.symm

/-- Places with the same answers lie on the lines of the same probes. -/
lemma cls_rel {Y P : Finset V} {u v p : V} (hu : u ∈ cls (relGraph r h.symm) Y P v) (hp : p ∈ P)
    (hv : v ∉ P) : r u p ↔ r v p := by
  have uP : u ∉ P := fun k => hv (h.cls_mem' hu k ▸ k)
  have e : (relGraph r h.symm).Adj u p ↔ (relGraph r h.symm).Adj v p := by
    rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj,
      (mem_filter.mp hu).2 p hp]
  have e1 : (relGraph r h.symm).Adj u p ↔ r u p :=
    ⟨fun k => k.2, fun k => ⟨fun e => uP (e ▸ hp), k⟩⟩
  have e2 : (relGraph r h.symm).Adj v p ↔ r v p :=
    ⟨fun k => k.2, fun k => ⟨fun e => hv (e ▸ hp), k⟩⟩
  rw [← e1, ← e2, e]

lemma cl_rel {A : Finset V} {v : V} (hv : v ∈ cl (relGraph r h.symm) A) :
    ∃ a ∈ A, v = a ∨ r v a := by
  obtain ⟨a, ha, e⟩ := mem_cl.mp hv
  exact ⟨a, ha, e.imp id fun e => e.2⟩

/-- At most one place on two different lines. -/
lemma uniq' {x y z w : V} (hxy : x ≠ y) (h1 : r z x) (h2 : r z y) (h3 : r w x) (h4 : r w y) :
    z = w := h.uniq hxy (h.symm _ _ h1) (h.symm _ _ h2) (h.symm _ _ h3) (h.symm _ _ h4)

/-- At most `s` places on the line of `c`, not all of it. -/
def LineGood (_h : Polar r q) (s : ℕ) : Prop :=
  ∀ (c : V) (A : Finset V), (∀ x ∈ A, r c x) → A.card ≤ s → (∃ m, r c m ∧ m ∉ A ∧ m ≠ c) →
    Good (relGraph r _h.symm) (q + 1) A

lemma line_step (hq : 6 ≤ q) {s : ℕ} (hs : s + 1 ≤ q) (IH : h.LineGood s) : h.LineGood (s + 1) := by
  intro c A hA cA ⟨m, cm, mA, mc⟩ hA1
  have IH' : ∀ (t : V) (B : Finset V), (∀ x ∈ B, r t x) → B.card ≤ s →
      Good (relGraph r h.symm) (q + 1) B := fun t B hB cB => by
    refine IH t B hB cB ?_
    obtain ⟨z, hz, hz2⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [h.deg]; exact (Finset.card_insert_le _ _).trans_lt (by omega) :
        (insert t B).card < (univ.filter (r t)).card)
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_or] at hz hz2
    exact ⟨z, hz, hz2.2, hz2.1⟩
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have c1 := hA x1 hx1
  obtain ⟨m', m1, m2⟩ := h.ex mc
  obtain ⟨y, my, yc, ym'⟩ := h.other (by omega) m c m'
  have nyc : ¬ r c y := fun e => ym' (h.uniq mc my e m1 m2)
  -- the line of `y` meets that of `c` in `m` only
  have only : ∀ z, r y z → r c z → z = m := fun z h1 h2 => h.uniq yc h1 h2 (h.symm _ _ my) cm
  -- the second point that is left out
  have pick : ∃ d, r y d ∧ d ≠ m ∧ d ≠ y ∧ (¬ r c c → A.card = 2 →
      ∀ v ∈ cl (relGraph r h.symm) A, r v c → ¬ r v d) := by
    by_cases hc : ¬ r c c ∧ A.card = 2
    · obtain ⟨hcc, h2⟩ := hc
      let T := (cl (relGraph r h.symm) A).filter fun v => r v c
      have cT : T.card ≤ 4 := by
        have sub : T ⊆ A ∪ A.biUnion fun a => univ.filter fun v => r a v ∧ r c v := by
          intro v hv
          obtain ⟨v1, v2⟩ := mem_filter.mp hv
          obtain ⟨a, ha, e⟩ := h.cl_rel v1
          rcases e with rfl | e
          · exact mem_union_left _ ha
          · exact mem_union_right _ (mem_biUnion.mpr ⟨a, ha, by simp [h.symm _ _ e, h.symm _ _ v2]⟩)
        have b := Finset.card_biUnion_le_card_mul A
          (fun a => univ.filter fun v => r a v ∧ r c v) 1 fun a ha =>
            (h.meet a c fun e => hcc (by have := hA a ha; rwa [e] at this)).le
        have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
        omega
      let B := T.biUnion fun v => univ.filter fun d => r v d ∧ r y d
      have cB : B.card ≤ 4 := by
        have b := Finset.card_biUnion_le_card_mul T
          (fun v => univ.filter fun d => r v d ∧ r y d) 1 fun v hv =>
            (h.meet v y fun e => nyc (e ▸ h.symm _ _ (mem_filter.mp hv).2)).le
        have b : B.card ≤ T.card * 1 := b
        omega
      obtain ⟨d, hd, hd2⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by rw [h.deg]
            have := Finset.card_insert_le m (insert y B)
            have := Finset.card_insert_le y B
            omega : (insert m (insert y B)).card < (univ.filter (r y)).card)
      simp only [mem_filter, mem_univ, true_and, mem_insert, not_or] at hd hd2
      exact ⟨d, hd, hd2.1, hd2.2.1, fun _ _ v hv vc vd => hd2.2.2
        (mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hv, vc⟩, by simp [vd, hd]⟩)⟩
    · obtain ⟨d, h1, h2, h3⟩ := h.other (by omega) y m y
      exact ⟨d, h1, h2, h3, fun a b => (hc ⟨a, b⟩).elim⟩
  obtain ⟨d, yd, dm, dy, hd⟩ := pick
  let N := ((univ.filter (r y)).erase m).erase d
  have hN : ∀ t, t ∈ N ↔ t ≠ d ∧ t ≠ m ∧ r y t := fun t => by simp [N]
  have cN : N.card = q - 1 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem, h.deg]
    · rfl
    · simpa using h.symm _ _ my
    · simp [dm, yd]
  have cP : (insert c (insert x1 N)).card ≤ q + 1 := by
    have := Finset.card_insert_le c (insert x1 N)
    have := Finset.card_insert_le x1 N
    omega
  have PN : ∀ t ∈ N, t ∈ insert c (insert x1 N) := fun t ht => by simp [ht]
  have Pc : c ∈ insert c (insert x1 N) := by simp
  have Px : x1 ∈ insert c (insert x1 N) := by simp
  obtain ⟨p1, hp1, p2, hp2, hpp⟩ := Finset.one_lt_card.mp (by omega : 1 < N.card)
  set Y := cl (relGraph r h.symm) A with hY
  refine .probe Y _ cP fun v hv => ?_
  change Good (relGraph r h.symm) (q + 1) _
  by_cases vP : v ∈ insert c (insert x1 N)
  · exact good_sub fun u hu => h.cls_mem hu vP
  set C := cls (relGraph r h.symm) Y (insert c (insert x1 N)) v with hC
  have out : ∀ u ∈ C, u ∉ insert c (insert x1 N) := fun u hu k => vP (h.cls_mem' hu k ▸ k)
  have inY : ∀ u ∈ C, u ∈ Y := fun u hu => (mem_filter.mp hu).1
  have rel : ∀ u ∈ C, ∀ p ∈ insert c (insert x1 N), (r u p ↔ r v p) := fun u hu p hp =>
    h.cls_rel hu hp vP
  have isy : ∀ u, r u p1 → r u p2 → u = y := fun u e1 e2 =>
    h.uniq' hpp e1 e2 ((hN _).mp hp1).2.2 ((hN _).mp hp2).2.2
  by_cases vy : v = y
  · refine good_sub (v := y) fun u hu => isy u ?_ ?_
    · rw [rel u hu p1 (PN _ hp1), vy]; exact ((hN _).mp hp1).2.2
    · rw [rel u hu p2 (PN _ hp2), vy]; exact ((hN _).mp hp2).2.2
  have uy : ∀ u ∈ C, u ≠ y := fun u hu e => vy (isy v
    (by rw [← rel u hu p1 (PN _ hp1), e]; exact ((hN _).mp hp1).2.2)
    (by rw [← rel u hu p2 (PN _ hp2), e]; exact ((hN _).mp hp2).2.2))
  have foot : ∀ u ∈ C, ∃ t, r y t ∧ r u t := fun u hu => h.ex (Ne.symm (uy u hu))
  -- places on the line of `t`, away from those of `x1` and `c`
  have proj : ∀ t, r y t → t ≠ m → (∀ u ∈ C, r u t ∧ ¬ r u x1 ∧ ¬ r u c) →
      Good (relGraph r h.symm) (q + 1) C := by
    intro t yt tm H
    refine IH' t C (fun u hu => h.symm _ _ (H u hu).1) ?_
    have own : ∀ u ∈ C, ∃ x, x ∈ A.erase x1 ∧ r u x := fun u hu => by
      obtain ⟨x, hx, e⟩ := h.cl_rel (inY u hu)
      rcases e with rfl | e
      · exact ((H u hu).2.2 (h.symm _ _ (hA u hx))).elim
      · exact ⟨x, mem_erase.mpr ⟨fun k => (H u hu).2.1 (k ▸ e), hx⟩, e⟩
    choose! f f1 f2 using own
    have := Finset.card_le_card_of_injOn f (fun u hu => f1 u hu) fun u hu w hw e => by
      have tf : t ≠ f u := fun k => tm (only t yt (k ▸ hA _ (Finset.mem_of_mem_erase (f1 u hu))))
      exact h.uniq' tf (H u hu).1 (f2 u hu) (H w hw).1 (e ▸ f2 w hw)
    rw [Finset.card_erase_of_mem hx1] at this
    omega
  have offc : ∀ t, r y t → t ≠ m → t ≠ c ∧ t ≠ x1 := fun t yt tm =>
    ⟨fun e => nyc (h.symm _ _ (e ▸ yt)), fun e => tm (only t yt (e ▸ c1))⟩
  by_cases hq' : ∃ t ∈ N, r v t
  · obtain ⟨t, tN, vt⟩ := hq'
    obtain ⟨-, tm, yt⟩ := (hN t).mp tN
    obtain ⟨tc, tx⟩ := offc t yt tm
    have ut : ∀ u ∈ C, r u t := fun u hu => (rel u hu t (PN _ tN)).mpr vt
    by_cases vx : r v x1
    · exact good_sub fun u hu => h.uniq' tx (ut u hu) ((rel u hu x1 Px).mpr vx) vt vx
    by_cases vc : r v c
    · exact good_sub fun u hu => h.uniq' tc (ut u hu) ((rel u hu c Pc).mpr vc) vt vc
    exact proj t yt tm fun u hu => ⟨ut u hu, fun e => vx ((rel u hu x1 Px).mp e),
      fun e => vc ((rel u hu c Pc).mp e)⟩
  · push Not at hq'
    have md : ∀ u ∈ C, r u m ∨ r u d := fun u hu => by
      obtain ⟨t, yt, ut⟩ := foot u hu
      by_contra hh
      push Not at hh
      have tN := (hN t).mpr ⟨fun e => hh.2 (e ▸ ut), fun e => hh.1 (e ▸ ut), yt⟩
      exact hq' t tN ((rel u hu t (PN _ tN)).mp ut)
    obtain ⟨dc, dx⟩ := offc d yd dm
    by_cases vc : r v c
    · have uc : ∀ u ∈ C, r u c := fun u hu => (rel u hu c Pc).mpr vc
      by_cases cc : r c c
      · have ud : ∀ u ∈ C, r u d := fun u hu => (md u hu).resolve_left fun e =>
          out u hu (h.uniq' mc e (uc u hu) cm cc ▸ Pc)
        exact good_one (Finset.card_le_one.mpr fun u hu w hw =>
          h.uniq' dc (ud u hu) (uc u hu) (ud w hw) (uc w hw))
      by_cases c2 : A.card = 2
      · have um : ∀ u ∈ C, r u m := fun u hu => (md u hu).resolve_right
          (hd cc c2 u (inY u hu) (uc u hu))
        exact good_one (Finset.card_le_one.mpr fun u hu w hw =>
          h.uniq' mc (um u hu) (uc u hu) (um w hw) (uc w hw))
      · refine IH' c C (fun u hu => h.symm _ _ (uc u hu)) ?_
        have e : C ⊆ (C.filter fun u => r u m) ∪ C.filter fun u => r u d := fun u hu => by
          rcases md u hu with k | k
          · exact mem_union_left _ (mem_filter.mpr ⟨hu, k⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hu, k⟩)
        have one : ∀ t, t ≠ c → (C.filter fun u => r u t).card ≤ 1 := fun t tc =>
          Finset.card_le_one.mpr fun u hu w hw => by
            obtain ⟨hu, h1⟩ := mem_filter.mp hu
            obtain ⟨hw, h2⟩ := mem_filter.mp hw
            exact h.uniq' tc h1 (uc u hu) h2 (uc w hw)
        have := (Finset.card_le_card e).trans (Finset.card_union_le _ _)
        have := one m mc
        have := one d dc
        omega
    · have nc : ∀ u ∈ C, ¬ r u c := fun u hu e => vc ((rel u hu c Pc).mp e)
      have ud : ∀ u ∈ C, r u d := fun u hu => (md u hu).resolve_left fun e => by
        obtain ⟨x, hx, k⟩ := h.cl_rel (inY u hu)
        rcases k with rfl | k
        · exact nc u hu (h.symm _ _ (hA u hx))
        · have xm : x ≠ m := fun e => mA (e ▸ hx)
          exact out u hu (h.uniq' xm k e (hA x hx) cm ▸ Pc)
      by_cases vx : r v x1
      · exact good_one (Finset.card_le_one.mpr fun u hu w hw =>
          h.uniq' dx (ud u hu) ((rel u hu x1 Px).mpr vx) (ud w hw) ((rel w hw x1 Px).mpr vx))
      · exact proj d yd dm fun u hu => ⟨ud u hu, fun e => vx ((rel u hu x1 Px).mp e), nc u hu⟩

lemma line_good (hq : 6 ≤ q) : ∀ s ≤ q, h.LineGood s
  | 0, _ => fun _ _ _ hc _ => good_one (by omega)
  | s + 1, hs => h.line_step hq hs (line_good hq s (by omega))

/-- **The strategy.** With `q + 1` probes in each round the robber is always found. -/
theorem win (hq : 6 ≤ q) : Win (relGraph r h.symm) (q + 1) univ := by
  have ne : 0 < Fintype.card V := by rw [h.card]; positivity
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp ne
  have hP : ∀ t, t ∈ univ.filter (r y) ↔ r y t := fun t => by simp
  obtain ⟨p1, hp1, p2, hp2, hpp⟩ := Finset.one_lt_card.mp
    (by rw [h.deg]; omega : 1 < (univ.filter (r y)).card)
  have isy : ∀ u, r u p1 → r u p2 → u = y := fun u e1 e2 =>
    h.uniq' hpp e1 e2 ((hP _).mp hp1) ((hP _).mp hp2)
  refine .probe _ (univ.filter (r y)) (h.deg y).le fun v _ => ?_
  change Good (relGraph r h.symm) (q + 1) _
  by_cases vP : v ∈ univ.filter (r y)
  · exact good_sub fun u hu => h.cls_mem hu vP
  by_cases vy : v = y
  · refine good_sub (v := y) fun u hu => isy u ?_ ?_
    · rw [h.cls_rel hu hp1 vP, vy]; exact (hP _).mp hp1
    · rw [h.cls_rel hu hp2 vP, vy]; exact (hP _).mp hp2
  obtain ⟨t, yt, vt⟩ := h.ex (Ne.symm vy)
  have ty : y ≠ t := fun e => vP ((hP v).mpr (h.symm _ _ (e ▸ vt)))
  have ut : ∀ u ∈ cls (relGraph r h.symm) univ (univ.filter (r y)) v, r t u := fun u hu =>
    h.symm _ _ ((h.cls_rel hu ((hP t).mpr yt) vP).mpr vt)
  have uy : y ∉ cls (relGraph r h.symm) univ (univ.filter (r y)) v := fun hu => vy (isy v
    ((h.cls_rel hu hp1 vP).mp ((hP _).mp hp1)) ((h.cls_rel hu hp2 vP).mp ((hP _).mp hp2)))
  refine h.line_good hq q le_rfl t _ ut ?_ ⟨y, h.symm _ _ yt, uy, ty⟩
  have : cls (relGraph r h.symm) univ (univ.filter (r y)) v ⊆ (univ.filter (r t)).erase y :=
    fun u hu => mem_erase.mpr ⟨fun e => uy (e ▸ hu), by simpa using ut u hu⟩
  have := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (by simpa using h.symm _ _ yt), h.deg] at this
  omega

/-- The points on the lines of a set of `a` points: at least `(q + 1)² a / (a + q)`. -/
lemma spread (A : Finset V) :
    (q + 1) ^ 2 * A.card ≤ (univ.filter fun v => ∃ x ∈ A, r v x).card * (A.card + q) := by
  set N := univ.filter fun v => ∃ x ∈ A, r v x
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have off : ∀ v ∈ univ, v ∉ N → pcnt r A v = 0 := fun v _ hv => by
    rw [pcnt, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    exact hv (mem_filter.mpr ⟨mem_univ _, x, h1, h2⟩)
  have s1 : ∑ v ∈ N, pcnt r A v = (q + 1) * A.card := by
    rw [← h.sum_cnt A]; exact Finset.sum_subset (Finset.subset_univ _) off
  have s2 : ∑ v ∈ N, pcnt r A v ^ 2 = A.card * A.card + q * A.card := by
    rw [← h.sum_pairs A]
    simp_rw [pow_two]
    exact Finset.sum_subset (Finset.subset_univ _) fun v hv hn => by
      rw [off v hv hn, Nat.zero_mul]
  have cs := sq_sum_le_card_mul_sum_sq (s := N) (f := fun v => pcnt r A v)
  rw [s1, s2, Nat.cast_id] at cs
  have pos : 0 < A.card := Finset.card_pos.mpr hA
  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc _ = ((q + 1) * A.card) ^ 2 := by ring
    _ ≤ _ := cs
    _ = _ := by ring

/-- **The robber's side.** If `a` places always leave `a` places unseen, the robber is never found. -/
theorem evade {a : ℕ} (ha : 2 ≤ a) (hm : (m * (q + 2) + a) * (a + q) ≤ (q + 1) ^ 2 * a)
    {Y : Finset V} (hw : Win (relGraph r h.symm) m Y) :
    ∀ A : Finset V, A.card = a → (∀ v, (∃ x ∈ A, r v x) → v ∈ Y) → False := by
  induction hw with
  | probe Y P hP _ ih =>
    intro A cA hA
    let N := univ.filter fun v => ∃ x ∈ A, r v x
    let K := P.biUnion fun p => insert p (univ.filter (r p))
    have cK : K.card ≤ m * (q + 2) := by
      refine (Finset.card_biUnion_le_card_mul _ _ (q + 2) fun p _ => ?_).trans
        (Nat.mul_le_mul_right _ hP)
      exact (Finset.card_insert_le _ _).trans (by rw [h.deg])
    have sp := h.spread A
    rw [cA] at sp
    have cN : m * (q + 2) + a ≤ N.card :=
      Nat.le_of_mul_le_mul_right (hm.trans sp) (by omega)
    have big : a ≤ (N \ K).card := by
      have := Finset.le_card_sdiff K N; omega
    obtain ⟨B, hB, cB⟩ := Finset.exists_subset_card_eq big
    have val : ∀ z ∈ B, ∀ p ∈ P, (relGraph r h.symm).dist z p = 2 := fun z hz p hp => by
      have hz := (mem_sdiff.mp (hB hz)).2
      have hz : ∀ p ∈ P, z ≠ p ∧ ¬ r p z := fun p hp => by
        by_contra hh
        refine hz (mem_biUnion.mpr ⟨p, hp, ?_⟩)
        by_cases e : z = p
        · simp [e]
        · simp only [mem_insert, mem_filter, mem_univ, true_and]
          exact .inr (by by_contra k; exact hh ⟨e, k⟩)
      exact dist_eq_two h.diamTwo (hz p hp).1 fun e => (hz p hp).2 (h.symm _ _ e.2)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have inY : ∀ z ∈ B, z ∈ Y := fun z hz => hA z (by
      have := (mem_sdiff.mp (hB hz)).1; simpa [N] using this)
    have sub : B ⊆ cls (relGraph r h.symm) Y P v := fun z hz =>
      mem_filter.mpr ⟨inY z hz, fun p hp => by rw [val z hz p hp, val v hv p hp]⟩
    refine ih v (inY v hv) (lt_of_lt_of_le (by omega) (Finset.card_le_card sub)) B cB ?_
    rintro z ⟨x, hx, zx⟩
    refine mem_cl.mpr ⟨x, sub hx, ?_⟩
    by_cases e : z = x
    · exact .inl e
    · exact .inr ⟨e, zx⟩

/-- With `q ≤ w²`, more than `q + 1 - 2w` probes are needed. -/
theorem lower_probes {w : ℕ} (hq : 2 ≤ q) (hw : q ≤ w ^ 2) (hm : Win (relGraph r h.symm) m univ) :
    q + 2 ≤ m + 2 * w := by
  by_contra hlt
  have hm' : m + 2 * w ≤ q + 1 := by omega
  have w2 : 2 ≤ w := by
    by_contra k
    have : w ≤ 1 := by omega
    have : w ^ 2 ≤ 1 := by nlinarith
    omega
  obtain ⟨a, ha⟩ : ∃ a, a + q = (q + 1) * w := ⟨(q + 1) * w - q, by
    have : q ≤ (q + 1) * w := by nlinarith
    omega⟩
  have a2 : 2 ≤ a := by nlinarith
  have key : (m * (q + 2) + a) * (a + q) ≤ (q + 1) ^ 2 * a := by
    rw [ha]
    zify at *
    have ea : (a : ℤ) = (q + 1) * w - q := by linarith
    have m1 : (m : ℤ) ≤ q + 1 - 2 * w := by linarith
    have q0 : (0 : ℤ) ≤ q := by linarith
    have s1 : (m : ℤ) * (q + 2) + a ≤ (q + 1) * (q + 1 - w) := by
      have := mul_le_mul_of_nonneg_right m1 (by linarith : (0 : ℤ) ≤ q + 2)
      rw [ea]; nlinarith
    have s2 : ((q : ℤ) + 1 - w) * w ≤ a := by rw [ea]; nlinarith
    have p1 : (0 : ℤ) ≤ (q + 1) * w := by positivity
    calc ((m : ℤ) * (q + 2) + a) * ((q + 1) * w) ≤ (q + 1) * (q + 1 - w) * ((q + 1) * w) :=
          mul_le_mul_of_nonneg_right s1 p1
      _ = (q + 1) ^ 2 * ((q + 1 - w) * w) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left s2 (by positivity)
  have an : a ≤ (univ : Finset V).card := by
    rw [Finset.card_univ, h.card]
    have : a + q ≤ (q + 1) ^ 2 := by
      have : (a + q) * a ≤ (q + 1) ^ 2 * a := le_trans (by nlinarith [Nat.zero_le (m * (q + 2))]) key
      exact Nat.le_of_mul_le_mul_right this (by omega)
    nlinarith
  obtain ⟨A, _, cA⟩ := Finset.exists_subset_card_eq an
  exact h.evade a2 key hm A cA fun v _ => mem_univ v

end Polar

section Plane
open Configuration
variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
  [DecidableEq P] [DecidableEq L] [∀ (p : P) (l : L), Decidable (p ∈ l)]

instance (π : P ≃ L) (hπ : IsPolarity π) : DecidableRel (polarityGraph π hπ).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ x ∈ π y))

/-- **Theorem.** In the polarity graph of a projective plane of order `q ≥ 6`, `q + 1` probes in
each round always find the robber. -/
theorem polarity_win (π : P ≃ L) (hπ : IsPolarity π) (hq : 6 ≤ ProjectivePlane.order P L) :
    ProjectivePlane.order P L + 1 ∈ probeNumbers (polarityGraph π hπ) := hπ.polar.win hq

/-- **Theorem.** If `q ≤ w²`, at least `q + 2 - 2w` probes are needed. -/
theorem polarity_evade (π : P ≃ L) (hπ : IsPolarity π) {w : ℕ}
    (hw : ProjectivePlane.order P L ≤ w ^ 2) :
    ∀ m ∈ probeNumbers (polarityGraph π hπ), ProjectivePlane.order P L + 2 ≤ m + 2 * w :=
  fun _ hm => hπ.polar.lower_probes (ProjectivePlane.one_lt_order P L) hw hm

end Plane

end MetricDimension
