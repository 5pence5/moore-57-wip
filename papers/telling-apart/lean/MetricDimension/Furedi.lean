import MetricDimension.ProbeGeneral

/-! Füredi's graphs: the vertices are the classes of nonzero vectors of `F × F` under multiplication by
a subgroup `H` of order `t`, and different classes `x`, `y` are joined if `x · y ∈ H`. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (H : Subgroup Fˣ) [DecidablePred (· ∈ H)]

abbrev Vec (F : Type*) [Field F] := {v : F × F // v ≠ 0}

/-- The bilinear form. -/
def dot (x y : F × F) : F := x.1 * y.1 + x.2 * y.2

lemma dot_comm (x y : F × F) : dot x y = dot y x := by simp only [dot]; ring
lemma dot_smul (c : F) (x y : F × F) : dot x (c • y) = c * dot x y := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
lemma smul_dot (c : F) (x y : F × F) : dot (c • x) y = c * dot x y := by
  rw [dot_comm, dot_smul, dot_comm]

/-- `a` is in `H`, as an element of the field. -/
def InH (a : F) : Prop := ∃ h ∈ H, (h : F) = a

omit [Fintype F] [DecidableEq F] [DecidablePred (· ∈ H)] in
lemma inH_mul {h : Fˣ} (hh : h ∈ H) (a : F) : InH H (h * a) ↔ InH H a := by
  constructor
  · rintro ⟨g, hg, e⟩
    exact ⟨h⁻¹ * g, H.mul_mem (H.inv_mem hh) hg, by rw [Units.val_mul, e]; simp⟩
  · rintro ⟨g, hg, e⟩
    exact ⟨h * g, H.mul_mem hh hg, by rw [Units.val_mul, e]⟩

/-- Proportional by a member of `H`. -/
def rel : Setoid (Vec F) where
  r x y := ∃ h ∈ H, y.val = (h : F) • x.val
  iseqv := ⟨fun x => ⟨1, H.one_mem, by simp⟩,
    fun {x y} ⟨h, hh, e⟩ => ⟨h⁻¹, H.inv_mem hh, by rw [e, smul_smul]; simp⟩,
    fun {x y z} ⟨h, hh, e⟩ ⟨g, hg, e'⟩ => ⟨g * h, H.mul_mem hg hh, by
      rw [e', e, smul_smul, Units.val_mul]⟩⟩

abbrev Cls := Quotient (rel H)

noncomputable instance : Fintype (Cls H) := Fintype.ofFinite _
noncomputable instance : DecidableEq (Cls H) := Classical.decEq _

/-- The class of a nonzero vector. -/
def toCls (x : Vec F) : Cls H := Quotient.mk (rel H) x

lemma toCls_eq {x y : Vec F} : toCls H x = toCls H y ↔ ∃ h ∈ H, y.val = (h : F) • x.val :=
  Quotient.eq (r := rel H)

/-- The product of two classes is in `H`. -/
def meets (x y : Cls H) : Prop :=
  Quotient.liftOn₂' (s₁ := rel H) (s₂ := rel H) x y (fun a b => InH H (dot a.val b.val)) (by
    rintro a b a' b' ⟨h, hh, e⟩ ⟨g, hg, e'⟩
    simp only [e, e', dot_smul, smul_dot, inH_mul H hg, inH_mul H hh])

lemma meets_mk (x y : Vec F) : meets H (toCls H x) (toCls H y) ↔ InH H (dot x.val y.val) := Iff.rfl

lemma meets_comm {x y : Cls H} (h : meets H x y) : meets H y x := by
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  change InH H _ at h ⊢
  rwa [dot_comm]

def furedi : SimpleGraph (Cls H) where
  Adj x y := x ≠ y ∧ meets H x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, meets_comm H h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance : DecidableRel (furedi H).Adj := Classical.decRel _

/-- Each class has `t` vectors. -/
lemma cls_card (P : Cls H → Prop) [DecidablePred P] :
    (univ.filter P).card * Fintype.card H = (univ.filter fun v : Vec F => P (toCls H v)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := toCls H) (t := univ.filter P)
    (fun v hv => by simpa using hv)]
  rw [Finset.sum_congr rfl (g := fun _ => Fintype.card H), Finset.sum_const, smul_eq_mul]
  intro c hc
  induction c using Quotient.inductionOn with
  | h x =>
    rw [← card_univ]
    symm
    refine Finset.card_bij (fun (h : H) _ => (⟨(h.1 : F) • x.val, smul_ne_zero h.1.ne_zero x.2⟩ : Vec F)) ?_ ?_ ?_
    · intro h _
      have e : toCls H ⟨(h.1 : F) • x.val, smul_ne_zero h.1.ne_zero x.2⟩ = toCls H x :=
        ((toCls_eq H).mpr ⟨h.1, h.2, rfl⟩).symm
      have hc := (mem_filter.mp hc).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, e⟩
      rw [e]; exact hc
    · intro h _ g _ e
      have e := congrArg Subtype.val e
      exact Subtype.ext (Units.ext (smul_left_injective F x.2 e))
    · intro v hv
      obtain ⟨h, hh, e⟩ := (toCls_eq H).mp (mem_filter.mp hv).2.symm
      exact ⟨⟨h, hh⟩, mem_univ _, Subtype.ext e.symm⟩

lemma H_pos : 0 < Fintype.card H := Fintype.card_pos

/-- Solutions of `x · y ∈ H`. -/
lemma meets_card (x : Cls H) [DecidablePred (meets H x)] :
    (univ.filter (meets H x)).card = Fintype.card F := by
  classical
  refine Nat.eq_of_mul_eq_mul_right (H_pos H) ?_
  rw [cls_card H]
  obtain ⟨x, rfl⟩ : ∃ y, toCls H y = x := Quotient.exists_rep x
  · obtain ⟨⟨a, b⟩, hx⟩ := x
    rw [mul_comm, ← Fintype.card_prod, ← card_univ]
    symm
    have nz : a ≠ 0 ∨ b ≠ 0 := by
      by_contra k; push Not at k; exact hx (by rw [k.1, k.2]; rfl)
    -- the solutions are `h v + s u`, with `x · v = 1` and `x · u = 0`
    obtain ⟨v, hv⟩ : ∃ v : F × F, dot (a, b) v = 1 := by
      rcases nz with k | k
      · exact ⟨(a⁻¹, 0), by simp [dot, k]⟩
      · exact ⟨(0, b⁻¹), by simp [dot, k]⟩
    let u : F × F := (-b, a)
    have hu : dot (a, b) u = 0 := by simp only [dot, u]; ring
    have val : ∀ h s : F, dot (a, b) (h • v + s • u) = h := fun h s => by
      have : dot (a, b) (h • v + s • u) = h * dot (a, b) v + s * dot (a, b) u := by
        simp only [dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [this, hv, hu]; ring
    refine Finset.card_bij (fun (p : H × F) _ => (⟨((p.1.1 : Fˣ) : F) • v + p.2 • u, fun e => by
      have := val p.1.1 p.2; rw [e] at this; simp [dot] at this
      exact p.1.1.ne_zero this.symm
      ⟩ : Vec F)) ?_ ?_ ?_
    · intro p _
      exact mem_filter.mpr ⟨mem_univ _, p.1.1, p.1.2, (val _ _).symm⟩
    · rintro ⟨h, s⟩ _ ⟨g, s'⟩ _ e
      have e := congrArg Subtype.val e
      have e1 : ((h.1 : Fˣ) : F) = g.1 := by rw [← val h.1 s, ← val g.1 s']; exact congrArg _ e
      have hg : h = g := Subtype.ext (Units.ext e1)
      subst hg
      have e2 : s • u = s' • u := add_left_cancel e
      have un : u ≠ 0 := fun k => by
        simp only [u, Prod.mk_eq_zero, neg_eq_zero] at k; exact nz.elim (· k.2) (· k.1)
      rw [smul_left_injective F un e2]
    · rintro ⟨y, hy⟩ h
      obtain ⟨h, hh, e⟩ := (mem_filter.mp h).2
      change (h : F) = dot (a, b) y at e
      have z : dot (a, b) (y - (h : F) • v) = 0 := by
        have : dot (a, b) (y - (h : F) • v) = dot (a, b) y - h * dot (a, b) v := by
          simp only [dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [this, hv, ← e]; ring
      obtain ⟨s, hs⟩ : ∃ s : F, y - (h : F) • v = s • u := by
        generalize y - (h : F) • v = w at z
        obtain ⟨c, d⟩ := w
        simp only [dot] at z
        rcases nz with k | k
        · refine ⟨d / a, Prod.ext ?_ ?_⟩ <;> simp only [u, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          · field_simp; linear_combination z
          · field_simp
        · refine ⟨-c / b, Prod.ext ?_ ?_⟩ <;> simp only [u, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          · field_simp
          · field_simp; linear_combination z
      exact ⟨(⟨h, hh⟩, s), mem_univ _, Subtype.ext (by simp only; rw [← hs]; abel)⟩

/-- The determinant of two vectors. -/
def det (x y : F × F) : F := x.1 * y.2 - x.2 * y.1

lemma common_le {x y : Cls H} (xy : x ≠ y) :
    (univ.filter fun z => (furedi H).Adj z x ∧ (furedi H).Adj z y).card ≤ Fintype.card H := by
  classical
  refine (card_le_card (t := univ.filter fun z => meets H x z ∧ meets H y z) fun z hz => by
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _, meets_comm H h1.2, meets_comm H h2.2⟩).trans ?_
  refine Nat.le_of_mul_le_mul_right ?_ (H_pos H)
  rw [cls_card H]
  induction x using Quotient.inductionOn with
  | h x =>
  induction y using Quotient.inductionOn with
  | h y =>
    by_cases dz : det x.val y.val = 0
    · -- dependent vectors in different classes have no common solution
      rw [Finset.filter_eq_empty_iff.mpr]; · simp
      rintro z - ⟨⟨h, hh, e⟩, ⟨g, hg, e'⟩⟩
      refine xy ((toCls_eq H).mpr ⟨g * h⁻¹, H.mul_mem hg (H.inv_mem hh), ?_⟩)
      have hn : dot x.val z.val ≠ 0 := by rw [← e]; exact h.ne_zero
      have c1 : x.val.1 * dot y.val z.val = y.val.1 * dot x.val z.val := by
        simp only [det, dot] at *; linear_combination z.val.2 * dz
      have c2 : x.val.2 * dot y.val z.val = y.val.2 * dot x.val z.val := by
        simp only [det, dot] at *; linear_combination (-z.val.1) * dz
      have cf : ((g * h⁻¹ : Fˣ) : F) = dot y.val z.val / dot x.val z.val := by
        rw [← e, ← e']; simp [div_eq_mul_inv]
      rw [cf]
      refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
      · linear_combination -c1
      · linear_combination -c2
    · rw [← Fintype.card_prod, ← card_univ]
      have ex : ∀ z ∈ univ.filter (fun v : Vec F => meets H (Quotient.mk (rel H) x) (toCls H v) ∧
          meets H (Quotient.mk (rel H) y) (toCls H v)), ∃ p : H × H,
          ((p.1.1 : Fˣ) : F) = dot x.val z.val ∧ ((p.2.1 : Fˣ) : F) = dot y.val z.val := fun z hz => by
        obtain ⟨-, ⟨h, hh, e⟩, ⟨g, hg, e'⟩⟩ := mem_filter.mp hz
        exact ⟨(⟨h, hh⟩, ⟨g, hg⟩), e, e'⟩
      choose! f f1 f2 using ex
      refine Finset.card_le_card_of_injOn f (fun _ _ => mem_coe.mpr (mem_univ _)) fun z hz w hw e => ?_
      have a1 : dot x.val z.val = dot x.val w.val := by rw [← f1 z hz, ← f1 w hw, e]
      have a2 : dot y.val z.val = dot y.val w.val := by rw [← f2 z hz, ← f2 w hw, e]
      refine Subtype.ext (Prod.ext ?_ ?_) <;> refine mul_left_cancel₀ dz ?_ <;> simp only [det, dot] at *
      · linear_combination y.val.2 * a1 - x.val.2 * a2
      · linear_combination (-y.val.1) * a1 + x.val.1 * a2

lemma furedi_degree (x : Cls H) :
    Fintype.card F ≤ (furedi H).degree x + 1 ∧ (furedi H).degree x ≤ Fintype.card F := by
  classical
  have e : (furedi H).neighborFinset x = (univ.filter (meets H x)).erase x := by
    ext y; rw [SimpleGraph.mem_neighborFinset]; simp [furedi, ne_comm]
  rw [← meets_card H x, ← SimpleGraph.card_neighborFinset_eq_degree, e]
  have := Finset.pred_card_le_card_erase (s := univ.filter (meets H x)) (a := x)
  have := Finset.card_erase_le (s := univ.filter (meets H x)) (a := x)
  omega

/-- The classes of the multiples of `p`. -/
noncomputable def fam (p : Vec F) : Finset (Cls H) :=
  univ.image fun c : Fˣ => toCls H ⟨(c : F) • p.val, smul_ne_zero c.ne_zero p.2⟩

lemma fam_card (p : Vec F) : (fam H p).card * Fintype.card H = Fintype.card F - 1 := by
  classical
  have e : fam H p = univ.filter (· ∈ fam H p) := by ext; simp
  rw [e, cls_card H, ← Fintype.card_units, ← card_univ]
  symm
  refine Finset.card_bij (fun (c : Fˣ) _ => (⟨(c : F) • p.val, smul_ne_zero c.ne_zero p.2⟩ : Vec F))
    (fun c _ => mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ (mem_univ c)⟩)
    (fun c _ d _ k => Units.ext (smul_left_injective F p.2 (congrArg Subtype.val k))) fun v hv => ?_
  obtain ⟨c, _, k⟩ := mem_image.mp (mem_filter.mp hv).2
  obtain ⟨h, hh, k⟩ := (toCls_eq H).mp k
  exact ⟨h * c, mem_univ _, Subtype.ext (by
    change ((h * c : Fˣ) : F) • p.val = v.val
    rw [k, smul_smul, Units.val_mul])⟩

/-- Independent vectors are adjacent or have a common neighbour. -/
lemma furedi_near {p v : Vec F} (dz : det p.val v.val ≠ 0) (k1 : ¬ meets H (toCls H p) (toCls H v)) :
    ∃ w, (furedi H).Adj (toCls H v) w ∧ (furedi H).Adj w (toCls H p) := by
  let w : F × F := ((v.val.2 - p.val.2) / det p.val v.val, (p.val.1 - v.val.1) / det p.val v.val)
  have w1 : dot p.val w = 1 := by
    simp only [dot, w]; field_simp; simp only [det]; ring
  have w2 : dot v.val w = 1 := by
    simp only [dot, w]; field_simp; simp only [det]; ring
  have w0 : w ≠ 0 := fun e => by rw [e] at w1; simp [dot] at w1
  have one : InH H (1 : F) := ⟨1, H.one_mem, by simp⟩
  have m1 : meets H (toCls H p) (toCls H ⟨w, w0⟩) := by
    change InH H (dot p.val w); rw [w1]; exact one
  have m2 : meets H (toCls H v) (toCls H ⟨w, w0⟩) := by
    change InH H (dot v.val w); rw [w2]; exact one
  exact ⟨toCls H ⟨w, w0⟩, ⟨fun e => k1 (by rw [e]; exact m1), m2⟩,
    ⟨fun e => k1 (meets_comm H (by rw [← e]; exact m2)), meets_comm H m1⟩⟩

/-- Dependent vectors are multiples. -/
lemma furedi_mult {p v : Vec F} (dz : det p.val v.val = 0) : ∃ c : Fˣ, (c : F) • p.val = v.val := by
  obtain ⟨⟨a, b⟩, hp⟩ := p
  obtain ⟨⟨c, d⟩, hv0⟩ := v
  simp only [det] at dz
  by_cases a0 : a = 0
  · subst a0
    have b0 : b ≠ 0 := fun e => hp (by rw [e]; rfl)
    have c0 : c = 0 := by
      rcases mul_eq_zero.mp (show b * c = 0 by linear_combination -dz) with e | e
      · exact (b0 e).elim
      · exact e
    subst c0
    have d0 : d ≠ 0 := fun e => hv0 (by rw [e]; rfl)
    exact ⟨Units.mk0 (d / b) (div_ne_zero d0 b0), Prod.ext (by simp) (by simp [b0])⟩
  · have c0 : c ≠ 0 := fun e => hv0 (by
      subst e
      have : d = 0 := by
        rcases mul_eq_zero.mp (show a * d = 0 by linear_combination dz) with e | e
        · exact (a0 e).elim
        · exact e
      rw [this]; rfl)
    refine ⟨Units.mk0 (c / a) (div_ne_zero c0 a0), Prod.ext (by simp [a0]) ?_⟩
    simp only [Units.val_mk0, Prod.smul_snd, smul_eq_mul]
    field_simp; linear_combination -dz

lemma furedi_reach (x y : Cls H) : (furedi H).Reachable x y := by
  have ind : ∀ p v : Vec F, det p.val v.val ≠ 0 → (furedi H).Reachable (toCls H v) (toCls H p) := by
    intro p v dz
    by_cases k : meets H (toCls H p) (toCls H v)
    · by_cases e : toCls H v = toCls H p
      · rw [e]
      · exact SimpleGraph.Adj.reachable ⟨e, meets_comm H k⟩
    · obtain ⟨w, h1, h2⟩ := furedi_near H dz k
      exact h1.reachable.trans h2.reachable
  obtain ⟨p, rfl⟩ : ∃ p, toCls H p = x := Quotient.exists_rep x
  obtain ⟨v, rfl⟩ : ∃ p, toCls H p = y := Quotient.exists_rep y
  by_cases dz : det p.val v.val = 0
  · obtain ⟨c, hc⟩ := furedi_mult dz
    obtain ⟨z, hz⟩ : ∃ z : Vec F, det p.val z.val ≠ 0 := by
      by_cases a : p.val.1 = 0
      · refine ⟨⟨(1, 0), by simp⟩, fun e => p.2 (Prod.ext a ?_)⟩
        simpa [det] using e
      · exact ⟨⟨(0, 1), by simp⟩, fun e => a (by simpa [det] using e)⟩
    have hz' : det v.val z.val ≠ 0 := by
      have : det v.val z.val = c * det p.val z.val := by
        rw [← hc]; simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [this]; exact mul_ne_zero c.ne_zero hz
    exact (ind p z hz).symm.trans (ind v z hz')
  · exact (ind p v dz).symm

/-- All but at most `q + (q - 1) / t` vertices are at distance exactly two from a given one. -/
lemma furedi_far (p : Cls H) : (univ.filter fun v => (furedi H).dist v p ≠ 2).card
    ≤ Fintype.card F + (Fintype.card F - 1) / Fintype.card H := by
  classical
  obtain ⟨p, rfl⟩ : ∃ q, toCls H q = p := Quotient.exists_rep p
  have sub : (univ.filter fun v => (furedi H).dist v (toCls H p) ≠ 2)
      ⊆ univ.filter (meets H (toCls H p)) ∪ fam H p := by
    intro v hv
    by_contra k
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at k hv
    obtain ⟨k1, k2⟩ := k
    obtain ⟨v, rfl⟩ : ∃ q, toCls H q = v := Quotient.exists_rep v
    have dz : det p.val v.val ≠ 0 := fun dz => k2 (by
      obtain ⟨c, hc⟩ := furedi_mult dz
      exact mem_image.mpr ⟨c, mem_univ _, congrArg (toCls H) (Subtype.ext hc)⟩)
    obtain ⟨w, a1, a2⟩ := furedi_near H dz k1
    have vp : toCls H v ≠ toCls H p := fun e => k2 (by
      rw [e]; exact mem_image.mpr ⟨1, mem_univ _, congrArg (toCls H) (Subtype.ext (by simp))⟩)
    have le : (furedi H).dist (toCls H v) (toCls H p) ≤ 2 :=
      SimpleGraph.dist_le (.cons a1 (.cons a2 .nil))
    have n0 : (furedi H).dist (toCls H v) (toCls H p) ≠ 0 :=
      fun e => vp ((furedi_reach H _ _).dist_eq_zero_iff.mp e)
    have n1 : (furedi H).dist (toCls H v) (toCls H p) ≠ 1 := fun e =>
      k1 (meets_comm H (SimpleGraph.dist_eq_one_iff_adj.mp e).2)
    omega
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [meets_card H]
  exact Nat.add_le_add_left ((Nat.le_div_iff_mul_le (H_pos H)).mpr (fam_card H p).le) _

/-- **Moving target** in Füredi's graph. -/
theorem furedi_probes {m w : ℕ} (w2 : 2 ≤ w) (wq : w + 1 ≤ Fintype.card F)
    (hw : m ∈ probeNumbers (furedi H)) :
    (Fintype.card F - 1) * (w - 1) * (Fintype.card F - 1 - w)
      < Fintype.card H * w * m * (Fintype.card F + (Fintype.card F - 1) / Fintype.card H) := by
  have : Nonempty (Cls H) := ⟨toCls H ⟨(1, 0), by simp⟩⟩
  refine probes_general (fun v => by have := (furedi_degree H v).1; omega) (furedi_far H)
    (fun u v uv => common_le H uv) (H_pos H) ?_ w2 (by omega) hw
  rw [← Fintype.card_units]
  exact Fintype.card_le_of_injective _ Subtype.val_injective

/-- **Fixed target** in Füredi's graph: four families of `(q - 1) / t` probes. -/
theorem furedi_resolving (hq : Fintype.card H ^ 4 + 1 < Fintype.card F) :
    ∃ S : Finset (Cls H), S.card ≤ 4 * ((Fintype.card F - 1) / Fintype.card H) ∧ Resolves (furedi H) S := by
  classical
  -- a number that is not a quotient of two special ones
  let T : H × H → F := fun p => ((p.1.1 : F) - p.2.1) / (1 - p.1.1)
  obtain ⟨c, hc⟩ : ∃ c : Fˣ, ∀ p p' : H × H, (c : F) ≠ T p / T p' := by
    by_contra k
    push Not at k
    choose p p' e using k
    have := Fintype.card_le_of_injective (fun c => (p c, p' c)) fun c d h => Units.ext (by
      rw [e c, e d]; simp only [Prod.mk.injEq] at h; rw [h.1, h.2])
    rw [Fintype.card_units, Fintype.card_prod, Fintype.card_prod] at this
    have e4 : Fintype.card H ^ 4 = Fintype.card H * Fintype.card H * (Fintype.card H * Fintype.card H) := by ring
    omega
  let p1 : Vec F := ⟨(1, 0), by simp⟩
  let p2 : Vec F := ⟨(0, 1), by simp⟩
  let p3 : Vec F := ⟨(1, 1), by simp⟩
  let p4 : Vec F := ⟨(1, c), by simp⟩
  let S := (fam H p1 ∪ fam H p2) ∪ (fam H p3 ∪ fam H p4)
  have fc : ∀ p, (fam H p).card ≤ (Fintype.card F - 1) / Fintype.card H := fun p =>
    (Nat.le_div_iff_mul_le (H_pos H)).mpr (fam_card H p).le
  refine ⟨S, ?_, ?_⟩
  · have a := card_union_le (fam H p1 ∪ fam H p2) (fam H p3 ∪ fam H p4)
    have b := card_union_le (fam H p1) (fam H p2)
    have d := card_union_le (fam H p3) (fam H p4)
    have := fc p1; have := fc p2; have := fc p3; have := fc p4
    change ((fam H p1 ∪ fam H p2) ∪ (fam H p3 ∪ fam H p4)).card ≤ _
    omega
  · -- what one family tells
    have tell : ∀ p : Vec F, fam H p ⊆ S → ∀ u v : Vec F,
        (∀ s ∈ S, (furedi H).dist (toCls H u) s = (furedi H).dist (toCls H v) s) →
        toCls H u ∉ S → toCls H v ∉ S →
        (dot p.val u.val = 0 ∧ dot p.val v.val = 0) ∨
          ∃ h ∈ H, dot p.val u.val ≠ 0 ∧ dot p.val v.val = (h : F) * dot p.val u.val := by
      intro p hp u v huv nu nv
      have iff : ∀ d : Fˣ, InH H (d * dot p.val u.val) ↔ InH H (d * dot p.val v.val) := fun d => by
        have mem : toCls H ⟨(d : F) • p.val, smul_ne_zero d.ne_zero p.2⟩ ∈ S :=
          hp (mem_image_of_mem _ (mem_univ d))
        have a := huv _ mem
        have a : (furedi H).Adj (toCls H u) (toCls H ⟨(d : F) • p.val, smul_ne_zero d.ne_zero p.2⟩) ↔
            (furedi H).Adj (toCls H v) (toCls H ⟨(d : F) • p.val, smul_ne_zero d.ne_zero p.2⟩) := by
          rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, a]
        have b : ∀ x : Vec F, toCls H x ∉ S →
            ((furedi H).Adj (toCls H x) (toCls H ⟨(d : F) • p.val, smul_ne_zero d.ne_zero p.2⟩) ↔
              InH H (d * dot p.val x.val)) := fun x nx => by
          rw [dot_comm, ← dot_smul, ← meets_mk H x ⟨(d : F) • p.val, smul_ne_zero d.ne_zero p.2⟩]
          exact ⟨fun k => k.2, fun k => ⟨fun e => nx (e ▸ mem), k⟩⟩
        rw [← b u nu, ← b v nv, a]
      have one : InH H (1 : F) := ⟨1, H.one_mem, by simp⟩
      have nz : ¬ InH H (0 : F) := fun ⟨h, _, e⟩ => h.ne_zero e
      by_cases a : dot p.val u.val = 0
      · left
        refine ⟨a, ?_⟩
        by_contra b
        have := (iff (Units.mk0 _ b)⁻¹).mpr (by simp [b, one])
        rw [a, mul_zero] at this; exact nz this
      · right
        obtain ⟨h, hh, e⟩ := (iff (Units.mk0 _ a)⁻¹).mp (by simp [a, one])
        refine ⟨h, hh, a, ?_⟩
        rw [e, Units.val_inv_eq_inv_val, Units.val_mk0]; field_simp
    intro x y hxy
    obtain ⟨u, rfl⟩ : ∃ q, toCls H q = x := Quotient.exists_rep x
    obtain ⟨v, rfl⟩ : ∃ q, toCls H q = y := Quotient.exists_rep y
    by_contra ne
    have nu : toCls H u ∉ S := fun hs => by
      have := hxy _ hs
      rw [SimpleGraph.dist_self] at this
      exact ne ((furedi_reach H _ _).dist_eq_zero_iff.mp this.symm).symm
    have nv : toCls H v ∉ S := fun hs => by
      have := hxy _ hs
      rw [SimpleGraph.dist_self] at this
      exact ne ((furedi_reach H _ _).dist_eq_zero_iff.mp this)
    have t1 := tell p1 (subset_union_left.trans subset_union_left) u v hxy nu nv
    have t2 := tell p2 (subset_union_right.trans subset_union_left) u v hxy nu nv
    have t3 := tell p3 (subset_union_left.trans subset_union_right) u v hxy nu nv
    have t4 := tell p4 (subset_union_right.trans subset_union_right) u v hxy nu nv
    obtain ⟨⟨a, b⟩, hu⟩ := u
    obtain ⟨⟨a', b'⟩, hv⟩ := v
    simp only [p1, p2, p3, p4, dot, one_mul, zero_mul, add_zero, zero_add] at t1 t2 t3 t4
    have same : ∀ h ∈ H, a' = (h : F) * a → b' = (h : F) * b → False := fun h hh e1 e2 =>
      ne ((toCls_eq H).mpr ⟨h, hh, Prod.ext e1 e2⟩)
    rcases t1 with ⟨a0, a0'⟩ | ⟨h, hh, a0, ea⟩
    · rcases t2 with ⟨b0, _⟩ | ⟨k, hk, _, eb⟩
      · exact hu (by rw [a0, b0]; rfl)
      · exact same k hk (by rw [a0, a0', mul_zero]) eb
    rcases t2 with ⟨b0, b0'⟩ | ⟨k, hk, b0, eb⟩
    · exact same h hh ea (by rw [b0, b0', mul_zero])
    have hk' : (h : F) ≠ k := fun e => same h hh ea (by rw [e]; exact eb)
    have k0 : (k : F) ≠ 0 := k.ne_zero
    -- both remaining families give a special number
    have special : ∀ d : F, (a + d * b = 0 ∧ a' + d * b' = 0) ∨
        (∃ s ∈ H, a + d * b ≠ 0 ∧ a' + d * b' = (s : F) * (a + d * b)) →
        ∃ p : H × H, d * b / a = T p := by
      intro d hd
      rcases hd with ⟨e1, e2⟩ | ⟨s, hs, _, e⟩
      · exfalso
        have : ((h : F) - k) * a = 0 := by rw [ea, eb] at e2; linear_combination e2 - (k : F) * e1
        rcases mul_eq_zero.mp this with z | z
        · exact hk' (sub_eq_zero.mp z)
        · exact a0 z
      · refine ⟨(⟨s * k⁻¹, H.mul_mem hs (H.inv_mem hk)⟩, ⟨h * k⁻¹, H.mul_mem hh (H.inv_mem hk)⟩), ?_⟩
        rw [ea, eb] at e
        have sk : (k : F) - s ≠ 0 := fun z => hk' (by
          have : ((h : F) - k) * a = 0 := by linear_combination e - (d * b + a) * z
          rcases mul_eq_zero.mp this with z | z
          · exact sub_eq_zero.mp z
          · exact (a0 z).elim)
        have e1 : (1 : F) - s * (k : F)⁻¹ ≠ 0 := fun z => sk (by field_simp at z; linear_combination z)
        simp only [T, Units.val_mul, Units.val_inv_eq_inv_val]
        rw [div_eq_div_iff a0 e1]
        field_simp
        linear_combination e
    obtain ⟨p, hp⟩ := special 1 (by simpa only [one_mul] using t3)
    obtain ⟨p', hp'⟩ := special c t4
    refine hc p' p ?_
    rw [← hp, ← hp']
    field_simp

end MetricDimension
