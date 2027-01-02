import MetricDimension.SevenCells
import MetricDimension.LastRound

/-! The last round in a cyclic group, with the explicit probe set. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension.Seven

/-- The addition table of the integers modulo `n`. -/
def add (n : ℕ) : ZMod n → ZMod n → ZMod n := fun x y => x + y

lemma add_latin (n : ℕ) : IsLatin (add n) :=
  ⟨fun r => (Equiv.addLeft r).bijective, fun c => (Equiv.addRight c).bijective⟩

/-- The colours of the lines of the cells in the two parts of the probe set. -/
def KK (i : Fin 2) (g : Fin 3) : Fin 4 := ![![1, 2, 3], ![2, 3, 1]] i g

lemma KK_false : ∀ d : Fin 3, ∀ c c' : Fin 4, c ≠ 0 → c' ≠ 0 →
    (∀ i g, g ≠ d → c = KK i g → ∃ g', g' ≠ d ∧ g' ≠ g ∧ c' = KK i g') →
    (∀ i g, g ≠ d → c' = KK i g → ∃ g', g' ≠ d ∧ g' ≠ g ∧ c = KK i g') → False := by decide

namespace Par

variable (p : Par)

/-- A residue that the multiplier brings near zero. -/
def Sp (v : ZMod p.n) : Prop := ∃ y u : ℤ, (y : ZMod p.n) = v ∧ |p.q * y - p.n * (p.b * u)| ≤ p.E

lemma sp_neg {v : ZMod p.n} (h : p.Sp v) : p.Sp (-v) := by
  obtain ⟨y, u, h1, h2⟩ := h
  refine ⟨-y, -u, by push_cast; rw [h1], ?_⟩
  rw [show (p.q : ℤ) * -y - p.n * (p.b * -u) = -(p.q * y - p.n * (p.b * u)) by ring, abs_neg]; exact h2

lemma has_unique {v : ZMod p.n} {c c' : Fin 4} (h : p.Has v c) (h' : p.Has v c') : c = c' :=
  p.has_eq h (p.has_neg h') ⟨0, 0, by simp, by simp⟩ (z := 0) (by ring)

/-- On a special line the other two lines of a cell have the same colour. -/
lemma same_colour {u : ZMod p.n × ZMod p.n} {d g g' : Fin 3} (gd : g ≠ d) (gd' : g' ≠ d) (gg : g ≠ g')
    {c c' : Fin 4} (hs : p.Sp (lab (add p.n) d u)) (h : p.Has (lab (add p.n) g u) c)
    (h' : p.Has (lab (add p.n) g' u) c') : c = c' := by
  have l0 : lab (add p.n) 0 u = u.1 := rfl
  have l1 : lab (add p.n) 1 u = u.2 := rfl
  have l2 : lab (add p.n) 2 u = u.1 + u.2 := rfl
  have hs' := p.sp_neg hs
  have hn := p.has_neg h
  have hn' := p.has_neg h'
  fin_cases d <;> fin_cases g <;> fin_cases g' <;> first | exact absurd rfl gd | exact absurd rfl gd' | exact absurd rfl gg | skip
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, l0, l1, l2] at *
  · exact p.has_eq h hn' hs (by ring)
  · exact p.has_eq hn h' hs (by ring)
  · exact p.has_eq h hn' hs (by ring)
  · exact p.has_eq hn h' hs (by ring)
  · exact p.has_eq h h' hs' (by ring)
  · exact p.has_eq h h' hs' (by ring)

/-- The two parts of the probe set. -/
def MM (i : Fin 2) : Finset (ZMod p.n × ZMod p.n) :=
  if i = 0 then p.D.image fun t => ((p.X t : ZMod p.n), (p.Y t : ZMod p.n))
  else p.D.image fun t => ((p.Y t : ZMod p.n), -((p.X t + p.Y t : ℤ) : ZMod p.n))

lemma MM_card (i : Fin 2) : (p.MM i).card ≤ p.D.card := by
  unfold MM; split_ifs <;> exact card_image_le

lemma MM_has {i : Fin 2} {z : ZMod p.n × ZMod p.n} (hz : z ∈ p.MM i) (g : Fin 3) :
    p.Has (lab (add p.n) g z) (KK i g) := by
  fin_cases i
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp (show z ∈ p.D.image fun t => ((p.X t : ZMod p.n), (p.Y t : ZMod p.n)) from hz)
    fin_cases g
    · exact p.hasX ht
    · exact p.hasY ht
    · have := p.hasS ht
      push_cast at this; exact this
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp (by simpa only [MM, Fin.mk_one, one_ne_zero, if_false] using hz)
    fin_cases g
    · exact p.hasY ht
    · exact p.has_neg (p.hasS ht)
    · have := p.has_neg (p.hasX ht)
      have e : lab (add p.n) 2 ((p.Y t : ZMod p.n), -((p.X t + p.Y t : ℤ) : ZMod p.n)) = -(p.X t : ZMod p.n) := by
        show (p.Y t : ZMod p.n) + -((p.X t + p.Y t : ℤ) : ZMod p.n) = _
        push_cast; ring
      show p.Has (lab (add p.n) 2 _) _
      rw [e]; exact this

lemma cast_eq {x y : ℤ} (h : (x : ZMod p.n) = y) : ∃ κ, x - y = p.n * κ := by
  have : ((x - y : ℤ) : ZMod p.n) = 0 := by push_cast; rw [h, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this

/-- The good labels in direction `g`, and their number. -/
lemma good_labels (g : Fin 3) : ∃ U : Finset (ZMod p.n), U.card = 3 * p.D.card ∧ ∀ v ∈ U, ∃ c, c ≠ 0 ∧ p.Has v c ∧
    ∀ i, c = KK i g → ∃ z ∈ p.MM i, lab (add p.n) g z = v := by
  classical
  let A := p.D.image fun t => (p.X t : ZMod p.n)
  let B := p.D.image fun t => (p.Y t : ZMod p.n)
  let C := p.D.image fun t => ((p.X t + p.Y t : ℤ) : ZMod p.n)
  have cA : A.card = p.D.card := card_image_of_injOn fun a ha b hb e => by
    obtain ⟨κ, h⟩ := p.cast_eq e; exact p.injX ha hb h
  have cB : B.card = p.D.card := card_image_of_injOn fun a ha b hb e => by
    obtain ⟨κ, h⟩ := p.cast_eq e; exact p.injY ha hb h
  have cC : C.card = p.D.card := card_image_of_injOn fun a ha b hb e => by
    obtain ⟨κ, h⟩ := p.cast_eq e; exact p.injS ha hb h
  have neg : ∀ S : Finset (ZMod p.n), (S.image Neg.neg).card = S.card := fun S => card_image_of_injective _ neg_injective
  have hA : ∀ v ∈ A, p.Has v 1 := fun v hv => by obtain ⟨t, ht, rfl⟩ := mem_image.mp hv; exact p.hasX ht
  have hB : ∀ v ∈ B, p.Has v 2 := fun v hv => by obtain ⟨t, ht, rfl⟩ := mem_image.mp hv; exact p.hasY ht
  have hC : ∀ v ∈ C, p.Has v 3 := fun v hv => by obtain ⟨t, ht, rfl⟩ := mem_image.mp hv; exact p.hasS ht
  have hn : ∀ (S : Finset (ZMod p.n)) c, (∀ v ∈ S, p.Has v c) → ∀ v ∈ S.image Neg.neg, p.Has v c := fun S c h v hv => by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv; exact p.has_neg (h t ht)
  have un : ∀ S1 S2 S3 : Finset (ZMod p.n), (∀ v ∈ S1, p.Has v 1) → (∀ v ∈ S2, p.Has v 2) → (∀ v ∈ S3, p.Has v 3) →
      S1.card = p.D.card → S2.card = p.D.card → S3.card = p.D.card → (S1 ∪ S2 ∪ S3).card = 3 * p.D.card := by
    intro S1 S2 S3 h1 h2 h3 c1 c2 c3
    rw [card_union_of_disjoint, card_union_of_disjoint, c1, c2, c3]
    · ring
    · exact disjoint_left.mpr fun v a b => absurd (p.has_unique (h1 v a) (h2 v b)) (by decide)
    · refine disjoint_left.mpr fun v a b => ?_
      rcases mem_union.mp a with a | a
      · exact absurd (p.has_unique (h1 v a) (h3 v b)) (by decide)
      · exact absurd (p.has_unique (h2 v a) (h3 v b)) (by decide)
  have m0 : ∀ t ∈ p.D, ((p.X t : ZMod p.n), (p.Y t : ZMod p.n)) ∈ p.MM 0 := fun t ht => by
    simp only [MM, if_true]; exact mem_image_of_mem _ ht
  have m1 : ∀ t ∈ p.D, ((p.Y t : ZMod p.n), -((p.X t + p.Y t : ℤ) : ZMod p.n)) ∈ p.MM 1 := fun t ht => by
    simp only [MM, one_ne_zero, if_false]
    exact mem_image_of_mem (fun t => ((p.Y t : ZMod p.n), -((p.X t + p.Y t : ℤ) : ZMod p.n))) ht
  have k2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  fin_cases g
  · refine ⟨A ∪ B ∪ C, un _ _ _ hA hB hC cA cB cC, fun v hv => ?_⟩
    rcases mem_union.mp hv with hv | hv
    · rcases mem_union.mp hv with hv | hv
      · refine ⟨1, by decide, hA v hv, fun i hi => ?_⟩
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        rcases k2 i with rfl | rfl
        · exact ⟨_, m0 t ht, rfl⟩
        · exact absurd hi (by decide)
      · refine ⟨2, by decide, hB v hv, fun i hi => ?_⟩
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        rcases k2 i with rfl | rfl
        · exact absurd hi (by decide)
        · exact ⟨_, m1 t ht, rfl⟩
    · refine ⟨3, by decide, hC v hv, fun i hi => ?_⟩
      rcases k2 i with rfl | rfl <;> exact absurd hi (by decide)
  · refine ⟨A ∪ B ∪ C.image Neg.neg, un _ _ _ hA hB (hn _ _ hC) cA cB ((neg _).trans cC), fun v hv => ?_⟩
    rcases mem_union.mp hv with hv | hv
    · rcases mem_union.mp hv with hv | hv
      · refine ⟨1, by decide, hA v hv, fun i hi => ?_⟩
        rcases k2 i with rfl | rfl <;> exact absurd hi (by decide)
      · refine ⟨2, by decide, hB v hv, fun i hi => ?_⟩
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
        rcases k2 i with rfl | rfl
        · exact ⟨_, m0 t ht, rfl⟩
        · exact absurd hi (by decide)
    · refine ⟨3, by decide, hn _ _ hC v hv, fun i hi => ?_⟩
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
      rcases k2 i with rfl | rfl
      · exact absurd hi (by decide)
      · exact ⟨_, m1 t ht, rfl⟩
  · refine ⟨A.image Neg.neg ∪ B ∪ C, un _ _ _ (hn _ _ hA) hB hC ((neg _).trans cA) cB cC, fun v hv => ?_⟩
    rcases mem_union.mp hv with hv | hv
    · rcases mem_union.mp hv with hv | hv
      · refine ⟨1, by decide, hn _ _ hA v hv, fun i hi => ?_⟩
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
        rcases k2 i with rfl | rfl
        · exact absurd hi (by decide)
        · refine ⟨_, m1 t ht, ?_⟩
          show (p.Y t : ZMod p.n) + -((p.X t + p.Y t : ℤ) : ZMod p.n) = _
          push_cast; ring
      · refine ⟨2, by decide, hB v hv, fun i hi => ?_⟩
        rcases k2 i with rfl | rfl <;> exact absurd hi (by decide)
    · refine ⟨3, by decide, hC v hv, fun i hi => ?_⟩
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
      rcases k2 i with rfl | rfl
      · refine ⟨_, m0 t ht, ?_⟩
        show (p.X t : ZMod p.n) + (p.Y t : ZMod p.n) = _
        push_cast; rfl
      · exact absurd hi (by decide)

/-- **The last round.** If the multiplier brings all lines through the six cells near zero, the explicit
probe set and some more cells on these lines tell all places apart. -/
theorem round [NeZero p.n] (h3 : 3 ≤ p.n) (K : Finset (ZMod p.n × ZMod p.n)) (cK : K.card ≤ 6)
    (sp : ∀ z ∈ K, ∀ g, p.Sp (lab (add p.n) g z)) :
    ∃ P : Finset (ZMod p.n × ZMod p.n), P.card ≤ 2 * p.D.card + 54 * (p.n - 3 * p.D.card) + 54 ∧
      ∀ x ∈ cl (latinGraph (add p.n)) K, ∀ y ∈ cl (latinGraph (add p.n)) K,
        (∀ z ∈ P, (latinGraph (add p.n)).dist x z = (latinGraph (add p.n)).dist y z) → x = y := by
  classical
  have h := add_latin p.n
  set L := add p.n
  choose U cU hU using p.good_labels
  let S := K ×ˢ (univ : Finset (Fin 3))
  have cS : S.card ≤ 18 := by simp only [S, card_product, card_univ, Fintype.card_fin]; omega
  let bad : (ZMod p.n × ZMod p.n) × Fin 3 → Finset (ZMod p.n × ZMod p.n) := fun l =>
    univ.filter fun y => lab L l.2 y = lab L l.2 l.1 ∧ ¬ ∀ g, g ≠ l.2 → lab L g y ∈ U g
  have cbad : ∀ l, (bad l).card ≤ 3 * (p.n - 3 * p.D.card) := fun l => by
    have : bad l ⊆ (univ : Finset (Fin 3)).biUnion fun g =>
        univ.filter fun y => lab L l.2 y = lab L l.2 l.1 ∧ g ≠ l.2 ∧ lab L g y ∈ univ \ U g := fun y hy => by
      obtain ⟨y1, y2⟩ := (mem_filter.mp hy).2
      push Not at y2
      obtain ⟨g, gd, hg⟩ := y2
      exact mem_biUnion.mpr ⟨g, mem_univ _, mem_filter.mpr ⟨mem_univ _, y1, gd, mem_sdiff.mpr ⟨mem_univ _, hg⟩⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans
      ((sum_le_sum fun g _ => (show _ ≤ p.n - 3 * p.D.card from ?_)).trans (by simp)))
    have e1 : (univ \ U g).card = p.n - 3 * p.D.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, cU]
    rw [← e1]
    refine card_le_card_of_injOn (lab L g) (fun y hy => (mem_filter.mp hy).2.2.2) fun x hx y hy q => ?_
    obtain ⟨_, x1, x2, _⟩ := mem_filter.mp hx
    obtain ⟨_, y1, _⟩ := mem_filter.mp hy
    exact h.lab_inj x2.symm (x1.trans y1.symm) q
  have three : ∀ l : (ZMod p.n × ZMod p.n) × Fin 3, ∃ T : Finset (ZMod p.n × ZMod p.n), T.card = 3 ∧
      ∀ x ∈ T, lab L l.2 x = lab L l.2 l.1 := fun l => by
    have e1 : p.n ≤ (univ.filter fun x => lab L l.2 x = lab L l.2 l.1).card := by
      have := box_card h (succ_ne l.2) {lab L l.2 l.1} univ
      simpa [card_univ, ZMod.card] using this
    obtain ⟨T, T1, T2⟩ := exists_subset_card_eq
      (show 3 ≤ (univ.filter fun x => lab L l.2 x = lab L l.2 l.1).card by omega)
    exact ⟨T, T2, fun x hx => (mem_filter.mp (T1 hx)).2⟩
  choose T cT hT using three
  let P := (p.MM 0 ∪ p.MM 1) ∪ S.biUnion bad ∪ S.biUnion T
  have PM : ∀ i, p.MM i ⊆ P := fun i => by
    have : i = 0 ∨ i = 1 := by revert i; decide
    rcases this with rfl | rfl
    · exact subset_union_left.trans (subset_union_left.trans subset_union_left)
    · exact subset_union_right.trans (subset_union_left.trans subset_union_left)
  refine ⟨P, ?_, fun x hx y hy same => ?_⟩
  · have e1 : (S.biUnion bad).card ≤ 18 * (3 * (p.n - 3 * p.D.card)) :=
      card_biUnion_le.trans ((sum_le_sum fun l _ => cbad l).trans
        (by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ cS))
    have e2 : (S.biUnion T).card ≤ 54 :=
      card_biUnion_le.trans ((sum_le_sum fun l _ => (cT l).le).trans
        (by rw [sum_const, smul_eq_mul]; omega))
    have e3 : P.card ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have e4 := card_union_le (p.MM 0) (p.MM 1)
    have := p.MM_card 0; have := p.MM_card 1
    omega
  by_contra xy
  have rel : ∀ z ∈ P, x ≠ z ∧ y ≠ z ∧ ((∃ d, lab L d x = lab L d z) ↔ ∃ d, lab L d y = lab L d z) := fun z hz => by
    have a := latin_dist h (same z hz)
    have b := latin_dist h (same z hz).symm
    exact ⟨fun q => xy (q.trans (a.1 q).symm), fun q => xy ((b.1 q).trans q.symm), a.2, b.2⟩
  obtain ⟨z, zK, hz⟩ := mem_cl.mp hx
  have : ∃ d, lab L d x = lab L d z := by
    rcases hz with rfl | q
    · exact ⟨0, rfl⟩
    · exact (latin_adj.mp q).2
  obtain ⟨d, xl⟩ := this
  have lS : (z, d) ∈ S := mem_product.mpr ⟨zK, mem_univ _⟩
  have yl : lab L d y = lab L d z := by
    by_contra c
    have sub : T (z, d) ⊆ nearOn L d (lab L d z) y := fun t ht => by
      obtain ⟨e, he⟩ := (rel t (mem_union_right _ (mem_biUnion.mpr ⟨_, lS, ht⟩))).2.2.mp
        ⟨d, xl.trans (hT (z, d) t ht).symm⟩
      exact mem_near.mpr ⟨hT (z, d) t ht, e, fun q => c (by rw [q] at he; exact he.trans (hT (z, d) t ht)), he.symm⟩
    have := card_le_card sub
    have := near_card h d (lab L d z) y
    have := cT (z, d)
    omega
  have good : ∀ u, lab L d u = lab L d z → u ∉ P → ∃ c, c ≠ 0 ∧ ∀ g, g ≠ d → p.Has (lab L g u) c ∧
      ∀ i, c = KK i g → ∃ t ∈ p.MM i, lab L g t = lab L g u := fun u hu uP => by
    have gd : ∀ g, g ≠ d → lab L g u ∈ U g := by
      by_contra c
      exact uP (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨_, lS, mem_filter.mpr ⟨mem_univ _, hu, c⟩⟩)))
    obtain ⟨e, f, ed, fd, ef, all⟩ := others d
    obtain ⟨c, c0, c1, c2⟩ := hU e _ (gd e ed)
    obtain ⟨c', _, c1', c2'⟩ := hU f _ (gd f fd)
    have cc : c = c' := p.same_colour ed fd ef (by rw [show lab (add p.n) d u = lab (add p.n) d z from hu]; exact sp z zK d) c1 c1'
    subst cc
    refine ⟨c, c0, fun g hg => ?_⟩
    rcases all g hg with rfl | rfl
    · exact ⟨c1, c2⟩
    · exact ⟨c1', c2'⟩
  obtain ⟨c, c0, hc⟩ := good x xl fun a => (rel x a).1 rfl
  obtain ⟨c', c0', hc'⟩ := good y yl fun a => (rel y a).2.1 rfl
  have key : ∀ u v c c', lab L d u = lab L d z → lab L d v = lab L d z → u ≠ v → u ∉ P →
      (∀ t ∈ P, (∃ g, lab L g u = lab L g t) → ∃ g, lab L g v = lab L g t) →
      (∀ g, g ≠ d → p.Has (lab L g u) c ∧ ∀ i, c = KK i g → ∃ t ∈ p.MM i, lab L g t = lab L g u) →
      (∀ g, g ≠ d → p.Has (lab L g v) c' ∧ ∀ i, c' = KK i g → ∃ t ∈ p.MM i, lab L g t = lab L g v) →
      ∀ i g, g ≠ d → c = KK i g → ∃ g', g' ≠ d ∧ g' ≠ g ∧ c' = KK i g' := by
    intro u v c c' ul vl uv uP re h1 h2 i g gd e
    obtain ⟨t, ht, tg⟩ := (h1 g gd).2 i e
    obtain ⟨g', hg'⟩ := re t (PM i ht) ⟨g, tg.symm⟩
    have gd' : g' ≠ d := fun q => by
      subst q
      have : t = u := h.lab_inj gd.symm (hg'.symm.trans (vl.trans ul.symm)) tg
      exact uP (this ▸ PM i ht)
    refine ⟨g', gd', fun q => ?_, ?_⟩
    · subst q
      exact uv (h.lab_inj gd.symm (ul.trans vl.symm) (tg.symm.trans hg'.symm))
    · refine p.has_unique (h2 g' gd').1 ?_
      have := p.MM_has ht g'
      rw [show lab L g' v = lab (add p.n) g' t from hg']; exact this
  exact KK_false d c c' c0 c0'
    (key x y c c' xl yl xy (fun a => (rel x a).1 rfl) (fun t ht => (rel t ht).2.2.mp) hc hc')
    (key y x c' c yl xl (Ne.symm xy) (fun a => (rel y a).2.1 rfl) (fun t ht => (rel t ht).2.2.mpr) hc' hc)

end Par

end MetricDimension.Seven
