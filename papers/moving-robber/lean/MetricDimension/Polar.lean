import MetricDimension.Count

/-! Polarities of projective planes, as a symmetric relation on the points. `r x y` means that `x`
lies on the polar line of `y`. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A symmetric relation such that the sets `{z | r x z}` are the lines of a projective plane of
order `q` on the vertices. -/
structure Polar (r : V → V → Prop) [DecidableRel r] (q : ℕ) : Prop where
  symm : ∀ x y, r x y → r y x
  deg : ∀ x, (univ.filter (r x)).card = q + 1
  meet : ∀ x y, x ≠ y → (univ.filter fun z => r x z ∧ r y z).card = 1
  card : Fintype.card V = q ^ 2 + q + 1

variable {r : V → V → Prop} [DecidableRel r] {q : ℕ}

/-- The members of `S` on the polar line of `v`. -/
def pcode (r : V → V → Prop) [DecidableRel r] (S : Finset V) (v : V) : Finset V := S.filter (r v)

def pcnt (r : V → V → Prop) [DecidableRel r] (S : Finset V) (v : V) : ℕ := (pcode r S v).card

/-- Points outside `S` have different codes. -/
def Sep (r : V → V → Prop) [DecidableRel r] (S : Finset V) : Prop :=
  ∀ u ∉ S, ∀ v ∉ S, pcode r S u = pcode r S v → u = v

/-- The members of `T`, other than `a`, whose line meets `O`. -/
def hit (r : V → V → Prop) [DecidableRel r] (a : V) (O T : Finset V) : Finset V :=
  T.filter fun v => v ≠ a ∧ ∃ p ∈ O, r p v

lemma hit_subset (a : V) (O T : Finset V) : hit r a O T ⊆ T := Finset.filter_subset _ _

namespace Polar

variable (h : Polar r q)
include h

lemma uniq {x y z w : V} (hxy : x ≠ y) (h1 : r x z) (h2 : r y z) (h3 : r x w) (h4 : r y w) :
    z = w := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (h.meet x y hxy)
  have e1 : z ∈ ({t} : Finset V) := by rw [← ht]; simp [h1, h2]
  have e2 : w ∈ ({t} : Finset V) := by rw [← ht]; simp [h3, h4]
  rw [mem_singleton] at e1 e2
  rw [e1, e2]

lemma ex {x y : V} (hxy : x ≠ y) : ∃ z, r x z ∧ r y z := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (h.meet x y hxy)
  have e1 : t ∈ univ.filter fun z => r x z ∧ r y z := by rw [ht]; simp
  exact ⟨t, by simpa using e1⟩

lemma deg' (x : V) : (univ.filter fun v => r v x).card = q + 1 := by
  rw [← h.deg x]; congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
  exact ⟨h.symm _ _, h.symm _ _⟩

lemma sum_cnt (S : Finset V) : ∑ v, pcnt r S v = (q + 1) * S.card := by
  have : ∀ v, pcnt r S v = ∑ s ∈ S, if r v s then 1 else 0 := fun v => by
    simp [pcnt, pcode, Finset.sum_boole]
  simp_rw [this]
  rw [Finset.sum_comm]
  have : ∀ s ∈ S, (∑ v, if r v s then 1 else 0) = q + 1 := fun s _ => by
    rw [← h.deg' s]; simp [Finset.sum_boole]
  rw [Finset.sum_congr rfl this]; simp [mul_comm]

lemma sum_pairs (S : Finset V) :
    ∑ v, pcnt r S v * pcnt r S v = S.card * S.card + q * S.card := by
  have e : ∀ v, pcnt r S v * pcnt r S v
      = ∑ s ∈ S, ∑ t ∈ S, if r v s ∧ r v t then 1 else 0 := fun v => by
    have : pcnt r S v = ∑ s ∈ S, if r v s then 1 else 0 := by
      simp [pcnt, pcode, Finset.sum_boole]
    rw [this, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases a : r v s <;> by_cases b : r v t <;> simp [a, b]
  simp_rw [e]
  rw [Finset.sum_comm]
  have inner : ∀ s ∈ S, (∑ v, ∑ t ∈ S, if r v s ∧ r v t then 1 else 0) = S.card + q := by
    intro s hs
    rw [Finset.sum_comm]
    have f : ∀ t ∈ S, (∑ v, if r v s ∧ r v t then 1 else 0) = 1 + if s = t then q else 0 := by
      intro t _
      by_cases est : s = t
      · subst est
        rw [ite_eq_left rfl, add_comm, ← h.deg' s]; simp [Finset.sum_boole]
      · simp only [est, ite_false, add_zero]
        rw [Finset.sum_boole, Nat.cast_id]
        refine Eq.trans ?_ (h.meet s t est)
        congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun k => ⟨h.symm _ _ k.1, h.symm _ _ k.2⟩, fun k => ⟨h.symm _ _ k.1, h.symm _ _ k.2⟩⟩
    rw [Finset.sum_congr rfl f, Finset.sum_add_distrib]
    simp [hs]
  rw [Finset.sum_congr rfl inner]
  simp; ring

lemma cnt_le (S : Finset V) (v : V) : pcnt r S v ≤ q + 1 := by
  rw [← h.deg v]; exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

end Polar

lemma Sep.zero {S : Finset V} (hS : Sep r S) :
    ((univ \ S).filter fun v => pcnt r S v = 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu v hv => ?_
  simp only [mem_filter, mem_sdiff, mem_univ, true_and, pcnt, Finset.card_eq_zero] at hu hv
  exact hS u hu.1 v hv.1 (hu.2.trans hv.2.symm)

/-- Points outside `S` that see one member of `S` see different ones. -/
lemma Sep.one {S : Finset V} (hS : Sep r S) (M T : Finset V) (hM : ∀ v ∈ M, v ∉ S ∧ pcnt r S v = 1)
    (hT : ∀ v ∈ M, pcode r S v ⊆ T) : M.card ≤ T.card := by
  calc _ ≤ (T.image fun s => ({s} : Finset V)).card := by
        refine Finset.card_le_card_of_injOn (pcode r S) (fun v hv => ?_) fun u hu v hv he =>
          hS u (hM u hu).1 v (hM v hv).1 he
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hM v hv).2
        have : x ∈ T := hT v hv (by rw [hx]; simp)
        simp only [coe_image, Set.mem_image, mem_coe]
        exact ⟨x, this, hx.symm⟩
    _ ≤ _ := Finset.card_image_le

lemma Sep.one' {S : Finset V} (hS : Sep r S) :
    ((univ \ S).filter fun v => pcnt r S v = 1).card ≤ S.card :=
  hS.one _ S (fun v hv => by simpa using hv) fun _ _ => Finset.filter_subset _ _

namespace Polar
variable (h : Polar r q)
include h

/-- Lines through a point outside `S`. -/
lemma pencil {S : Finset V} {p : V} (hp : p ∉ S) :
    ∑ v ∈ univ.filter (fun v => r p v), pcnt r S v = S.card := by
  have : ∀ v, pcnt r S v = ∑ s ∈ S, if r v s then 1 else 0 := fun v => by
    simp [pcnt, pcode, Finset.sum_boole]
  simp_rw [this]
  rw [Finset.sum_comm]
  have : ∀ s ∈ S, (∑ v ∈ univ.filter (fun v => r p v), if r v s then 1 else 0) = 1 := by
    intro s hs
    have hps : p ≠ s := fun e => hp (e ▸ hs)
    rw [Finset.sum_boole, Finset.filter_filter, Nat.cast_id]
    refine Eq.trans ?_ (h.meet p s hps)
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
    exact and_congr_right fun _ => ⟨h.symm _ _, h.symm _ _⟩
  rw [Finset.sum_congr rfl this]; simp

/-- Lines with fewer than two members of `S`, counted at a set `O` of points outside `S` on the
line of `a`. -/
lemma line_count {S : Finset V} (hS : Sep r S) (a : V) (O : Finset V)
    (hO : ∀ p ∈ O, r a p ∧ p ∉ S) (hc : S.card + 3 = 2 * q) :
    O.card * (pcnt r S a + 3) + pcnt r S a ≤
      2 * (hit r a O S).card + 2 + S.card := by
  set x := pcnt r S a with hx
  have each : ∀ p ∈ O, x + 3 ≤ ∑ v ∈ (univ.filter (fun v => r p v)).erase a, (2 - pcnt r S v) := by
    intro p hp
    have hp := hO p hp
    have ha : a ∈ univ.filter (fun v => r p v) := by simpa using h.symm _ _ hp.1
    have s1 := h.pencil hp.2
    rw [← Finset.add_sum_erase _ _ ha] at s1
    have c1 : ((univ.filter (fun v => r p v)).erase a).card = q := by
      rw [Finset.card_erase_of_mem ha, h.deg]; rfl
    have s2 : ∑ v ∈ (univ.filter (fun v => r p v)).erase a, 2
        ≤ ∑ v ∈ (univ.filter (fun v => r p v)).erase a, ((2 - pcnt r S v) + pcnt r S v) :=
      Finset.sum_le_sum fun v _ => by omega
    rw [Finset.sum_add_distrib, Finset.sum_const, c1, smul_eq_mul] at s2
    omega
  have dis : Set.PairwiseDisjoint (O : Set V) fun p => (univ.filter (fun v => r p v)).erase a := by
    intro p hp p' hp' hne
    refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
    simp only [mem_filter, mem_univ, true_and, mem_erase] at h1 h2
    exact h1.1 (h.uniq hne h1.2 h2.2 (h.symm _ _ (hO p hp).1) (h.symm _ _ (hO p' hp').1))
  let W := univ.filter fun v => v ≠ a ∧ ∃ p ∈ O, r p v
  have hW : (O.biUnion fun p => (univ.filter (fun v => r p v)).erase a) = W := by
    ext v; simp only [W, mem_biUnion, mem_erase, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨p, h1, h2, h3⟩; exact ⟨h2, p, h1, h3⟩
    · rintro ⟨h2, p, h1, h3⟩; exact ⟨p, h1, h2, h3⟩
  have tot : O.card * (x + 3) ≤ ∑ v ∈ W, (2 - pcnt r S v) := by
    calc _ = ∑ p ∈ O, (x + 3) := by simp
      _ ≤ ∑ p ∈ O, ∑ v ∈ (univ.filter (fun v => r p v)).erase a, (2 - pcnt r S v) :=
          Finset.sum_le_sum each
      _ = _ := by rw [← Finset.sum_biUnion dis, hW]
  have split : ∑ v ∈ W, (2 - pcnt r S v) ≤ ∑ v ∈ W, (2 * (if v ∈ S then 1 else 0)
      + 2 * (if v ∉ S ∧ pcnt r S v = 0 then 1 else 0)
      + if v ∉ S ∧ pcnt r S v = 1 then 1 else 0) :=
    Finset.sum_le_sum fun v _ => by
      by_cases vS : v ∈ S
      · simp [vS]
      · simp only [vS, ite_false, not_false_eq_true, true_and]; split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole, Finset.sum_boole] at split
  simp only [Nat.cast_id] at split
  have e1 : W.filter (· ∈ S) = hit r a O S := by
    ext v; simp only [W, hit, mem_filter, mem_univ, true_and]; exact and_comm
  have e2 : (W.filter fun v => v ∉ S ∧ pcnt r S v = 0).card ≤ 1 :=
    (Finset.card_le_card fun v hv => by
      have := (mem_filter.mp hv).2
      simp [this.1, this.2]).trans hS.zero
  have e3 : (W.filter fun v => v ∉ S ∧ pcnt r S v = 1).card ≤ (S \ pcode r S a).card :=
    hS.one _ _ (fun v hv => (mem_filter.mp hv).2) fun v hv s hs => by
      obtain ⟨vW, -, -⟩ := mem_filter.mp hv
      obtain ⟨-, va, p, pO, pv⟩ := mem_filter.mp vW
      obtain ⟨sS, vs⟩ := mem_filter.mp hs
      refine mem_sdiff.mpr ⟨sS, fun k => ?_⟩
      have as := (mem_filter.mp k).2
      exact (hO p pO).2 (h.uniq va (h.symm _ _ pv) (hO p pO).1 vs as ▸ sS)
  have e4 : (S \ pcode r S a).card + x = S.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  rw [e1] at split
  omega

lemma card_outer (S : Finset V) (a : V) :
    (univ.filter (r a) \ S).card + pcnt r S a = q + 1 := by
  have e := Finset.card_sdiff_add_card_inter (univ.filter (r a)) S
  have e2 : (univ.filter (r a)) ∩ S = pcode r S a := by ext; simp [pcode, and_comm]
  rw [e2, h.deg] at e
  exact e

/-- A line with more than three members of `S` has at most four points outside `S`. -/
lemma big {S : Finset V} (hq : 11 ≤ q) (hS : Sep r S) (hc : S.card + 3 = 2 * q) (a : V)
    (ha : 4 ≤ pcnt r S a) : q ≤ pcnt r S a + 3 := by
  by_contra hh
  have hO : ∀ p ∈ univ.filter (r a) \ S, r a p ∧ p ∉ S := fun p hp => by simpa using hp
  have cO := h.card_outer S a
  have k1 := h.line_count hS a _ hO hc
  have W1 := Finset.card_le_card
    (hit_subset (r := r) a (univ.filter (r a) \ S) S)
  have five : (univ.filter (r a) \ S).card = 5 := by
    by_contra h5
    have k2 : (univ.filter (r a) \ S).card * (pcnt r S a + 3) + pcnt r S a ≤ 3 * S.card + 2 := by
      omega
    clear k1 W1 hO
    generalize (univ.filter (r a) \ S).card = k at *
    generalize pcnt r S a = x at *
    have k6 : 6 ≤ k := by omega
    have k3 : k * (x + 3) + x + 13 ≤ 6 * k + 6 * x := by omega
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le k6
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le ha
    have : 2 ≤ u + w := by omega
    nlinarith [Nat.zero_le (u * w)]
  have inter : ∀ O : Finset V, (hit r a O S).card ≤
      (S \ pcode r S a).card + (hit r a O (pcode r S a)).card :=
    fun O => by
      refine (Finset.card_le_card fun v hv => ?_).trans (Finset.card_union_le _ _)
      obtain ⟨vS, hv⟩ := mem_filter.mp hv
      by_cases k : v ∈ pcode r S a
      · exact mem_union_right _ (mem_filter.mpr ⟨k, hv⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨vS, k⟩)
  have e4 : (S \ pcode r S a).card + pcnt r S a = S.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  by_cases aa : r a a
  · have hO' : ∀ p ∈ (univ.filter (r a) \ S).erase a, r a p ∧ p ∉ S :=
      fun p hp => hO p (Finset.mem_of_mem_erase hp)
    have k2 := h.line_count hS a _ hO' hc
    have i2 := inter ((univ.filter (r a) \ S).erase a)
    have z : (hit r a ((univ.filter (r a) \ S).erase a) (pcode r S a)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨vX, va, p, hp, pv⟩ := mem_filter.mp hv
      have av := (mem_filter.mp vX).2
      exact Finset.ne_of_mem_erase hp
        (h.uniq va (h.symm _ _ pv) (hO' p hp).1 (h.symm _ _ av) aa)
    have c4 : 4 ≤ ((univ.filter (r a) \ S).erase a).card := by
      have := Finset.pred_card_le_card_erase (s := univ.filter (r a) \ S) (a := a); omega
    have := Nat.mul_le_mul_right (pcnt r S a + 3) c4
    omega
  · have i2 := inter (univ.filter (r a) \ S)
    have z : (hit r a (univ.filter (r a) \ S) (pcode r S a)).card ≤ (univ.filter (r a) \ S).card := by
      have : ∀ v ∈ hit r a (univ.filter (r a) \ S) (pcode r S a),
          ∃ p, p ∈ univ.filter (r a) \ S ∧ r p v := fun v hv => by
        obtain ⟨-, -, p, h1, h2⟩ := mem_filter.mp hv; exact ⟨p, h1, h2⟩
      choose! f f1 f2 using this
      refine Finset.card_le_card_of_injOn f (fun v hv => f1 v hv) fun v hv w hw e => ?_
      have pa : f v ≠ a := fun k => aa (by have := (hO _ (f1 v hv)).1; rwa [k] at this)
      have av := (mem_filter.mp (mem_filter.mp hv).1).2
      have aw := (mem_filter.mp (mem_filter.mp hw).1).2
      exact h.uniq pa (f2 v hv) av (e ▸ f2 w hw) aw
    rw [five] at k1 z
    omega

/-- There are two lines with at least four members of `S`. -/
lemma two_long {S : Finset V} (hq : 11 ≤ q) (hS : Sep r S) (hc : S.card + 3 = 2 * q) :
    ∃ a b, a ≠ b ∧ 4 ≤ pcnt r S a ∧ 4 ≤ pcnt r S b := by
  have ne : (univ : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, h.card]; positivity
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image univ (pcnt r S) ne
  by_contra hcon
  push Not at hcon
  have sm : ∀ v ∈ univ.erase a, pcnt r S v ≤ 3 := fun v hv => by
    by_contra hh
    have h1 : 4 ≤ pcnt r S v := by omega
    have := hcon a v (Ne.symm (Finset.ne_of_mem_erase hv)) (h1.trans (ha v (mem_univ _)))
    omega
  have t1 := h.sum_cnt S
  have t2 := h.sum_pairs S
  rw [← Finset.add_sum_erase _ _ (mem_univ a)] at t1 t2
  have cE : (univ.erase a).card = q ^ 2 + q := by
    rw [Finset.card_erase_of_mem (mem_univ a), Finset.card_univ, h.card]; rfl
  have low : ∑ v ∈ univ.erase a, (6 * (if pcnt r S v = 0 then 1 else 0)
      + 2 * if pcnt r S v = 1 then 1 else 0) ≤ 8 * S.card + 6 := by
    calc _ ≤ ∑ v, (6 * (if pcnt r S v = 0 then 1 else 0) + 2 * if pcnt r S v = 1 then 1 else 0) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ _ := by
          rw [← Finset.sum_sdiff (Finset.subset_univ S)]
          have i1 : ∑ v ∈ S, (6 * (if pcnt r S v = 0 then 1 else 0)
              + 2 * if pcnt r S v = 1 then 1 else 0) ≤ ∑ v ∈ S, 6 :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          rw [Finset.sum_add_distrib (s := univ \ S), ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_boole, Finset.sum_boole]
          have z0 := hS.zero
          have z1 := hS.one'
          simp only [Finset.sum_const, smul_eq_mul, Nat.cast_id] at i1 ⊢
          omega
  have full : q ≤ pcnt r S a → ∑ v ∈ univ.erase a, (6 * (if pcnt r S v = 0 then 1 else 0)
      + 2 * if pcnt r S v = 1 then 1 else 0) ≤ 4 * q + 4 * S.card + 2 := by
    intro hfull
    have cO := h.card_outer S a
    have skew : ((univ.erase a).filter fun v => pcnt r S v = 0).card ≤ q := by
      have : ∀ v ∈ (univ.erase a).filter fun v => pcnt r S v = 0,
          ∃ p, p ∈ univ.filter (r a) \ S ∧ r p v := fun v hv => by
        obtain ⟨v1, v2⟩ := mem_filter.mp hv
        obtain ⟨p, p1, p2⟩ := h.ex (Finset.ne_of_mem_erase v1)
        refine ⟨p, mem_sdiff.mpr ⟨by simpa using p2, fun pS => ?_⟩, h.symm _ _ p1⟩
        rw [pcnt, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at v2
        exact v2 p (mem_filter.mpr ⟨pS, p1⟩)
      rcases Finset.eq_empty_or_nonempty (univ.filter (r a) \ S) with e | ⟨p, hp⟩
      · rw [Finset.card_eq_zero.mpr]
        · omega
        · rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv; obtain ⟨p, hp, _⟩ := this v hv; rw [e] at hp; simp at hp
      · have one : (univ.filter (r a) \ S).card ≤ 1 := by omega
        have pa : a ∈ univ.filter fun v => r p v := by
          have := (mem_sdiff.mp hp).1
          simpa using h.symm _ _ (by simpa using this)
        calc _ ≤ ((univ.filter fun v => r p v).erase a).card := Finset.card_le_card fun v hv => by
              obtain ⟨p', hp', pv⟩ := this v hv
              rw [Finset.card_le_one.mp one p' hp' p hp] at pv
              exact mem_erase.mpr ⟨Finset.ne_of_mem_erase (mem_filter.mp hv).1, by simpa using pv⟩
          _ = q := by rw [Finset.card_erase_of_mem pa, h.deg]; rfl
    have both : ∑ v ∈ univ.erase a, ((if pcnt r S v = 0 then 1 else 0)
        + if pcnt r S v = 1 then 1 else 0) ≤ 2 * S.card + 1 := by
      calc _ ≤ ∑ v, ((if pcnt r S v = 0 then 1 else 0) + if pcnt r S v = 1 then 1 else 0) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ ≤ _ := by
          rw [← Finset.sum_sdiff (Finset.subset_univ S)]
          have i1 : ∑ v ∈ S, ((if pcnt r S v = 0 then 1 else 0)
              + if pcnt r S v = 1 then 1 else 0) ≤ ∑ v ∈ S, 1 :=
            Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          rw [Finset.sum_add_distrib (s := univ \ S), Finset.sum_boole, Finset.sum_boole]
          have z0 := hS.zero
          have z1 := hS.one'
          simp only [Finset.sum_const, smul_eq_mul, Nat.cast_id] at i1 ⊢
          omega
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole] at both
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_boole]
    simp only [Nat.cast_id] at both ⊢
    omega
  have pt : ∑ v ∈ univ.erase a, (pcnt r S v * pcnt r S v + 6) ≤ ∑ v ∈ univ.erase a,
      (5 * pcnt r S v + (6 * (if pcnt r S v = 0 then 1 else 0) + 2 * if pcnt r S v = 1 then 1 else 0)) :=
    Finset.sum_le_sum fun v hv => by
      have := sm v hv
      interval_cases pcnt r S v <;> simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, cE,
    smul_eq_mul] at pt
  have hx := h.cnt_le S a
  have hs : (S.card : ℤ) = 2 * q - 3 := by
    have : (S.card : ℤ) + 3 = 2 * q := by exact_mod_cast hc
    linarith
  clear ha sm hcon
  generalize ∑ v ∈ univ.erase a, (6 * (if pcnt r S v = 0 then 1 else 0)
      + 2 * if pcnt r S v = 1 then 1 else 0) = C at *
  generalize pcnt r S a = x at *
  generalize ∑ v ∈ univ.erase a, pcnt r S v = A at *
  generalize ∑ v ∈ univ.erase a, pcnt r S v * pcnt r S v = B at *
  have hx0 : (0 : ℤ) ≤ x := by positivity
  by_cases hxq : q ≤ x
  · have low := full hxq
    zify at t1 t2 pt low hx hq hxq
    rw [hs] at t1 t2 low
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
  · have hxq : x + 1 ≤ q := by omega
    zify at t1 t2 pt low hx hq hxq
    rw [hs] at t1 t2 low
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hxq)]

/-- Two lines cannot both miss few points of `S`. -/
lemma pair {S : Finset V} (hq : 11 ≤ q) (hS : Sep r S) (hc : S.card + 3 = 2 * q) {a b : V}
    (hab : a ≠ b) (hxa : q ≤ pcnt r S a + 3) (hxb : q ≤ pcnt r S b + 3) : False := by
  obtain ⟨p, ap, bp⟩ := h.ex hab
  let A := (univ.filter (r a) \ S).erase p
  let B := (univ.filter (r b) \ S).erase p
  let Z := S.filter fun s => ¬ r a s ∧ ¬ r b s
  have hA : ∀ v, v ∈ A ↔ v ≠ p ∧ r a v ∧ v ∉ S := fun v => by simp [A]
  have hB : ∀ v, v ∈ B ↔ v ≠ p ∧ r b v ∧ v ∉ S := fun v => by simp [B]
  let I := if p ∈ S then 1 else 0
  have size : ∀ c, r c p → pcnt r S c + ((univ.filter (r c) \ S).erase p).card + 1 = q + 1 + I := by
    intro c cp
    have e := Finset.card_sdiff_add_card_inter (univ.filter (r c)) S
    have e2 : (univ.filter (r c)) ∩ S = pcode r S c := by ext; simp [pcode, and_comm]
    rw [e2, h.deg] at e
    have e3 : pcnt r S c = (pcode r S c).card := rfl
    by_cases pS : p ∈ S
    · rw [Finset.erase_eq_of_notMem (by simp [pS])]; simp only [I, pS, ite_true]; omega
    · have m : p ∈ univ.filter (r c) \ S := by simp [pS, cp]
      have := Finset.card_erase_add_one m
      simp only [I, pS, ite_false]; omega
  have sA := size a ap
  have sB := size b bp
  have cS : pcnt r S a + pcnt r S b + Z.card = S.card + I := by
    have e1 := Finset.card_union_add_card_inter (pcode r S a) (pcode r S b)
    have e2 : (pcode r S a ∩ pcode r S b).card = I := by
      by_cases pS : p ∈ S
      · simp only [I, pS, ite_true]
        rw [Finset.card_eq_one]; refine ⟨p, ?_⟩
        ext v; simp only [pcode, mem_inter, mem_filter, mem_singleton]
        exact ⟨fun k => h.uniq hab k.1.2 k.2.2 ap bp, fun k => by subst k; exact ⟨⟨pS, ap⟩, pS, bp⟩⟩
      · simp only [I, pS, ite_false]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro v hv; simp only [pcode, mem_inter, mem_filter] at hv
        exact pS (h.uniq hab hv.1.2 hv.2.2 ap bp ▸ hv.1.1)
    have e3 : Z = S \ (pcode r S a ∪ pcode r S b) := by
      ext v; simp only [Z, pcode, mem_filter, mem_sdiff, mem_union]; tauto
    have e4 := Finset.card_sdiff_add_card_eq_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
        pcode r S a ∪ pcode r S b ⊆ S)
    rw [e3]; unfold pcnt; omega
  -- the other lines through `p` or through a missing point of one of the two lines
  let L : V → Finset V := fun x => (univ.filter (r x) \ {a, b})
  let MA := A.biUnion fun x => (univ.filter (r x)).erase a
  let MB := B.biUnion fun x => (univ.filter (r x)).erase b
  let M0 := ((univ.filter (r p)).erase a).erase b
  have hMA : ∀ v, v ∈ MA ↔ ∃ x ∈ A, v ≠ a ∧ r x v := fun v => by simp [MA]
  have hMB : ∀ v, v ∈ MB ↔ ∃ x ∈ B, v ≠ b ∧ r x v := fun v => by simp [MB]
  have hM0 : ∀ v, v ∈ M0 ↔ v ≠ b ∧ v ≠ a ∧ r p v := fun v => by simp [M0]
  have cMA : MA.card = A.card * q := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun x hx => ?_, Finset.sum_const, smul_eq_mul]
      rw [Finset.card_erase_of_mem (by simpa using h.symm _ _ ((hA x).mp hx).2.1), h.deg]; rfl
    · intro x hx y hy hne
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      simp only [mem_erase, mem_filter, mem_univ, true_and] at h1 h2
      exact h1.1 (h.uniq hne h1.2 h2.2 (h.symm _ _ ((hA x).mp hx).2.1) (h.symm _ _ ((hA y).mp hy).2.1))
  have cMB : MB.card = B.card * q := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl fun x hx => ?_, Finset.sum_const, smul_eq_mul]
      rw [Finset.card_erase_of_mem (by simpa using h.symm _ _ ((hB x).mp hx).2.1), h.deg]; rfl
    · intro x hx y hy hne
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      simp only [mem_erase, mem_filter, mem_univ, true_and] at h1 h2
      exact h1.1 (h.uniq hne h1.2 h2.2 (h.symm _ _ ((hB x).mp hx).2.1) (h.symm _ _ ((hB y).mp hy).2.1))
  have cM0 : M0.card + 1 = q := by
    have m1 : a ∈ univ.filter (r p) := by simpa using h.symm _ _ ap
    have m2 : b ∈ (univ.filter (r p)).erase a := by simp [hab.symm, h.symm _ _ bp]
    have := Finset.card_erase_add_one m2
    have := Finset.card_erase_add_one m1
    rw [h.deg] at this; simp only [M0]; omega
  have nA : ∀ x ∈ A, x ≠ p := fun x hx => ((hA x).mp hx).1
  have nB : ∀ x ∈ B, x ≠ p := fun x hx => ((hB x).mp hx).1
  have nAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy e => by
    subst e; exact nA x hx (h.uniq hab ((hA x).mp hx).2.1 ((hB x).mp hy).2.1 ap bp)
  have cI : (MA ∩ MB).card ≤ A.card * B.card := by
    rw [← Finset.card_product]
    have : ∀ v ∈ MA ∩ MB, ∃ z : V × V, z ∈ A ×ˢ B ∧ r z.1 v ∧ r z.2 v := fun v hv => by
      obtain ⟨h1, h2⟩ := mem_inter.mp hv
      obtain ⟨x, hx, _, x2⟩ := (hMA v).mp h1
      obtain ⟨y, hy, _, y2⟩ := (hMB v).mp h2
      exact ⟨(x, y), by simp [hx, hy], x2, y2⟩
    choose! f f1 f2 f3 using this
    refine Finset.card_le_card_of_injOn f (fun v hv => f1 v hv) fun v hv w hw e => ?_
    have m := mem_product.mp (f1 v hv)
    exact h.uniq (nAB _ m.1 _ m.2) (f2 v hv) (f3 v hv) (e ▸ f2 w hw) (e ▸ f3 w hw)
  have d1 : Disjoint (MA ∪ MB) M0 := Finset.disjoint_left.mpr fun v h1 h2 => by
    obtain ⟨vb, va, pv⟩ := (hM0 v).mp h2
    rcases mem_union.mp h1 with h1 | h1
    · obtain ⟨x, hx, _, x2⟩ := (hMA v).mp h1
      exact va (h.uniq (nA x hx) x2 pv (h.symm _ _ ((hA x).mp hx).2.1) (h.symm _ _ ap))
    · obtain ⟨x, hx, _, x2⟩ := (hMB v).mp h1
      exact vb (h.uniq (nB x hx) x2 pv (h.symm _ _ ((hB x).mp hx).2.1) (h.symm _ _ bp))
  let M := (MA ∪ MB) ∪ M0
  have cM : M.card + A.card * B.card + 1 ≥ A.card * q + B.card * q + q := by
    have e1 := Finset.card_union_add_card_inter MA MB
    have e2 : M.card = (MA ∪ MB).card + M0.card := Finset.card_union_of_disjoint d1
    omega
  -- a point `x` of the pencil set with the line `v` through it
  let X := insert p (A ∪ B)
  have cX : X.card ≤ A.card + B.card + 1 :=
    (Finset.card_insert_le _ _).trans (by have := Finset.card_union_le A B; omega)
  have hX : ∀ v ∈ M, ∃ x ∈ X, r x v := fun v hv => by
    rcases mem_union.mp hv with hv | hv
    · rcases mem_union.mp hv with hv | hv
      · obtain ⟨x, hx, _, x2⟩ := (hMA v).mp hv; exact ⟨x, by simp [X, hx], x2⟩
      · obtain ⟨x, hx, _, x2⟩ := (hMB v).mp hv; exact ⟨x, by simp [X, hx], x2⟩
    · exact ⟨p, by simp [X], ((hM0 v).mp hv).2.2⟩
  let H := M.filter fun v => ∃ z ∈ Z, r v z
  have XZ : ∀ x ∈ X, ∀ z ∈ Z, x ≠ z := fun x hx z hz e => by
    subst e
    obtain ⟨zS, za, zb⟩ := mem_filter.mp hz
    simp only [X, mem_insert, mem_union] at hx
    rcases hx with rfl | hx | hx
    · exact za ap
    · exact ((hA x).mp hx).2.2 zS
    · exact ((hB x).mp hx).2.2 zS
  have cH : H.card ≤ X.card * Z.card := by
    rw [← Finset.card_product]
    have : ∀ v ∈ H, ∃ z : V × V, z ∈ X ×ˢ Z ∧ r z.1 v ∧ r z.2 v := fun v hv => by
      obtain ⟨h1, z, hz, vz⟩ := mem_filter.mp hv
      obtain ⟨x, hx, xv⟩ := hX v h1
      exact ⟨(x, z), mem_product.mpr ⟨hx, hz⟩, xv, h.symm _ _ vz⟩
    choose! f f1 f2 f3 using this
    refine Finset.card_le_card_of_injOn f (fun v hv => f1 v hv) fun v hv w hw e => ?_
    have m := mem_product.mp (f1 v hv)
    exact h.uniq (XZ _ m.1 _ m.2) (f2 v hv) (f3 v hv) (e ▸ f2 w hw) (e ▸ f3 w hw)
  have low : ∀ v ∈ M \ H, pcode r S v ⊆ S \ Z ∧ pcnt r S v ≤ 1 := by
    intro v hv
    obtain ⟨vM, vH⟩ := mem_sdiff.mp hv
    have noZ : ∀ s ∈ S, r v s → r a s ∨ r b s := fun s sS vs => by
      by_contra hh
      push Not at hh
      exact vH (mem_filter.mpr ⟨vM, s, mem_filter.mpr ⟨sS, hh⟩, vs⟩)
    refine ⟨fun s hs => ?_, Finset.card_le_one.mpr fun s hs t ht => ?_⟩
    · obtain ⟨sS, vs⟩ := mem_filter.mp hs
      refine mem_sdiff.mpr ⟨sS, fun hz => ?_⟩
      exact vH (mem_filter.mpr ⟨vM, s, hz, vs⟩)
    · obtain ⟨sS, vs⟩ := mem_filter.mp hs
      obtain ⟨tS, vt⟩ := mem_filter.mp ht
      rcases mem_union.mp vM with hv | hv
      · rcases mem_union.mp hv with hv | hv
        · obtain ⟨x, hx, va, xv⟩ := (hMA v).mp hv
          have only : ∀ u ∈ S, r v u → ¬ r a u := fun u uS vu au =>
            ((hA x).mp hx).2.2 (h.uniq va (h.symm _ _ xv) ((hA x).mp hx).2.1 vu au ▸ uS)
          have vb : v ≠ b := fun e => by
            subst e
            exact nA x hx (h.uniq hab ((hA x).mp hx).2.1 (h.symm _ _ xv) ap bp)
          exact h.uniq vb vs ((noZ s sS vs).resolve_left (only s sS vs)) vt
            ((noZ t tS vt).resolve_left (only t tS vt))
        · obtain ⟨x, hx, vb, xv⟩ := (hMB v).mp hv
          have only : ∀ u ∈ S, r v u → ¬ r b u := fun u uS vu bu =>
            ((hB x).mp hx).2.2 (h.uniq vb (h.symm _ _ xv) ((hB x).mp hx).2.1 vu bu ▸ uS)
          have va : v ≠ a := fun e => by
            subst e
            exact nB x hx (h.uniq hab (h.symm _ _ xv) ((hB x).mp hx).2.1 ap bp)
          exact h.uniq va vs ((noZ s sS vs).resolve_right (only s sS vs)) vt
            ((noZ t tS vt).resolve_right (only t tS vt))
      · obtain ⟨vb, va, pv⟩ := (hM0 v).mp hv
        have isp : ∀ u ∈ S, r v u → u = p := fun u uS vu => by
          rcases noZ u uS vu with k | k
          · exact h.uniq va vu k (h.symm _ _ pv) ap
          · exact h.uniq vb vu k (h.symm _ _ pv) bp
        rw [isp s sS vs, isp t tS vt]
  have cLow : (M \ H).card ≤ S.card + 1 + (S.card - Z.card) := by
    have e : M \ H ⊆ S ∪ ((univ \ S).filter fun v => pcnt r S v = 0)
        ∪ ((M \ H) \ S).filter fun v => pcnt r S v = 1 := by
      intro v hv
      have := (low v hv).2
      by_cases vS : v ∈ S
      · simp [vS]
      · rcases Nat.lt_or_ge (pcnt r S v) 1 with k | k
        · have : pcnt r S v = 0 := by omega
          simp [vS, this]
        · have k2 : pcnt r S v = 1 := by omega
          refine mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv, vS⟩, k2⟩)
    have z0 := hS.zero
    have z1 : (((M \ H) \ S).filter fun v => pcnt r S v = 1).card ≤ (S \ Z).card :=
      hS.one (((M \ H) \ S).filter fun v => pcnt r S v = 1) (S \ Z)
      (fun v hv => ⟨(mem_sdiff.mp (mem_filter.mp hv).1).2, (mem_filter.mp hv).2⟩)
      fun v hv => (low v (mem_sdiff.mp (mem_filter.mp hv).1).1).1
    have z2 : (S \ Z).card = S.card - Z.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have e1 := Finset.card_le_card e
    have e2 := Finset.card_union_le (S ∪ ((univ \ S).filter fun v => pcnt r S v = 0))
      (((M \ H) \ S).filter fun v => pcnt r S v = 1)
    have e3 := Finset.card_union_le S ((univ \ S).filter fun v => pcnt r S v = 0)
    omega
  have cMH : (M \ H).card + H.card = M.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _ : H ⊆ M)
  have cH' : H.card ≤ (A.card + B.card + 1) * Z.card := cH.trans (Nat.mul_le_mul_right _ cX)
  have hI : I ≤ 1 := by simp only [I]; split_ifs <;> omega
  have eA : A.card = ((univ.filter (r a) \ S).erase p).card := rfl
  have eB : B.card = ((univ.filter (r b) \ S).erase p).card := rfl
  rw [← eA] at sA
  rw [← eB] at sB
  have kA : A.card ≤ 4 := by omega
  have kB : B.card ≤ 4 := by omega
  have hz : Z.card + 3 + I = A.card + B.card := by omega
  clear_value I
  clear cH cMA cMB cM0 cX cS size
  generalize (M \ H).card = mh at *
  generalize H.card = hh at *
  generalize M.card = mm at *
  generalize A.card = k at *
  generalize B.card = l at *
  generalize Z.card = z at *
  interval_cases k <;> interval_cases l <;> omega

/-- For `q ≥ 11` every separating set has at least `2q - 2` points. -/
theorem lower {S : Finset V} (hq : 11 ≤ q) (hS : Sep r S) : 2 * q - 2 ≤ S.card := by
  by_contra hlt
  have hs : S.card ≤ 2 * q - 3 := by omega
  obtain ⟨T, hST, _, cT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hs
    (by rw [Finset.card_univ, h.card]; have : 2 * q ≤ q ^ 2 := by nlinarith
        omega)
  have hT : Sep r T := fun u hu v hv he => hS u (fun k => hu (hST k)) v (fun k => hv (hST k)) (by
    ext s
    have := congrArg (s ∈ ·) he
    simp only [pcode, mem_filter, eq_iff_iff] at this ⊢
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, (this.mp ⟨hST a, b⟩).2⟩
    · rintro ⟨a, b⟩; exact ⟨a, (this.mpr ⟨hST a, b⟩).2⟩)
  have hc : T.card + 3 = 2 * q := by omega
  obtain ⟨a, b, hab, ha, hb⟩ := h.two_long hq hT hc
  exact h.pair hq hT hc hab (h.big hq hT hc a ha) (h.big hq hT hc b hb)

end Polar

end MetricDimension
