import MatchingsDRG.Cut

/-!
# Cuts that miss a whole fibre

If `m ≥ 2` fibres contain no vertex of the cut, each class meets all of them equally often, and
a count of pairs in these fibres gives the bound.
-/

open Finset

set_option linter.unusedSectionVars false

namespace MatchingsDRG

/-- The arithmetic at the end of the argument. -/
lemma miss_arith {R c m μ N E : ℤ} (hc : 2 ≤ c) (hcR : c ≤ R + 1) (hm : 2 ≤ m) (hμ : 1 ≤ μ)
    (hmR : m ≤ 2 * R * μ) (hN : N ≤ 2 * E)
    (hp : c * (m - 1) * μ * (2 * (R + 1) - c) ≤ N * m) : m + c ≤ E + 3 := by
  by_contra hcon
  push Not at hcon
  have h1 : c * (m - 1) * μ * (2 * (R + 1) - c) ≤ 2 * m * (m + c - 4) := by nlinarith
  have hpos : 0 ≤ c * (m - 1) * (2 * (R + 1) - c) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  rcases eq_or_lt_of_le hc with rfl | hc3
  · nlinarith [mul_le_mul_of_nonneg_right hmR (by linarith : 0 ≤ m - 1)]
  have hc3 : 3 ≤ c := hc3
  obtain ⟨r, hr⟩ := Int.le.dest hc3
  rcases le_total (2 * R) m with hmR2 | hmR2
  · -- `m ≥ 2R`
    have h2 : c * (m - 1) * (2 * (R + 1) - c) * m ≤ 2 * m * (m + c - 4) * (2 * R) := by
      have := mul_le_mul_of_nonneg_left hmR hpos
      have := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 2 * R)
      nlinarith
    have h3 : c * (m - 1) * (2 * (R + 1) - c) ≤ 4 * R * (m + c - 4) := by
      refine le_of_mul_le_mul_right ?_ (by linarith : 0 < m)
      nlinarith
    obtain ⟨p, hp'⟩ := Int.le.dest hmR2
    obtain ⟨q, hq⟩ := Int.le.dest hcR
    have hR : R = 2 + r + q := by linarith
    have : c * (m - 1) * (2 * (R + 1) - c) - 4 * R * (m + c - 4) = (2*p*q*r + 2*p*q + p*r^2 + 2*p*r + p + 4*q^2*r + 4*q^2 + 6*q*r^2 + 10*q*r + 8*q + 2*r^3 + 3*r^2 + 3) := by
      rw [← hp', hR, ← hr]; ring
    have h4 : (0 : ℤ) < (2*p*q*r + 2*p*q + p*r^2 + 2*p*r + p + 4*q^2*r + 4*q^2 + 6*q*r^2 + 10*q*r + 8*q + 2*r^3 + 3*r^2 + 3) := by positivity
    linarith
  have h2 : c * (m - 1) * (2 * (R + 1) - c) ≤ 2 * m * (m + c - 4) := by nlinarith
  have hcm : 0 ≤ c * (m - 1) := mul_nonneg (by linarith) (by linarith)
  rcases le_total (2 * c - 2) m with h5 | h5
  · have h3 : c * (m - 1) * (m + 2 - c) ≤ 2 * m * (m + c - 4) :=
      (mul_le_mul_of_nonneg_left (by linarith) hcm).trans h2
    obtain ⟨p, hp'⟩ := Int.le.dest h5
    have : c * (m - 1) * (m + 2 - c) - 2 * m * (m + c - 4) = (p^2*r + p^2 + 3*p*r^2 + 5*p*r + 4*p + 2*r^3 + 3*r^2 + 3) := by
      rw [← hp', ← hr]; ring
    have h4 : (0 : ℤ) < (p^2*r + p^2 + 3*p*r^2 + 5*p*r + 4*p + 2*r^3 + 3*r^2 + 3) := by positivity
    linarith
  · have h3 : c * (m - 1) * c ≤ 2 * m * (m + c - 4) :=
      (mul_le_mul_of_nonneg_left (by linarith) hcm).trans h2
    obtain ⟨a, ha⟩ := Int.le.dest hm
    obtain ⟨b, hb⟩ := Int.le.dest h5
    have h6 : 2 * c = 4 + a + b := by linarith
    have : 4 * (c * (m - 1) * c - 2 * m * (m + c - 4)) = (a^3 + 2*a^2*b - 3*a^2 + a*b^2 + 6*a*b + b^2 + 16) := by
      have : 4 * (c * (m - 1) * c - 2 * m * (m + c - 4)) =
        (2 * c) * (2 * c) * (m - 1) - 4 * m * (2 * m + 2 * c - 8) := by ring
      rw [this, h6, ← ha]; ring
    have h4 : (0 : ℤ) < (a^3 + 2*a^2*b - 3*a^2 + a*b^2 + 6*a*b + b^2 + 16) := by 
      have e1 : (0 : ℤ) ≤ (a + 1) * (a - 2) ^ 2 := by positivity
      have e2 : (0 : ℤ) ≤ 2 * a ^ 2 * b + a * b ^ 2 + 6 * a * b + b ^ 2 := by positivity
      nlinarith
    linarith

variable {V I C : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C]
variable {G : SimpleGraph V} {φ : V → I} {r μ : ℕ} {S : Finset V} {p : V → C}

/-- The fibres without a vertex of `S`. -/
def missed (φ : V → I) (S : Finset V) : Finset I := univ.filter fun i => ∀ y ∈ S, φ y ≠ i

/-- The number of vertices of a class in a fibre. -/
def lev (φ : V → I) (S : Finset V) (p : V → C) (i : I) (q : C) : ℕ :=
  (univ.filter fun v => φ v = i ∧ v ∉ S ∧ p v = q).card

lemma mem_missed {i : I} : i ∈ missed φ S ↔ ∀ y ∈ S, φ y ≠ i := by simp [missed]

lemma notMem_of_missed {i : I} (hi : i ∈ missed φ S) {v : V} (hv : φ v = i) : v ∉ S :=
  fun hvS => mem_missed.1 hi v hvS hv

namespace IsCover
variable (h : IsCover G φ r μ) (hS : IsCut G S p)
include h

lemma nb_missed {i : I} (hi : i ∈ missed φ S) (v : V) : h.nb v i ∉ S :=
  notMem_of_missed hi (by simp)

include hS

/-- A class meets a missed fibre at least as often as any other fibre. -/
lemma lev_le {i j : I} (hi : i ∈ missed φ S) (q : C) : lev φ S p j q ≤ lev φ S p i q := by
  refine card_le_card_of_injOn (fun v => h.nb v i) ?_ ?_
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    have := h.nb_missed hi v
    exact ⟨by simp, this, by rw [h.p_nb hS hv.2.1 this, hv.2.2]⟩
  · intro v hv w hw he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
    exact h.nb_inj (hv.1.trans hw.1.symm) he

lemma lev_eq {i j : I} (hi : i ∈ missed φ S) (hj : j ∈ missed φ S) (q : C) :
    lev φ S p i q = lev φ S p j q := le_antisymm (h.lev_le hS hj q) (h.lev_le hS hi q)

lemma lev_pos {i : I} (hi : i ∈ missed φ S) (q : C) : 1 ≤ lev φ S p i q := by
  obtain ⟨v, hv, hq⟩ := hS.surj q
  refine le_trans ?_ (h.lev_le hS (j := φ v) hi q)
  exact card_pos.2 ⟨v, by simp [hv, hq]⟩

lemma lev_sum {i : I} (hi : i ∈ missed φ S) : ∑ q, lev φ S p i q = r := by
  rw [← h.fibre i, card_eq_sum_card_fiberwise (f := p) (t := univ) (by simp)]
  refine sum_congr rfl fun q _ => ?_
  unfold lev
  rw [filter_filter]
  congr 1; ext v
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, _, b⟩; exact ⟨a, b⟩
  · rintro ⟨a, b⟩; exact ⟨a, notMem_of_missed hi a, b⟩

lemma card_le_r {i : I} (hi : i ∈ missed φ S) : Fintype.card C ≤ r := by
  rw [← h.lev_sum hS hi, ← card_univ, card_eq_sum_ones]
  exact sum_le_sum fun q _ => h.lev_pos hS hi q

/-- If `y` is the only vertex of `S` in its fibre, its neighbours in the missed fibres all lie in
one class. -/
lemma alone {y : V} (hy : y ∈ S) (ha : ∀ z ∈ S, φ z = φ y → z = y) {i : I}
    (hi : i ∈ missed φ S) (q : C) :
    lev φ S p i q = lev φ S p (φ y) q + if p (h.nb y i) = q then 1 else 0 := by
  have h1 : lev φ S p i q = (univ.filter fun v => φ v = φ y ∧ p (h.nb v i) = q).card := by
    unfold lev
    refine card_bij (fun v _ => h.nb v (φ y)) ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      have : h.nb (h.nb v (φ y)) i = v := by rw [← hv.1]; exact h.nb_nb v _
      rw [this]; exact ⟨by simp, hv.2.2⟩
    · intro v hv w hw he
      simp only [mem_filter, mem_univ, true_and] at hv hw
      exact h.nb_inj (hv.1.trans hw.1.symm) he
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      refine ⟨h.nb v i, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact ⟨by simp, h.nb_missed hi v, hv.2⟩
      · rw [← hv.1]; exact h.nb_nb v i
  rw [h1]
  have h2 : (univ.filter fun v => φ v = φ y ∧ p (h.nb v i) = q) =
      (univ.filter fun v => φ v = φ y ∧ v ∉ S ∧ p v = q) ∪
        (if p (h.nb y i) = q then {y} else ∅) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_union]
    by_cases hv : v = y
    · subst hv; split_ifs with hq <;> simp [hy, hq]
    · have : v ∈ (if p (h.nb y i) = q then ({y} : Finset V) else ∅) ↔ False := by
        split_ifs <;> simp [hv]
      rw [this, or_false]
      refine and_congr_right fun hf => ?_
      have hvS : v ∉ S := fun hvS => hv (ha v hvS hf)
      rw [h.p_nb hS hvS (h.nb_missed hi v)]
      simp [hvS]
  rw [h2, card_union_of_disjoint]
  · unfold lev; congr 1; split_ifs <;> simp
  · split_ifs
    · simp [hy]
    · simp

lemma alone_const {y : V} (hy : y ∈ S) (ha : ∀ z ∈ S, φ z = φ y → z = y) {i j : I}
    (hi : i ∈ missed φ S) (hj : j ∈ missed φ S) : p (h.nb y i) = p (h.nb y j) := by
  have h1 := h.alone hS hy ha hi (p (h.nb y i))
  have h2 := h.alone hS hy ha hj (p (h.nb y i))
  rw [h.lev_eq hS hi hj, h2] at h1
  by_contra hne
  rw [ite_eq_left rfl, ite_eq_right (fun e => hne e.symm)] at h1
  omega

/-- The vertices of `S` whose neighbours in the missed fibres lie in different classes. -/
noncomputable def mixed (S : Finset V) (p : V → C) : Finset V :=
  S.filter fun y => ∃ i ∈ missed φ S, ∃ j ∈ missed φ S, p (h.nb y i) ≠ p (h.nb y j)

/-- A mixed vertex limits the number of missed fibres. -/
lemma missed_le {y : V} (hy : y ∈ h.mixed S p) :
    (missed φ S).card ≤ 2 * (r - 1) * μ := by
  simp only [mixed, mem_filter] at hy
  obtain ⟨hyS, i, hi, j, hj, hij⟩ := hy
  set M := missed φ S
  have key : ∀ i ∈ M, (h.agr y (h.nb y i)).card + (M.filter fun k => p (h.nb y k) ≠ p (h.nb y i)).card
      ≤ Fintype.card I := by
    intro i hi
    rw [← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_left]
      intro k hk hk'
      rw [mem_agr] at hk
      simp only [mem_filter] at hk'
      have h1 := h.nb_missed hk'.1 y
      apply hk'.2
      rw [hk] at h1 ⊢
      exact h.p_nb hS (h.nb_missed hi y) h1
  have hadj : ∀ i ∈ M, (h.agr y (h.nb y i)).card + (r - 1) * μ = Fintype.card I := by
    intro i hi
    refine h.agr_adj (h.nb_spec ?_).2
    rintro rfl
    exact mem_missed.1 hi y hyS rfl
  have h1 := key i hi
  have h2 := key j hj
  have h3 := hadj i hi
  have h4 := hadj j hj
  have h5 : M.card ≤ (M.filter fun k => p (h.nb y k) ≠ p (h.nb y i)).card +
      (M.filter fun k => p (h.nb y k) ≠ p (h.nb y j)).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro k hk
    simp only [mem_union, mem_filter]
    by_cases e : p (h.nb y k) = p (h.nb y i)
    · right; exact ⟨hk, by rw [e]; exact hij⟩
    · left; exact ⟨hk, e⟩
  rw [mul_assoc]; omega

omit h hS in
lemma card_hit : Fintype.card I ≤ (missed φ S).card + (S.image φ).card := by
  rw [← card_univ]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i _
  simp only [mem_union, mem_missed, mem_image]
  by_cases e : ∃ y ∈ S, φ y = i
  · right; exact e
  · left; intro y hy hi; exact e ⟨y, hy, hi⟩

/-- Mixed vertices share their fibre with another vertex of `S`. -/
lemma mixed_card : (h.mixed S p).card + 2 * (S.image φ).card ≤ 2 * S.card := by
  have h1 : S.card = ∑ i ∈ S.image φ, (S.filter fun y => φ y = i).card :=
    card_eq_sum_card_image φ S
  have h2 : (h.mixed S p).card = ∑ i ∈ S.image φ, ((h.mixed S p).filter fun y => φ y = i).card := by
    apply card_eq_sum_card_fiberwise
    intro y hy
    simp only [mixed, coe_filter, Set.mem_ofPred_eq] at hy
    exact mem_coe.2 (mem_image_of_mem φ hy.1)
  have h3 : ∀ i ∈ S.image φ, ((h.mixed S p).filter fun y => φ y = i).card + 2 ≤
      2 * (S.filter fun y => φ y = i).card := by
    intro i hi
    have hsub : ((h.mixed S p).filter fun y => φ y = i) ⊆ S.filter fun y => φ y = i := by
      intro y hy
      simp only [mixed, mem_filter] at hy ⊢
      exact ⟨hy.1.1, hy.2⟩
    have hle := card_le_card hsub
    obtain ⟨y, hy, hyi⟩ := mem_image.1 hi
    have hpos : 0 < (S.filter fun y => φ y = i).card := card_pos.2 ⟨y, by simp [hy, hyi]⟩
    by_cases h2 : 2 ≤ (S.filter fun y => φ y = i).card
    · omega
    · have h1 : (S.filter fun y => φ y = i).card = 1 := by omega
      have : ((h.mixed S p).filter fun y => φ y = i) = ∅ := by
        rw [filter_eq_empty_iff]
        intro z hz hzi
        simp only [mixed, mem_filter] at hz
        obtain ⟨hzS, a, ha, b, hb, hab⟩ := hz
        apply hab
        refine h.alone_const hS hzS ?_ ha hb
        intro w hw hwz
        exact card_le_one.1 h1.le w (by simp [hw, hwz, hzi]) z (by simp [hzS, hzi])
      rw [this, h1]; simp
  have h4 := sum_le_sum h3
  rw [sum_add_distrib, ← h2, sum_const, smul_eq_mul, ← mul_sum, ← h1] at h4
  omega

/-- The number of pairs of vertices of two fibres in different classes, through `S`. -/
lemma pair_count {i j : I} (hi : i ∈ missed φ S) (hj : j ∈ missed φ S) (hij : i ≠ j) :
    (S.filter fun y => p (h.nb y i) ≠ p (h.nb y j)).card =
      μ * (((univ.filter fun v => φ v = i) ×ˢ (univ.filter fun v => φ v = j)).filter
        fun x => p x.1 ≠ p x.2).card := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  rw [card_eq_sum_card_fiberwise (f := fun y => (h.nb y i, h.nb y j))
    (t := ((univ.filter fun v => φ v = i) ×ˢ (univ.filter fun v => φ v = j)).filter
        fun x => p x.1 ≠ p x.2)]
  · refine sum_congr rfl fun x hx => ?_
    obtain ⟨u, v⟩ := x
    simp only [mem_filter, mem_product, mem_univ, true_and] at hx
    obtain ⟨⟨rfl, rfl⟩, hp⟩ := hx
    have hu := notMem_of_missed hi rfl
    have hv := notMem_of_missed hj rfl
    refine Eq.trans ?_ (h.agr_cut hS hu hv hp hij)
    symm
    refine card_bij (fun k _ => h.nb u k) ?_ ?_ ?_
    · intro k hk
      rw [mem_agr] at hk
      have h1 := h.nb_mem hS hu hv hp hk
      have h2 : h.nb (h.nb u k) (φ v) = v := by rw [hk]; exact h.nb_nb v k
      simp only [mem_filter, h.nb_nb, h2, Prod.mk.injEq, and_self, and_true]
      exact ⟨h1, hp⟩
    · intro k _ l _ he
      have := congrArg φ he
      simpa using this
    · intro y hy
      simp only [mem_filter, Prod.mk.injEq] at hy
      have h1 : h.nb u (φ y) = y := by rw [← hy.2.1]; exact h.nb_nb y _
      have h2 : h.nb v (φ y) = y := by rw [← hy.2.2]; exact h.nb_nb y _
      exact ⟨φ y, by rw [mem_agr, h1, h2], h1⟩
  · intro y hy
    simp only [coe_filter, Set.mem_ofPred_eq] at hy
    simp [hy.2]

/-- Two missed fibres have many pairs in different classes. -/
lemma pair_low {i j : I} (hi : i ∈ missed φ S) (hj : j ∈ missed φ S) :
    ((Fintype.card C : ℤ) - 1) * (2 * r - Fintype.card C) ≤
      (((univ.filter fun v => φ v = i) ×ˢ (univ.filter fun v => φ v = j)).filter
        fun x => p x.1 ≠ p x.2).card := by
  set P := (univ.filter fun v => φ v = i) ×ˢ (univ.filter fun v => φ v = j)
  have h1 := card_filter_add_card_filter_not (s := P) (fun x => p x.1 = p x.2)
  have h2 : P.card = r * r := by rw [card_product, h.fibre, h.fibre]
  have h3 : (P.filter fun x => p x.1 = p x.2).card = ∑ q, lev φ S p i q * lev φ S p i q := by
    rw [card_eq_sum_card_fiberwise (f := fun x => p x.1) (t := univ) (by simp)]
    refine sum_congr rfl fun q _ => ?_
    have : lev φ S p i q * lev φ S p i q = lev φ S p i q * lev φ S p j q := by
      rw [h.lev_eq hS hi hj]
    rw [this]; unfold lev
    rw [← card_product]
    congr 1; ext ⟨u, v⟩
    simp only [P, mem_filter, mem_product, mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
      exact ⟨⟨a, notMem_of_missed hi a, d⟩, ⟨b, notMem_of_missed hj b, by rw [← c, d]⟩⟩
    · rintro ⟨⟨a, _, d⟩, ⟨b, _, e⟩⟩
      exact ⟨⟨⟨a, b⟩, by rw [d, e]⟩, d⟩
  have h4 : ∑ q, ((lev φ S p i q : ℤ) - 1) = r - Fintype.card C := by
    rw [sum_sub_distrib, ← Nat.cast_sum, h.lev_sum hS hi]; simp
  have h5 : ∑ q, ((lev φ S p i q : ℤ) - 1) ^ 2 ≤ (∑ q, ((lev φ S p i q : ℤ) - 1)) ^ 2 := by
    apply sum_sq_le_sq_sum_of_nonneg
    intro q _
    have : (1 : ℤ) ≤ lev φ S p i q := by exact_mod_cast h.lev_pos hS hi q
    linarith
  have h6 : ∑ q, ((lev φ S p i q : ℤ) - 1) ^ 2 =
      ((∑ q, lev φ S p i q * lev φ S p i q : ℕ) : ℤ) - 2 * r + Fintype.card C := by
    have : ∀ q, ((lev φ S p i q : ℤ) - 1) ^ 2 =
      (lev φ S p i q : ℤ) * lev φ S p i q - 2 * lev φ S p i q + 1 := fun q => by ring
    simp only [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, h.lev_sum hS hi]
    push_cast; simp
  rw [h4, h6] at h5
  rw [h3, h2] at h1
  zify at h1
  simp only [ne_eq]
  push_cast at h5
  nlinarith

/-- For one vertex `y`, the pairs of missed fibres which it joins to different classes. -/
lemma vertex_pairs (y : V) :
    Fintype.card C * ((missed φ S ×ˢ missed φ S).filter
      fun x => p (h.nb y x.1) ≠ p (h.nb y x.2)).card + (missed φ S).card * (missed φ S).card ≤
      Fintype.card C * ((missed φ S).card * (missed φ S).card) := by
  set M := missed φ S
  have h1 := card_filter_add_card_filter_not (s := M ×ˢ M)
    (fun x => p (h.nb y x.1) = p (h.nb y x.2))
  rw [card_product] at h1
  have h2 : ((M ×ˢ M).filter fun x => p (h.nb y x.1) = p (h.nb y x.2)).card =
      ∑ q, (M.filter fun i => p (h.nb y i) = q).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun x => p (h.nb y x.1)) (t := univ) (by simp)]
    refine sum_congr rfl fun q _ => ?_
    rw [sq, ← card_product]
    congr 1; ext ⟨i, j⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨⟨a, d⟩, ⟨b, by rw [← c, d]⟩⟩
    · rintro ⟨⟨a, d⟩, ⟨b, e⟩⟩; exact ⟨⟨⟨a, b⟩, by rw [d, e]⟩, d⟩
  have h3 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset C))
    (f := fun q => (M.filter fun i => p (h.nb y i) = q).card)
  have h4 : M.card = ∑ q, (M.filter fun i => p (h.nb y i) = q).card :=
    card_eq_sum_card_fiberwise (by simp)
  rw [← h4, ← h2, card_univ, sq] at h3
  simp only [Nat.cast_id] at h3
  simp only [ne_eq]
  rw [← h1, mul_add, h1]
  omega

/-- **Cuts that miss at least two fibres.** -/
theorem miss (hμ : 1 ≤ μ) (hc : 2 ≤ Fintype.card C) (hm : 2 ≤ (missed φ S).card) :
    Fintype.card I + Fintype.card C ≤ S.card + 3 := by
  set M := missed φ S with hM
  set c := Fintype.card C with hcdef
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < M.card)
  have hcr := h.card_le_r hS hi
  set N := h.mixed S p with hN
  -- count pairs in two ways
  have h1 : ∑ x ∈ (M ×ˢ M).filter (fun x => x.1 ≠ x.2),
      (S.filter fun y => p (h.nb y x.1) ≠ p (h.nb y x.2)).card =
      ∑ y ∈ N, ((M ×ˢ M).filter fun x => p (h.nb y x.1) ≠ p (h.nb y x.2)).card := by
    have e1 : ∀ y, ((M ×ˢ M).filter fun x => p (h.nb y x.1) ≠ p (h.nb y x.2)).card =
        (((M ×ˢ M).filter fun x => x.1 ≠ x.2).filter
          fun x => p (h.nb y x.1) ≠ p (h.nb y x.2)).card := by
      intro y; rw [filter_filter]; congr 1; ext x
      simp only [mem_filter]
      refine and_congr_right fun _ => ⟨fun a => ⟨fun e => a (by rw [e]), a⟩, fun a => a.2⟩
    simp only [e1]
    have e2 : ∑ y ∈ N, (((M ×ˢ M).filter fun x => x.1 ≠ x.2).filter
          fun x => p (h.nb y x.1) ≠ p (h.nb y x.2)).card =
        ∑ y ∈ S, (((M ×ˢ M).filter fun x => x.1 ≠ x.2).filter
          fun x => p (h.nb y x.1) ≠ p (h.nb y x.2)).card := by
      refine sum_subset (filter_subset _ _) fun y hy hyN => ?_
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hxy
      simp only [mem_filter, mem_product] at hx
      exact hyN (mem_filter.2 ⟨hy, x.1, hx.1.1, x.2, hx.1.2, hxy⟩)
    rw [e2]
    simp only [card_filter _ S, card_filter _ ((M ×ˢ M).filter _)]
    exact sum_comm
  have hoff : ((M ×ˢ M).filter fun x => x.1 ≠ x.2).card = M.card * M.card - M.card := by
    have : ((M ×ˢ M).filter fun x => x.1 ≠ x.2) = M.offDiag := by
      ext x; simp [mem_offDiag, and_assoc]
    rw [this, offDiag_card]
  have h2 : ((M.card : ℤ) * M.card - M.card) * (μ * ((c - 1) * (2 * r - c))) ≤
      ((∑ y ∈ N, ((M ×ˢ M).filter fun x => p (h.nb y x.1) ≠ p (h.nb y x.2)).card : ℕ) : ℤ) := by
    rw [← h1]
    push_cast
    have e3 : ((M.card : ℤ) * M.card - M.card) = ((M ×ˢ M).filter fun x => x.1 ≠ x.2).card := by
      rw [hoff, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
    rw [e3, ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    simp only [mem_filter, mem_product] at hx
    rw [h.pair_count hS hx.1.1 hx.1.2 hx.2]
    push_cast
    exact mul_le_mul_of_nonneg_left (h.pair_low hS hx.1.1 hx.1.2) (by positivity)
  have h3 : (c : ℤ) * ((∑ y ∈ N, ((M ×ˢ M).filter
      fun x => p (h.nb y x.1) ≠ p (h.nb y x.2)).card : ℕ) : ℤ) ≤
      N.card * ((c - 1) * (M.card * M.card)) := by
    push_cast
    rw [mul_sum, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun y _ => ?_
    have := h.vertex_pairs hS y
    zify at this
    linarith
  have hm' : (2 : ℤ) ≤ M.card := by exact_mod_cast hm
  have hc' : (2 : ℤ) ≤ c := by exact_mod_cast hc
  have hcr' : (c : ℤ) ≤ r := by exact_mod_cast hcr
  have hμ' : (1 : ℤ) ≤ μ := by exact_mod_cast hμ
  have h4 : (c : ℤ) * (M.card - 1) * μ * (2 * r - c) ≤ N.card * M.card := by
    have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℤ) ≤ c)
    have h6 := h5.trans h3
    have h7 : (0 : ℤ) < (c - 1) * M.card := mul_pos (by linarith) (by linarith)
    refine le_of_mul_le_mul_right ?_ h7
    linarith
  -- there is a mixed vertex
  have hNne : N.Nonempty := by
    rw [← card_pos]
    by_contra h0
    have h0 : N.card = 0 := by omega
    rw [h0] at h4
    have : (0 : ℤ) < c * (M.card - 1) * μ * (2 * r - c) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    push_cast at h4; linarith
  obtain ⟨y, hy⟩ := hNne
  have h8 := h.missed_le hS hy
  have h9 := h.mixed_card hS
  have h10 := card_hit (φ := φ) (S := S)
  rw [← hM] at h8 h10
  rw [← hN] at h9
  have h11 := miss_arith (R := r - 1) (c := c) (m := M.card) (μ := μ) (N := N.card)
    (E := S.card + M.card - Fintype.card I) hc' (by linarith) hm' hμ'
    (by have : ((r - 1 : ℕ) : ℤ) = r - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
        rw [← this]; exact_mod_cast h8) (by omega) (by convert h4 using 2; ring)
  omega

/-- **Cuts that miss exactly one fibre**, with at least three classes, have at least `n` vertices. -/
theorem miss_one (hμ : 1 ≤ μ) (hc : 3 ≤ Fintype.card C) (hr : 2 ≤ r)
    (hn : 2 ≤ Fintype.card I) (hm : (missed φ S).card = 1) : Fintype.card I ≤ S.card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi⟩ := card_eq_one.1 hm
  have hi : i ∈ missed φ S := by rw [hi]; simp
  have h1 := card_hit (φ := φ) (S := S)
  have h2 : (S.image φ).card = S.card := le_antisymm card_image_le (by omega)
  have hinj : Set.InjOn φ S := card_image_iff.1 h2
  obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < S.card)
  have alone : ∀ z ∈ S, ∀ w ∈ S, φ w = φ z → w = z := fun z hz w hw e => hinj hw hz e
  -- another vertex of the fibre of `y`
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ univ.filter (fun v => φ v = φ y), x ≠ y := by
    refine exists_mem_ne ?_ y
    rw [h.fibre]; omega
  have hx : φ x = φ y := by simpa using hx
  have hxS : x ∉ S := fun hxS => hxy (alone y hy x hxS hx)
  have hiy : i ≠ φ y := fun e => mem_missed.1 hi y hy e.symm
  have main : ∀ q, q ≠ p x → p (h.nb y i) = q := by
    intro q hq
    obtain ⟨u, hu⟩ := card_pos.1 (h.lev_pos hS hi q)
    simp only [mem_filter, mem_univ, true_and] at hu
    obtain ⟨hui, huS, huq⟩ := hu
    have hpux : p u ≠ p x := by rw [huq]; exact hq
    have h3 := h.agr_cut hS huS hxS hpux (by rw [hui, hx]; exact hiy)
    obtain ⟨k, hk⟩ := card_pos.1 (by rw [h3]; omega : 0 < (h.agr u x).card)
    rw [mem_agr] at hk
    have hz := h.nb_mem hS huS hxS hpux hk
    have hzi : h.nb (h.nb u k) i = u := by rw [← hui]; exact h.nb_nb u k
    have h4 := h.alone hS hz (alone _ hz) hi q
    rw [hzi, h.φ_nb, ite_eq_left huq] at h4
    have h5 := h.alone hS hy (alone y hy) hi q
    have h6 : lev φ S p (φ y) q ≤ lev φ S p k q := by
      refine card_le_card_of_injOn (fun v => h.nb v k) ?_ ?_
      · intro v hv
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
        have hvS : h.nb v k ∉ S := by
          intro hvS
          have h7 := alone _ hz _ hvS (by simp)
          rw [hk] at h7
          have h8 := h.nb_inj (hv.1.trans hx.symm) h7
          rw [h8] at hv
          exact hq hv.2.2.symm
        exact ⟨by simp, hvS, by rw [h.p_nb hS hv.2.1 hvS, hv.2.2]⟩
      · intro v hv w hw he
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv hw
        exact h.nb_inj (hv.1.trans hw.1.symm) he
    by_contra hne
    rw [ite_eq_right hne] at h5
    omega
  have : (univ : Finset C) ⊆ {p x, p (h.nb y i)} := by
    intro q _
    by_cases e : q = p x
    · simp [e]
    · simp [main q e]
  have h9 := (card_le_card this).trans card_le_two
  rw [card_univ] at h9
  omega

end IsCover
end MatchingsDRG
