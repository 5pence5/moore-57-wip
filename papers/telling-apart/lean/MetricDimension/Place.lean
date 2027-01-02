import MetricDimension.Reserve
import MetricDimension.Covering

/-! **Placing probes by weights.** Cells get weights such that the weights on each line add up to at most
one. Then there are probes, about as many as the total weight, such that each line outside a small set
`H` has at most one probe, each line outside `H` with full weight has one, and each line of `H` has three. -/

open Finset Filter

namespace MetricDimension

variable {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I}

/-- The weight on a line. -/
def load (L : I → I → I) (W : I × I → ℝ) (d : Fin 3) (i : I) : ℝ := ∑ x with lab L d x = i, W x

lemma sum_load (W : I × I → ℝ) (d : Fin 3) : ∑ i, load L W d i = ∑ x, W x := by
  unfold load
  exact sum_fiberwise _ _ _

/-- The matching: few lines with full weight are missed, and the number of cells is about the total weight. -/
theorem matched {η : ℝ} (hη : 0 < η) (K : ℝ) : ∃ δ > (0 : ℝ), ∃ n0 : ℕ,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (L : I → I → I), IsLatin L → n0 ≤ Fintype.card I →
    ∀ W : I × I → ℝ, (∀ x, 0 ≤ W x) → (∀ x, W x * Fintype.card I ≤ K) → (∀ d i, load L W d i ≤ 1) →
      ∃ M : Finset (I × I), Partial L M ∧ (M.card : ℝ) ≤ ∑ x, W x + η * Fintype.card I ∧ (∀ x ∈ M, 0 < W x) ∧
        ∀ d, ((univ.filter fun i => 1 - δ ≤ load L W d i ∧ i ∉ M.image (lab L d)).card : ℝ) ≤ η * Fintype.card I := by
  -- cost `A` for a missed line
  set A : ℝ := 2 / η + 1 with hA
  have A0 : 0 < A := by positivity
  set ε : ℝ := min 1 (η / (1 + 9 * A)) with hε
  have e0 : 0 < ε := by positivity
  have e1 : ε ≤ 1 := min_le_left _ _
  have e2 : ε * (1 + 9 * A) ≤ η := by
    have : ε ≤ η / (1 + 9 * A) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨κ, hκ, H⟩ := cost_matching e0 3
  obtain ⟨m, hm⟩ := exists_nat_gt (|K| / κ)
  refine ⟨ε, e0, m + 1, fun I _ _ L h hn W W0 WK W1 => ?_⟩
  set n := Fintype.card I with hnd
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hWκ : ∀ x, W x ≤ κ := fun x => by
    have h1 : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
    have h2 : |K| ≤ n * κ := by rw [div_lt_iff₀ hκ] at hm; nlinarith
    have h3 := (WK x).trans ((le_abs_self K).trans h2)
    exact le_of_mul_le_mul_right (by linarith) (by linarith : (0 : ℝ) < n)
  let vs : (I × I) ⊕ (Fin 3 × I) → Finset (Fin 3 × I) :=
    Sum.elim (fun x => univ.image fun d => (d, lab L d x)) fun v => {v}
  have mg : ∀ x d i, (d, i) ∈ vs (.inl x) ↔ lab L d x = i := fun x d i => by simp [vs]
  have mf : ∀ v u, u ∈ vs (.inr v) ↔ u = v := fun v u => by simp [vs]
  let w : (I × I) ⊕ (Fin 3 × I) → ℝ := Sum.elim W fun v => 1 - load L W v.1 v.2
  have hyp : Nib.Hyp vs w 3 κ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro (x | v)
      · exact ⟨(0, lab L 0 x), (mg x 0 _).mpr rfl⟩
      · exact ⟨v, (mf v v).mpr rfl⟩
    · rintro (x | v)
      · exact card_image_le
      · simp [vs]
    · rintro (x | v)
      · exact W0 x
      · have := W1 v.1 v.2; simp only [w, Sum.elim_inr]; linarith
    · rintro ⟨d, i⟩
      rw [sum_filter, Fintype.sum_sum_type]
      simp only [mg, mf, w, Sum.elim_inl, Sum.elim_inr]
      rw [sum_ite_eq univ, if_pos (mem_univ _), ← sum_filter]
      show load L W d i + (1 - load L W d i) = 1
      ring
    · rintro ⟨d, i⟩ ⟨e, j⟩ uv
      rw [sum_filter, Fintype.sum_sum_type]
      simp only [mg, mf, w, Sum.elim_inl, Sum.elim_inr]
      rw [sum_eq_zero (s := (univ : Finset (Fin 3 × I))) fun v _ => if_neg fun q => uv (q.1.trans q.2.symm),
        add_zero, ← sum_filter]
      by_cases de : d = e
      · subst de
        rw [filter_eq_empty_iff.mpr fun x _ q => uv (by rw [← q.1, ← q.2])]; simpa using hκ.le
      · obtain ⟨z, z1, z2⟩ := h.meet de i j
        have : (univ.filter fun x => lab L d x = i ∧ lab L e x = j) = {z} := by
          ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun q => h.lab_inj de (q.1.trans z1.symm) (q.2.trans z2.symm), by rintro rfl; exact ⟨z1, z2⟩⟩
        rw [this, sum_singleton]; exact hWκ z
  have tot : ∑ x, W x ≤ n := by
    rw [← sum_load (L := L) W 0]
    refine (sum_le_sum fun i _ => W1 0 i).trans ?_
    simp [hnd]
  have tot0 : 0 ≤ ∑ x, W x := sum_nonneg fun x _ => W0 x
  let full : Fin 3 × I → Prop := fun v => 1 - ε ≤ load L W v.1 v.2
  let B : ℝ := ∑ x, W x + η * n
  have B0 : 0 ≤ B := by positivity
  let a : Fin 3 × I → ℝ := fun _ => A
  let c : (I × I) ⊕ (Fin 3 × I) → ℝ :=
    Sum.elim (fun x => if W x = 0 then B + 1 else 1) fun v => if full v then A else 0
  have c0 : ∀ e, 0 ≤ c e := by
    rintro (x | v) <;> simp only [c, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> linarith
  obtain ⟨M, dis, hM⟩ := H _ _ vs w hyp a c (fun _ => A0.le) c0
  have bound : ε * ∑ v, a v + (1 + ε) * ∑ e, c e * w e ≤ B := by
    have s1 : ∑ v, a v = 3 * n * A := by simp [a, hnd]
    have s2 : ∑ e, c e * w e ≤ ∑ x, W x + 3 * n * (A * ε) := by
      rw [Fintype.sum_sum_type]
      refine add_le_add (sum_le_sum fun x _ => ?_) ?_
      · simp only [c, w, Sum.elim_inl]
        split_ifs with q
        · rw [q, mul_zero]
        · rw [one_mul]
      · refine (sum_le_sum (g := fun _ => A * ε) fun v _ => ?_).trans ?_
        · simp only [c, w, Sum.elim_inr]
          split_ifs with q
          · have : 1 - ε ≤ load L W v.1 v.2 := q
            exact mul_le_mul_of_nonneg_left (by linarith) A0.le
          · rw [zero_mul]; positivity
        · simp [hnd]
    have s3 := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 1 + ε by linarith)
    have s4 : ε * (n * A * ε) ≤ 1 * (n * A * ε) := mul_le_mul_of_nonneg_right e1 (by positivity)
    have s5 : ε * ∑ x, W x ≤ ε * n := mul_le_mul_of_nonneg_left tot e0.le
    have s6 := mul_le_mul_of_nonneg_right e2 (show (0 : ℝ) ≤ n by linarith)
    rw [s1]; simp only [B]; nlinarith
  have hM' := hM.trans bound
  have miss0 : 0 ≤ ∑ v with ∀ e ∈ M, v ∉ vs e, a v := sum_nonneg fun _ _ => A0.le
  have use0 : 0 ≤ ∑ e ∈ M, c e := sum_nonneg fun e _ => c0 e
  have pos : ∀ x, .inl x ∈ M → 0 < W x := fun x hx => by
    refine lt_of_le_of_ne (W0 x) fun q => ?_
    have := single_le_sum (fun e _ => c0 e) hx
    simp only [c, Sum.elim_inl, if_pos q.symm] at this
    linarith
  let N : Finset (I × I) := univ.filter fun x => .inl x ∈ M
  have mN : ∀ x, x ∈ N ↔ .inl x ∈ M := fun x => by simp [N]
  have AB : B ≤ A * (η * n) := by
    have : A * (η * n) = 2 * n + η * n := by rw [hA]; field_simp
    rw [this]; simp only [B]; linarith
  refine ⟨N, fun d p hp q hq e => ?_, ?_, fun x hx => pos x ((mN x).mp hx), fun d => ?_⟩
  · by_contra pq
    exact disjoint_left.mp (dis _ ((mN p).mp hp) _ ((mN q).mp hq) fun t => pq (Sum.inl.inj t))
      ((mg p d _).mpr rfl) ((mg q d _).mpr e.symm)
  · have s : (N.card : ℝ) ≤ ∑ e ∈ M, c e := by
      have s1 : ∑ e ∈ N.image Sum.inl, c e = N.card := by
        rw [sum_image fun _ _ _ _ t => Sum.inl.inj t, card_eq_sum_ones]; push_cast
        refine sum_congr rfl fun x hx => ?_
        simp only [c, Sum.elim_inl, if_neg (pos x ((mN x).mp hx)).ne']
      rw [← s1]
      refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => c0 e
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      exact (mN x).mp hx
    linarith
  · set Q := univ.filter fun i => 1 - ε ≤ load L W d i ∧ i ∉ N.image (lab L d) with hQ
    let Q1 := Q.filter fun i => .inr (d, i) ∈ M
    let Q2 := Q.filter fun i => .inr (d, i) ∉ M
    have t1 : A * Q1.card ≤ ∑ e ∈ M, c e := by
      have : ∑ e ∈ Q1.image fun i => (.inr (d, i) : (I × I) ⊕ (Fin 3 × I)), c e = A * Q1.card := by
        rw [sum_image fun _ _ _ _ t => (Prod.mk.inj (Sum.inr.inj t)).2, mul_comm, ← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun i hi => ?_
        have := (mem_filter.mp (mem_filter.mp hi).1).2.1
        simp only [c, Sum.elim_inr]; exact if_pos this
      rw [← this]
      refine sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => c0 e
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2
    have t2 : A * Q2.card ≤ ∑ v with ∀ e ∈ M, v ∉ vs e, a v := by
      have : ∑ v ∈ Q2.image fun i => (d, i), a v = A * Q2.card := by
        rw [sum_image fun _ _ _ _ t => (Prod.mk.inj t).2]; simp [a, mul_comm]
      rw [← this]
      refine sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun _ _ _ => A0.le
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      obtain ⟨hi1, hi2⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rintro (x | v) hx q
      · exact (mem_filter.mp hi1).2.2 (mem_image.mpr ⟨x, (mN x).mpr hx, (mg x d i).mp q⟩)
      · rw [mf] at q; exact hi2 (q ▸ hx)
    have t3 : (Q1.card : ℝ) + Q2.card = Q.card := by exact_mod_cast card_filter_add_card_filter_not _
    have : A * Q.card ≤ A * (η * n) := by rw [← t3]; linarith
    exact le_of_mul_le_mul_left this A0

/-- **Placing probes.** The set `Z` of lines that become heavy can be as large as `ε n / 100`. -/
theorem place_wide {ε : ℝ} (hε : 0 < ε) (K : ℝ) : ∃ δ > (0 : ℝ), ∃ n0 : ℕ,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (L : I → I → I), IsLatin L → n0 ≤ Fintype.card I →
    ∀ W : I × I → ℝ, (∀ x, 0 ≤ W x) → (∀ x, W x * Fintype.card I ≤ K) → (∀ d i, load L W d i ≤ 1) →
    ∀ Z : Fin 3 → Finset I, (∀ d, ((Z d).card : ℝ) ≤ ε / 100 * Fintype.card I) →
      ∃ (P : Finset (I × I)) (H : Fin 3 → Finset I),
        (P.card : ℝ) ≤ ∑ x, W x + ε * Fintype.card I ∧ (∀ d, Z d ⊆ H d) ∧
        (∀ d, ((H d).card : ℝ) ≤ ε * Fintype.card I) ∧
        (∀ d, ∀ i ∈ H d, 3 ≤ (P.filter fun x => lab L d x = i).card) ∧
        (∀ d, ∀ i ∉ H d, ∀ x ∈ P, ∀ y ∈ P, lab L d x = i → lab L d y = i → x = y) ∧
        (∀ d, ∀ i ∉ H d, ∀ x ∈ P, lab L d x = i → 0 < W x) ∧
        ∀ d, ∀ i ∉ H d, 1 - δ ≤ load L W d i → ∃ x ∈ P, lab L d x = i := by
  set η := ε / 100 with hη
  have h0 : 0 < η := by positivity
  obtain ⟨δ, hδ, n1, hM⟩ := matched h0 K
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / η)
  have k0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  obtain ⟨n2, hR⟩ := reserve k (by exact_mod_cast k0)
  refine ⟨δ, hδ, max n1 n2, fun I _ _ L h hn W W0 WK W1 Z hZ => ?_⟩
  set n := Fintype.card I with hnd
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨M, pM, cM, posM, misM⟩ := hM I L h ((le_max_left _ _).trans hn) W W0 WK W1
  obtain ⟨R, cR, hR⟩ := hR I L h ((le_max_right _ _).trans hn)
  have cR' : ∀ d, ((R d).card : ℝ) ≤ η * n := fun d => (cR d).trans (by
    rw [div_lt_iff₀ h0] at hk
    rw [div_le_iff₀ k0]; nlinarith)
  have cZ : ∀ d, ((Z d).card : ℝ) ≤ η * n := hZ
  let S : Fin 3 → Finset I := fun d => R d ∪ Z d
  let D : Finset (I × I) := M.filter fun x => ∃ e, lab L e x ∈ S e
  let mis : Fin 3 → Finset I := fun d => univ.filter fun i => 1 - δ ≤ load L W d i ∧ i ∉ M.image (lab L d)
  let H : Fin 3 → Finset I := fun d => S d ∪ mis d ∪ D.image (lab L d)
  have cS : ∀ d, ((S d).card : ℝ) ≤ 2 * η * n := fun d => by
    have : ((S d).card : ℝ) ≤ (R d).card + (Z d).card := by exact_mod_cast card_union_le _ _
    linarith [cR' d, cZ d]
  have cD : (D.card : ℝ) ≤ 6 * η * n := by
    have h1 : D ⊆ univ.biUnion fun e => M.filter fun x => lab L e x ∈ S e := fun x hx => by
      obtain ⟨a, e, b⟩ := mem_filter.mp hx
      exact mem_biUnion.mpr ⟨e, mem_univ _, mem_filter.mpr ⟨a, b⟩⟩
    have h2 : ∀ e, (M.filter fun x => lab L e x ∈ S e).card ≤ (S e).card := fun e =>
      card_le_card_of_injOn (lab L e) (fun x hx => (mem_filter.mp hx).2)
        fun x hx y hy q => pM e x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 q
    have h3 : D.card ≤ ∑ e, (S e).card := (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun e _ => h2 e))
    have h4 : (D.card : ℝ) ≤ ∑ e, ((S e).card : ℝ) := by exact_mod_cast h3
    rw [Fin.sum_univ_three] at h4
    linarith [cS 0, cS 1, cS 2]
  have cH : ∀ d, ((H d).card : ℝ) ≤ 9 * η * n := fun d => by
    have h1 : (H d).card ≤ (S d).card + (mis d).card + D.card :=
      (card_union_le _ _).trans (add_le_add (card_union_le _ _) card_image_le)
    have h2 : ((H d).card : ℝ) ≤ (S d).card + (mis d).card + D.card := by exact_mod_cast h1
    have h3 : ((mis d).card : ℝ) ≤ η * n := misM d
    linarith [cS d]
  choose ex exs exc using fun q : Fin 3 × I => exists_subset_card_eq (hR q.1 q.2)
  let X : Finset (I × I) := univ.biUnion fun d => (H d).biUnion fun i => ex (d, i)
  have mX : ∀ x ∈ X, ∀ e, lab L e x ∈ H e := fun x hx e => by
    obtain ⟨d, _, hx⟩ := mem_biUnion.mp hx
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    obtain ⟨-, x1, x2⟩ := mem_filter.mp (exs (d, i) hx)
    by_cases ed : e = d
    · subst ed; simp only at x1; rw [x1]; exact hi
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (x2 e ed)))
  have cX : (X.card : ℝ) ≤ 81 * η * n := by
    have h1 : X.card ≤ ∑ d, (H d).card * 3 := card_biUnion_le.trans (sum_le_sum fun d _ =>
      card_biUnion_le.trans (by rw [sum_congr rfl fun i _ => exc (d, i), sum_const, smul_eq_mul]))
    have h2 : (X.card : ℝ) ≤ ∑ d, ((H d).card : ℝ) * 3 := by exact_mod_cast h1
    rw [Fin.sum_univ_three] at h2
    linarith [cH 0, cH 1, cH 2]
  have light : ∀ d, ∀ i ∉ H d, ∀ x ∈ (M \ D) ∪ X, lab L d x = i → x ∈ M := fun d i hi x hx q => by
    rcases mem_union.mp hx with t | t
    · exact (mem_sdiff.mp t).1
    · exact absurd (q ▸ mX x t d) hi
  refine ⟨(M \ D) ∪ X, H, ?_, fun d => ?_, fun d => ?_, fun d i hi => ?_, fun d i hi x hx y hy qx qy => ?_,
    fun d i hi x hx q => posM x (light d i hi x hx q), fun d i hi f => ?_⟩
  · have h1 : ((M \ D ∪ X).card : ℝ) ≤ M.card + X.card := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_le_card sdiff_subset) _)
    have h2 : ε = 100 * η := by rw [hη]; ring
    rw [h2]; nlinarith
  · exact fun i hi => mem_union_left _ (mem_union_left _ (mem_union_right _ hi))
  · refine (cH d).trans ?_
    have h2 : ε = 100 * η := by rw [hη]; ring
    rw [h2]; nlinarith
  · rw [← exc (d, i)]
    refine card_le_card fun x hx => mem_filter.mpr ⟨mem_union_right _ ?_, (mem_filter.mp (exs (d, i) hx)).2.1⟩
    exact mem_biUnion.mpr ⟨d, mem_univ _, mem_biUnion.mpr ⟨i, hi, hx⟩⟩
  · exact pM d x (light d i hi x hx qx) y (light d i hi y hy qy) (qx.trans qy.symm)
  · have hit : i ∈ M.image (lab L d) := by
      by_contra q
      refine hi (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, f, q⟩)))
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hit
    refine ⟨x, mem_union_left _ (mem_sdiff.mpr ⟨hx, fun t => hi ?_⟩), rfl⟩
    exact mem_union_right _ (mem_image_of_mem _ t)

theorem place {ε : ℝ} (hε : 0 < ε) (K : ℝ) : ∃ δ > (0 : ℝ), ∃ n0 : ℕ,
    ∀ (I : Type) [Fintype I] [DecidableEq I] (L : I → I → I), IsLatin L → n0 ≤ Fintype.card I →
    ∀ W : I × I → ℝ, (∀ x, 0 ≤ W x) → (∀ x, W x * Fintype.card I ≤ K) → (∀ d i, load L W d i ≤ 1) →
    ∀ Z : Fin 3 → Finset I, (∀ d, ((Z d).card : ℝ) ≤ δ * Fintype.card I) →
      ∃ (P : Finset (I × I)) (H : Fin 3 → Finset I),
        (P.card : ℝ) ≤ ∑ x, W x + ε * Fintype.card I ∧ (∀ d, Z d ⊆ H d) ∧
        (∀ d, ((H d).card : ℝ) ≤ ε * Fintype.card I) ∧
        (∀ d, ∀ i ∈ H d, 3 ≤ (P.filter fun x => lab L d x = i).card) ∧
        (∀ d, ∀ i ∉ H d, ∀ x ∈ P, ∀ y ∈ P, lab L d x = i → lab L d y = i → x = y) ∧
        (∀ d, ∀ i ∉ H d, ∀ x ∈ P, lab L d x = i → 0 < W x) ∧
        ∀ d, ∀ i ∉ H d, 1 - δ ≤ load L W d i → ∃ x ∈ P, lab L d x = i := by
  obtain ⟨δ, hδ, n0, h⟩ := place_wide hε K
  refine ⟨min δ (ε / 100), by positivity, n0, fun I _ _ L hL hn W W0 WK W1 Z hZ => ?_⟩
  obtain ⟨P, H, a1, a2, a3, a4, a5, a6, a7⟩ := h I L hL hn W W0 WK W1 Z fun d =>
    (hZ d).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  exact ⟨P, H, a1, a2, a3, a4, a5, a6, fun d i hi f => a7 d i hi (by linarith [min_le_left δ (ε / 100)])⟩

end MetricDimension
