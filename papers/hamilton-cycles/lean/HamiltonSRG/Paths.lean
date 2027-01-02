import HamiltonSRG.CommonNbrs

/-! # Few common neighbours give a Hamilton path between any two vertices

Join a new vertex to the two ends and take a longest cycle among those through the new vertex. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

/-! ### The count, with some indices left out -/

section weight
variable {b : ℕ}

def lo (h : ℕ) (A : Finset (Fin b)) : Finset (Fin b) := A.filter fun i => (i : ℕ) < h
def hi (h : ℕ) (A : Finset (Fin b)) : Finset (Fin b) := A.filter fun i => ¬ (i : ℕ) < h

theorem lo_add_hi (h : ℕ) (A : Finset (Fin b)) : #(lo h A) + #(hi h A) = #A :=
  card_filter_add_card_filter_not _

/-- the weight of a set of indices, cut at `h` -/
noncomputable def wt (t : ℝ) (h : ℕ) (A : Finset (Fin b)) : ℝ :=
  (3 * t / 2 - 3 / 4) * #A - 3 / 4 * (#A * (#A - 1)) + #(lo h A) * #(hi h A)

noncomputable def pr (h : ℕ) (i j : Fin b) : ℝ :=
  -(3 / 4) * 1 + (if (i : ℕ) < h ∧ ¬ (j : ℕ) < h then 1 else 0) * (1 / 2) +
    (if (j : ℕ) < h ∧ ¬ (i : ℕ) < h then 1 else 0) * (1 / 2)

theorem pr_neg (h : ℕ) (i j : Fin b) : pr h i j ≤ 0 := by
  unfold pr
  by_cases p : (i : ℕ) < h <;> by_cases q : (j : ℕ) < h <;> norm_num [p, q]

theorem pairs_cut' (h : ℕ) (A : Finset (Fin b)) : ∑ i ∈ A, ∑ j ∈ A, (if i = j then (0 : ℝ) else
    if (i : ℕ) < h ∧ ¬ (j : ℕ) < h then 1 else 0) = #(lo h A) * #(hi h A) := by
  rw [lo, hi, card_filter, card_filter]; push_cast
  rw [sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst e; by_cases q : (i : ℕ) < h <;> simp [q]
  · by_cases q : (i : ℕ) < h <;> by_cases q' : (j : ℕ) < h <;> simp [e, q, q']

theorem sum_pr (h : ℕ) (A : Finset (Fin b)) : ∑ i ∈ A, ∑ j ∈ A, (if i = j then 0 else pr h i j) =
    -(3 / 4) * (#A * (#A - 1)) + #(lo h A) * #(hi h A) := by
  have e : ∀ i j : Fin b, (if i = j then 0 else pr h i j) =
      -(3 / 4) * (if i = j then (0 : ℝ) else 1) +
      (if i = j then (0 : ℝ) else if (i : ℕ) < h ∧ ¬ (j : ℕ) < h then 1 else 0) * (1 / 2) +
      (if j = i then (0 : ℝ) else if (j : ℕ) < h ∧ ¬ (i : ℕ) < h then 1 else 0) * (1 / 2) :=
    fun i j => by
      by_cases h : i = j
      · simp [h]
      · simp only [pr, h, Ne.symm h, ite_false]
  simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [pairs_one, pairs_cut', sum_comm, pairs_cut']; ring

/-- The total weight of any family of sets in which each index is often met and each pair rarely. -/
theorem weigh {V : Type*} [Fintype V] (A : V → Finset (Fin b)) (I : Finset (Fin b)) (h d μ : ℕ)
    (t : ℝ) (ht : 1 / 2 ≤ t) (AI : ∀ v, A v ⊆ I) (hd : ∀ i ∈ I, d ≤ #{v | i ∈ A v})
    (hμ : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → #{v | i ∈ A v ∧ j ∈ A v} ≤ μ) :
    (3 * t / 2 - 3 / 4) * (d * #I) + μ * (-(3 / 4) * (#I * (#I - 1)) + #(lo h I) * #(hi h I)) ≤
      ∑ v, wt t h (A v) := by
  have s1 : (d : ℝ) * #I ≤ ∑ v, (#(A v) : ℝ) := by
    have e : ∀ v, (#(A v) : ℝ) = ∑ i ∈ I, if i ∈ A v then (1 : ℝ) else 0 := fun v => by
      rw [sum_boole, filter_mem_eq_inter, inter_eq_right.2 (AI v)]
    simp only [e]
    rw [sum_comm, mul_comm, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    rw [sum_boole]; exact_mod_cast hd i hi
  have s2 : μ * ∑ i ∈ I, ∑ j ∈ I, (if i = j then 0 else pr h i j) ≤
      ∑ v, ∑ i ∈ A v, ∑ j ∈ A v, (if i = j then 0 else pr h i j) := by
    have e : ∀ v, ∑ i ∈ A v, ∑ j ∈ A v, (if i = j then 0 else pr h i j) =
        ∑ i ∈ I, ∑ j ∈ I, (if i = j then 0 else pr h i j) *
          (if i ∈ A v ∧ j ∈ A v then 1 else 0) := fun v => by
      rw [← inter_eq_right.2 (AI v), ← filter_mem_eq_inter, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ A v
      · rw [ite_eq_left h, sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases h' : j ∈ A v <;> simp [h, h', filter_mem_eq_inter, inter_eq_right.2 (AI v)]
      · simp [h, filter_mem_eq_inter, inter_eq_right.2 (AI v)]
    simp only [e]
    rw [mul_sum, sum_comm (s := (univ : Finset V))]
    apply sum_le_sum
    intro i hi
    rw [mul_sum, sum_comm (s := (univ : Finset V))]
    apply sum_le_sum
    intro j hj
    rw [← mul_sum]
    by_cases q : i = j
    · simp [q]
    · rw [ite_eq_right q, mul_comm]
      refine mul_le_mul_of_nonpos_left ?_ (pr_neg h i j)
      rw [sum_boole, Nat.cast_le]
      exact hμ i hi j hj q
  simp only [sum_pr] at s2
  have s1' := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 3 * t / 2 - 3 / 4)
  have e : ∑ v, wt t h (A v) = (3 * t / 2 - 3 / 4) * ∑ v, (#(A v) : ℝ) +
      ∑ v, (-(3 / 4) * ((#(A v) : ℝ) * (#(A v) - 1)) + #(lo h (A v)) * #(hi h (A v))) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by unfold wt; ring
  rw [e]; linarith

theorem wt_le (t : ℝ) (h : ℕ) (A : Finset (Fin b)) : wt t h A ≤ 3 / 4 * t ^ 2 + 3 / 8 * t ^ 2 := by
  have e : (#(lo h A) : ℝ) + #(hi h A) = #A := by exact_mod_cast lo_add_hi h A
  unfold wt; rw [← e]
  nlinarith [sq_nonneg (2 * ((#(lo h A) : ℝ) + #(hi h A)) - 3 * t),
    sq_nonneg ((#(lo h A) : ℝ) - #(hi h A))]

theorem wt_le' (t : ℝ) (h : ℕ) (A : Finset (Fin b)) (z : (#(lo h A) : ℝ) * #(hi h A) = 0) :
    wt t h A ≤ 3 / 4 * t ^ 2 := by
  unfold wt; rw [z]; nlinarith [sq_nonneg ((#A : ℝ) - t)]

end weight

/-- The cost of a missed vertex, when only the indices in `I` are weighed. -/
theorem Miss.count_some {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
    [DecidableRel G.Adj] {b : ℕ} (m : Miss G b) (I : Finset (Fin b)) (h : ℕ) (t : ℝ) :
    ∑ y, wt t h (m.A y ∩ I) ≤ 3 / 4 * t ^ 2 * ((Fintype.card W : ℝ) - 1) := by
  classical
  have c := m.count (fun A => wt t h (A ∩ I)) (fun e i => cat h e i) 2 (3 / 8 * t ^ 2)
    (3 / 4 * t ^ 2) (by positivity) (by push_cast; linarith)
    (fun e i => by unfold cat; split_ifs <;> omega)
    (fun e he p q hpq => by
      have := p.2; have := q.2
      unfold lab at hpq; unfold cat
      split_ifs at hpq ⊢ <;> omega)
    (by simp [wt, lo, hi])
    (fun i => by
      refine wt_le' _ _ _ ?_
      have x := lo_add_hi h ({i} ∩ I)
      have y : #({i} ∩ I) ≤ 1 := (card_le_card inter_subset_left).trans (by simp)
      rcases Nat.eq_zero_or_pos #(lo h ({i} ∩ I)) with q | q
      · rw [q]; simp
      · rw [show #(hi h ({i} ∩ I)) = 0 by omega]; simp)
    (fun e he A hA => by
      have zero : (#(lo h (A ∩ I)) : ℝ) * #(hi h (A ∩ I)) = 0 → ∃ p ∈ A, ∃ q ∈ A,
          cat h e q ≤ cat h e p ∧ wt t h (A ∩ I) ≤
            3 / 4 * t ^ 2 + 3 / 8 * t ^ 2 * ((cat h e p - cat h e q : ℕ) : ℝ) := fun z => by
        obtain ⟨i, hi⟩ := hA
        exact ⟨i, hi, i, hi, le_rfl, by simpa using wt_le' t h _ z⟩
      by_cases hX : (lo h (A ∩ I)).Nonempty
      · by_cases hY : (hi h (A ∩ I)).Nonempty
        · obtain ⟨i, hi⟩ := hX; obtain ⟨j, hj⟩ := hY
          have hi' := mem_filter.1 hi; have hj' := mem_filter.1 hj
          have iA := (mem_inter.1 hi'.1).1; have jA := (mem_inter.1 hj'.1).1
          have ne : cat h e i ≠ cat h e j := by
            have := i.2; have := j.2
            have := hi'.2; have := hj'.2
            unfold cat; split_ifs <;> omega
          have fin : ∀ p q : Fin b, cat h e q < cat h e p → wt t h (A ∩ I) ≤
              3 / 4 * t ^ 2 + 3 / 8 * t ^ 2 * ((cat h e p - cat h e q : ℕ) : ℝ) := fun p q lt => by
            have : (1 : ℝ) ≤ ((cat h e p - cat h e q : ℕ) : ℝ) := by exact_mod_cast (by omega)
            have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 3 / 8 * t ^ 2)
            have := wt_le t h (A ∩ I)
            linarith
          rcases lt_or_gt_of_ne ne with q | q
          · exact ⟨j, jA, i, iA, q.le, fin _ _ q⟩
          · exact ⟨i, iA, j, jA, q.le, fin _ _ q⟩
        · exact zero (by rw [not_nonempty_iff_eq_empty.1 hY]; simp)
      · exact zero (by rw [not_nonempty_iff_eq_empty.1 hX]; simp))
  push_cast at c
  linarith

/-- Leaving out at most one index, the cut can be placed so that both sides are about equal. -/
theorem good_cut {b : ℕ} (I : Finset (Fin b)) (hI : ∀ i j, i ∉ I → j ∉ I → i = j) :
    ∃ h, ((#I : ℝ) ^ 2 - 1) / 4 ≤ #(lo h I) * #(hi h I) := by
  suffices ∃ h, #(lo h I) = #I / 2 by
    obtain ⟨h, e⟩ := this
    refine ⟨h, ?_⟩
    have x := lo_add_hi h I
    rw [e] at x
    have xr : ((#I / 2 : ℕ) : ℝ) + #(hi h I) = #I := by exact_mod_cast x
    rw [e, show (#(hi h I) : ℝ) = #I - (#I / 2 : ℕ) by linarith]
    obtain ⟨c, hc⟩ := Nat.even_or_odd' #I
    have e : #I / 2 = c := by omega
    rw [e]
    rcases hc with hc | hc
    · have : (#I : ℝ) = 2 * c := by exact_mod_cast hc
      rw [this]; nlinarith
    · have : (#I : ℝ) = 2 * c + 1 := by exact_mod_cast hc
      rw [this]; nlinarith
  -- the count of `I` below `h` grows by at most one each time
  have step : ∀ h, #(lo (h + 1) I) ≤ #(lo h I) + 1 := fun h => by
    have : lo (h + 1) I ⊆ lo h I ∪ (univ.filter fun i : Fin b => (i : ℕ) = h) := fun i hi => by
      have := mem_filter.1 hi
      simp only [mem_union, lo, mem_filter, mem_univ, true_and]
      by_cases q : (i : ℕ) < h
      · exact Or.inl ⟨this.1, q⟩
      · right; have := this.2; omega
    refine (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    exact card_le_one.2 fun i hi j hj => Fin.ext (by
      rw [(mem_filter.1 hi).2, (mem_filter.1 hj).2])
  have all : ∀ n, n ≤ #I → ∃ h, #(lo h I) = n := by
    intro n hn
    by_contra hc
    push Not at hc
    have : ∀ h, #(lo h I) < n := fun h => by
      induction h with
      | zero =>
        have z : #(lo 0 I) = 0 := by simp [lo]
        have := hc 0
        omega
      | succ h ih => have := step h; have := hc (h + 1); omega
    have l := this b
    have : lo b I = I := filter_true_of_mem fun i _ => i.2
    rw [this] at l; omega
  exact all _ (Nat.div_le_self _ _)


/-! ### The graph with one more vertex -/

section ext
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u w : V} {d μ b : ℕ}

/-- `G` with a new vertex joined to `u` and `w`. -/
def plus (G : SimpleGraph V) (u w : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | none, some b => b = u ∨ b = w
    | some a, none => a = u ∨ a = w
    | none, none => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> first | exact h | exact SimpleGraph.Adj.symm h⟩
  loopless := ⟨fun x h => by cases x; exact h; exact G.loopless.irrefl _ h⟩

@[simp] theorem plus_ss {a b : V} : (plus G u w).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl
@[simp] theorem plus_ns {b : V} : (plus G u w).Adj none (some b) ↔ b = u ∨ b = w := Iff.rfl
@[simp] theorem plus_sn {a : V} : (plus G u w).Adj (some a) none ↔ a = u ∨ a = w := Iff.rfl
@[simp] theorem plus_nn : ¬ (plus G u w).Adj none none := fun h => h

instance : DecidableRel (plus G u w).Adj := fun x y => by
  cases x <;> cases y <;> simp only [plus_ss, plus_ns, plus_sn, plus_nn] <;> infer_instance

/-- The indices whose successor is an old vertex. -/
def old (m : Miss (plus G u w) b) : Finset (Fin b) := {i | m.s i ≠ none}

theorem mem_old {m : Miss (plus G u w) b} {i : Fin b} : i ∈ old m ↔ ∃ v, m.s i = some v := by
  simp [old, Option.ne_none_iff_exists']

theorem old_miss (m : Miss (plus G u w) b) (i j : Fin b) (hi : i ∉ old m) (hj : j ∉ old m) :
    i = j := by
  simp only [old, mem_filter, mem_univ, true_and, not_not] at hi hj
  exact m.s_inj (hi.trans hj.symm)

theorem card_old (m : Miss (plus G u w) b) : b ≤ #(old m) + 1 := by
  have c := card_add_card_compl (old m)
  have : #(old m)ᶜ ≤ 1 := card_le_one.2 fun i hi j hj =>
    old_miss m i j (mem_compl.1 hi) (mem_compl.1 hj)
  rw [Fintype.card_fin] at c; omega

/-- What a missed vertex costs here. -/
theorem few_plus (m : Miss (plus G u w) b) (hd : ∀ x, d ≤ G.degree x)
    (hμ : ∀ x z, x ≠ z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ)
    (hn : 1 ≤ Fintype.card V) :
    3 * (d : ℝ) ^ 2 * #(old m) ^ 2 ≤ (Fintype.card V : ℝ) *
      (3 * d * #(old m) + μ * ((2 * #(old m) - 1) * (#(old m) - 1))) := by
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set q : ℝ := (#(old m) : ℝ) with hq
  have q0 : 0 ≤ q := by positivity
  have bb : (0 : ℝ) ≤ μ * ((2 * q - 1) * (q - 1)) := by
    refine mul_nonneg (by positivity) ?_
    rcases Nat.eq_zero_or_pos #(old m) with h | h
    · rw [hq, h]; norm_num
    · have : (1 : ℝ) ≤ q := by rw [hq]; exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  set t : ℝ := d * q / N with ht
  have tN : t * N = d * q := by rw [ht]; field_simp
  by_cases th : t < 1
  · have : (d : ℝ) * q ≤ N := by nlinarith
    have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3 * d * q)
    have := mul_nonneg n0.le bb
    nlinarith
  push Not at th
  obtain ⟨h, hh⟩ := good_cut (old m) (old_miss m)
  have up := m.count_some (old m) h t
  rw [Fintype.sum_option, Fintype.card_option] at up
  have lw := weigh (fun v : V => m.A (some v) ∩ old m) (old m) h d μ t (by linarith)
    (fun v => inter_subset_right)
    (fun i hi => by
      obtain ⟨v, hv⟩ := mem_old.1 hi
      refine (hd v).trans_eq ?_
      rw [← G.card_neighborFinset_eq_degree]; congr 1; ext z
      simp [hi, m.mem_A, hv])
    (fun i hi j hj ij => by
      obtain ⟨v, hv⟩ := mem_old.1 hi
      obtain ⟨v', hv'⟩ := mem_old.1 hj
      refine (card_le_card fun z hz => ?_).trans (hμ v v' fun e => ij (m.s_inj (by rw [hv, hv', e])))
      simpa [hi, hj, m.mem_A, hv, hv'] using hz)
  have new : 0 ≤ wt t h (m.A none ∩ old m) := by
    have c2 : #(m.A none ∩ old m) ≤ 2 := by
      have : (m.A none ∩ old m).image m.s ⊆ {some u, some w} := fun x hx => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        obtain ⟨v, hv⟩ := mem_old.1 (mem_inter.1 hi).2
        have := m.mem_A.1 (mem_inter.1 hi).1
        rw [hv] at this ⊢
        simpa using this
      have := (card_le_card this).trans card_le_two
      rwa [card_image_of_injective _ m.s_inj] at this
    unfold wt
    have pos : (0 : ℝ) ≤ #(lo h (m.A none ∩ old m)) * #(hi h (m.A none ∩ old m)) := by positivity
    interval_cases k : #(m.A none ∩ old m) <;> push_cast <;> linarith
  push_cast at up
  rw [← hN] at up
  rw [← hq] at lw hh
  have hh := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ μ)
  have e1 : t ^ 2 * N = t * (d * q) := by rw [pow_two, mul_assoc, tN]
  have c' : 3 * t * (d * q) ≤ 3 * d * q + μ * ((2 * q - 1) * (q - 1)) := by nlinarith
  have := mul_le_mul_of_nonneg_right c' n0.le
  calc _ = 3 * t * (d * q) * N := by linear_combination (-3 * ((d : ℝ) * q)) * tN
    _ ≤ _ := this
    _ = _ := by ring

/-- The cut that `H` leaves in `G`. -/
theorem sides_plus (m : Miss (plus G u w) b) (uw : u ≠ w) (h0 : ¬ m.H none)
    (hu : ¬ m.H (some u)) (hw : ¬ m.H (some w)) : ∃ H K R : Finset V, H.Nonempty ∧ R.Nonempty ∧
    #K ≤ b ∧ Disjoint H K ∧ Disjoint R K ∧ Disjoint R H ∧ #H + #K + #R = Fintype.card V ∧
    (∀ x ∈ H, G.neighborFinset x ⊆ H ∪ K) ∧ (∀ x ∈ R, G.neighborFinset x ⊆ R ∪ K) ∧
    (∀ i v, m.s i = some v → v ∈ R ∧ Disjoint (G.neighborFinset v) H) := by
  classical
  let H : Finset V := univ.filter fun v => m.H (some v)
  let K : Finset V := univ.filter fun v => v ∉ H ∧ ∃ x ∈ H, G.Adj x v
  have mH : ∀ {v}, v ∈ H ↔ m.H (some v) := by simp [H]
  have cK : #K ≤ b := by
    have : K.image some ⊆ univ.image m.a := fun x hx => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨_, hv, x, hx, e⟩ := mem_filter.1 hv
      rcases m.nbr (some x) (some v) (mH.1 hx) e with q | ⟨i, q⟩
      · exact absurd (mH.2 q) hv
      · rw [q]; exact mem_image_of_mem _ (mem_univ _)
    have := (card_le_card this).trans card_image_le
    rwa [card_image_of_injective _ (Option.some_injective _), card_univ, Fintype.card_fin] at this
  have HK : Disjoint H K := disjoint_left.2 fun x hx hx' => (mem_filter.1 hx').2.1 hx
  have HN : ∀ x ∈ H, G.neighborFinset x ⊆ H ∪ K := fun x hx z hz => by
    rw [mem_union]
    by_cases q : z ∈ H
    · exact Or.inl q
    · exact Or.inr (mem_filter.2 ⟨mem_univ _, q, x, hx, (G.mem_neighborFinset _ _).1 hz⟩)
  have sR : ∀ i v, m.s i = some v → v ∈ (H ∪ K)ᶜ ∧ Disjoint (G.neighborFinset v) H := by
    intro i v hv
    have nH : ∀ x ∈ H, ¬ G.Adj v x := fun x hx e =>
      m.sH i _ (mH.1 hx) (by rw [hv]; exact e)
    refine ⟨?_, disjoint_left.2 fun x hx hx' => nH x hx' ((G.mem_neighborFinset _ _).1 hx)⟩
    simp only [mem_compl, mem_union, not_or]
    constructor
    · intro h
      obtain ⟨t, ht, e⟩ := m.s_on i
      exact m.off _ (mH.1 h) t ht (by rw [e, hv])
    · intro h
      obtain ⟨_, _, x, hx, e⟩ := mem_filter.1 h
      exact nH x hx e.symm
  refine ⟨H, K, (H ∪ K)ᶜ, ?_, ?_, cK, HK,
    disjoint_left.2 fun x hx hx' => (mem_compl.1 hx) (mem_union_right _ hx'),
    disjoint_left.2 fun x hx hx' => (mem_compl.1 hx) (mem_union_left _ hx'), ?_, HN, ?_, sR⟩
  · have := m.hH
    rcases hh : m.h with _ | v
    · rw [hh] at this; exact absurd this h0
    · rw [hh] at this; exact ⟨v, mH.2 this⟩
  · by_contra hR
    rw [not_nonempty_iff_eq_empty] at hR
    have all : ∀ v, v ∉ H → v ∈ K := fun v hv => by
      by_contra q
      have : v ∈ (H ∪ K)ᶜ := by simp [hv, q]
      rw [hR] at this; simp at this
    have two : 2 ≤ #K := by
      rw [← card_pair uw]
      refine card_le_card fun x hx => ?_
      rcases mem_insert.1 hx with rfl | hx
      · exact all _ fun q => hu (mH.1 q)
      · rw [mem_singleton.1 hx]; exact all _ fun q => hw (mH.1 q)
    have := card_old m
    obtain ⟨i, hi⟩ : (old m).Nonempty := card_pos.1 (by omega)
    obtain ⟨v, hv⟩ := mem_old.1 hi
    have := (sR i v hv).1
    rw [hR] at this; simp at this
  · rw [← card_union_of_disjoint HK, card_add_card_compl]
  · intro y hy z hz
    rw [mem_union]
    by_cases zK : z ∈ K
    · exact Or.inr zK
    · left
      rw [mem_compl, mem_union, not_or]
      refine ⟨fun zH => ?_, zK⟩
      exact (mem_compl.1 hy) (HN z zH (by rw [mem_neighborFinset] at hz ⊢; exact hz.symm))

theorem large_plus (m : Miss (plus G u w) b) (uw : u ≠ w) (h0 : ¬ m.H none)
    (hu : ¬ m.H (some u)) (hw : ¬ m.H (some w)) (hd : ∀ x, d ≤ G.degree x)
    (hμ : ∀ x z, x ≠ z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ) (μ1 : 1 ≤ μ)
    (d1 : 1 ≤ d) (h : (2 * μ + 4) * Fintype.card V ≤ 3 * d ^ 2) :
    4 * μ + 8 ≤ 3 * d ∧ d + 1 ≤ b + μ := by
  classical
  obtain ⟨H, K, R, hH, hR, cK, dH, dR, dRH, tot, NH, NR, sR⟩ := sides_plus m uw h0 hu hw
  have near : ∀ X : Finset V, X.Nonempty → Disjoint X K → (∀ x ∈ X, G.neighborFinset x ⊆ X ∪ K) →
      d + 1 ≤ #X + #K := by
    intro X ⟨x, hx⟩ dX NX
    have := card_le_card (insert_subset (mem_union_left K hx) (NX x hx))
    rw [card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree,
      card_union_of_disjoint dX] at this
    have := hd x; omega
  have n1 := near H hH dH NH
  have n2 := near R hR dR NR
  have size : 2 * d ≤ Fintype.card V := by
    by_cases q : (old m).Nonempty
    · obtain ⟨i, hi⟩ := q
      obtain ⟨v, hv⟩ := mem_old.1 hi
      let S : Finset V := univ.filter fun x => ∃ j, m.s j = some x
      have cS : #(old m) = #S := by
        rw [← card_image_of_injective _ m.s_inj, ← card_image_of_injective S (Option.some_injective V)]
        congr 1; ext x
        simp only [mem_image, S, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩
          obtain ⟨x, hx⟩ := mem_old.1 hj
          exact ⟨x, ⟨j, hx⟩, hx.symm⟩
        · rintro ⟨x, ⟨j, hj⟩, rfl⟩
          exact ⟨j, mem_old.2 ⟨x, hj⟩, hj⟩
      have d1 : Disjoint (G.neighborFinset v) S := disjoint_left.2 fun x hx hx' => by
        obtain ⟨_, j, hj⟩ := mem_filter.1 hx'
        have := m.indep i j
        rw [hv, hj] at this
        exact this ((G.mem_neighborFinset _ _).1 hx)
      have d2 : Disjoint (G.neighborFinset v ∪ S) H := disjoint_union_left.2 ⟨(sR i v hv).2,
        disjoint_left.2 fun x hx hx' => by
          obtain ⟨_, j, hj⟩ := mem_filter.1 hx
          exact disjoint_left.1 dRH (sR j x hj).1 hx'⟩
      have := card_le_univ (G.neighborFinset v ∪ S ∪ H)
      rw [card_union_of_disjoint d2, card_union_of_disjoint d1, G.card_neighborFinset_eq_degree,
        ← cS] at this
      have := card_old m; have := hd v
      omega
    · have := card_old m
      rw [not_nonempty_iff_eq_empty.1 q] at this
      simp at this
      omega
  have big : 4 * μ + 8 ≤ 3 * d := by
    have : d * (4 * μ + 8) ≤ d * (3 * d) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this d1
  refine ⟨big, ?_⟩
  by_contra hb
  push Not at hb
  have side : ∀ X : Finset V, X.Nonempty → Disjoint X K → (∀ x ∈ X, G.neighborFinset x ⊆ X ∪ K) →
      d + 1 ≤ #X + #K → 2 * (#X + #K) ≤ Fintype.card V + #K → False := by
    intro X hX dX NX p1 le
    have sc := side_count hd hμ X (X ∪ K) hX NX
    rw [card_union_of_disjoint dX] at sc
    have w0 : (0 : ℝ) < 2 * μ + 3 := by positivity
    have hR : (2 * (μ : ℝ) + 4) * Fintype.card V ≤ 3 * d ^ 2 := by exact_mod_cast h
    have n0 : (0 : ℝ) ≤ Fintype.card V := by positivity
    have nN : (Fintype.card V : ℝ) ≤ 3 * d ^ 2 / (2 * μ + 3) := by
      rw [le_div_iff₀ w0]; nlinarith
    have bigR : (4 * (μ : ℝ) + 8) ≤ 3 * d := by exact_mod_cast big
    have μR : (1 : ℝ) ≤ μ := by exact_mod_cast μ1
    have le' : 2 * ((#X : ℝ) + #K) ≤ Fintype.card V + #K := by exact_mod_cast le
    have Ke : (#K : ℝ) ≤ d - μ := by
      have : #K + μ ≤ d := by omega
      have : (#K : ℝ) + μ ≤ d := by exact_mod_cast this
      linarith
    have szR : 2 * (d : ℝ) ≤ Fintype.card V := by exact_mod_cast size
    have p1R : (d : ℝ) + 1 ≤ #X + #K := by exact_mod_cast p1
    have := cut_arith (μ := (μ : ℝ)) (e := d - μ) (N := 3 * d ^ 2 / (2 * μ + 3)) (p := #X + #K)
      (x := #X) μR (by linarith) (by linarith) (by field_simp; ring) (by linarith) (by linarith)
      (by linarith)
    rw [show (μ : ℝ) + (d - μ) = d by ring] at this
    push_cast at sc
    linarith
  rcases Nat.le_total #H #R with q | q
  · exact side H hH dH NH n1 (by omega)
  · exact side R hR dR NR n2 (by omega)

/-- A cycle through everything, opened at the new vertex. -/
theorem open_cycle (uw : u ≠ w) {c : ℕ → Option V} {L : ℕ} (h : Long (plus G u w) c L)
    (c0 : c 0 = none) (all : ∀ x, ∃ t, c t = x) : ∃ p : G.Walk u w, p.IsHamiltonian := by
  classical
  have h3 := h.three
  obtain ⟨N, rfl⟩ : ∃ N, L = N + 1 := ⟨L - 1, by omega⟩
  have ex : ∀ i, i < N → ∃ v, c (i + 1) = some v := fun i hi => by
    rw [← Option.ne_none_iff_exists']
    intro q
    have := h.inj (i + 1) 0 (by omega) (by omega) (by rw [q, c0])
    omega
  have : Nonempty V := ⟨u⟩
  choose! g hg using ex
  let l := (List.range N).map g
  have len : l.length = N := by simp [l]
  have ne : l ≠ [] := by intro e; rw [e] at len; simp at len; omega
  have gi : ∀ i (hi : i < l.length), l[i] = g i := fun i hi => by simp [l]
  have ch : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [gi, gi]
    have := h.adj (i + 1)
    rwa [hg i (by omega), hg (i + 1) (by omega)] at this
  have nd : l.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    have hi := List.mem_range.1 hi; have hj := List.mem_range.1 hj
    have := h.inj (i + 1) (j + 1) (by omega) (by omega) (by rw [hg i hi, hg j hj, e])
    omega
  have mem : ∀ v, v ∈ l := fun v => by
    obtain ⟨t, ht⟩ := all (some v)
    rw [← h.mod t] at ht
    have lt : t % (N + 1) < N + 1 := Nat.mod_lt _ (by omega)
    rcases hq : t % (N + 1) with _ | i
    · rw [hq, c0] at ht; simp at ht
    · rw [hq] at ht lt
      refine List.mem_map.2 ⟨i, List.mem_range.2 (by omega), ?_⟩
      rw [hg i (by omega)] at ht; exact Option.some_injective _ ht
  have hd : l.head ne = g 0 := by rw [List.head_eq_getElem]; exact gi 0 _
  have lt : l.getLast ne = g (N - 1) := by rw [List.getLast_eq_getElem, gi, len]
  have e1 : g 0 = u ∨ g 0 = w := by
    have := h.adj 0
    rwa [c0, hg 0 (by omega), plus_ns] at this
  have e2 : g (N - 1) = u ∨ g (N - 1) = w := by
    have := h.adj N
    have z : c (N + 1) = none := by have := h.per 0; rwa [zero_add, c0] at this
    have y := hg (N - 1) (by omega)
    rw [show N - 1 + 1 = N by omega] at y
    rwa [z, y, plus_sn] at this
  have e3 : g 0 ≠ g (N - 1) := fun e => by
    have := h.inj (0 + 1) (N - 1 + 1) (by omega) (by omega)
      (by rw [hg 0 (by omega), hg (N - 1) (by omega), e])
    omega
  have key : ∀ a b, l.head ne = a → l.getLast ne = b → ∃ p : G.Walk a b, p.IsHamiltonian := by
    rintro _ _ rfl rfl
    refine ⟨Walk.ofSupport l ne ch, fun v => ?_⟩
    rw [Walk.support_ofSupport]
    exact List.count_eq_one_of_mem nd (mem v)
  rcases e1 with e1 | e1
  · have : g (N - 1) = w := e2.resolve_left fun q => e3 (e1.trans q.symm)
    exact key u w (hd.trans e1) (lt.trans this)
  · have : g (N - 1) = u := e2.resolve_right fun q => e3 (e1.trans q.symm)
    obtain ⟨p, hp⟩ := key w u (hd.trans e1) (lt.trans this)
    refine ⟨p.reverse, fun v => ?_⟩
    rw [Walk.support_reverse, List.count_reverse]; exact hp v

/-- **Few common neighbours give a Hamilton path between any two vertices.** -/
theorem exists_hamiltonian_path (hv : 3 ≤ Fintype.card V) (hd : ∀ x, d ≤ G.degree x)
    (hμ : ∀ x z, x ≠ z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ)
    (h : (2 * μ + 4) * Fintype.card V ≤ 3 * d ^ 2) (uw : u ≠ w) :
    ∃ p : G.Walk u w, p.IsHamiltonian := by
  classical
  have d2 : 2 ≤ d := by
    by_contra q
    have : d ^ 2 ≤ 1 := by have : d ≤ 1 := by omega
                           nlinarith
    have : 4 * 3 ≤ (2 * μ + 4) * Fintype.card V := Nat.mul_le_mul (by omega) hv
    omega
  have μ1 : 1 ≤ μ := by
    obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.1 (by
      rw [G.card_neighborFinset_eq_degree]; exact d2.trans (hd u) : 1 < #(G.neighborFinset u))
    rw [mem_neighborFinset] at hp hq
    exact (card_pos.2 ⟨u, by simp [hp.symm, hq.symm]⟩ : 0 < #(_ ∩ _)).trans_le (hμ p q pq)
  -- a cycle through the new vertex
  have con : G.Connected := (isHamiltonian_of_common_le hv hd hμ
    ((Nat.mul_le_mul (by omega) (Nat.sub_le _ _)).trans h)).connected
  obtain ⟨p, hp⟩ := con.exists_isPath u w
  obtain ⟨c, L, hc, t0, ht0⟩ := exists_long_through (G := plus G u w) none
    (l := none :: p.support.map some) (a := none) (b := some w) (by simp)
    (List.nodup_cons.2 ⟨by simp, hp.support_nodup.map (Option.some_injective _)⟩)
    (by
      have : p.length ≠ 0 := fun q => uw (Walk.eq_of_length_eq_zero q)
      simp; omega)
    ⟨by
      obtain ⟨r, hr⟩ : ∃ r, p.support = u :: r := ⟨_, p.cons_tail_support.symm⟩
      have c := p.isChain_adj_support
      rw [hr] at c ⊢
      rw [List.map_cons, List.isChain_cons_cons]
      refine ⟨by simp, ?_⟩
      rw [← List.map_cons, List.isChain_map]; exact c,
     by simp, by
      rw [List.getLast?_cons, List.getLast?_map, List.getLast?_eq_some_getLast p.support_ne_nil]
      simp⟩ (by simp)
  have hc := hc.shift t0
  have c0 : (fun t => c (t + t0)) 0 = none := by simpa using ht0
  generalize (fun t => c (t + t0)) = c at hc c0
  refine open_cycle uw hc c0 fun x => ?_
  by_contra hx
  push Not at hx
  obtain ⟨b, m, mL, my⟩ := hc.exists_miss' hx
  have h3 := hc.three
  have on : ∀ t, ¬ m.H (c t) := fun t q => m.off _ q (t % L) (by rw [mL]; exact Nat.mod_lt _ (by omega))
    (by rw [my]; exact hc.mod t)
  have h0 : ¬ m.H none := by rw [← c0]; exact on 0
  -- the two ends are next to the new vertex
  have a1 := hc.adj 0
  have a2 := (hc.adj (L - 1)).symm
  rw [show L - 1 + 1 = 0 + L by omega, hc.per, c0] at a2
  rw [c0] at a1
  have nn : c (0 + 1) ≠ c (L - 1) := fun q => by
    have := hc.inj _ _ (by omega) (by omega) q; omega
  have ends : ¬ m.H (some u) ∧ ¬ m.H (some w) := by
    have o1 := on (0 + 1); have o2 := on (L - 1)
    rcases q1 : c (0 + 1) with _ | x <;> rcases q2 : c (L - 1) with _ | y <;>
      rw [q1] at a1 o1 nn <;> rw [q2] at a2 o2 nn <;> simp only [plus_nn, plus_ns] at a1 a2
    rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl
    · exact absurd rfl nn
    · exact ⟨o1, o2⟩
    · exact ⟨o2, o1⟩
    · exact absurd rfl nn
  obtain ⟨big, hb⟩ := large_plus m uw h0 ends.1 ends.2 hd hμ μ1 (by omega) h
  have few := few_plus m hd hμ (by omega)
  have cb := card_old m
  have n0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hR : (2 * (μ : ℝ) + 4) * Fintype.card V ≤ 3 * d ^ 2 := by exact_mod_cast h
  have bR : (d : ℝ) ≤ #(old m) + μ := by exact_mod_cast (by omega : d ≤ #(old m) + μ)
  have bigR : 4 * (μ : ℝ) + 8 ≤ 3 * d := by exact_mod_cast big
  have μ0 : (1 : ℝ) ≤ μ := by exact_mod_cast μ1
  set q : ℝ := (#(old m) : ℝ) with hq
  have h1 := mul_le_mul_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ q ^ 2)
  have h2 : (Fintype.card V : ℝ) * ((2 * μ + 4) * q ^ 2) ≤
      (Fintype.card V : ℝ) * (3 * d * q + μ * ((2 * q - 1) * (q - 1))) := by linarith
  have h3 := le_of_mul_le_mul_left h2 n0
  have q0 : (μ : ℝ) + 8 ≤ 3 * q := by linarith
  have h4 := mul_nonneg (by linarith : (0 : ℝ) ≤ q) (by linarith : (0 : ℝ) ≤ q + μ - d)
  nlinarith

end ext

end HamSRG

#print axioms HamSRG.exists_hamiltonian_path
