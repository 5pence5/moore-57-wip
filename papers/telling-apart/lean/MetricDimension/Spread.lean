import MetricDimension.Coins
import MetricDimension.Cover
import MetricDimension.Rounds

/-! **Random colours of the lines of a Latin square.** If the colour of each line depends on few coins and each coin
is used by few lines, then on most lines each pair of colours of the other two lines occurs about as often as expected. -/

open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace MetricDimension

variable {I V Ω C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype Ω] [Fintype C] [DecidableEq C]
variable {L : I → I → I}

/-- Each line uses at most `b` coins and each coin is used by at most `b` lines. -/
structure Loc (X : (V → Ω) → Fin 3 → I → C) (S : Fin 3 → I → Finset V) (b : ℕ) : Prop where
  dep : ∀ d i, Dep (fun ω => X ω d i) (S d i)
  small : ∀ d i, (S d i).card ≤ b
  few : ∀ d v, (univ.filter fun i => v ∈ S d i).card ≤ b

/-- The probability of a colour. -/
noncomputable def mu (p : Ω → ℝ) (X : (V → Ω) → Fin 3 → I → C) (d : Fin 3) (i : I) (c : C) : ℝ :=
  Ex p fun ω => if X ω d i = c then 1 else 0

/-- The number of cells of a line for which the other two lines have given colours. -/
def occ (L : I → I → I) (F : Fin 3 → I → C) (d : Fin 3) (i : I) (c c' : C) : ℕ :=
  (univ.filter fun x => lab L d x = i ∧ F (d + 1) (lab L (d + 1) x) = c ∧ F (d + 2) (lab L (d + 2) x) = c').card

/-- The expected number. -/
noncomputable def eocc (L : I → I → I) (p : Ω → ℝ) (X : (V → Ω) → Fin 3 → I → C) (d : Fin 3) (i : I) (c c' : C) : ℝ :=
  ∑ x with lab L d x = i, mu p X (d + 1) (lab L (d + 1) x) c * mu p X (d + 2) (lab L (d + 2) x) c'

variable {p : Ω → ℝ} {X : (V → Ω) → Fin 3 → I → C} {S : Fin 3 → I → Finset V} {b : ℕ}

lemma mu_nonneg (p0 : ∀ a, 0 ≤ p a) (d : Fin 3) (i : I) (c : C) : 0 ≤ mu p X d i c :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => p0 _) (by dsimp only; split_ifs <;> norm_num)

lemma mu_le_one (p0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1) (d : Fin 3) (i : I) (c : C) : mu p X d i c ≤ 1 := by
  have := Ex_mono (V := V) p0 (f := fun ω => if X ω d i = c then 1 else 0) (g := fun _ => 1) fun ω => by split_ifs <;> norm_num
  rwa [Ex_const hp] at this

lemma line_full (h : IsLatin L) (d : Fin 3) (i : I) : (univ.filter fun x => lab L d x = i).card = Fintype.card I := by
  refine card_bij (fun x _ => lab L (d + 1) x) (fun _ _ => mem_univ _) (fun x hx y hy e =>
    h.lab_inj (three_one d).symm ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) e) fun j _ => ?_
  obtain ⟨x, x1, x2⟩ := h.meet (three_one d).symm i j
  exact ⟨x, mem_filter.mpr ⟨mem_univ _, x1⟩, x2⟩

/-- On a line, the cells whose line in another direction uses a given coin. -/
lemma line_few (h : IsLatin L) (hL : Loc X S b) {d e : Fin 3} (ed : e ≠ d) (i : I) (v : V) :
    (univ.filter fun x => lab L d x = i ∧ v ∈ S e (lab L e x)).card ≤ b :=
  (card_le_card_of_injOn (lab L e) (fun x hx => by
    have := (mem_filter.mp (mem_coe.mp hx)).2.2
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, this⟩)) fun x hx y hy q =>
    h.lab_inj ed q ((mem_filter.mp (mem_coe.mp hx)).2.1.trans (mem_filter.mp (mem_coe.mp hy)).2.1.symm)).trans (hL.few e v)

/-- The deviation at one cell. -/
noncomputable def dev (L : I → I → I) (p : Ω → ℝ) (X : (V → Ω) → Fin 3 → I → C) (d : Fin 3) (c c' : C) (x : I × I) (ω : V → Ω) : ℝ :=
  (if X ω (d + 1) (lab L (d + 1) x) = c then 1 else 0) * (if X ω (d + 2) (lab L (d + 2) x) = c' then 1 else 0) -
    mu p X (d + 1) (lab L (d + 1) x) c * mu p X (d + 2) (lab L (d + 2) x) c'

lemma one_line (h : IsLatin L) (p0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1) (hL : Loc X S b) (d : Fin 3) (c c' : C) :
    Ex p (fun ω => ∑ i, ((occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c') ^ 2) ≤ 5 * b ^ 2 * (Fintype.card I : ℝ) ^ 2 := by
  classical
  set n := Fintype.card I with hn
  let D := dev L p X d c c'
  let R : I × I → Finset V := fun x => S (d + 1) (lab L (d + 1) x) ∪ S (d + 2) (lab L (d + 2) x)
  have D1 : ∀ x ω, |D x ω| ≤ 1 := fun x ω => by
    have a := mu_nonneg (X := X) p0 (d + 1) (lab L (d + 1) x) c
    have a' := mu_nonneg (X := X) p0 (d + 2) (lab L (d + 2) x) c'
    have e := mu_le_one (X := X) p0 hp (d + 1) (lab L (d + 1) x) c
    have e' := mu_le_one (X := X) p0 hp (d + 2) (lab L (d + 2) x) c'
    have f := mul_nonneg a a'
    have g := mul_le_one₀ e a' e'
    simp only [D, dev]; rw [abs_le]
    split_ifs <;> constructor <;> norm_num <;> linarith
  have dD : ∀ x, Dep (D x) (R x) := fun x ω ω' e => by
    have a := hL.dep (d + 1) (lab L (d + 1) x) ω ω' fun v hv => e v (mem_union_left _ hv)
    have a' := hL.dep (d + 2) (lab L (d + 2) x) ω ω' fun v hv => e v (mem_union_right _ hv)
    simp only at a a'
    simp only [D, dev, a, a']
  let bad1 : I × I → Prop := fun x => ¬ Disjoint (S (d + 1) (lab L (d + 1) x)) (S (d + 2) (lab L (d + 2) x))
  have z1 : ∀ x, ¬ bad1 x → Ex p (D x) = 0 := fun x hx => by
    have hx := not_not.mp hx
    have := Ex_mul hp (f := fun ω => if X ω (d + 1) (lab L (d + 1) x) = c then 1 else 0)
      (g := fun ω => if X ω (d + 2) (lab L (d + 2) x) = c' then 1 else 0)
      (fun ω ω' e => by have := hL.dep _ _ ω ω' e; simp only at this ⊢; rw [this])
      (fun ω ω' e => by have := hL.dep _ _ ω ω' e; simp only at this ⊢; rw [this]) hx
    show Ex p (fun ω => _ - _) = 0
    rw [Ex_sub, Ex_const hp, this]; exact sub_self _
  have le : ∀ x y, Ex p (fun ω => D x ω * D y ω) ≤ (if bad1 x then 1 else 0) + if Disjoint (R x) (R y) then 0 else 1 := fun x y => by
    by_cases q : Disjoint (R x) (R y)
    · by_cases r : bad1 x
      · rw [if_pos r, if_pos q]
        refine (Ex_mono p0 (g := fun _ => 1) fun ω => ?_).trans (by rw [Ex_const hp]; norm_num)
        exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_one₀ (D1 _ _) (abs_nonneg _) (D1 _ _))
      · rw [if_neg r, if_pos q, Ex_mul hp (dD x) (dD y) q, z1 x r]; norm_num
    · rw [if_neg q]
      refine (Ex_mono p0 (g := fun _ => 1) fun ω => ?_).trans (by rw [Ex_const hp]; split_ifs <;> norm_num)
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_one₀ (D1 _ _) (abs_nonneg _) (D1 _ _))
  have sq : ∀ ω i, ((occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c') ^ 2 =
      ∑ x with lab L d x = i, ∑ y with lab L d y = i, D x ω * D y ω := fun ω i => by
    rw [← sum_mul_sum, ← pow_two]; congr 1
    simp only [D, dev, sum_sub_distrib]
    unfold eocc; congr 1
    unfold occ
    rw [← filter_filter, card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases q : X ω (d + 1) (lab L (d + 1) x) = c <;> by_cases r : X ω (d + 2) (lab L (d + 2) x) = c' <;> simp [q, r]
  have b1 : ((univ.filter bad1).card : ℝ) ≤ n * b ^ 2 := by
    have : univ.filter bad1 ⊆ univ.biUnion fun i : I => (S (d + 1) i).biUnion fun v =>
        univ.filter fun x => lab L (d + 1) x = i ∧ v ∈ S (d + 2) (lab L (d + 2) x) := fun x hx => by
      obtain ⟨v, v1, v2⟩ := not_disjoint_iff.mp (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨_, mem_univ _, mem_biUnion.mpr ⟨v, v1, mem_filter.mpr ⟨mem_univ _, rfl, v2⟩⟩⟩
    have q := (card_le_card this).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ (b * b) fun i _ =>
      (card_biUnion_le.trans (sum_le_card_nsmul _ _ b fun v _ => line_few h hL (by clear * -; revert d; decide) i v)).trans
        (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (hL.small _ _))))
    rw [card_univ, smul_eq_mul, ← hn] at q
    rw [pow_two]; exact_mod_cast q
  have b2 : ∀ x, ((univ.filter fun y => lab L d y = lab L d x ∧ ¬ Disjoint (R x) (R y)).card : ℝ) ≤ 4 * b ^ 2 := fun x => by
    have : (univ.filter fun y => lab L d y = lab L d x ∧ ¬ Disjoint (R x) (R y)) ⊆ (R x).biUnion fun v =>
        (univ.filter fun y => lab L d y = lab L d x ∧ v ∈ S (d + 1) (lab L (d + 1) y)) ∪
        univ.filter fun y => lab L d y = lab L d x ∧ v ∈ S (d + 2) (lab L (d + 2) y) := fun y hy => by
      obtain ⟨-, y1, y2⟩ := mem_filter.mp hy
      obtain ⟨v, v1, v2⟩ := not_disjoint_iff.mp y2
      refine mem_biUnion.mpr ⟨v, v1, ?_⟩
      rcases mem_union.mp v2 with v2 | v2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, y1, v2⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, y1, v2⟩)
    have q := (card_le_card this).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ (b + b) fun v _ =>
      (card_union_le _ _).trans (add_le_add (line_few h hL (three_one d) _ v) (line_few h hL (three_two d) _ v))))
    have r : (R x).card ≤ b + b := (card_union_le _ _).trans (add_le_add (hL.small _ _) (hL.small _ _))
    rw [smul_eq_mul] at q
    have := q.trans (Nat.mul_le_mul_right _ r)
    have e : (((b + b) * (b + b) : ℕ) : ℝ) = 4 * b ^ 2 := by push_cast; ring
    rw [← e]; exact_mod_cast this
  have cells : ∀ f : I × I → ℝ, ∑ i, ∑ x with lab L d x = i, f x = ∑ x, f x := fun f => sum_fiberwise _ _ _
  calc Ex p (fun ω => ∑ i, ((occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c') ^ 2)
      = ∑ i, ∑ x with lab L d x = i, ∑ y with lab L d y = i, Ex p (fun ω => D x ω * D y ω) := by
        simp only [sq]
        rw [Ex_sum]; refine sum_congr rfl fun i _ => ?_
        rw [Ex_sum]; refine sum_congr rfl fun x _ => ?_
        rw [Ex_sum]
    _ ≤ ∑ i, ∑ x with lab L d x = i, (n * ((if bad1 x then 1 else 0 : ℝ)) + 4 * (b : ℝ) ^ 2) := by
        refine sum_le_sum fun i _ => sum_le_sum fun x hx => ?_
        have xi := (mem_filter.mp hx).2
        refine (sum_le_sum fun y _ => le x y).trans ?_
        rw [sum_add_distrib, sum_const, line_full h, nsmul_eq_mul]
        refine add_le_add_right ?_ _
        refine le_trans (le_of_eq ?_) (b2 x)
        rw [← filter_filter, xi, card_eq_sum_ones, Nat.cast_sum, sum_filter (fun y => ¬ Disjoint (R x) (R y))]
        refine sum_congr rfl fun y _ => ?_
        by_cases q : Disjoint (R x) (R y) <;> simp [q]
    _ = n * (univ.filter bad1).card + n ^ 2 * (4 * b ^ 2) := by
        rw [cells, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, sum_boole, ← hn]
        push_cast; ring
    _ ≤ n * (n * b ^ 2) + n ^ 2 * (4 * b ^ 2) := by gcongr
    _ = _ := by ring

/-- There is an outcome for which all counts are good on all but a bounded number of lines. -/
theorem spread_out (h : IsLatin L) (p0 : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1) (hL : Loc X S b) {τ : ℝ} (hτ : 0 < τ)
    (hn : 0 < Fintype.card I) : ∃ ω, ∃ B : Fin 3 → Finset I,
      (∀ d, ((B d).card : ℝ) ≤ 15 * (Fintype.card C) ^ 2 * b ^ 2 / τ ^ 2) ∧
      ∀ d, ∀ i ∉ B d, ∀ c c', |(occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c'| ≤ τ * Fintype.card I := by
  classical
  set n := Fintype.card I with hnd
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have tot : Ex p (fun ω => ∑ d : Fin 3, ∑ i, ∑ c, ∑ c', ((occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c') ^ 2) ≤
      15 * (Fintype.card C) ^ 2 * b ^ 2 * n ^ 2 := by
    have e : ∀ ω d, ∑ i, ∑ c, ∑ c', ((occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c') ^ 2 =
        ∑ c, ∑ c', ∑ i, ((occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c') ^ 2 := fun ω d => by
      rw [sum_comm]; exact sum_congr rfl fun c _ => sum_comm
    simp only [e]
    rw [Ex_sum]
    have : ∀ d : Fin 3, Ex p (fun ω => ∑ c, ∑ c', ∑ i, ((occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c') ^ 2) ≤
        (Fintype.card C) ^ 2 * (5 * b ^ 2 * (n : ℝ) ^ 2) := fun d => by
      rw [Ex_sum]
      have : ∀ c : C, Ex p (fun ω => ∑ c', ∑ i, ((occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c') ^ 2) ≤
          Fintype.card C * (5 * b ^ 2 * (n : ℝ) ^ 2) := fun c => by
        rw [Ex_sum]
        refine (sum_le_sum fun c' _ => one_line h p0 hp hL d c c').trans (le_of_eq ?_)
        rw [sum_const, card_univ, nsmul_eq_mul]
      refine (sum_le_sum fun c _ => this c).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]; ring
    refine (sum_le_sum fun d _ => this d).trans (le_of_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]; simp; ring
  obtain ⟨ω, hω⟩ := exists_Ex p0 hp tot
  let T : Fin 3 → I → ℝ := fun d i => ∑ c, ∑ c', ((occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c') ^ 2
  have T0 : ∀ d i, 0 ≤ T d i := fun d i => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨ω, fun d => univ.filter fun i => (τ * n) ^ 2 < T d i, fun d => ?_, fun d i hi c c' => ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have a : ((univ.filter fun i => (τ * n) ^ 2 < T d i).card : ℝ) * (τ * n) ^ 2 ≤ ∑ i, T d i := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum fun i hi => (mem_filter.mp hi).2.le).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => T0 d i)
    have a' : ∑ i, T d i ≤ ∑ d, ∑ i, T d i := single_le_sum (f := fun d => ∑ i, T d i) (fun d _ => sum_nonneg fun i _ => T0 d i) (mem_univ d)
    have a'' := a.trans (a'.trans hω)
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < n ^ 2 by positivity)
    calc _ = _ := by ring
      _ ≤ _ := a''
  · have hi : T d i ≤ (τ * n) ^ 2 := by simpa using hi
    have a : ((occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c') ^ 2 ≤ T d i :=
      (single_le_sum (f := fun c' => ((occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c') ^ 2) (fun _ _ => sq_nonneg _) (mem_univ c')).trans
        (single_le_sum (f := fun c => ∑ c', ((occ L (X ω) d i c c' : ℝ) - eocc L p X d i c c') ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ c))
    exact abs_le_of_sq_le_sq (a.trans hi) (by positivity)

end MetricDimension
