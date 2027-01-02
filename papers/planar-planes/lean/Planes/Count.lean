import Mathlib

/-!
# Counting patterns in a projective plane

A pattern is a list of pairs `(i, j)`, read as "point `i` lies on line `j`", with at most 16 points and 16 lines.
`count E P L` is the number of ways to choose 16 points and 16 lines of the plane that satisfy `E`. Points and
lines that do not occur in `E` are free, and only contribute a factor that depends on the order.
-/

open Configuration Function
open scoped Classical

namespace Planes
universe u

abbrev Pattern := List (ℕ × ℕ)

section
variable (P L : Type u)

/-- A choice of 16 points and 16 lines. -/
abbrev Asg := (Fin 16 → P) × (Fin 16 → L)

variable {P L} [Membership P L]

/-- The choice satisfies the pattern. -/
def Sat (E : Pattern) (s : Asg P L) : Prop := ∀ i j : Fin 16, ((i : ℕ), (j : ℕ)) ∈ E → s.1 i ∈ s.2 j

variable (P L) [Fintype P] [Fintype L]

/-- The number of choices with a property. -/
noncomputable def cnt (Q : Asg P L → Prop) : ℤ := ∑ s, if Q s then 1 else 0

/-- The number of choices that satisfy the pattern. -/
noncomputable def count (E : Pattern) : ℤ := cnt P L (Sat E)
end

/-- Summing over one coordinate twice. -/
theorem sum_update {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] (y : ι) (f : (ι → A) → ℤ) :
    ∑ s, ∑ q, f (update s y q) = Fintype.card A * ∑ s, f s := by
  rw [← (Equiv.funSplitAt y A).symm.sum_comp, ← (Equiv.funSplitAt y A).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have h : ∀ (a q : A) (r : {j // j ≠ y} → A),
      update ((Equiv.funSplitAt y A).symm (a, r)) y q = (Equiv.funSplitAt y A).symm (q, r) := by
    intro a q r
    ext j
    by_cases hj : j = y
    · subst hj; simp
    · simp [hj]
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm]

section
variable {P L : Type u} [Membership P L] [Fintype P] [Fintype L]

def mergeP (x y : ℕ) (E : Pattern) : Pattern := E.map fun e => (if e.1 = y then x else e.1, e.2)
def mergeL (x y : ℕ) (E : Pattern) : Pattern := E.map fun e => (e.1, if e.2 = y then x else e.2)
def delL (v : ℕ) (E : Pattern) : Pattern := E.filter fun e => e.2 ≠ v

omit [Fintype P] [Fintype L] in
theorem sat_mergeP {x y : Fin 16} {E : Pattern} {s : Asg P L} :
    Sat (mergeP x y E) s ↔ Sat E (update s.1 y (s.1 x), s.2) := by
  constructor
  · intro h i j hij
    have := List.mem_map_of_mem (f := fun e : ℕ × ℕ => (if e.1 = y then (x : ℕ) else e.1, e.2)) hij
    by_cases hi : i = y
    · subst hi; simp only [ite_true] at this; simpa using h x j this
    · have hi' : (i : ℕ) ≠ y := fun h => hi (Fin.ext h)
      simp only [hi', ite_false] at this
      simpa [hi] using h i j this
  · intro h i j hij
    obtain ⟨⟨a, b⟩, he, h'⟩ := List.mem_map.1 hij
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, rfl⟩ := h'
    by_cases ha : a = y
    · subst ha; rw [ite_eq_left rfl] at h1
      have := h y j he
      simpa [Fin.ext h1] using this
    · rw [ite_eq_right ha] at h1; subst h1
      have : update s.1 y (s.1 x) i ∈ s.2 j := h i j he
      rwa [update_of_ne (fun h => ha (congrArg Fin.val h))] at this

omit [Fintype P] [Fintype L] in
theorem sat_mergeL {x y : Fin 16} {E : Pattern} {s : Asg P L} :
    Sat (mergeL x y E) s ↔ Sat E (s.1, update s.2 y (s.2 x)) := by
  constructor
  · intro h i j hij
    have := List.mem_map_of_mem (f := fun e : ℕ × ℕ => (e.1, if e.2 = y then (x : ℕ) else e.2)) hij
    by_cases hi : j = y
    · subst hi; simp only [ite_true] at this; simpa using h i x this
    · have hi' : (j : ℕ) ≠ y := fun h => hi (Fin.ext h)
      simp only [hi', ite_false] at this
      simpa [hi] using h i j this
  · intro h i j hij
    obtain ⟨⟨a, b⟩, he, h'⟩ := List.mem_map.1 hij
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, h1⟩ := h'
    by_cases ha : b = y
    · subst ha; rw [ite_eq_left rfl] at h1
      have := h i y he
      simpa [Fin.ext h1] using this
    · rw [ite_eq_right ha] at h1; subst h1
      have : s.1 i ∈ update s.2 y (s.2 x) j := h i j he
      rwa [update_of_ne (fun h => ha (congrArg Fin.val h))] at this

/-- Identifying two points. `R` is a further property that may be given. -/
theorem cnt_mergeP {x y : Fin 16} (hxy : x ≠ y) (Q : Asg P L → Prop) :
    (Fintype.card P : ℤ) * cnt P L (fun s => Q s ∧ s.1 x = s.1 y) =
      cnt P L fun s => Q (update s.1 y (s.1 x), s.2) := by
  unfold cnt
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_update y]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (s x)]
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp [hxy]
  · intro q _ hq
    refine Finset.sum_eq_zero fun t _ => ?_
    simp [hxy, hq.symm]
  · simp

theorem cnt_mergeL {x y : Fin 16} (hxy : x ≠ y) (Q : Asg P L → Prop) :
    (Fintype.card L : ℤ) * cnt P L (fun s => Q s ∧ s.2 x = s.2 y) =
      cnt P L fun s => Q (s.1, update s.2 y (s.2 x)) := by
  unfold cnt
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← sum_update y]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (s x)]
  · simp [hxy]
  · intro q _ hq
    simp [hxy, hq.symm]
  · simp

omit [Membership P L] in
theorem cnt_add_cnt_not (Q R : Asg P L → Prop) :
    cnt P L Q = cnt P L (fun s => Q s ∧ R s) + cnt P L (fun s => Q s ∧ ¬ R s) := by
  unfold cnt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : Q s <;> by_cases h' : R s <;> simp [h, h']

theorem cnt_congr {Q R : Asg P L → Prop} (h : ∀ s, Q s ↔ R s) : cnt P L Q = cnt P L R := by
  rw [show Q = R from funext fun s => propext (h s)]
end

section
variable {P L : Type u} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

theorem card_P : (Fintype.card P : ℤ) = ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1 := by
  have := ProjectivePlane.card_points P L
  rw [this]; push_cast; rfl

theorem card_L : (Fintype.card L : ℤ) = ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1 := by
  have := ProjectivePlane.card_lines P L
  rw [this]; push_cast; rfl

/-- The number of lines through one point. -/
theorem lines_one (a : P) : (∑ l : L, if a ∈ l then (1 : ℤ) else 0) = ProjectivePlane.order P L + 1 := by
  have h := ProjectivePlane.lineCount_eq (L := L) a
  rw [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [Finset.sum_boole, h]; push_cast; rfl

/-- The number of lines through two points. -/
theorem lines_two (a b : P) : (∑ l : L, if a ∈ l ∧ b ∈ l then (1 : ℤ) else 0) =
    1 + ProjectivePlane.order P L * if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h; simp only [and_self, lines_one, ite_true]; ring
  · rw [Finset.sum_eq_single (HasLines.mkLine h)]
    · rw [ite_eq_left (HasLines.mkLine_ax h), ite_eq_right h]; ring
    · intro l _ hl
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      rcases Nondegenerate.eq_or_eq h1 h2 (HasLines.mkLine_ax h).1 (HasLines.mkLine_ax h).2 with h' | h'
      · exact h h'
      · exact hl h'
    · simp

omit [ProjectivePlane P L] [Fintype P] [Fintype L] in
theorem sat_split {E : Pattern} {v : Fin 16} {s : Asg P L} {l : L} :
    Sat E (s.1, update s.2 v l) ↔ Sat (delL v E) s ∧ ∀ i : Fin 16, ((i : ℕ), (v : ℕ)) ∈ E → s.1 i ∈ l := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun i hi => by simpa using h i v hi⟩
    rw [delL, List.mem_filter] at hij
    have hj : j ≠ v := fun hj => by simp [hj] at hij
    simpa [hj] using h i j hij.1
  · rintro ⟨h1, h2⟩ i j hij
    by_cases hj : j = v
    · subst hj; simpa using h2 i hij
    · have : ((i : ℕ), (j : ℕ)) ∈ delL v E := by
        rw [delL, List.mem_filter]; exact ⟨hij, by simpa using fun h => hj (Fin.ext h)⟩
      simpa [hj] using h1 i j this

/-- A line with one point. -/
theorem count_l1 {E : Pattern} {v a : Fin 16} (h1 : ((a : ℕ), (v : ℕ)) ∈ E)
    (h2 : ∀ i : Fin 16, ((i : ℕ), (v : ℕ)) ∈ E → i = a) :
    (Fintype.card L : ℤ) * count P L E = (ProjectivePlane.order P L + 1) * count P L (delL v E) := by
  unfold count cnt
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← sum_update v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ∀ l : L, Sat E ((t, update s v l) : Asg P L) ↔ Sat (delL v E) ((t, s) : Asg P L) ∧ t a ∈ l := fun l => by
    rw [show ((t, update s v l) : Asg P L) = (((t, s) : Asg P L).1, update ((t, s) : Asg P L).2 v l) from rfl, sat_split]
    exact and_congr Iff.rfl ⟨fun h => h a h1, fun h i hi => h2 i hi ▸ h⟩
  simp only [h]
  by_cases hs : Sat (delL v E) ((t, s) : Asg P L)
  · simp only [hs, true_and, ite_true, mul_one]; exact lines_one _
  · simp [hs]

/-- A line with two points. -/
theorem count_l2 {E : Pattern} {v a b : Fin 16} (hab : a ≠ b) (h1 : ((a : ℕ), (v : ℕ)) ∈ E)
    (h1' : ((b : ℕ), (v : ℕ)) ∈ E) (h2 : ∀ i : Fin 16, ((i : ℕ), (v : ℕ)) ∈ E → i = a ∨ i = b) :
    (Fintype.card P : ℤ) * (Fintype.card L * count P L E) = Fintype.card P * count P L (delL v E) +
      ProjectivePlane.order P L * count P L (mergeP a b (delL v E)) := by
  have key : (Fintype.card L : ℤ) * count P L E = count P L (delL v E) +
      ProjectivePlane.order P L * cnt P L (fun s => Sat (delL v E) s ∧ s.1 a = s.1 b) := by
    unfold count cnt
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← sum_update v, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h : ∀ l : L, Sat E ((t, update s v l) : Asg P L) ↔
        Sat (delL v E) ((t, s) : Asg P L) ∧ (t a ∈ l ∧ t b ∈ l) := fun l => by
      rw [show ((t, update s v l) : Asg P L) = (((t, s) : Asg P L).1, update ((t, s) : Asg P L).2 v l) from rfl,
        sat_split]
      refine and_congr Iff.rfl ⟨fun h => ⟨h a h1, h b h1'⟩, fun h i hi => ?_⟩
      rcases h2 i hi with rfl | rfl
      exacts [h.1, h.2]
    simp only [h]
    by_cases hs : Sat (delL v E) ((t, s) : Asg P L)
    · simp only [hs, true_and, ite_true]; exact lines_two _ _
    · simp [hs]
  rw [key, mul_add, mul_left_comm, cnt_mergeP hab]
  unfold count
  rw [cnt_congr fun s => (sat_mergeP (E := delL v E) (x := a) (y := b) (s := s))]

/-- Two points on two lines: one of the pairs is equal. `Q` is any property that forces this. -/
theorem cnt_c4 {x y l m : Fin 16} (hxy : x ≠ y) (hlm : l ≠ m) (Q : Asg P L → Prop)
    (h : ∀ s, Q s → s.1 x ∈ s.2 l ∧ s.1 x ∈ s.2 m ∧ s.1 y ∈ s.2 l ∧ s.1 y ∈ s.2 m) :
    (Fintype.card P : ℤ) * (Fintype.card L * cnt P L Q) =
      Fintype.card L * cnt P L (fun s => Q (update s.1 y (s.1 x), s.2)) +
      Fintype.card P * cnt P L (fun s => Q (s.1, update s.2 m (s.2 l))) -
      cnt P L (fun s => Q (update s.1 y (s.1 x), update s.2 m (s.2 l))) := by
  have e1 := cnt_mergeP hxy Q
  have e2 := cnt_mergeL hlm Q
  have e3 := cnt_mergeL hlm (fun s => Q (update s.1 y (s.1 x), s.2))
  have e4 := cnt_mergeP hxy (fun s => Q s ∧ s.2 l = s.2 m)
  have e5 : cnt P L Q = cnt P L (fun s => Q s ∧ s.1 x = s.1 y) + cnt P L (fun s => Q s ∧ s.2 l = s.2 m) -
      cnt P L (fun s => (Q s ∧ s.2 l = s.2 m) ∧ s.1 x = s.1 y) := by
    unfold cnt
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hQ : Q s
    · obtain ⟨a, b, c, d⟩ := h s hQ
      rcases Nondegenerate.eq_or_eq a c b d with h' | h' <;>
        by_cases h1 : s.1 x = s.1 y <;> by_cases h2 : s.2 l = s.2 m <;> simp_all
    · simp [hQ]
  simp only at e3 e4
  linear_combination (Fintype.card P * Fintype.card L : ℤ) * e5 + (Fintype.card L : ℤ) * e1 +
    (Fintype.card P : ℤ) * e2 - (Fintype.card L : ℤ) * e4 - e3

theorem count_c4 {E : Pattern} {x y l m : Fin 16} (hxy : x ≠ y) (hlm : l ≠ m)
    (h1 : ((x : ℕ), (l : ℕ)) ∈ E) (h2 : ((x : ℕ), (m : ℕ)) ∈ E) (h3 : ((y : ℕ), (l : ℕ)) ∈ E)
    (h4 : ((y : ℕ), (m : ℕ)) ∈ E) :
    (Fintype.card P : ℤ) * (Fintype.card L * count P L E) = Fintype.card L * count P L (mergeP x y E) +
      Fintype.card P * count P L (mergeL l m E) - count P L (mergeL l m (mergeP x y E)) := by
  unfold count
  rw [cnt_c4 hxy hlm (Sat E) fun s h => ⟨h x l h1, h x m h2, h y l h3, h y m h4⟩]
  rw [cnt_congr fun s => (sat_mergeP (E := E) (x := x) (y := y) (s := s)),
    cnt_congr fun s => (sat_mergeL (E := E) (x := l) (y := m) (s := s)),
    cnt_congr fun s => (sat_mergeL (E := mergeP x y E) (x := l) (y := m) (s := s)).trans sat_mergeP]
end

end Planes
