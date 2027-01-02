import Mathlib

/-!
# Strongly regular parameters: no wrong vertex, or many

`G` is `k`-regular on `n` vertices with `k (k - l - 1) = (n - k - 1) m`. A vertex is wrong if for
some other vertex the number of common neighbours is not `l` (joined) or `m` (not joined).
-/

namespace General
open Finset Classical
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] (G : SimpleGraph V) {k l m : ℕ}

/-- adjacency as a number -/
noncomputable def adj (x y : V) : ℤ := if G.Adj x y then 1 else 0

/-- number of common neighbours minus what it should be -/
noncomputable def Err (k l m : ℕ) (x y : V) : ℤ :=
  ∑ z, adj G x z * adj G z y - ((l : ℤ) - m) * adj G x y - (if x = y then (k : ℤ) - m else 0) - m

/-- the wrong vertices -/
noncomputable def Wr (l m : ℕ) : Finset V :=
  {x | ∃ y, y ≠ x ∧ #{z | G.Adj x z ∧ G.Adj y z} ≠ if G.Adj x y then l else m}

variable {G}

lemma adj_symm (x y : V) : adj G x y = adj G y x := by simp [adj, G.adj_comm]
lemma adj_self (x : V) : adj G x x = 0 := by simp [adj]
lemma adj_nn (x y : V) : 0 ≤ adj G x y := by unfold adj; split_ifs <;> simp
lemma adj_le (x y : V) : adj G x y ≤ 1 := by unfold adj; split_ifs <;> simp
lemma adj_sq (x y : V) : adj G x y * adj G x y = adj G x y := by unfold adj; split_ifs <;> simp

lemma adj_common (x y : V) : ∑ z, adj G x z * adj G z y = #{z | G.Adj x z ∧ G.Adj y z} := by
  have : ∀ z, adj G x z * adj G z y = if G.Adj x z ∧ G.Adj y z then 1 else 0 := by
    intro z; rw [adj_symm z y]; unfold adj; split_ifs <;> simp_all
  simp_rw [this]; simp

lemma deg (hr : G.IsRegularOfDegree k) (x : V) : ∑ y, adj G x y = k := by
  unfold adj
  rw [sum_boole, ← hr x, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]

lemma Err_symm (x y : V) : Err G k l m x y = Err G k l m y x := by
  unfold Err
  rw [adj_symm x y, sum_congr rfl fun z _ => by rw [adj_symm x z, adj_symm z y, mul_comm]]
  simp only [eq_comm]

lemma Err_self (hr : G.IsRegularOfDegree k) (x : V) : Err G k l m x x = 0 := by
  unfold Err
  rw [sum_congr rfl fun z _ => by rw [adj_symm z x, adj_sq], deg hr, adj_self]; simp

lemma Err_ne {x y : V} (h : x ≠ y) : Err G k l m x y =
    #{z | G.Adj x z ∧ G.Adj y z} - ((if G.Adj x y then l else m : ℕ) : ℤ) := by
  unfold Err; rw [adj_common, ite_eq_right h]; unfold adj
  split_ifs <;> ring

lemma mem_Wr (hr : G.IsRegularOfDegree k) {x : V} :
    x ∈ Wr G l m ↔ ∃ y, Err G k l m x y ≠ 0 := by
  simp only [Wr, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y, h1, h2⟩
    exact ⟨y, by rw [Err_ne h1.symm]; lia⟩
  · rintro ⟨y, hy⟩
    have h1 : x ≠ y := fun e => hy (e ▸ Err_self hr x)
    exact ⟨y, h1.symm, by rw [Err_ne h1] at hy; lia⟩

lemma Err_row (hr : G.IsRegularOfDegree k)
    (hp : (k : ℤ) * (k - l - 1) = (Fintype.card V - k - 1) * m) (x : V) :
    ∑ y, Err G k l m x y = 0 := by
  unfold Err
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_comm]
  simp_rw [← mul_sum, deg hr, ← sum_mul, deg hr]
  simp; linear_combination hp

/-- the error matrix commutes with the adjacency matrix -/
lemma Err_comm (hr : G.IsRegularOfDegree k) (x g : V) :
    ∑ y, Err G k l m x y * adj G y g = ∑ y, adj G x y * Err G k l m y g := by
  have e1 : ∑ y, Err G k l m x y * adj G y g = (∑ y, ∑ z, adj G x z * adj G z y * adj G y g)
      - ((l : ℤ) - m) * (∑ y, adj G x y * adj G y g) - (k - m) * adj G x g - m * k := by
    have : ∑ y, adj G y g = k := by rw [← deg hr g]; exact sum_congr rfl fun y _ => adj_symm _ _
    simp only [Err, sub_mul, sum_sub_distrib, sum_mul, ← mul_sum, this]
    simp [mul_sum, mul_assoc, sub_mul]
  have e2 : ∑ y, adj G x y * Err G k l m y g = (∑ y, ∑ z, adj G x y * adj G y z * adj G z g)
      - ((l : ℤ) - m) * (∑ y, adj G x y * adj G y g) - (k - m) * adj G x g - m * k := by
    have h1 : ∑ y, adj G x y * (if y = g then (k : ℤ) - m else 0) = (k - m) * adj G x g := by
      simp [mul_comm]
    simp only [Err, mul_sub, sum_sub_distrib, h1, ← sum_mul, deg hr]
    rw [mul_sum, mul_comm (k : ℤ) m]
    congr 3
    · exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun z _ => by ring
    · exact sum_congr rfl fun y _ => by ring
  rw [e1, e2, sum_comm]

/-- number of wrong neighbours -/
noncomputable def w (G : SimpleGraph V) (l m : ℕ) (g : V) : ℤ := ∑ x ∈ Wr G l m, adj G x g

lemma w_card (g : V) : w G l m g = #{x ∈ Wr G l m | G.Adj x g} := by
  unfold w adj; rw [sum_boole]

/-- a right vertex does not have exactly one wrong neighbour -/
lemma w_ne (hr : G.IsRegularOfDegree k) {g : V} (hg : g ∉ Wr G l m) :
    0 ≤ w G l m g * w G l m g - 2 * w G l m g := by
  have h1 := w_card (G := G) (l := l) (m := m) g
  by_contra c
  have h2 : #{x ∈ Wr G l m | G.Adj x g} = 1 := by
    have : (0 : ℤ) ≤ #{x ∈ Wr G l m | G.Adj x g} := by positivity
    rw [h1] at c
    have : (#{x ∈ Wr G l m | G.Adj x g} : ℤ) < 2 := by nlinarith
    have : (#{x ∈ Wr G l m | G.Adj x g} : ℤ) ≠ 0 := by intro e; rw [e] at c; simp at c
    lia
  obtain ⟨y, hy⟩ := card_eq_one.1 h2
  have hy' : y ∈ ({x ∈ Wr G l m | G.Adj x g} : Finset V) := by rw [hy]; simp
  obtain ⟨y1, y2⟩ := mem_filter.1 hy'
  obtain ⟨x, hx⟩ := (mem_Wr hr).1 y1
  have h3 := Err_comm (l := l) (m := m) hr x g
  have hz : ∀ v u, v ∉ Wr G l m → Err G k l m u v = 0 := fun v u hv => by
    by_contra c; exact hv ((mem_Wr hr).2 ⟨u, by rwa [Err_symm]⟩)
  rw [sum_eq_zero (s := univ) (f := fun y => adj G x y * Err G k l m y g) fun y _ => by
    rw [hz g y hg, mul_zero], sum_eq_single y] at h3
  · rw [Err_symm] at h3; simp [adj, y2] at h3; exact hx h3
  · intro z _ hzy
    by_cases hzW : z ∈ Wr G l m
    · have : ¬ G.Adj z g := fun hc => hzy (by
        have : z ∈ ({x ∈ Wr G l m | G.Adj x g} : Finset V) := mem_filter.2 ⟨hzW, hc⟩
        rw [hy] at this; simpa using this)
      simp [adj, this]
    · rw [hz z x hzW, zero_mul]
  · simp

/-- **Counting wrong neighbours.** -/
lemma count (hr : G.IsRegularOfDegree k)
    (hp : (k : ℤ) * (k - l - 1) = (Fintype.card V - k - 1) * m) :
    ∑ g ∈ Wr G l m, (w G l m g * w G l m g - ((l : ℤ) - m + 2) * w G l m g)
      + (k + m) * #(Wr G l m) ≤ m * (#(Wr G l m) : ℤ) ^ 2 := by
  set B := Wr G l m with hB
  have h0 : ∀ x, ∑ y ∈ B, Err G k l m x y = 0 := by
    intro x
    rw [← Err_row hr hp x]
    refine sum_subset (subset_univ _) fun y _ hy => ?_
    by_contra c; exact hy ((mem_Wr hr).2 ⟨x, by rwa [Err_symm]⟩)
  have h1 : ∑ g, w G l m g * w G l m g = ((l : ℤ) - m) * (∑ g ∈ B, w G l m g)
      + (k - m) * #B + m * (#B : ℤ) ^ 2 := by
    have e1 : ∑ g, w G l m g * w G l m g = ∑ x ∈ B, ∑ y ∈ B, ∑ g, adj G x g * adj G g y := by
      simp_rw [w, sum_mul_sum, ← hB]
      rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]; exact sum_congr rfl fun y _ => sum_congr rfl fun g _ => by rw [adj_symm g y]
    have e2 : ∀ x ∈ B, ∑ y ∈ B, ∑ g, adj G x g * adj G g y
        = ((l : ℤ) - m) * w G l m x + (k - m) + m * #B := by
      intro x hx
      have : ∀ y, ∑ g, adj G x g * adj G g y = Err G k l m x y + ((l : ℤ) - m) * adj G x y
          + (if x = y then (k : ℤ) - m else 0) + m := by intro y; unfold Err; ring
      simp_rw [this, sum_add_distrib, h0, ← mul_sum]
      have e3 : ∑ y ∈ B, adj G x y = w G l m x := sum_congr rfl fun y _ => adj_symm _ _
      rw [e3]; simp [hx]; ring
    rw [e1, sum_congr rfl e2, sum_add_distrib, sum_add_distrib, ← mul_sum]; simp; ring
  have h2 : ∑ g, w G l m g = k * #B := by
    unfold w; rw [sum_comm]; simp_rw [deg hr, ← hB]; simp [mul_comm]
  have h3 : ∑ g ∈ B, (w G l m g * w G l m g - 2 * w G l m g)
      ≤ ∑ g, (w G l m g * w G l m g - 2 * w G l m g) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ hx => w_ne hr hx
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1, h2] at h3
  rw [sum_sub_distrib, ← mul_sum]; linarith

/-- **Theorem.** No vertex is wrong, or there are at least `1 + k / max (l + 2) m` wrong ones. -/
theorem none_or_many (hr : G.IsRegularOfDegree k)
    (hp : (k : ℤ) * (k - l - 1) = (Fintype.card V - k - 1) * m) :
    Wr G l m = ∅ ∨ k + max (l + 2) m ≤ max (l + 2) m * #(Wr G l m) := by
  by_cases h0 : Wr G l m = ∅
  · exact Or.inl h0
  right
  have hb : 0 < #(Wr G l m) := card_pos.2 (ne_empty_iff_nonempty.1 h0)
  have h1 := count hr hp
  set b := #(Wr G l m) with hbdef
  obtain ⟨q, hq⟩ : ∃ q, q = max (l + 2) m := ⟨_, rfl⟩
  have q1 : l + 2 ≤ q := hq ▸ le_max_left _ _
  have q2 : m ≤ q := hq ▸ le_max_right _ _
  rw [← hq]
  have h2 : ∀ g ∈ Wr G l m, -(((q : ℤ) - m) * (b - 1)) ≤
      w G l m g * w G l m g - ((l : ℤ) - m + 2) * w G l m g := by
    intro g hg
    have e1 : 0 ≤ w G l m g := by rw [w_card]; positivity
    have e2 : w G l m g ≤ b - 1 := by
      rw [w_card]
      have : #{x ∈ Wr G l m | G.Adj x g} < b := card_lt_card (filter_ssubset.2 ⟨g, hg, by simp⟩)
      lia
    have e3 : ((l : ℤ) - m + 2) * w G l m g ≤ (q - m) * (b - 1) :=
      (mul_le_mul_of_nonneg_right (by lia) e1).trans (mul_le_mul_of_nonneg_left e2 (by lia))
    nlinarith
  have h3 := card_nsmul_le_sum _ _ _ h2
  rw [nsmul_eq_mul, ← hbdef] at h3
  have h4 : (b : ℤ) * (k + q) ≤ b * (q * b) := by nlinarith
  have := le_of_mul_le_mul_left h4 (by exact_mod_cast hb)
  exact_mod_cast this

/-- A second form, better when `l - m` is small. -/
theorem none_or_many' (hr : G.IsRegularOfDegree k)
    (hp : (k : ℤ) * (k - l - 1) = (Fintype.card V - k - 1) * m) :
    Wr G l m = ∅ ∨ 4 * ((k : ℤ) + m) ≤ 4 * m * #(Wr G l m) + ((l : ℤ) - m + 2) ^ 2 := by
  by_cases h0 : Wr G l m = ∅
  · exact Or.inl h0
  right
  have hb : 0 < #(Wr G l m) := card_pos.2 (ne_empty_iff_nonempty.1 h0)
  have h1 := count hr hp
  have h2 : ∀ g ∈ Wr G l m, -((l : ℤ) - m + 2) ^ 2 ≤
      4 * (w G l m g * w G l m g - ((l : ℤ) - m + 2) * w G l m g) := fun g _ => by
    nlinarith [sq_nonneg (2 * w G l m g - ((l : ℤ) - m + 2))]
  have h3 := card_nsmul_le_sum _ _ _ h2
  rw [nsmul_eq_mul, ← mul_sum] at h3
  set b := #(Wr G l m)
  have h4 : (b : ℤ) * (4 * (k + m)) ≤ b * (4 * m * b + ((l : ℤ) - m + 2) ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h4 (by exact_mod_cast hb)

/-- **Friendship graphs.** In a `k`-regular graph on `k² - k + 1` vertices, `k ≥ 3`, at least `k`
vertices fail to have exactly one common neighbour with every other vertex. -/
theorem friendship (hr : G.IsRegularOfDegree k) (hk : 3 ≤ k)
    (hn : Fintype.card V = k * (k - 1) + 1) (hF : Wr G 1 1 ≠ ∅) : k ≤ #(Wr G 1 1) := by
  have hp : (k : ℤ) * (k - (1 : ℕ) - 1) = (Fintype.card V - k - 1) * (1 : ℕ) := by
    rw [hn]; push_cast [Nat.cast_sub (show 1 ≤ k by lia)]; ring
  have := (none_or_many' hr hp).resolve_left hF
  push_cast at this; lia

end General
