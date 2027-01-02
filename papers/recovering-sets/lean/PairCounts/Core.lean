import Mathlib

/-!
# Sets determined by their pair counts: the main estimate

`N i` and `N' j` are two lists of finite sets of points. They have the same pair counts: any two
points, equal or not, lie together in equally many sets of each list. If the sets `N i` have at
least `n` points, any two of them share at most `M` points, and no set is in both lists, then there
are at least `2 n / M - 2` of them.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PairCounts

open Finset
open scoped Classical

variable {X ι κ : Type*} [Fintype X] [Fintype ι] [Fintype κ]

/-- The sets of the list that contain `x`. -/
noncomputable def T (N : ι → Finset X) (x : X) : Finset ι := {i | x ∈ N i}

@[simp] theorem mem_T {N : ι → Finset X} {x : X} {i : ι} : i ∈ T N x ↔ x ∈ N i := by simp [T]

/-- Any two points lie together in equally many sets of each list. -/
def SamePairs (N : ι → Finset X) (N' : κ → Finset X) : Prop :=
  ∀ x y, #(T N x ∩ T N y) = #(T N' x ∩ T N' y)

variable {N : ι → Finset X} {N' : κ → Finset X} {M n : ℕ}

theorem SamePairs.card (h : SamePairs N N') (x : X) : #(T N x) = #(T N' x) := by
  simpa using h x x

/-- Counting with weights on the sets other than `N a`. -/
theorem weigh (hM : ∀ i j, i ≠ j → #(N i ∩ N j) ≤ M) {a : ι} (w : ι → ℕ) (hw : w a = 0)
    {D : Finset X} (hD : D ⊆ N a) {c : ℕ} (hc : ∀ x ∈ D, c ≤ ∑ j ∈ T N x, w j) :
    c * #D ≤ M * ∑ j, w j := by
  calc c * #D = ∑ x ∈ D, c := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ D, ∑ j ∈ T N x, w j := sum_le_sum hc
    _ = ∑ x ∈ D, ∑ j, if x ∈ N j then w j else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [T, sum_filter]
    _ = ∑ j, ∑ x ∈ D, if x ∈ N j then w j else 0 := sum_comm
    _ ≤ ∑ j, M * w j := by
        refine sum_le_sum fun j _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul]
        by_cases hj : j = a
        · subst hj; simp [hw]
        · refine Nat.mul_le_mul_right _ (le_trans (card_le_card ?_) (hM a j (Ne.symm hj)))
          intro x hx; rw [mem_filter] at hx; exact mem_inter.2 ⟨hD hx.1, hx.2⟩
    _ = M * ∑ j, w j := (mul_sum _ _ _).symm

/-- A point on only one set forces a set in both lists. -/
theorem common_of_one (h : SamePairs N N') {x : X} (hx : #(T N x) = 1) : ∃ i j, N i = N' j := by
  obtain ⟨a, ha⟩ := card_eq_one.1 hx
  obtain ⟨c, hc⟩ := card_eq_one.1 ((h.card x).symm.trans hx)
  refine ⟨a, c, ?_⟩
  ext y
  have := h x y
  rw [ha, hc] at this
  by_cases h1 : y ∈ N a <;> by_cases h2 : y ∈ N' c <;>
    simp_all [singleton_inter_of_mem, singleton_inter_of_notMem]

/-- The sets that share with `N a` a point on no third set. -/
noncomputable def nb (N : ι → Finset X) (a : ι) : Finset ι := {b | b ≠ a ∧ ∃ x, T N x = {a, b}}

theorem low (h : SamePairs N N') (hno : ∀ i j, N i ≠ N' j)
    (hM : ∀ i j, i ≠ j → #(N i ∩ N j) ≤ M) (a : ι) (ha : #(nb N a) ≤ 3) :
    2 * #(N a) ≤ M * (Fintype.card ι + 2) := by
  have h1 := weigh hM (a := a) (fun j => (if j ≠ a then 1 else 0) + if j ∈ nb N a then 1 else 0)
    (by simp [nb]) (subset_refl (N a)) (c := 2) ?_
  · refine h1.trans (Nat.mul_le_mul_left _ ?_)
    rw [sum_add_distrib, ← card_filter, ← card_filter, filter_ne', card_erase_of_mem (mem_univ a),
      card_univ]
    have h2 : #{j | j ∈ nb N a} = #(nb N a) := by congr 1; ext; simp
    have h3 : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨a⟩
    omega
  · intro x hx
    have hax : a ∈ T N x := mem_T.2 hx
    rw [sum_add_distrib, ← card_filter, ← card_filter, filter_ne', card_erase_of_mem hax]
    have h2 : #(T N x) ≠ 1 := fun h3 => by
      obtain ⟨i, j, h4⟩ := common_of_one h h3; exact hno i j h4
    have h3 : 0 < #(T N x) := card_pos.2 ⟨a, hax⟩
    by_cases h4 : #(T N x) = 2
    · obtain ⟨b, hb, hba⟩ : ∃ b ∈ T N x, b ≠ a := exists_mem_ne (by omega) a
      have h5 : T N x = {a, b} := by
        symm; apply eq_of_subset_of_card_le
        · intro z hz; rcases mem_insert.1 hz with rfl | hz
          · exact hax
          · rw [mem_singleton.1 hz]; exact hb
        · rw [h4, card_pair (Ne.symm hba)]
      have h6 : 0 < #{j ∈ T N x | j ∈ nb N a} :=
        card_pos.2 ⟨b, mem_filter.2 ⟨hb, by simp only [nb, mem_filter, mem_univ, true_and]; exact ⟨hba, x, h5⟩⟩⟩
      omega
    · omega

/-- A pair that meets three different pairs through `c` contains `c`. -/
theorem tri {F₁ F₂ F₃ G : Finset κ} {c : κ} (h1 : #F₁ = 2) (h2 : #F₂ = 2) (h3 : #F₃ = 2)
    (hG : #G = 2) (c1 : c ∈ F₁) (c2 : c ∈ F₂) (c3 : c ∈ F₃) (h12 : #(F₁ ∩ F₂) = 1)
    (h13 : #(F₁ ∩ F₃) = 1) (h23 : #(F₂ ∩ F₃) = 1) (g1 : (G ∩ F₁).Nonempty)
    (g2 : (G ∩ F₂).Nonempty) (g3 : (G ∩ F₃).Nonempty) : c ∈ G := by
  by_contra hc
  obtain ⟨d, hd⟩ := g1; obtain ⟨e, he⟩ := g2; obtain ⟨f, hf⟩ := g3
  rw [mem_inter] at hd he hf
  have key : ∀ {F F' : Finset κ} {u v : κ}, c ∈ F → c ∈ F' → #(F ∩ F') = 1 → u ∈ F → v ∈ F' →
      u ∈ G → u ≠ v := by
    rintro F F' u v a1 a2 a3 a4 a5 a6 rfl
    have := card_le_one.1 a3.le u (mem_inter.2 ⟨a4, a5⟩) c (mem_inter.2 ⟨a1, a2⟩)
    exact hc (this ▸ a6)
  have n1 : d ≠ e := key c1 c2 h12 hd.2 he.2 hd.1
  have n2 : d ≠ f := key c1 c3 h13 hd.2 hf.2 hd.1
  have n3 : e ≠ f := key c2 c3 h23 he.2 hf.2 he.1
  have : #({d, e, f} : Finset κ) ≤ #G := card_le_card (by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [hd.1, he.1, hf.1])
  rw [card_eq_three.2 ⟨d, e, f, n1, n2, n3, rfl⟩] at this
  omega

theorem star3 {F₁ F₂ F₃ F₄ : Finset κ} (h1 : #F₁ = 2) (h2 : #F₂ = 2) (h3 : #F₃ = 2)
    (h4 : #F₄ = 2) (h12 : #(F₁ ∩ F₂) = 1) (h13 : #(F₁ ∩ F₃) = 1) (h14 : #(F₁ ∩ F₄) = 1)
    (h23 : #(F₂ ∩ F₃) = 1) (h24 : #(F₂ ∩ F₄) = 1) (h34 : #(F₃ ∩ F₄) = 1) :
    ∃ c, c ∈ F₁ ∧ c ∈ F₂ ∧ c ∈ F₃ := by
  obtain ⟨c, hc⟩ := card_eq_one.1 h12
  have hc' : c ∈ F₁ ∩ F₂ := hc ▸ mem_singleton_self c
  rw [mem_inter] at hc'
  by_cases c3 : c ∈ F₃
  · exact ⟨c, hc'.1, hc'.2, c3⟩
  exfalso
  obtain ⟨d, hd⟩ := card_pos.1 (by omega : 0 < #(F₁ ∩ F₃))
  obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < #(F₂ ∩ F₃))
  rw [mem_inter] at hd he
  have n1 : c ≠ d := fun h => c3 (h ▸ hd.2)
  have n2 : c ≠ e := fun h => c3 (h ▸ he.2)
  have n3 : d ≠ e := fun h => by
    have : d ∈ F₁ ∩ F₂ := mem_inter.2 ⟨hd.1, h ▸ he.1⟩
    rw [hc, mem_singleton] at this; exact n1 this.symm
  have pr : ∀ {F : Finset κ} {u v : κ}, #F = 2 → u ∈ F → v ∈ F → u ≠ v → F = {u, v} := by
    intro F u v a1 a2 a3 a4
    symm; apply eq_of_subset_of_card_le
    · intro z hz; rcases mem_insert.1 hz with rfl | hz
      · exact a2
      · rw [mem_singleton.1 hz]; exact a3
    · rw [a1, card_pair a4]
  have e1 := pr h1 hc'.1 hd.1 n1
  have e2 := pr h2 hc'.2 he.1 n2
  have e3 := pr h3 hd.2 he.2 n3
  rw [e1] at h14; rw [e2] at h24; rw [e3] at h34
  by_cases a1 : c ∈ F₄ <;> by_cases a2 : d ∈ F₄ <;> by_cases a3 : e ∈ F₄ <;>
    simp_all [insert_inter_of_mem, insert_inter_of_notMem, singleton_inter_of_mem,
      singleton_inter_of_notMem, card_pair]

/-- If `N a` has four such neighbours, it has a partner in the second list. -/
theorem exists_partner (h : SamePairs N N') {a : ι} (ha : 4 ≤ #(nb N a)) :
    ∃ c, ∀ x, a ∈ T N x → #(T N x) = 2 → c ∈ T N' x := by
  obtain ⟨t, ht, ht4⟩ := exists_subset_card_eq ha
  obtain ⟨b₁, b₂, b₃, b₄, n12, n13, n14, n23, n24, n34, rfl⟩ := card_eq_four.1 ht4
  have get : ∀ b ∈ ({b₁, b₂, b₃, b₄} : Finset ι), b ≠ a ∧ ∃ x, T N x = {a, b} := fun b hb => by
    have := ht hb; simpa [nb] using this
  obtain ⟨m1, x1, e1⟩ := get b₁ (by simp)
  obtain ⟨m2, x2, e2⟩ := get b₂ (by simp)
  obtain ⟨m3, x3, e3⟩ := get b₃ (by simp)
  obtain ⟨m4, x4, e4⟩ := get b₄ (by simp)
  have two : ∀ {x b}, b ≠ a → T N x = {a, b} → #(T N' x) = 2 := fun hb he => by
    rw [← h.card, he, card_pair hb.symm]
  have one : ∀ {x y b b'}, b ≠ a → b' ≠ a → b ≠ b' → T N x = {a, b} → T N y = {a, b'} →
      #(T N' x ∩ T N' y) = 1 := fun {x y b b'} h1 h2 h3 h4 h5 => by
    rw [← h x y, h4, h5, card_eq_one]
    refine ⟨a, ?_⟩; ext z; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h6 | h6⟩
      · rfl
      · rfl
      · exact h6
      · exact absurd h6 h3
    · rintro rfl; simp
  obtain ⟨c, c1, c2, c3⟩ := star3 (two m1 e1) (two m2 e2) (two m3 e3) (two m4 e4)
    (one m1 m2 n12 e1 e2) (one m1 m3 n13 e1 e3) (one m1 m4 n14 e1 e4) (one m2 m3 n23 e2 e3)
    (one m2 m4 n24 e2 e4) (one m3 m4 n34 e3 e4)
  refine ⟨c, fun x hx hx2 => ?_⟩
  have meet : ∀ {y b}, T N y = {a, b} → (T N' x ∩ T N' y).Nonempty := fun {y b} he => by
    rw [← card_pos, ← h x y, card_pos]; exact ⟨a, mem_inter.2 ⟨hx, by rw [he]; simp⟩⟩
  exact tri (two m1 e1) (two m2 e2) (two m3 e3) (by rw [← h.card, hx2]) c1 c2 c3
    (one m1 m2 n12 e1 e2) (one m1 m3 n13 e1 e3) (one m2 m3 n23 e2 e3) (meet e1) (meet e2) (meet e3)

theorem card_pair_inter {α : Type*} {u v : α} (F : Finset α) (huv : u ≠ v) :
    (#({u, v} ∩ F) : ℤ) = (if u ∈ F then 1 else 0) + if v ∈ F then 1 else 0 := by
  by_cases h1 : u ∈ F <;> by_cases h2 : v ∈ F <;>
    simp [insert_inter_of_mem, insert_inter_of_notMem, singleton_inter_of_notMem, h1, h2, huv]

/-- The main estimate. -/
theorem two_mul_le [Nonempty ι] (h : SamePairs N N') (hno : ∀ i j, N i ≠ N' j)
    (hM : ∀ i j, i ≠ j → #(N i ∩ N j) ≤ M) (hn : ∀ i, n ≤ #(N i)) :
    2 * n ≤ M * (Fintype.card ι + 2) := by
  by_cases hl : ∃ a, #(nb N a) ≤ 3
  · obtain ⟨a, ha⟩ := hl
    exact (Nat.mul_le_mul_left 2 (hn a)).trans (low h hno hM a ha)
  push Not at hl
  choose f hf using fun a => exists_partner h (hl a)
  -- neighbours outside a given small set
  have other : ∀ a (t : Finset ι), #t ≤ 3 → ∃ b ∉ t, b ≠ a ∧ ∃ x, T N x = {a, b} := fun a t ht => by
    obtain ⟨b, hb, hbt⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt ht (hl a))
    exact ⟨b, hbt, by simpa [nb] using hb⟩
  have inj : ∀ a b, a ≠ b → f a ≠ f b := fun a b hab he => by
    obtain ⟨c, hc, hca, x, hx⟩ := other a {a, b} (card_le_two.trans (by norm_num))
    obtain ⟨d, hd, hdb, y, hy⟩ := other b {a, b, c} card_le_three
    have h1 := hf a x (by rw [hx]; simp) (by rw [hx, card_pair hca.symm])
    have h2 := hf b y (by rw [hy]; simp) (by rw [hy, card_pair hdb.symm])
    have h3 : 0 < #(T N' x ∩ T N' y) := card_pos.2 ⟨f a, mem_inter.2 ⟨h1, he ▸ h2⟩⟩
    rw [← h x y, card_pos, hx, hy] at h3
    obtain ⟨z, hz⟩ := h3
    simp only [mem_inter, mem_insert, mem_singleton, not_or] at hz hc hd
    rcases hz with ⟨rfl | rfl, h4 | h4⟩
    · exact hab h4
    · exact hd.1 h4.symm
    · exact hc.2 h4
    · exact hd.2.2 h4.symm
  -- the change at `a`
  let s : ι → X → ℤ := fun a x => (if a ∈ T N x then 1 else 0) - if f a ∈ T N' x then 1 else 0
  have edge : ∀ {a b x}, b ≠ a → T N x = {a, b} → s b = - s a := by
    intro a b x hba hx
    have hx' : T N' x = {f a, f b} := by
      symm; apply eq_of_subset_of_card_le
      · intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact hf a x (by rw [hx]; simp) (by rw [hx, card_pair hba.symm])
        · rw [mem_singleton.1 hz]; exact hf b x (by rw [hx]; simp) (by rw [hx, card_pair hba.symm])
      · rw [← h.card, hx, card_pair hba.symm, card_pair (inj a b hba.symm)]
    funext y
    have h1 : (#(T N x ∩ T N y) : ℤ) = #(T N' x ∩ T N' y) := by exact_mod_cast h x y
    rw [hx, hx', card_pair_inter _ hba.symm, card_pair_inter _ (inj a b hba.symm)] at h1
    simp only [s, Pi.neg_apply]; linarith
  have move : ∀ a, ∃ y, s a y ≠ 0 := fun a => by
    by_contra hc; push Not at hc
    refine hno a (f a) ?_
    ext y; have := hc y; simp only [s, mem_T] at this
    by_cases h1 : y ∈ N a <;> by_cases h2 : y ∈ N' (f a) <;> simp_all
  have three : ∀ a y, s a y = 0 ∨ s a y = 1 ∨ s a y = -1 := fun a y => by
    simp only [s]; split_ifs <;> simp
  have one_iff : ∀ {a y}, s a y = 1 → a ∈ T N y ∧ f a ∉ T N' y := fun {a y} h1 => by
    simp only [s] at h1; split_ifs at h1 with h2 h3 <;> simp_all
  have neg_iff : ∀ {a y}, s a y = -1 → a ∉ T N y ∧ f a ∈ T N' y := fun {a y} h1 => by
    simp only [s] at h1; split_ifs at h1 with h2 h3 <;> simp_all
  have zero_iff : ∀ {a y}, s a y = 0 → a ∈ T N y → f a ∈ T N' y := fun {a y} h1 h2 => by
    simp only [s] at h1; split_ifs at h1 with h3 <;> simp_all
  have side : ∀ a, 2 * #(N a) + M * #{j | s j = s a} ≤
      M * (Fintype.card ι + #{j | s j = - s a} + 2) := by
    intro a
    obtain ⟨y, hy⟩ := move a
    have hne : s a ≠ - s a := fun h1 => hy (by have := congrFun h1 y; simp only [Pi.neg_apply] at this; omega)
    obtain ⟨b, -, hba, x₀, hx₀⟩ := other a ∅ (by simp)
    obtain ⟨a₂, ha₂, ha₂b, x₁, hx₁⟩ := other b {a} (by simp)
    have hs₂ : s a₂ = s a := by rw [edge ha₂b hx₁, edge hba hx₀, neg_neg]
    have ha₂' : a ≠ a₂ := fun h1 => ha₂ (by simp [h1])
    let w : ι → ℕ := fun j => if s j = s a then 0 else if s j = - s a then 2 else 1
    have hsum : ∑ j, w j + #{j | s j = s a} = Fintype.card ι + #{j | s j = - s a} := by
      rw [card_filter, card_filter, ← sum_add_distrib, ← card_univ, card_eq_sum_ones,
        ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h1 : s j = s a
      · simp [w, h1, hne]
      · by_cases h2 : s j = - s a <;> simp [w, h1, h2, hne.symm]
    have hR : #{x ∈ N a | s a x ≠ 0} ≤ M := by
      refine (card_le_card ?_).trans (hM a a₂ ha₂')
      intro x hx; rw [mem_filter] at hx
      refine mem_inter.2 ⟨hx.1, ?_⟩
      rcases three a x with h1 | h1 | h1
      · exact absurd h1 hx.2
      · exact mem_T.1 (one_iff (by rw [hs₂]; exact h1)).1
      · exact absurd (mem_T.2 hx.1) (neg_iff h1).1
    have hD : 2 * #{x ∈ N a | s a x = 0} ≤ M * ∑ j, w j := by
      refine weigh hM w (by simp [w]) (filter_subset _ _) fun x hx => ?_
      rw [mem_filter] at hx
      have hax : a ∈ T N x := mem_T.2 hx.1
      by_contra hlt; push Not at hlt
      have hwle : ∀ j ∈ T N x, w j ≤ 1 := fun j hj => by
        have := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hj; omega
      have noQ : ∀ j ∈ T N x, s j ≠ - s a := fun j hj h1 => by
        have := hwle j hj; simp [w, h1, hne.symm] at this
      let K : Finset ι := {j ∈ T N x | s j = s a}
      have hoff : #(T N x) ≤ #K + 1 := by
        have h1 : ∑ j ∈ T N x, w j = #{j ∈ T N x | ¬ s j = s a} := by
          rw [card_filter]; refine sum_congr rfl fun j hj => ?_
          by_cases h2 : s j = s a <;> simp [w, h2, noQ j hj]
        have h2 := card_filter_add_card_filter_not (s := T N x) (fun j => s j = s a)
        simp only [K]; omega
      have h1 : #(T N x) ≠ 1 := fun h3 => by
        obtain ⟨i, j, h4⟩ := common_of_one h h3; exact hno i j h4
      have h2 : #(T N x) ≠ 2 := fun h3 => by
        obtain ⟨b, hb, hba⟩ : ∃ b ∈ T N x, b ≠ a := exists_mem_ne (by omega) a
        have h5 : T N x = {a, b} := by
          symm; apply eq_of_subset_of_card_le
          · intro z hz; rcases mem_insert.1 hz with rfl | hz
            · exact hax
            · rw [mem_singleton.1 hz]; exact hb
          · rw [h3, card_pair (Ne.symm hba)]
        exact noQ b hb (edge hba h5)
      have h3 : 0 < #(T N x) := card_pos.2 ⟨a, hax⟩
      have hK2 : 2 ≤ #K := by omega
      have himg : #(K.image f) = #K := card_image_of_injective _ fun u v huv => by
        by_contra hc; exact inj u v hc huv
      have hsub : K.image f ⊆ T N' x := by
        intro z hz; obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
        rw [mem_filter] at hj
        exact zero_iff (by rw [hj.2]; exact hx.2) hj.1
      have hc := h.card x
      have hxy := h x y
      rcases three a y with h4 | h4 | h4
      · exact hy h4
      · have h5 : K ⊆ T N x ∩ T N y := fun j hj => by
          rw [mem_filter] at hj
          exact mem_inter.2 ⟨hj.1, (one_iff (by rw [hj.2]; exact h4)).1⟩
        have h6 : T N' x ∩ T N' y ⊆ T N' x \ K.image f := fun z hz => by
          rw [mem_inter] at hz
          refine mem_sdiff.2 ⟨hz.1, fun h7 => ?_⟩
          obtain ⟨j, hj, rfl⟩ := mem_image.1 h7
          rw [mem_filter] at hj
          exact (one_iff (by rw [hj.2]; exact h4)).2 hz.2
        have h7 := card_le_card h5
        have h8 := card_le_card h6
        rw [card_sdiff_of_subset hsub] at h8
        omega
      · have h5 : K.image f ⊆ T N' x ∩ T N' y := fun z hz => by
          refine mem_inter.2 ⟨hsub hz, ?_⟩
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
          rw [mem_filter] at hj
          exact (neg_iff (by rw [hj.2]; exact h4)).2
        have h6 : T N x ∩ T N y ⊆ T N x \ K := fun j hj => by
          rw [mem_inter] at hj
          refine mem_sdiff.2 ⟨hj.1, fun h7 => ?_⟩
          rw [mem_filter] at h7
          exact (neg_iff (by rw [h7.2]; exact h4)).1 hj.2
        have h7 := card_le_card h5
        have h8 := card_le_card h6
        have h9 : #(T N x \ K) + #K = #(T N x) := card_sdiff_add_card_eq_card (filter_subset _ _)
        omega
    have hsplit := card_filter_add_card_filter_not (s := N a) (fun x => s a x = 0)
    have h1 : M * ∑ j, w j + M * #{j | s j = s a} = M * (Fintype.card ι + #{j | s j = - s a}) := by
      rw [← mul_add, hsum]
    have h2 : M * (Fintype.card ι + #{j | s j = - s a} + 2) =
      M * (Fintype.card ι + #{j | s j = - s a}) + 2 * M := by ring
    simp only [ne_eq] at hR
    omega
  obtain ⟨a⟩ := ‹Nonempty ι›
  obtain ⟨b, -, hba, x, hx⟩ := other a ∅ (by simp)
  have h1 := side a
  have h2 := side b
  rw [edge hba hx, neg_neg] at h2
  have h3 := hn a
  have h4 := hn b
  nlinarith

end PairCounts
