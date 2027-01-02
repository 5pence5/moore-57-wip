import Covers.Basic

/-!
# Cutting a graph into pieces that all have an edge

`edge_cut` is the general test: degrees, common neighbours and the second eigenvalue decide.
The second eigenvalue enters as the bound `SecondLE G θ` on the quadratic form.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Covers

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The quadratic form of the adjacency matrix is at most `θ |f|²` on vectors with sum zero:
the second largest eigenvalue is at most `θ`. -/
def SecondLE (θ : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ x, f x = 0 → ∑ x, ∑ y, (if G.Adj x y then f x * f y else 0) ≤ θ * ∑ x, f x ^ 2

/-- Deleting `S` leaves at least two parts, and no vertex without a neighbour. -/
def IsEdgeCut (S : Finset V) : Prop :=
  (∃ A : Finset V, A.Nonempty ∧ (Sᶜ \ A).Nonempty ∧ A ⊆ Sᶜ ∧
    ∀ x ∈ A, ∀ y ∈ Sᶜ \ A, ¬ G.Adj x y) ∧
  ∀ x ∈ Sᶜ, ∃ y ∈ Sᶜ, G.Adj x y

variable {G}

/-- Neighbours of `y` inside `X`. -/
def deg (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (y : V) : ℕ := (X ∩ nb G y).card

lemma deg_eq (X : Finset V) (y : V) :
    (deg G X y : ℝ) = ∑ x ∈ X, if G.Adj x y then (1 : ℝ) else 0 := by
  rw [sum_boole, deg]
  congr 2; ext x; simp [G.adj_comm]

/-- The second moment estimate. -/
lemma moment {k a c : ℕ} (reg : ∀ x, (nb G x).card = k)
    (adj : ∀ x y, G.Adj x y → (nb G x ∩ nb G y).card = a)
    (two : ∀ x y, x ≠ y → ¬ G.Adj x y → (nb G x ∩ nb G y).card ≤ c)
    {X S : Finset V} (hXS : Disjoint X S) (hN : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ S)
    (hX : X.Nonempty) :
    let δ : ℝ := (∑ x ∈ X, (deg G X x : ℝ)) / X.card
    0 ≤ k + δ * (a - c) - δ ^ 2 + (X.card - 1) * c ∧
    X.card * (k - δ) ^ 2 ≤
      S.card * (k + δ * (a - c) - δ ^ 2 + (X.card - 1) * c) := by
  intro δ
  have hm : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hδ : ∑ x ∈ X, (deg G X x : ℝ) = X.card * δ := by simp only [δ]; field_simp
  -- first moment
  have swap : ∑ y, (deg G X y : ℝ) = X.card * k := by
    simp_rw [deg_eq]
    rw [sum_comm]
    have : ∀ x ∈ X, ∑ y, (if G.Adj x y then (1 : ℝ) else 0) = k := by
      intro x _
      rw [sum_boole, ← reg x, nb]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have zero : ∀ y, y ∉ X → y ∉ S → (deg G X y : ℝ) = 0 := by
    intro y h1 h2
    have : X ∩ nb G y = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      simp only [mem_inter, mem_nb] at hx
      rcases hN x hx.1 y hx.2.symm with h | h
      · exact h1 h
      · exact h2 h
    simp [deg, this]
  have split : ∀ F : V → ℝ, (∀ y, y ∉ X → y ∉ S → F y = 0) →
      ∑ y, F y = ∑ y ∈ X, F y + ∑ y ∈ S, F y := by
    intro F hF
    rw [← sum_union hXS]
    exact (sum_subset (subset_univ _) (fun y _ h => by
      simp only [mem_union, not_or] at h; exact hF y h.1 h.2)).symm
  have e1 : ∑ y ∈ S, (deg G X y : ℝ) = X.card * (k - δ) := by
    have := split (fun y => (deg G X y : ℝ)) zero
    rw [swap, hδ] at this; linarith
  -- second moment
  have pair : ∀ x z, ∑ y, (if G.Adj x y then (1 : ℝ) else 0) * (if G.Adj z y then (1 : ℝ) else 0)
      = (nb G x ∩ nb G z).card := by
    intro x z
    have : ∀ y, (if G.Adj x y then (1 : ℝ) else 0) * (if G.Adj z y then (1 : ℝ) else 0) =
        if G.Adj x y ∧ G.Adj z y then 1 else 0 := by
      intro y; by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj z y <;> simp [h1, h2]
    simp_rw [this]
    rw [sum_boole]
    congr 2; ext y; simp
  have sq : ∑ y, (deg G X y : ℝ) ^ 2 = ∑ x ∈ X, ∑ z ∈ X, ((nb G x ∩ nb G z).card : ℝ) := by
    simp_rw [deg_eq, pow_two, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun z _ => pair x z
  have row : ∀ x ∈ X, ∑ z ∈ X, ((nb G x ∩ nb G z).card : ℝ) ≤
      k + deg G X x * (a - c) + (X.card - 1) * c := by
    intro x hx
    have b : ∀ z ∈ X, ((nb G x ∩ nb G z).card : ℝ) ≤
        c + (if z = x then ((k : ℝ) - c) else 0) + (if G.Adj z x then ((a : ℝ) - c) else 0) := by
      intro z _
      by_cases h1 : z = x
      · subst h1; simp [reg]
      · by_cases h2 : G.Adj z x
        · simp [h1, h2, adj x z h2.symm]
        · simp only [h1, h2, ite_false, add_zero]
          exact_mod_cast two x z (Ne.symm h1) (fun q => h2 q.symm)
    refine (sum_le_sum b).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_ite_eq' X x, ite_eq_left hx, nsmul_eq_mul]
    have : ∑ z ∈ X, (if G.Adj z x then ((a : ℝ) - c) else 0) = deg G X x * (a - c) := by
      rw [deg_eq, sum_mul]; exact sum_congr rfl fun z _ => by split_ifs <;> simp
    rw [this]; ring
  have tot : ∑ y, (deg G X y : ℝ) ^ 2 ≤ X.card * (k + δ * (a - c) + (X.card - 1) * c) := by
    rw [sq]
    refine (sum_le_sum row).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, ← sum_mul, hδ]
    simp only [nsmul_eq_mul]; ring
  have inner : X.card * δ ^ 2 ≤ ∑ y ∈ X, (deg G X y : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := X) (f := fun y => (deg G X y : ℝ))
    rw [hδ, mul_pow, pow_two (X.card : ℝ), mul_assoc] at this
    exact le_of_mul_le_mul_left this hm
  have e2 : ∑ y ∈ S, (deg G X y : ℝ) ^ 2 ≤ X.card * (k + δ * (a - c) - δ ^ 2 + (X.card - 1) * c) := by
    have := split (fun y => (deg G X y : ℝ) ^ 2) (fun y h1 h2 => by simp [zero y h1 h2])
    nlinarith
  have cs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun y => (deg G X y : ℝ))
  rw [e1] at cs
  have h3 := cs.trans (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _))
  have h4 : (X.card : ℝ) * (X.card * (k - δ) ^ 2) ≤
      X.card * (S.card * (k + δ * (a - c) - δ ^ 2 + (X.card - 1) * c)) := by nlinarith
  refine ⟨?_, le_of_mul_le_mul_left h4 hm⟩
  have h5 : ∑ y ∈ X, (deg G X y : ℝ) ^ 2 ≤ ∑ y, (deg G X y : ℝ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  have h6 := le_of_mul_le_mul_left (inner.trans (h5.trans tot)) hm
  linarith

/-- Of two sets with no edges between them, one has average inner degree at most `θ`. -/
lemma one_small {θ : ℝ} (hθ : SecondLE G θ) {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty)
    (hd : Disjoint A B) (hn : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    (∑ x ∈ A, (deg G A x : ℝ)) / A.card ≤ θ ∨ (∑ x ∈ B, (deg G B x : ℝ)) / B.card ≤ θ := by
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  by_contra q
  push Not at q
  obtain ⟨q1, q2⟩ := q
  rw [lt_div_iff₀ ha] at q1
  rw [lt_div_iff₀ hb] at q2
  let f : V → ℝ := fun x => (if x ∈ A then (B.card : ℝ) else 0) - (if x ∈ B then (A.card : ℝ) else 0)
  have h0 : ∑ x, f x = 0 := by
    simp only [f, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; ring
  have key := hθ f h0
  have nAB : ∀ x, x ∈ A → x ∉ B := fun x h1 h2 => disjoint_left.mp hd h1 h2
  have s2 : ∑ x, f x ^ 2 = A.card * (B.card : ℝ) ^ 2 + B.card * (A.card : ℝ) ^ 2 := by
    have : ∀ x, f x ^ 2 = (if x ∈ A then (B.card : ℝ) ^ 2 else 0) + (if x ∈ B then (A.card : ℝ) ^ 2 else 0) := by
      intro x
      by_cases h1 : x ∈ A
      · simp [f, h1, nAB x h1]
      · by_cases h2 : x ∈ B <;> simp [f, h1, h2]
    simp_rw [this, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  have form : ∀ X : Finset V, ∑ x ∈ X, (deg G X x : ℝ) =
      ∑ x, ∑ y, if G.Adj x y then (if x ∈ X then (1 : ℝ) else 0) * (if y ∈ X then 1 else 0) else 0 := by
    intro X
    simp_rw [deg_eq]
    rw [← sum_filter_add_sum_filter_not univ (· ∈ X)]
    have z : ∑ x with x ∉ X, ∑ y, (if G.Adj x y then (if x ∈ X then (1 : ℝ) else 0) * (if y ∈ X then 1 else 0) else 0) = 0 := by
      apply sum_eq_zero; intro x hx
      have : x ∉ X := by simpa using hx
      simp [this]
    rw [z, add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_subset (subset_univ X) (fun y _ hy => by simp [hy])]
    refine sum_congr rfl fun y hy => ?_
    simp [hx, hy, G.adj_comm]
  have s3 : ∑ x, ∑ y, (if G.Adj x y then f x * f y else 0) =
      (B.card : ℝ) ^ 2 * ∑ x ∈ A, (deg G A x : ℝ) + (A.card : ℝ) ^ 2 * ∑ x ∈ B, (deg G B x : ℝ) := by
    rw [form A, form B, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : G.Adj x y
    · by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> by_cases h3 : y ∈ A <;> by_cases h4 : y ∈ B
      all_goals first
        | exact absurd h2 (nAB x h1)
        | exact absurd h4 (nAB y h3)
        | exact absurd e (hn x h1 y h4)
        | exact absurd e.symm (hn y h3 x h2)
        | (simp [f, e, h1, h2, h3, h4, pow_two])
    · simp [e]
  rw [s2, s3] at key
  nlinarith [mul_lt_mul_of_pos_left q1 (pow_pos hb 2), mul_lt_mul_of_pos_left q2 (pow_pos ha 2)]

/-- The union of closed neighbourhoods of three vertices of `A` lies in `A ∪ S`. -/
lemma three {k a c : ℕ} (reg : ∀ x, (nb G x).card = k)
    (adj : ∀ x y, G.Adj x y → (nb G x ∩ nb G y).card = a)
    (two : ∀ x y, x ≠ y → ¬ G.Adj x y → (nb G x ∩ nb G y).card ≤ c)
    {A S : Finset V} (hN : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ S)
    {x y z : V} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (e1 : G.Adj x y) (e2 : G.Adj x z)
    (hyz : y ≠ z) :
    3 * k ≤ A.card + S.card + 2 * a + max a c := by
  have hsub : ∀ t ∈ A, nb G t ⊆ A ∪ S := fun t ht u hu => by
    rw [mem_union]; exact hN t ht u (by simpa using hu)
  -- the three open neighbourhoods already cover the three vertices
  have hU : (nb G x ∪ nb G y ∪ nb G z).card ≤ A.card + S.card :=
    (card_le_card (union_subset (union_subset (hsub x hx) (hsub y hy)) (hsub z hz))).trans
      (card_union_le _ _)
  have h1 := card_union_add_card_inter (nb G x) (nb G y)
  have h2 := card_union_add_card_inter (nb G x ∪ nb G y) (nb G z)
  have h3 : ((nb G x ∪ nb G y) ∩ nb G z).card ≤ a + (nb G y ∩ nb G z).card := by
    rw [union_inter_distrib_right, ← adj x z e2]; exact card_union_le _ _
  have h4 : (nb G y ∩ nb G z).card ≤ max a c := by
    by_cases e : G.Adj y z
    · rw [adj y z e]; exact le_max_left _ _
    · exact (two y z hyz e).trans (le_max_right _ _)
  rw [adj x y e1, reg, reg] at h1
  rw [reg] at h2
  omega

/-- In a triangle `u v w`, some neighbour of `u` is next to neither `v` nor `w`. -/
lemma triangle {k a c : ℕ} (reg : ∀ x, (nb G x).card = k)
    (adj : ∀ x y, G.Adj x y → (nb G x ∩ nb G y).card = a)
    (two : ∀ x y, x ≠ y → ¬ G.Adj x y → (nb G x ∩ nb G y).card ≤ c)
    (h0 : 1 ≤ c) (h1 : k + c < 2 * a + 3) (h2 : a + c + 1 ≤ k) {u v w : V} (e1 : G.Adj u v) :
    ∃ t, G.Adj u t ∧ t ∉ nb G v ∪ nb G w := by
  by_contra q
  push Not at q
  have h3 : 1 < (nb G u \ nb G v).card := by
    have := card_sdiff_add_card_inter (nb G u) (nb G v)
    rw [adj u v e1, reg] at this; omega
  obtain ⟨t, ht, htv⟩ := exists_mem_ne h3 v
  simp only [mem_sdiff, mem_nb] at ht
  have hsub : nb G u ∩ nb G t ⊆ ((nb G v ∩ nb G t).erase u) ∪ (((nb G u \ nb G v).erase v).erase t) := by
    intro s hs
    simp only [mem_inter, mem_nb] at hs
    simp only [mem_union, mem_erase, mem_inter, mem_sdiff, mem_nb]
    by_cases q1 : G.Adj v s
    · exact Or.inl ⟨hs.1.ne', q1, hs.2⟩
    · refine Or.inr ⟨hs.2.ne', ?_, hs.1, q1⟩
      rintro rfl; exact ht.2 hs.2.symm
  have h5 := (card_le_card hsub).trans (card_union_le _ _)
  have h6 := card_sdiff_add_card_inter (nb G u) (nb G v)
  rw [adj u v e1, reg] at h6
  rw [adj u t ht.1, card_erase_of_mem (by simp [e1.symm, ht.1.symm]),
    card_erase_of_mem (by simp [htv, ht.1, ht.2]), card_erase_of_mem (by simp [e1])] at h5
  have h7 := two v t (Ne.symm htv) ht.2
  have h8 : 0 < (nb G v ∩ nb G t).card := card_pos.mpr ⟨u, by simp [e1.symm, ht.1.symm]⟩
  omega

/-- `edge_cut` with one addition: parts of three vertices may be treated by `triangle` instead. -/
theorem edge_cut' {k a c : ℕ} {θ : ℝ} (reg : ∀ x, (nb G x).card = k)
    (adj : ∀ x y, G.Adj x y → (nb G x ∩ nb G y).card = a)
    (two : ∀ x y, x ≠ y → ¬ G.Adj x y → (nb G x ∩ nb G y).card ≤ c)
    (hθ : SecondLE G θ)
    {m₀ : ℕ} (hm₀ : m₀ = 3 ∨ (m₀ = 4 ∧ 1 ≤ c ∧ k + c < 2 * a + 3 ∧ a + c + 1 ≤ k))
    (test : ∀ m : ℕ, m₀ ≤ m → 3 * k ≤ m + (2 * k - 3 - a) + 2 * a + max a c →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ θ → δ ≤ m - 1 →
      ((2 * k - 3 - a : ℕ) : ℝ) * (k + δ * (a - c) - δ ^ 2 + (m - 1) * c) < m * (k - δ) ^ 2)
    {S : Finset V} (hS : IsEdgeCut G S) : 2 * k - 2 - a ≤ S.card := by
  by_contra hlt
  have hs : S.card ≤ 2 * k - 3 - a := by omega
  obtain ⟨⟨A₀, h1, h2, h3, h4⟩, hiso⟩ := hS
  -- a smallest closed part
  let P : Finset (Finset V) := univ.filter (fun A => A.Nonempty ∧ (Sᶜ \ A).Nonempty ∧ A ⊆ Sᶜ ∧
    ∀ x ∈ A, ∀ y ∈ Sᶜ \ A, ¬ G.Adj x y)
  obtain ⟨A, hAP, hmin⟩ := exists_min_image P card ⟨A₀, by simp only [P, mem_filter, mem_univ, true_and]; exact ⟨h1, h2, h3, h4⟩⟩
  simp only [P, mem_filter, mem_univ, true_and] at hAP hmin
  obtain ⟨hA, hB, hAS, hAB⟩ := hAP
  set B := Sᶜ \ A with hBd
  have hBS : B ⊆ Sᶜ := sdiff_subset
  have hBA : Sᶜ \ B = A := by rw [hBd, sdiff_sdiff_right_self]; exact inf_eq_right.mpr hAS
  have hcard : A.card ≤ B.card := hmin B ⟨hB, by rw [hBA]; exact hA, hBS, by
    rw [hBA]; exact fun x hx y hy e => hAB y hy x hx e.symm⟩
  have hNA : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y ∈ S := by
    intro x hx y e
    by_contra q; push Not at q
    exact hAB x hx y (by simp [hBd, q.1, q.2]) e
  have hNB : ∀ x ∈ B, ∀ y, G.Adj x y → y ∈ B ∨ y ∈ S := by
    intro x hx y e
    by_contra q; push Not at q
    have : y ∈ A := by
      by_contra hy; exact q.1 (by simp [hBd, hy, q.2])
    exact hAB y this x hx e.symm
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hyS, exy⟩ := hiso x (hAS hx)
  have hy : y ∈ A := (hNA x hx y exy).resolve_right (by simpa using hyS)
  have hxy : x ≠ y := exy.ne
  have hpairA : ({x, y} : Finset V) ⊆ A := by
    intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
  by_cases hA2 : A = {x, y}
  · -- the part is an edge
    have hsub : (nb G x ∪ nb G y) \ {x, y} ⊆ S := by
      intro t ht
      simp only [mem_sdiff, mem_union, mem_nb] at ht
      rcases ht.1 with h | h
      · exact (hNA x hx t h).resolve_left (by rw [hA2]; exact ht.2)
      · exact (hNA y hy t h).resolve_left (by rw [hA2]; exact ht.2)
    have c1 := card_le_card hsub
    have c2 := le_card_sdiff ({x, y} : Finset V) (nb G x ∪ nb G y)
    have c3 := card_union_add_card_inter (nb G x) (nb G y)
    rw [adj x y exy, reg, reg] at c3
    rw [card_pair hxy] at c2
    omega
  -- otherwise three vertices of `A` form a path or a triangle
  have hz : ∃ u v w, u ∈ A ∧ v ∈ A ∧ w ∈ A ∧ G.Adj u v ∧ G.Adj u w ∧ v ≠ w := by
    by_contra q
    push Not at q
    have hc : ({x, y} : Finset V).card < A.card := card_lt_card (hpairA.ssubset_of_ne (Ne.symm hA2))
    obtain ⟨t, htA, ht⟩ : ∃ t ∈ A, t ∉ ({x, y} : Finset V) := by
      by_contra q'; push Not at q'
      exact hA2 (Subset.antisymm q' hpairA)
    refine absurd (hmin {x, y} ⟨⟨x, by simp⟩, ⟨t, by simp only [mem_sdiff]; exact ⟨hAS htA, ht⟩⟩,
      hpairA.trans hAS, ?_⟩) (by omega)
    intro u hu v hv e
    simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at hu hv
    rcases hu with rfl | rfl
    · have hv' := (hNA u hx v e).resolve_right (by simpa using hv.1)
      exact hv.2.2 (q u y v hx hy hv' exy e).symm
    · have hv' := (hNA u hy v e).resolve_right (by simpa using hv.1)
      exact hv.2.1 (q u x v hy hx hv' exy.symm e).symm
  obtain ⟨u, v, w, hu, hv, hw, e1, e2, hvw⟩ := hz
  have h3A : 3 ≤ A.card := by
    rw [← card_eq_three.mpr ⟨u, v, w, e1.ne, e2.ne, hvw, rfl⟩]
    apply card_le_card
    intro t ht; simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have h4A : m₀ ≤ A.card := by
    rcases hm₀ with rfl | ⟨rfl, c0, c1, c2⟩
    · exact h3A
    by_contra h4
    have hA3 : A.card = 3 := by omega
    have hAe : ({u, v, w} : Finset V) = A := by
      apply eq_of_subset_of_card_le
      · intro t ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      · rw [hA3, card_eq_three.mpr ⟨u, v, w, e1.ne, e2.ne, hvw, rfl⟩]
    have hsub : (nb G u ∪ (nb G v ∪ nb G w)) \ A ⊆ S := by
      intro t ht
      simp only [mem_sdiff, mem_union, mem_nb] at ht
      rcases ht.1 with h | h | h
      · exact (hNA u hu t h).resolve_left ht.2
      · exact (hNA v hv t h).resolve_left ht.2
      · exact (hNA w hw t h).resolve_left ht.2
    have d1 := card_le_card hsub
    have d2 := le_card_sdiff A (nb G u ∪ (nb G v ∪ nb G w))
    have d3 := card_union_add_card_inter (nb G v) (nb G w)
    rw [reg, reg] at d3
    by_cases e3 : G.Adj v w
    · rw [adj v w e3] at d3
      obtain ⟨t, t1, t2⟩ := triangle reg adj two c0 c1 c2 (w := w) e1
      have d4 : (nb G v ∪ nb G w).card + 1 ≤ (nb G u ∪ (nb G v ∪ nb G w)).card := by
        rw [← card_insert_of_notMem t2]
        exact card_le_card (insert_subset (by simp [t1]) subset_union_right)
      omega
    · have d5 := two v w hvw e3
      have d6 := card_union_add_card_inter (nb G u) (nb G v ∪ nb G w)
      have d7 : (nb G u ∩ (nb G v ∪ nb G w)).card ≤ a + a := by
        rw [inter_union_distrib_left]
        refine (card_union_le _ _).trans ?_
        rw [adj u v e1, adj u w e2]
      rw [reg] at d6
      omega
  have hbig := three reg adj two hNA hu hv hw e1 e2 hvw
  have dAB : Disjoint A B := disjoint_sdiff
  have dS : ∀ X : Finset V, X ⊆ Sᶜ → Disjoint X S := fun X hX =>
    disjoint_left.mpr fun t h1 h2 => by simpa [h2] using hX h1
  -- finish with whichever part has small average inner degree
  have finish : ∀ X : Finset V, X ⊆ Sᶜ → A.card ≤ X.card →
      (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ X ∨ y ∈ S) →
      (∑ x ∈ X, (deg G X x : ℝ)) / X.card ≤ θ → False := by
    intro X hXS hAX hNX hδ
    have hXn : X.Nonempty := card_pos.mp (by omega)
    have hm : (0 : ℝ) < X.card := by exact_mod_cast hXn.card_pos
    obtain ⟨hpos, mo⟩ := moment reg adj two (dS X hXS) hNX hXn
    set δ := (∑ x ∈ X, (deg G X x : ℝ)) / X.card with hδd
    have d0 : 0 ≤ δ := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) hm.le
    have d1 : δ ≤ X.card - 1 := by
      rw [hδd, div_le_iff₀ hm]
      have : ∀ x ∈ X, (deg G X x : ℝ) ≤ X.card - 1 := by
        intro x hx
        have h : (deg G X x) + 1 ≤ X.card := by
          rw [deg, ← card_insert_of_notMem (show x ∉ X ∩ nb G x by simp)]
          exact card_le_card (insert_subset hx inter_subset_left)
        have : (deg G X x : ℝ) + 1 ≤ X.card := by exact_mod_cast h
        linarith
      refine (sum_le_sum this).trans (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul]; ring
    have t := test X.card (by omega) (by omega) δ d0 hδ d1
    have hs' : (S.card : ℝ) ≤ ((2 * k - 3 - a : ℕ) : ℝ) := by exact_mod_cast hs
    exact absurd (mo.trans (mul_le_mul_of_nonneg_right hs' hpos)) (not_le.mpr t)
  rcases one_small hθ ⟨x, hx⟩ hB dAB hAB with h | h
  · exact finish A hAS le_rfl hNA h
  · exact finish B hBS hcard hNB h

/-- **The general test.**  `G` is `k`-regular, adjacent vertices have `a` common neighbours, other
pairs at most `c`, and the second eigenvalue is at most `θ`.  If the displayed inequality holds for
every size `m` with `3 k ≤ m + (2 k - 3 - a) + 2 a + max a c` and `m ≥ 3`, and every real
`0 ≤ δ ≤ min(θ, m - 1)`, then every edge cut set has at least `2 k - 2 - a` vertices, the number of
neighbours of an edge. -/
theorem edge_cut {k a c : ℕ} {θ : ℝ} (reg : ∀ x, (nb G x).card = k)
    (adj : ∀ x y, G.Adj x y → (nb G x ∩ nb G y).card = a)
    (two : ∀ x y, x ≠ y → ¬ G.Adj x y → (nb G x ∩ nb G y).card ≤ c)
    (hθ : SecondLE G θ)
    (test : ∀ m : ℕ, 3 ≤ m → 3 * k ≤ m + (2 * k - 3 - a) + 2 * a + max a c →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ θ → δ ≤ m - 1 →
      ((2 * k - 3 - a : ℕ) : ℝ) * (k + δ * (a - c) - δ ^ 2 + (m - 1) * c) < m * (k - δ) ^ 2)
    {S : Finset V} (hS : IsEdgeCut G S) : 2 * k - 2 - a ≤ S.card :=
  edge_cut' reg adj two hθ (Or.inl rfl) test hS

end Covers
