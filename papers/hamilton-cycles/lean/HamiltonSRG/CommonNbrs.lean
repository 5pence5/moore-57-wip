import HamiltonSRG.Final

/-! # Few common neighbours are enough for a Hamilton cycle

No strong regularity, no regularity, and in `isHamiltonian_of_common_le` no assumption on
connectivity. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d μ b : ℕ}

/-! ### A cycle exists -/

theorem exists_cycle_of_two_le [Nonempty V] (h : ∀ x, 2 ≤ G.degree x) : ∃ c L, Long G c L := by
  classical
  let P : ℕ → Prop := fun m => ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = m
  have bd : ∀ m, P m → m ≤ Fintype.card V := by
    rintro m ⟨l, n, _, rfl⟩; exact n.length_le_card
  have h1 : P 1 := ⟨[Classical.arbitrary V], by simp, by simp, rfl⟩
  obtain ⟨l, n, ch, hl⟩ := Nat.findGreatest_spec (P := P) (bd _ h1) h1
  have mx := fun m (hm : P m) => Nat.le_findGreatest (P := P) (bd _ hm) hm
  rw [← hl] at mx
  have l1 := mx 1 h1
  obtain ⟨a, r, rfl⟩ : ∃ a r, l = a :: r := by
    cases l with
    | nil => simp at l1
    | cons a r => exact ⟨a, r, rfl⟩
  have inl : ∀ z, G.Adj a z → z ∈ a :: r := fun z e => by
    by_contra hz
    have := mx _ ⟨z :: a :: r, List.nodup_cons.2 ⟨hz, n⟩,
      List.isChain_cons_cons.2 ⟨e.symm, ch⟩, rfl⟩
    simp at this
  obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.1 (by rw [G.card_neighborFinset_eq_degree]; exact h a :
    1 < #(G.neighborFinset a))
  rw [mem_neighborFinset] at hp hq
  have key : ∃ i, ∃ hi : i < (a :: r).length, 2 ≤ i ∧ G.Adj (a :: r)[i] a := by
    obtain ⟨i, hi, ei⟩ := List.getElem_of_mem (inl p hp)
    obtain ⟨j, hj, ej⟩ := List.getElem_of_mem (inl q hq)
    have i0 : i ≠ 0 := fun e => by subst e; simp at ei; exact hp.ne ei
    have j0 : j ≠ 0 := fun e => by subst e; simp at ej; exact hq.ne ej
    have ij : i ≠ j := fun e => by subst e; exact pq (ei.symm.trans ej)
    by_cases i2 : 2 ≤ i
    · exact ⟨i, hi, i2, by rw [ei]; exact hp.symm⟩
    · exact ⟨j, hj, by omega, by rw [ej]; exact hq.symm⟩
  obtain ⟨i, hi, i2, e⟩ := key
  refine exists_long (l := (a :: r).take (i + 1)) (a := a) (b := (a :: r)[i])
    (n.sublist (List.take_sublist _ _)) (by rw [List.length_take]; omega) ⟨ch.take _, by simp, ?_⟩ e
  rw [List.getLast?_eq_getElem?, List.length_take, min_eq_left (by omega), Nat.add_sub_cancel,
    List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hi]

/-! ### The inequality -/

section
variable (m : Miss G b) (hd : ∀ x, d ≤ G.degree x)

theorem sum_A : ∑ x, (#(m.A x) : ℝ) = ∑ i, (G.degree (m.s i) : ℝ) := by
  have e : ∀ x, (#(m.A x) : ℝ) = ∑ i, if G.Adj (m.s i) x then (1 : ℝ) else 0 := fun x => by
    rw [Miss.A, card_filter]; push_cast; rfl
  simp only [e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]; push_cast; rfl

/-- With weights that are never positive, fewer common neighbours only help. -/
theorem pairs_le (hμ : ∀ x z, x ≠ z → ¬ G.Adj x z →
    #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ) (F : Fin b → Fin b → ℝ)
    (F0 : ∀ i j, F i j ≤ 0) : μ * ∑ i, ∑ j, (if i = j then 0 else F i j) ≤
      ∑ x, ∑ i ∈ m.A x, ∑ j ∈ m.A x, (if i = j then 0 else F i j) := by
  have e : ∀ x, ∑ i ∈ m.A x, ∑ j ∈ m.A x, (if i = j then 0 else F i j) =
      ∑ i, ∑ j, (if i = j then 0 else F i j) *
        (if G.Adj (m.s i) x ∧ G.Adj (m.s j) x then 1 else 0) := fun x => by
    rw [Miss.A, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      simp [h]
    · simp [h]
  simp only [e]
  rw [mul_sum, sum_comm (s := (univ : Finset V))]
  apply sum_le_sum
  intro i _
  rw [mul_sum, sum_comm (s := (univ : Finset V))]
  apply sum_le_sum
  intro j _
  rw [← mul_sum]
  by_cases h : i = j
  · simp [h]
  · rw [ite_eq_right h, mul_comm]
    refine mul_le_mul_of_nonpos_left ?_ (F0 i j)
    rw [sum_boole, Nat.cast_le]
    refine le_trans (card_le_card fun y hy => ?_) (hμ _ _ (m.s_inj.ne h) (m.indep i j))
    simpa using hy

include m hd in
/-- **What a missed vertex costs**, for minimum degree `d` and at most `μ` common neighbours of
any two vertices that are not joined. -/
theorem Miss.few (hμ : ∀ x z, x ≠ z → ¬ G.Adj x z →
    #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ) (hv : 2 ≤ Fintype.card V) :
    3 * (d : ℝ) ^ 2 * b ^ 2 ≤
      ((Fintype.card V : ℝ) - 1) * (3 * d * b + μ * ((2 * b - 1) * (b - 1))) := by
  have v1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hv
    linarith
  set N : ℝ := (Fintype.card V : ℝ) - 1 with hN
  have bb : (0 : ℝ) ≤ μ * ((2 * b - 1) * (b - 1)) := by
    refine mul_nonneg (by positivity) ?_
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; norm_num
    · have : (1 : ℝ) ≤ b := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  set t : ℝ := d * b / N with ht
  have tN : t * N = d * b := by rw [ht]; field_simp
  have t0 : 0 ≤ t := by positivity
  by_cases th : t < 1 / 2
  · have : (d : ℝ) * b ≤ N := by nlinarith
    have h := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3 * d * b)
    have := mul_nonneg v1.le bb
    nlinarith
  push Not at th
  have c := m.cut_count (3 * t / 2 - 3 / 4) (3 / 4) 1 (3 / 8 * t ^ 2) (3 / 4 * t ^ 2)
    (by positivity) (by linarith)
    (fun x w _ _ _ => by nlinarith [sq_nonneg (2 * ((x : ℝ) + w) - 3 * t), sq_nonneg ((x : ℝ) - w)])
    (fun d _ => by nlinarith [sq_nonneg ((d : ℝ) - t)])
  have s1 : (d : ℝ) * b ≤ ∑ x, (#(m.A x) : ℝ) := by
    rw [sum_A]
    calc (d : ℝ) * b = ∑ i : Fin b, (d : ℝ) := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun i _ => by exact_mod_cast hd _
  let F : Fin b → Fin b → ℝ := fun i j =>
    -(3 / 4) * 1 + (if (i : ℕ) < b / 2 ∧ ¬ (j : ℕ) < b / 2 then 1 else 0) * (1 / 2) +
      (if (j : ℕ) < b / 2 ∧ ¬ (i : ℕ) < b / 2 then 1 else 0) * (1 / 2)
  have FA : ∀ A : Finset (Fin b), ∑ i ∈ A, ∑ j ∈ A, (if i = j then 0 else F i j) =
      -(3 / 4) * (#A * (#A - 1)) + #(lft A) * #(rgt A) := fun A => by
    have e : ∀ i j, (if i = j then 0 else F i j) = -(3 / 4) * (if i = j then (0 : ℝ) else 1) +
        (if i = j then (0 : ℝ) else if (i : ℕ) < b / 2 ∧ ¬ (j : ℕ) < b / 2 then 1 else 0) * (1 / 2) +
        (if j = i then (0 : ℝ) else if (j : ℕ) < b / 2 ∧ ¬ (i : ℕ) < b / 2 then 1 else 0) * (1 / 2) :=
      fun i j => by
        by_cases h : i = j
        · simp [h]
        · simp only [F, h, Ne.symm h, ite_false]
    simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [pairs_one, pairs_cut, sum_comm, pairs_cut]; ring
  have s2 := pairs_le m hμ F fun i j => by
    simp only [F]
    by_cases p : (i : ℕ) < b / 2 <;> by_cases q : (j : ℕ) < b / 2 <;> norm_num [p, q]
  simp only [FA] at s2
  rw [card_cut, card_univ, Fintype.card_fin] at s2
  have hh : ((b : ℝ) ^ 2 - 1) / 4 ≤ (b / 2 : ℕ) * (b - (b / 2 : ℕ)) := by
    obtain ⟨c, hc⟩ := Nat.even_or_odd' b
    have e : b / 2 = c := by omega
    rw [e]
    rcases hc with hc | hc
    · have : (b : ℝ) = 2 * c := by exact_mod_cast hc
      rw [this]; nlinarith
    · have : (b : ℝ) = 2 * c + 1 := by exact_mod_cast hc
      rw [this]; nlinarith
  have hh := mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ μ)
  have s1' := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 3 * t / 2 - 3 / 4)
  have e : ∑ x, ((3 * t / 2 - 3 / 4) * (#(m.A x) : ℝ) - 3 / 4 * (#(m.A x) * (#(m.A x) - 1)) +
      1 * (#(lft (m.A x)) * #(rgt (m.A x)))) = (3 * t / 2 - 3 / 4) * ∑ x, (#(m.A x) : ℝ) +
      ∑ x, (-(3 / 4) * ((#(m.A x) : ℝ) * (#(m.A x) - 1)) + #(lft (m.A x)) * #(rgt (m.A x))) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [e, ← hN] at c
  have e1 : t ^ 2 * N = t * (d * b) := by rw [pow_two, mul_assoc, tN]
  have c' : 3 * t * (d * b) ≤ 3 * d * b + μ * ((2 * b - 1) * (b - 1)) := by nlinarith
  have := mul_le_mul_of_nonneg_right c' v1.le
  calc _ = 3 * t * (d * b) * N := by linear_combination (-3 * ((d : ℝ) * b)) * tN
    _ ≤ _ := this
    _ = _ := by ring
end

/-! ### Every cut is large enough -/

/-- A set `X` whose neighbours all lie in `X ∪ T`. -/
theorem side_count (hd : ∀ x, d ≤ G.degree x)
    (hμ : ∀ x z, x ≠ z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ) (X M : Finset V)
    (hX : X.Nonempty) (h : ∀ x ∈ X, G.neighborFinset x ⊆ M) :
    (d : ℝ) ^ 2 * #X ≤ #M * (d + μ * (#X - 1)) := by
  let f : V → ℝ := fun z => ∑ x ∈ X, if G.Adj x z then 1 else 0
  have s1 : ∑ z ∈ M, f z = ∑ x ∈ X, (G.degree x : ℝ) := by
    simp only [f]; rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_boole, ← G.card_neighborFinset_eq_degree]
    congr 2; ext z; simp only [mem_filter, mem_neighborFinset]
    exact ⟨fun a => a.2, fun a => ⟨h x hx ((G.mem_neighborFinset _ _).2 a), a⟩⟩
  have s2 : ∑ z ∈ M, f z ^ 2 ≤ ∑ x ∈ X, (G.degree x : ℝ) + μ * (#X * (#X - 1)) := by
    have e : ∑ z ∈ M, f z ^ 2 = ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ M,
        if G.Adj x z ∧ G.Adj y z then (1 : ℝ) else 0 := by
      simp only [f, pow_two, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      by_cases a : G.Adj x z <;> by_cases b : G.Adj y z <;> simp [a, b]
    rw [e]
    have row : ∀ x ∈ X, ∑ y ∈ X, ∑ z ∈ M, (if G.Adj x z ∧ G.Adj y z then (1 : ℝ) else 0) ≤
        G.degree x + μ * (#X - 1) := fun x hx => by
      rw [← add_sum_erase _ _ hx]
      refine add_le_add ?_ ?_
      · rw [sum_boole, ← G.card_neighborFinset_eq_degree, Nat.cast_le]
        exact card_le_card fun z hz => by simpa using (mem_filter.1 hz).2
      · have : ∑ y ∈ X.erase x, ∑ z ∈ M, (if G.Adj x z ∧ G.Adj y z then (1 : ℝ) else 0) ≤
            ∑ y ∈ X.erase x, (μ : ℝ) := by
          apply sum_le_sum
          intro y hy
          rw [sum_boole, Nat.cast_le]
          refine le_trans (card_le_card fun z hz => ?_) (hμ x y (ne_of_mem_erase hy).symm)
          simpa using (mem_filter.1 hz).2
        rw [sum_const, card_erase_of_mem hx, nsmul_eq_mul, Nat.cast_sub (card_pos.2 hX)] at this
        push_cast at this; linarith
    refine (sum_le_sum row).trans_eq ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have cs := sq_sum_le_card_mul_sum_sq (s := M) (f := f)
  rw [s1] at cs
  set D := ∑ x ∈ X, (G.degree x : ℝ) with hD
  have D1 : (d : ℝ) * #X ≤ D := by
    rw [hD, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => by exact_mod_cast hd x
  have x1 : (1 : ℝ) ≤ #X := by exact_mod_cast card_pos.2 hX
  have cs := cs.trans (mul_le_mul_of_nonneg_left s2 (by positivity))
  have p0 : (0 : ℝ) ≤ #M * (μ * (#X * (#X - 1))) := by
    have : (0 : ℝ) ≤ #X - 1 := by linarith
    positivity
  have key : ((d : ℝ) * #X) ^ 2 ≤ #M * (d * #X + μ * (#X * (#X - 1))) := by
    have d0 : (0 : ℝ) ≤ d * #X := by positivity
    by_cases q : (#M : ℝ) ≤ d * #X + D
    · nlinarith [mul_nonneg (sub_nonneg.2 D1) (sub_nonneg.2 q)]
    · push Not at q
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : (d : ℝ) * #X ≤ #M) d0]
  have : (#X : ℝ) * (d ^ 2 * #X) ≤ #X * (#M * (d + μ * (#X - 1))) := by nlinarith
  exact le_of_mul_le_mul_left this (by linarith)

/-- A missed vertex leaves at least `2d+1` vertices. -/
theorem Miss.size (m : Miss G b) (hd : ∀ x, d ≤ G.degree x) : 2 * d + 1 ≤ Fintype.card V := by
  classical
  let H : Finset V := univ.filter m.H
  let S : Finset V := univ.image m.s
  have cS : #S = b := by simp [S, card_image_of_injective _ m.s_inj]
  have HK : d + 1 ≤ #H + b := by
    have : insert m.h (G.neighborFinset m.h) ⊆ H ∪ univ.image m.a := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · simp [H, m.hH]
      · rcases m.nbr _ _ m.hH ((G.mem_neighborFinset _ _).1 hx) with h | ⟨i, h⟩
        · simp [H, h]
        · simp [h]
    have := (card_le_card this).trans (card_union_le _ _)
    rw [card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree] at this
    have : #(univ.image m.a) ≤ b := card_image_le.trans (by simp)
    have := hd m.h
    omega
  have SH : Disjoint S H := disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    obtain ⟨t, ht, e⟩ := m.s_on i
    exact m.off _ (mem_filter.1 hx').2 t ht e
  have cc := card_add_card_compl (S ∪ H)
  rw [card_union_of_disjoint SH, cS] at cc
  rcases Nat.eq_zero_or_pos b with b0 | b0
  · -- nothing of `H` is joined to the rest
    have : insert (m.y 0) (G.neighborFinset (m.y 0)) ⊆ (S ∪ H)ᶜ := by
      have S0 : S = ∅ := by rw [← card_eq_zero, cS, b0]
      have y0 : ¬ m.H (m.y 0) := fun h => m.off _ h 0 m.Lpos rfl
      intro x hx
      rw [S0, empty_union, mem_compl]
      intro hx'
      have hx' := (mem_filter.1 hx').2
      rcases mem_insert.1 hx with rfl | hx
      · exact y0 hx'
      · rcases m.nbr _ _ hx' ((G.mem_neighborFinset _ _).1 hx).symm with h | ⟨i, h⟩
        · exact y0 h
        · exact absurd i.2 (by omega)
    have := card_le_card this
    rw [card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree] at this
    have := hd (m.y 0)
    omega
  · have : G.neighborFinset (m.s ⟨0, b0⟩) ⊆ (S ∪ H)ᶜ := fun x hx => by
      rw [mem_neighborFinset] at hx
      simp only [mem_compl, mem_union, not_or]
      refine ⟨fun h => ?_, fun h => m.sH _ x (mem_filter.1 h).2 hx⟩
      obtain ⟨j, _, rfl⟩ := mem_image.1 h
      exact m.indep _ _ hx
    have := card_le_card this
    rw [G.card_neighborFinset_eq_degree] at this
    have := hd (m.s ⟨0, b0⟩)
    omega

/-- The cut between the part `H` and the rest, and its two sides. -/
theorem Miss.cut_sides (m : Miss G b) : ∃ H K R : Finset V, H.Nonempty ∧ R.Nonempty ∧ #K ≤ b ∧
    Disjoint H K ∧ Disjoint R K ∧ R = (H ∪ K)ᶜ ∧ #H + #K + #R = Fintype.card V ∧
    (∀ x ∈ H, G.neighborFinset x ⊆ H ∪ K) ∧ (∀ x ∈ R, G.neighborFinset x ⊆ R ∪ K) := by
  classical
  let H : Finset V := univ.filter m.H
  let K : Finset V := univ.image m.a
  have HN : ∀ y ∈ H, G.neighborFinset y ⊆ H ∪ K := fun y hy z hz => by
    rcases m.nbr _ _ (mem_filter.1 hy).2 ((G.mem_neighborFinset _ _).1 hz) with h | ⟨i, h⟩
    · simp [H, h]
    · simp [K, h]
  have HK : Disjoint H K := disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx'
    obtain ⟨t, ht, e⟩ := m.a_on i
    exact m.off _ (mem_filter.1 hx).2 t ht e
  refine ⟨H, K, (H ∪ K)ᶜ, ⟨m.h, by simp [H, m.hH]⟩, ?_, card_image_le.trans (by simp), HK,
    disjoint_left.2 fun x hx hx' => (mem_compl.1 hx) (mem_union_right _ hx'), rfl, ?_, HN, ?_⟩
  · rcases Nat.eq_zero_or_pos b with b0 | b0
    · refine ⟨m.y 0, ?_⟩
      simp only [mem_compl, mem_union, not_or]
      refine ⟨fun h => m.off _ (mem_filter.1 h).2 0 m.Lpos rfl, fun h => ?_⟩
      obtain ⟨i, _, _⟩ := mem_image.1 h
      exact absurd i.2 (by omega)
    · refine ⟨m.s ⟨0, b0⟩, ?_⟩
      simp only [mem_compl, mem_union, not_or]
      constructor
      · intro h
        obtain ⟨t, ht, e⟩ := m.s_on ⟨0, b0⟩
        exact m.off _ (mem_filter.1 h).2 t ht e
      · intro h
        obtain ⟨i, _, e⟩ := mem_image.1 h
        exact m.sa _ i e.symm
  · rw [← card_union_of_disjoint HK, card_add_card_compl]
  · intro y hy z hz
    rw [mem_union]
    by_cases zK : z ∈ K
    · exact Or.inr zK
    · left
      rw [mem_compl, mem_union, not_or]
      refine ⟨fun zH => ?_, zK⟩
      exact (mem_compl.1 hy) (HN z zH (by rw [mem_neighborFinset] at hz ⊢; exact hz.symm))

/-- The arithmetic behind `cut_large`. Here `e = d - μ`, and `p` is the size of one side together
with the cut. -/
theorem cut_arith {μ e N p x : ℝ} (μ1 : 1 ≤ μ) (e2 : 2 ≤ e) (N2 : 2 * (μ + e) ≤ N)
    (hN : (2 * μ + 3) * N = 3 * (μ + e) ^ 2) (p1 : μ + e + 1 ≤ p) (p2 : 2 * p ≤ N + 1 + e)
    (hx : p - e ≤ x) : p * (μ + e + μ * (x - 1)) < (μ + e) ^ 2 * x := by
  -- positive at both ends of the range of `p`
  have g1 : 0 < (μ + 1) * ((μ + e) ^ 2 - μ * (μ + e + 1)) - (μ + e + 1) * e := by
    nlinarith [mul_nonneg (sub_nonneg.2 μ1) (sub_nonneg.2 e2),
      mul_nonneg (mul_nonneg (sub_nonneg.2 μ1) (sub_nonneg.2 e2)) (by linarith : (0 : ℝ) ≤ μ + e)]
  have g2 : 0 < (N + 1 - e) * (2 * (μ + e) ^ 2 - μ * (N + 1 + e)) - 2 * e * (N + 1 + e) := by
    obtain ⟨y, hy⟩ : ∃ y, y = N - 2 * (μ + e) := ⟨_, rfl⟩
    have y0 : 0 ≤ y := by linarith
    have Ne : N = 2 * (μ + e) + y := by linarith
    have a : 2 * (μ + e) ^ 2 - μ * (N + 1 + e) =
        (μ ^ 2 + e ^ 2) / 2 + 2 * μ + 3 * e + 3 / 2 * y := by
      linear_combination (-1 / 2) * hN + (3 / 2) * Ne
    rw [a, Ne]
    have b1 : 0 < (2 * μ + e + 1) * ((μ ^ 2 + e ^ 2) / 2 + 2 * μ + 3 * e) -
        2 * e * (2 * μ + 3 * e + 1) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ e) (sq_nonneg (e - 5 / 2)),
        mul_nonneg (sub_nonneg.2 μ1) (sq_nonneg e), mul_nonneg (sub_nonneg.2 μ1) (by linarith : (0 : ℝ) ≤ e),
        mul_nonneg (mul_nonneg (sub_nonneg.2 μ1) (by linarith : (0 : ℝ) ≤ e)) (by linarith : (0 : ℝ) ≤ μ),
        pow_pos (by linarith : (0 : ℝ) < μ) 3, pow_pos (by linarith : (0 : ℝ) < μ) 2]
    have b2 : 0 ≤ y * ((μ ^ 2 + e ^ 2) / 2 + 2 * μ + 3 * e + 3 / 2 * (2 * μ + e + 1) - 2 * e +
        3 / 2 * y) := by
      refine mul_nonneg y0 ?_
      have := sq_nonneg μ; have := sq_nonneg e
      linarith
    nlinarith
  -- and concave in between
  have lin : 0 < (p - e) * ((μ + e) ^ 2 - μ * p) - p * e := by
    set A := (μ + 1) * ((μ + e) ^ 2 - μ * (μ + e + 1)) - (μ + e + 1) * e with hA
    set B := (N + 1 - e) * (2 * (μ + e) ^ 2 - μ * (N + 1 + e)) - 2 * e * (N + 1 + e) with hB
    have w0 : 0 < (N + 1 + e) / 2 - (μ + e + 1) := by linarith
    have q1 : 0 ≤ p - (μ + e + 1) := by linarith
    have q2 : 0 ≤ (N + 1 + e) / 2 - p := by linarith
    have id : ((N + 1 + e) / 2 - (μ + e + 1)) * ((p - e) * ((μ + e) ^ 2 - μ * p) - p * e) =
        ((N + 1 + e) / 2 - p) * A + (p - (μ + e + 1)) * (B / 4) +
        ((N + 1 + e) / 2 - (μ + e + 1)) * (μ * ((p - (μ + e + 1)) * ((N + 1 + e) / 2 - p))) := by
      rw [hA, hB]; ring
    have t1 := mul_nonneg q2 g1.le
    have t2 := mul_nonneg q1 (by linarith : 0 ≤ B / 4)
    have t3 := mul_nonneg w0.le (mul_nonneg (by linarith : (0 : ℝ) ≤ μ) (mul_nonneg q1 q2))
    have t4 : 0 < ((N + 1 + e) / 2 - p) * A + (p - (μ + e + 1)) * (B / 4) := by
      rcases eq_or_lt_of_le q2 with h | h
      · have : 0 < p - (μ + e + 1) := by linarith
        have := mul_pos this (by linarith : 0 < B / 4)
        linarith
      · have := mul_pos h g1
        linarith
    exact (mul_pos_iff_of_pos_left w0).1 (by linarith)
  have P : 0 < (μ + e) ^ 2 - μ * p := by
    by_contra h
    push Not at h
    have h1 : (p - e) * ((μ + e) ^ 2 - μ * p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    have : 0 ≤ p * e := mul_nonneg (by linarith) (by linarith)
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hx P.le]

/-- The part `H` has more than `d - μ` neighbours on the cycle. -/
theorem Miss.cut_large (m : Miss G b) (hd : ∀ x, d ≤ G.degree x)
    (hμ : ∀ x z, x ≠ z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ) (μ1 : 1 ≤ μ)
    (hv : 3 ≤ Fintype.card V) (h : (2 * μ + 3) * (Fintype.card V - 1) ≤ 3 * d ^ 2) :
    3 * d ≥ 4 * μ + 6 ∧ d + 1 ≤ b + μ := by
  classical
  have sz := m.size hd
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 1 := ⟨Fintype.card V - 1, by omega⟩
  rw [hn, Nat.add_sub_cancel] at h
  have d1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; exfalso; have : 2 ≤ n := by omega
      nlinarith
    · exact h0
  have big : 4 * μ + 6 ≤ 3 * d := by
    have : d * (4 * μ + 6) ≤ d * (3 * d) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this d1
  refine ⟨big, ?_⟩
  by_contra hb
  push Not at hb
  obtain ⟨H, K, R, hH, hR, cK, dH, dR, eR, tot, NH, NR⟩ := m.cut_sides
  have side : ∀ X : Finset V, X.Nonempty → Disjoint X K → (∀ x ∈ X, G.neighborFinset x ⊆ X ∪ K) →
      2 * (#X + #K) ≤ Fintype.card V + #K → False := by
    intro X hX dX NX le
    have sc := side_count hd hμ X (X ∪ K) hX NX
    have p1 : d + 1 ≤ #X + #K := by
      obtain ⟨x, hx⟩ := hX
      have := card_le_card (insert_subset (mem_union_left K hx) (NX x hx))
      rw [card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree,
        card_union_of_disjoint dX] at this
      have := hd x; omega
    rw [card_union_of_disjoint dX] at sc
    have w : (0 : ℝ) < 2 * μ + 3 := by positivity
    have hR : (2 * (μ : ℝ) + 3) * n ≤ 3 * d ^ 2 := by exact_mod_cast h
    have nN : (n : ℝ) ≤ 3 * d ^ 2 / (2 * μ + 3) := by rw [le_div_iff₀ w]; linarith
    have bigR : (4 * (μ : ℝ) + 6) ≤ 3 * d := by exact_mod_cast big
    have μR : (1 : ℝ) ≤ μ := by exact_mod_cast μ1
    have le' : 2 * ((#X : ℝ) + #K) ≤ n + 1 + #K := by rw [hn] at le; exact_mod_cast le
    have Ke : (#K : ℝ) ≤ d - μ := by
      have : #K + μ ≤ d := by omega
      have : (#K : ℝ) + μ ≤ d := by exact_mod_cast this
      linarith
    have szR : 2 * (d : ℝ) ≤ n := by
      have : 2 * d ≤ n := by omega
      exact_mod_cast this
    have p1R : (d : ℝ) + 1 ≤ #X + #K := by exact_mod_cast p1
    have := cut_arith (μ := (μ : ℝ)) (e := d - μ) (N := 3 * d ^ 2 / (2 * μ + 3)) (p := #X + #K)
      (x := #X) μR (by linarith) (by linarith) (by field_simp; ring) (by linarith) (by linarith)
      (by linarith)
    rw [show (μ : ℝ) + (d - μ) = d by ring] at this
    push_cast at sc
    linarith
  rcases Nat.le_total #H #R with q | q
  · exact side H hH dH NH (by omega)
  · exact side R hR dR NR (by omega)

/-! ### The theorems -/

/-- **Few common neighbours give a Hamilton cycle.** If every vertex has degree at least `d`, any
two vertices have at most `μ` common neighbours, and `(2μ+3)(n-1) ≤ 3d²`, then `G` has a
Hamilton cycle. -/
theorem isHamiltonian_of_common_le (hv : 3 ≤ Fintype.card V) (hd : ∀ x, d ≤ G.degree x)
    (hμ : ∀ x z, x ≠ z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ)
    (h : (2 * μ + 3) * (Fintype.card V - 1) ≤ 3 * d ^ 2) : G.IsHamiltonian := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have d2 : 2 ≤ d := by
    by_contra q
    have : d ^ 2 ≤ 1 := by have : d ≤ 1 := by omega
                           nlinarith
    have : 3 * 2 ≤ (2 * μ + 3) * (Fintype.card V - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨c, L, hc⟩ := exists_cycle_of_two_le (G := G) fun x => d2.trans (hd x)
  refine hc.isHamiltonian fun x => ?_
  by_contra hx
  push Not at hx
  obtain ⟨b, ⟨m⟩⟩ := hc.exists_miss hx
  -- two neighbours of one vertex have a common neighbour
  have μ1 : 1 ≤ μ := by
    obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.1 (by
      rw [G.card_neighborFinset_eq_degree]; exact d2.trans (hd x) : 1 < #(G.neighborFinset x))
    rw [mem_neighborFinset] at hp hq
    exact (card_pos.2 ⟨x, by simp [hp.symm, hq.symm]⟩ : 0 < #(_ ∩ _)).trans_le (hμ p q pq)
  obtain ⟨big, hb⟩ := m.cut_large hd hμ μ1 hv h
  have few := m.few hd (fun x z ne _ => hμ x z ne) (by omega)
  have n0 : (2 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hv
    linarith
  have hR : (2 * (μ : ℝ) + 3) * ((Fintype.card V : ℝ) - 1) ≤ 3 * d ^ 2 := by
    have : (((2 * μ + 3) * (Fintype.card V - 1) : ℕ) : ℝ) ≤ ((3 * d ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
    push_cast at this; exact this
  have bR : (d : ℝ) + 1 ≤ b + μ := by exact_mod_cast hb
  have bigR : (4 * (μ : ℝ) + 6) ≤ 3 * d := by exact_mod_cast big
  have μ0 : (0 : ℝ) ≤ μ := by positivity
  have h1 := mul_le_mul_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ 2)
  have h2 : ((Fintype.card V : ℝ) - 1) * ((2 * μ + 3) * b ^ 2) ≤
      ((Fintype.card V : ℝ) - 1) * (3 * d * b + μ * ((2 * b - 1) * (b - 1))) := by linarith
  have h3 := le_of_mul_le_mul_left h2 (by linarith)
  have b0 : (0 : ℝ) ≤ b := by positivity
  have h4 := mul_nonneg b0 (by linarith : (0 : ℝ) ≤ b + μ - d - 1)
  nlinarith

/-- **The version with connectivity.** Only unjoined pairs are limited here. Removing fewer than
`κ` vertices never disconnects `G`. -/
theorem isHamiltonian_of_common_le_of_connected {κ : ℕ} (hv : 3 ≤ Fintype.card V)
    (hd : ∀ x, d ≤ G.degree x)
    (hκ : ∀ K : Finset V, ¬ (G.induce ((K : Set V)ᶜ)).Preconnected → κ ≤ #K)
    (hμ : ∀ x z, x ≠ z → ¬ G.Adj x z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ μ)
    (κd : κ ≤ d) (μd : μ ≤ d)
    (h : ((Fintype.card V : ℤ) - 1) * (3 * d * κ + μ * ((2 * κ - 1) * (κ - 1))) <
      3 * (d : ℤ) ^ 2 * κ ^ 2) : G.IsHamiltonian := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have n0 : (2 : ℤ) ≤ (Fintype.card V : ℤ) - 1 := by omega
  have κ1 : 1 ≤ κ := by
    by_contra q
    obtain rfl : κ = 0 := by omega
    have : (0 : ℤ) ≤ ((Fintype.card V : ℤ) - 1) * μ := mul_nonneg (by linarith) (by positivity)
    norm_num at h; linarith
  have d2 : 2 ≤ d := by
    by_contra q
    obtain rfl : d = 1 := by omega
    obtain rfl : κ = 1 := by omega
    norm_num at h; linarith
  obtain ⟨c, L, hc⟩ := exists_cycle_of_two_le (G := G) fun x => d2.trans (hd x)
  refine hc.isHamiltonian fun x => ?_
  by_contra hx
  push Not at hx
  obtain ⟨b, ⟨m⟩⟩ := hc.exists_miss hx
  have hb : κ ≤ b := by
    obtain ⟨H, K, R, ⟨x, hx⟩, ⟨y, hy⟩, cK, dH, dR, eR, tot, NH, NR⟩ := m.cut_sides
    refine (hκ K fun pc => ?_).trans cK
    have hR : ∀ z ∈ R, z ∉ H := fun z hz h => by
      rw [eR, mem_compl] at hz; exact hz (mem_union_left _ h)
    have xK : x ∈ ((K : Set V)ᶜ) := fun h => disjoint_left.1 dH hx h
    have yK : y ∈ ((K : Set V)ᶜ) := fun h => disjoint_left.1 dR hy h
    obtain ⟨w⟩ := pc ⟨x, xK⟩ ⟨y, yK⟩
    have stay : ∀ (p q : ((K : Set V)ᶜ : Set V)), (G.induce ((K : Set V)ᶜ)).Walk p q →
        p.1 ∈ H → q.1 ∈ H := by
      intro p q w
      induction w with
      | nil => exact id
      | cons a _ ih =>
        intro hp
        refine ih ((mem_union.1 (NH _ hp ((G.mem_neighborFinset _ _).2 a))).resolve_right ?_)
        rename_i v _ _; exact v.2
    exact hR y hy (stay _ _ w hx)
  have few := m.few hd hμ (by omega)
  have hR : ((Fintype.card V : ℝ) - 1) * (3 * d * κ + μ * ((2 * κ - 1) * (κ - 1))) <
      3 * (d : ℝ) ^ 2 * κ ^ 2 := by exact_mod_cast h
  have N0 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hv
    linarith
  have k0 : (0 : ℝ) < κ := by exact_mod_cast κ1
  have bR : (κ : ℝ) ≤ b := by exact_mod_cast hb
  have e0 : (0 : ℝ) ≤ d - μ := by have : (μ : ℝ) ≤ d := by exact_mod_cast μd
                                  linarith
  have h1 := mul_lt_mul_of_pos_left hR (by nlinarith : (0 : ℝ) < (b : ℝ) ^ 2)
  have h2 := mul_le_mul_of_nonneg_left few (by positivity : (0 : ℝ) ≤ (κ : ℝ) ^ 2)
  have h3 : (κ : ℝ) ^ 2 * (3 * d * b + μ * ((2 * b - 1) * (b - 1))) ≤
      b ^ 2 * (3 * d * κ + μ * ((2 * κ - 1) * (κ - 1))) := by
    have b0 : (0 : ℝ) ≤ b := by linarith
    have a1 := mul_nonneg (mul_nonneg e0 (mul_nonneg k0.le b0)) (sub_nonneg.2 bR)
    have a2 : (0 : ℝ) ≤ μ * ((b - κ) * (b + κ)) :=
      mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.2 bR) (by linarith))
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 N0.le
  linarith

/-- The case of a strongly regular graph, used for `μ ≥ 3` in `Main.lean`. -/
theorem Miss.main {v k l : ℕ} (m : Miss G b) (hs : G.IsSRGWith v k l μ) (hv : 2 ≤ v) :
    ((μ : ℝ) * (b ^ 2 - 1)) * (v - 1) ≤
      3 * ((k * b + μ * (b * (b - 1))) * (v - 1) - k ^ 2 * b ^ 2) := by
  have h := m.few (d := k) (fun x => (hs.regular.degree_eq x).ge)
    (fun x z ne na => (common_card_nat m hs ne na).le) (by rw [hs.card]; exact hv)
  rw [hs.card] at h
  linarith

/-- The 729-vertex graph with parameters (729,112,1,20), from its degree and common neighbours
alone; also after deleting up to nine edges at every vertex. -/
theorem isHamiltonian_729 (hv : Fintype.card V = 729) (hd : ∀ x, 103 ≤ G.degree x)
    (hμ : ∀ x z, x ≠ z → #(G.neighborFinset x ∩ G.neighborFinset z) ≤ 20) : G.IsHamiltonian :=
  isHamiltonian_of_common_le (by omega) hd hμ (by rw [hv]; norm_num)

end HamSRG

#print axioms HamSRG.isHamiltonian_of_common_le
#print axioms HamSRG.isHamiltonian_of_common_le_of_connected
