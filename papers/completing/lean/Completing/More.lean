import Completing.Fill

/-!
# Filling in more vertices, one at a time

If a vertex of `Q` has a whole-number row, it can be put back, and `Q` gets smaller. If no vertex of
`Q` has one, exact counts give a contradiction while `Q` has at most about `4k/3` vertices.
-/

namespace Finished

open Finset SimpleGraph Classical Matrix

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ} {Q : Finset V}

/-- `z` has a forced row, and it is a whole-number row -/
def Ready (G : SimpleGraph V) (k : ℕ) (Q : Finset V) (z : V) : Prop :=
  ∃ ℓ : V → ℚ, Inv G Q z ℓ ∧ ∀ y, IsZ (rw' G k Q z ℓ y)

theorem IsZ.neg {p : ℚ} : IsZ p → IsZ (-p) := by rintro ⟨m, rfl⟩; exact ⟨-m, by push_cast; rfl⟩

section
variable (hM : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) (hn : Fintype.card V = k ^ 2 + 1)
include hM hn

/-- **Putting one vertex back.** -/
theorem put_back {z : V} (hz : z ∈ Q) (hr : Ready G k Q z) : ∃ G' : SimpleGraph V,
    (∀ x, x ∉ Q.erase z → ∀ y, y ∉ Q.erase z → M G' k x y = 0) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (G'.Adj x y ↔ G.Adj x y) := by
  obtain ⟨ℓ, hl, hi⟩ := hr
  set n := rw' G k Q z ℓ with hndef
  have h1 : ∀ x, x ∉ Q → n x = a G z x := fun x hx => r1 hM hl hx
  have h2 : ∀ x, x ∉ Q → ∑ y, n y * BB G k Q y x + n x = 1 := fun x hx => r2 hM hz hl hx
  have h4 : ∑ y, n y * n y + n z = k := by
    have := r4 hM hn hz hl hl hz; rw [ite_eq_left rfl] at this; linarith
  obtain ⟨n0, n01⟩ := row01 hM hn hi (r3 hM hn hl) h4
  let G' : SimpleGraph V :=
    { Adj := fun x y => if x ∉ Q ∨ y ∉ Q then G.Adj x y else (x = z ∧ n y = 1) ∨ (y = z ∧ n x = 1)
      symm := ⟨fun x y h => by
        by_cases c : x ∉ Q ∨ y ∉ Q
        · rw [ite_eq_left c] at h; rw [ite_eq_left c.symm]; exact h.symm
        · rw [ite_eq_right c] at h; rw [ite_eq_right (fun c' => c c'.symm)]; exact h.symm⟩
      loopless := ⟨fun x h => by
        by_cases c : x ∉ Q ∨ x ∉ Q
        · rw [ite_eq_left c] at h; exact G.loopless.irrefl x h
        · rw [ite_eq_right c] at h
          rcases h with ⟨r, s⟩ | ⟨r, s⟩ <;> (subst r; rw [n0] at s; norm_num at s)⟩ }
  have A1 : ∀ x y, x ∉ Q ∨ y ∉ Q → (G'.Adj x y ↔ G.Adj x y) := fun x y c => by
    change (if x ∉ Q ∨ y ∉ Q then G.Adj x y else _) ↔ _
    rw [ite_eq_left c]
  have a1 : ∀ x y, x ∉ Q ∨ y ∉ Q → a G' x y = a G x y := fun x y c => by
    unfold a; simp only [A1 x y c]
  have a2 : ∀ y, (a G' z y : ℚ) = n y := fun y => by
    by_cases c : y ∈ Q
    · have : G'.Adj z y ↔ n y = 1 := by
        change (if z ∉ Q ∨ y ∉ Q then G.Adj z y else _) ↔ _
        rw [ite_eq_right (by tauto)]
        constructor
        · rintro (h | ⟨r, s⟩)
          · exact h.2
          · subst r; exact s
        · intro h; exact Or.inl ⟨rfl, h⟩
      unfold a; simp only [this]
      rcases n01 y with r | r <;> simp [r]
    · rw [a1 z y (Or.inr c), h1 y c]
  have b2 : ∀ y, y ∉ Q → M G' k z y = 0 := fun y hy => by
    have hne : z ≠ y := fun c => hy (c ▸ hz)
    have : ((M G' k z y : ℤ) : ℚ) = 0 := by
      unfold M; push_cast
      rw [ite_eq_right hne, a2 y, sum_congr rfl fun w _ => by
        rw [a2 w, a1 w y (Or.inr hy), ← BB_out (G := G) (k := k) (x := w) (Or.inr hy)]]
      linarith [h2 y hy]
    exact_mod_cast this
  refine ⟨G', fun x hx y hy => ?_, A1⟩
  have cs : ∀ x, x ∉ Q.erase z → x = z ∨ x ∉ Q := fun x hx => by
    by_contra c; push Not at c; exact hx (mem_erase.2 c)
  rcases cs x hx with rfl | hx' <;> rcases cs y hy with rfl | hy'
  · have : ((M G' k y y : ℤ) : ℚ) = 0 := by
      unfold M; push_cast
      rw [ite_eq_left rfl, a2 y, sum_congr rfl fun w _ => by rw [a2 w, a_symm G' w y, a2 w]]
      linarith
    exact_mod_cast this
  · exact b2 y hy'
  · rw [M_symm]; exact b2 x hx'
  · rw [← hM x hx' y hy']; unfold M
    rw [a1 x y (Or.inl hx'), sum_congr rfl fun w _ => by rw [a1 x w (Or.inl hx'), a1 w y (Or.inr hy')]]

end

/-! ### whole-number combinations -/

/-- `v` is, on `Q`, a whole-number combination of outside neighbourhoods -/
def InL (G : SimpleGraph V) (Q : Finset V) (v : V → ℚ) : Prop :=
  ∃ ℓ : V → ℚ, (∀ w, IsZ (ℓ w)) ∧ (∀ w ∈ Q, ℓ w = 0) ∧ ∀ y ∈ Q, ∑ w, (a G y w : ℚ) * ℓ w = v y

def dl (g y : V) : ℚ := if y = g then 1 else 0

theorem InL.comb {u v w : V → ℚ} (hu : InL G Q u) (hv : InL G Q v) (c d : ℤ)
    (h : ∀ y ∈ Q, w y = c * u y + d * v y) : InL G Q w := by
  obtain ⟨l, l1, l2, l3⟩ := hu
  obtain ⟨m, m1, m2, m3⟩ := hv
  refine ⟨fun x => c * l x + d * m x, fun x => ((IsZ.int c).mul (l1 x)).add ((IsZ.int d).mul (m1 x)),
    fun x hx => by beta_reduce; rw [l2 x hx, m2 x hx]; ring, fun y hy => ?_⟩
  rw [h y hy, ← l3 y hy, ← m3 y hy, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem InL.zero {v : V → ℚ} (h : ∀ y ∈ Q, v y = 0) : InL G Q v :=
  ⟨fun _ => 0, fun _ => IsZ.int 0, fun _ _ => rfl, fun y hy => by simp [h y hy]⟩

theorem InL.nbhd {x : V} (hx : x ∉ Q) : InL G Q fun y => (a G y x : ℚ) :=
  ⟨fun w => if w = x then 1 else 0, fun w => by beta_reduce; split_ifs; exacts [IsZ.int 1, IsZ.int 0],
    fun w hw => by beta_reduce; rw [ite_eq_right]; rintro rfl; exact hx hw, fun y _ => by simp⟩

/-- `z` and `g` are the only two vertices of `Q` seen by some outside vertex -/
def Two (G : SimpleGraph V) (Q : Finset V) (z g : V) : Prop :=
  ∃ x, x ∉ Q ∧ G.Adj z x ∧ G.Adj x g ∧ ∀ g' ∈ Q, G.Adj x g' → g' = z ∨ g' = g

theorem Two.inL {z g : V} (hne : z ≠ g) (h : Two G Q z g) : InL G Q fun y => dl z y + dl g y := by
  obtain ⟨x, hx, h1, h2, h3⟩ := h
  refine (InL.nbhd (G := G) hx).comb (InL.zero (v := fun _ => 0) fun _ _ => rfl) 1 0 fun y hy => ?_
  unfold dl
  by_cases c : y = z
  · subst c; simp [hne, a_adj G h1]
  · by_cases c' : y = g
    · subst c'; simp [c, a_adj G h2.symm]
    · have : ¬ G.Adj y x := fun r => by rcases h3 y hy r.symm with s | s <;> contradiction
      simp [c, c', a, this]

/-- vertices of `Q` that are not paired with `z` -/
noncomputable def NB (G : SimpleGraph V) (Q : Finset V) (z : V) : Finset V :=
  (Q.erase z).filter fun g => ¬ Two G Q z g

section
variable (hM : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) (hn : Fintype.card V = k ^ 2 + 1)
variable (hs : ∀ z ∈ Q, ∀ x, x ∉ Q → G.Adj z x → ∃ g ∈ Q, g ≠ z ∧ G.Adj x g)

/-- how many vertices of `Q` other than `z` the vertex `x` sees -/
noncomputable def see (G : SimpleGraph V) (Q : Finset V) (z x : V) : ℚ := ∑ g ∈ Q.erase z, (a G x g : ℚ)

theorem un_see {z : V} (hz : z ∈ Q) :
    un G Q z = (Q.card : ℚ) - 1 - ∑ x ∈ Qᶜ, (a G z x : ℚ) * see G Q z x := by
  unfold un see sh
  rw [sum_sub_distrib, sum_comm, sum_const, card_erase_of_mem hz]
  have : 1 ≤ Q.card := card_pos.2 ⟨z, hz⟩
  rw [nsmul_eq_mul, mul_one, Nat.cast_sub this]
  simp_rw [mul_sum]; push_cast; rfl

include hs in
theorem see_pos {z : V} (hz : z ∈ Q) {x : V} (hx : x ∉ Q) (h : G.Adj z x) : 1 ≤ see G Q z x := by
  obtain ⟨g, hg, c1, c2⟩ := hs z hz x hx h
  have := single_le_sum (f := fun g => (a G x g : ℚ)) (fun g _ => aq_nonneg x g) (mem_erase.2 ⟨c1, hg⟩)
  simp only [a_adj G c2] at this; unfold see; exact_mod_cast this

include hs in
theorem un_le {z : V} (hz : z ∈ Q) : un G Q z ≤ e G k Q z + (Q.card - (k + 1)) := by
  rw [un_see hz]
  have : o G Q z ≤ ∑ x ∈ Qᶜ, (a G z x : ℚ) * see G Q z x := by
    refine sum_le_sum fun x hx => ?_
    rcases aq (G := G) z x with c | c
    · simp [c]
    · rw [c, one_mul]; exact see_pos hs hz (mem_compl.1 hx) (aq_adj (by rw [c]; norm_num))
  unfold e; linarith

include hM hs in
/-- few vertices are not paired with `z` -/
theorem NB_le {z : V} (hz : z ∈ Q) :
    ((NB G Q z).card : ℚ) ≤ 2 * (Q.card - (k + 1)) + 1 + (e G k Q z * e G k Q z - un G Q z) := by
  let I : V → ℚ := fun x => if see G Q z x = 1 then 1 else 0
  have p1 : ∀ g ∈ Q.erase z, ∑ x ∈ Qᶜ, (a G z x : ℚ) * (I x * a G x g) ≤ if Two G Q z g then 1 else 0 := by
    intro g hg
    have hg' := mem_erase.1 hg
    have le1 : ∑ x ∈ Qᶜ, (a G z x : ℚ) * (I x * a G x g) ≤ sh G Q z g := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (aq_nonneg _ _)
      have := aq_nonneg (G := G) x g
      simp only [I]; split_ifs <;> linarith
    split_ifs with c
    · exact le1.trans (sh_le hM (Ne.symm hg'.1))
    · refine (sum_eq_zero fun x hx => ?_).le
      by_contra c1
      apply c
      have c2 := aq_adj (left_ne_zero_of_mul c1)
      have c3 := right_ne_zero_of_mul c1
      have c4 := aq_adj (right_ne_zero_of_mul c3)
      have c5 : see G Q z x = 1 := by
        by_contra r; exact left_ne_zero_of_mul c3 (by simp [I, r])
      refine ⟨x, mem_compl.1 hx, c2, c4, fun g' hg'' r => ?_⟩
      by_contra t; push Not at t
      have : ∑ y ∈ ({g, g'} : Finset V), (a G x y : ℚ) ≤ see G Q z x :=
        sum_le_sum_of_subset_of_nonneg (by
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hg
          · exact mem_erase.2 ⟨t.1, hg''⟩) fun y _ _ => aq_nonneg x y
      rw [sum_pair (Ne.symm t.2), a_adj G c4, a_adj G r, c5] at this
      norm_num at this
  have p2 := sum_le_sum p1
  rw [sum_comm] at p2
  have p3 : ∑ x ∈ Qᶜ, (a G z x : ℚ) * (2 - see G Q z x)
      ≤ ∑ x ∈ Qᶜ, ∑ g ∈ Q.erase z, (a G z x : ℚ) * (I x * a G x g) := by
    refine sum_le_sum fun x hx => ?_
    rw [← mul_sum, ← mul_sum]
    change _ ≤ (a G z x : ℚ) * (I x * see G Q z x)
    rcases aq (G := G) z x with c | c
    · simp [c]
    · rw [c, one_mul, one_mul]
      have q1 := see_pos hs hz (mem_compl.1 hx) (aq_adj (by rw [c]; norm_num))
      by_cases q2 : see G Q z x = 1
      · simp [I, q2]; norm_num
      · obtain ⟨m, hm⟩ : IsZ (see G Q z x) := IsZ.sum _ _ fun _ _ => IsZ.int _
        rw [hm] at q1 q2
        have q3 : (1 : ℤ) ≤ m := by exact_mod_cast q1
        have q4 : m ≠ 1 := fun r => q2 (by rw [r]; rfl)
        have q5 : (2 : ℤ) ≤ m := by lia
        have q6 : (2 : ℚ) ≤ m := by exact_mod_cast q5
        have : I x = 0 := by simp only [I]; rw [ite_eq_right (by rw [hm]; exact q2)]
        rw [this, hm, zero_mul]; linarith
  have p4 : ((NB G Q z).card : ℚ) + ∑ g ∈ Q.erase z, (if Two G Q z g then (1 : ℚ) else 0) = Q.card - 1 := by
    have : 1 ≤ Q.card := card_pos.2 ⟨z, hz⟩
    rw [sum_boole]
    have h := card_filter_add_card_filter_not (s := Q.erase z) (fun g => Two G Q z g)
    rw [card_erase_of_mem hz] at h
    have h' : ((#{g ∈ Q.erase z | Two G Q z g} : ℚ)) + (NB G Q z).card = Q.card - 1 := by
      unfold NB; rw [← Nat.cast_add, h, Nat.cast_sub this]; push_cast; rfl
    linarith
  have p5 : ∑ x ∈ Qᶜ, (a G z x : ℚ) * (2 - see G Q z x) = 2 * o G Q z - (Q.card - 1 - un G Q z) := by
    rw [un_see hz]; unfold o; rw [mul_sum]
    simp_rw [mul_sub]; rw [sum_sub_distrib]; simp_rw [mul_comm _ (2 : ℚ)]; ring
  have p6 : o G Q z = k - e G k Q z := by unfold e; ring
  rw [p5, p6] at p3
  nlinarith [sq_nonneg (e G k Q z - 1)]

include hM hn hs in
theorem sum_NB : ∑ z ∈ Q, ((NB G Q z).card : ℚ) ≤ Q.card * (2 * (Q.card - (k + 1)) + 1) := by
  refine (sum_le_sum fun z hz => NB_le hM hs hz).trans_eq ?_
  rw [sum_add_distrib, ident hM hn, sum_const, nsmul_eq_mul]; ring

include hM hn hs in
theorem sum_ee : ∑ z ∈ Q, (e G k Q z * e G k Q z - e G k Q z) ≤ Q.card * (Q.card - (k + 1)) := by
  have h1 := ident hM hn
  have h2 : ∑ z ∈ Q, (e G k Q z * e G k Q z - e G k Q z)
      ≤ ∑ z ∈ Q, ((e G k Q z * e G k Q z - un G Q z) + (Q.card - (k + 1))) :=
    sum_le_sum fun z hz => by have := un_le (k := k) hs hz; linarith
  rw [sum_add_distrib, h1, sum_const, nsmul_eq_mul] at h2; linarith

end

theorem ee_nonneg (z : V) : 0 ≤ e G k Q z * e G k Q z - e G k Q z := by
  obtain ⟨m, hm⟩ := eZ (G := G) (k := k) (Q := Q) z
  rw [hm]; have := sq_sub_nonneg m; exact_mod_cast this

/-- **If no vertex is ready.** `j` is the excess of `|Q|` over `k+1`; `E` is a bound for a small
missing degree. -/
theorem some_ready (hM : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) (hn : Fintype.card V = k ^ 2 + 1)
    (j E : ℕ) (hq : Q.card = k + 1 + j)
    (hA : ∀ A B c : ℕ, A + B + c = k + 1 + j → c ≤ 2 * j + 1 →
      (k + 1 + j) * (2 * j + 1) + A + B < A * (A + c) + B * (B + c) + c * (A + B))
    (hE : ∀ m : ℕ, k ≤ m + j → (k + 1 + j) * j < m * ((E + 1) * E))
    (hY : ∀ y : ℕ, 1 ≤ y → y ≤ 4 * E + 2 → y ≤ k ∧ (k + 1 + j) * j < y * ((k + 1 - y) * (k - y))) :
    ∃ z ∈ Q, Ready G k Q z := by
  by_contra hno
  push Not at hno
  have inv_of : ∀ z, InL G Q (dl z) → Ready G k Q z := by
    rintro z ⟨ℓ, l1, l2, l3⟩
    refine ⟨ℓ, ⟨l2, l3⟩, fun y => ?_⟩
    have := rwZ (G := G) (k := k) (Q := Q) 1 (h := z) (ℓ := ℓ) (fun w => by simpa using l1 w) y
    simpa using this
  have hs : ∀ z ∈ Q, ∀ x, x ∉ Q → G.Adj z x → ∃ g ∈ Q, g ≠ z ∧ G.Adj x g := by
    intro z hz x hx h
    by_contra c; push Not at c
    refine hno z hz (inv_of z ((InL.nbhd (G := G) hx).comb (InL.zero (v := fun _ => 0) fun _ _ => rfl) 1 0
      fun y hy => ?_))
    unfold dl
    by_cases r : y = z
    · subst r; simp [a_adj G h]
    · have : ¬ G.Adj y x := fun t => c y hy r t.symm
      simp [r, a, this]
  have hqc : (Q.card : ℚ) - (k + 1) = j := by rw [hq]; push_cast; ring
  have sN := sum_NB hM hn hs
  have sE := sum_ee hM hn hs
  rw [hqc] at sN sE
  have sN' : ∑ z ∈ Q, (NB G Q z).card ≤ (k + 1 + j) * (2 * j + 1) := by
    rw [hq] at sN; exact_mod_cast sN
  have sE' : ∑ z ∈ Q, (e G k Q z * e G k Q z - e G k Q z) ≤ ((k + 1 + j) * j : ℕ) := by
    rw [hq] at sE; exact_mod_cast sE
  -- classes
  let P : V → Finset V := fun z => Q.filter fun g => InL G Q fun y => dl z y - dl g y
  let N : V → Finset V := fun z => Q.filter fun g => InL G Q fun y => dl z y + dl g y
  let C : V → Finset V := fun z => P z ∪ N z
  have CQ : ∀ z, C z ⊆ Q := fun z => union_subset (filter_subset _ _) (filter_subset _ _)
  have selfP : ∀ z ∈ Q, z ∈ P z := fun z hz =>
    mem_filter.2 ⟨hz, InL.zero fun y _ => sub_self _⟩
  have two : ∀ z g, z ≠ g → Two G Q z g → InL G Q fun y => dl z y + dl g y := fun z g h t => t.inL h
  have nb : ∀ z ∈ Q, ∀ g ∈ Q, g ∉ C z → g ∈ NB G Q z := by
    intro z hz g hg c
    have hne : g ≠ z := by rintro rfl; exact c (mem_union_left _ (selfP g hg))
    refine mem_filter.2 ⟨mem_erase.2 ⟨hne, hg⟩, fun t => c (mem_union_right _ ?_)⟩
    exact mem_filter.2 ⟨hg, two z g (Ne.symm hne) t⟩
  have Qne : Q.Nonempty := card_pos.1 (by lia)
  obtain ⟨z, hz, hmax⟩ := exists_max_image Q (fun z => (C z).card) Qne
  set m := (C z).card with hm
  have hmq : m ≤ k + 1 + j := hq ▸ card_le_card (CQ z)
  have hc : k + 1 + j - m ≤ 2 * j + 1 := by
    have h1 : ∀ g ∈ Q, k + 1 + j - m ≤ (NB G Q g).card := by
      intro g hg
      have h2 : Q \ C g ⊆ NB G Q g := fun y hy => nb g hg y (mem_sdiff.1 hy).1 (mem_sdiff.1 hy).2
      have h3 := card_le_card h2
      rw [card_sdiff_of_subset (CQ g), hq] at h3
      have := hmax g hg
      lia
    have h2 := (card_nsmul_le_sum Q _ _ h1).trans sN'
    rw [hq, smul_eq_mul] at h2
    exact Nat.le_of_mul_le_mul_left h2 (by lia)
  by_cases hd : ∃ g, g ∈ P z ∧ g ∈ N z
  swap
  · -- two sides with no common vertex: too many vertices are not paired
    push Not at hd
    have hdis : Disjoint (P z) (N z) := disjoint_left.2 hd
    have hAB : (P z).card + (N z).card = m := (card_union_of_disjoint hdis).symm
    have outC : ∀ g ∈ C z, ∀ g' ∈ Q, g' ∉ C z → ¬ Two G Q g g' := by
      intro g hg g' hg' c t
      have hne : g ≠ g' := by rintro rfl; exact c hg
      have t' := two g g' hne t
      rcases mem_union.1 hg with r | r
      · exact c (mem_union_right _ (mem_filter.2 ⟨hg', (mem_filter.1 r).2.comb t' 1 1
          fun y _ => by push_cast; ring⟩))
      · exact c (mem_union_left _ (mem_filter.2 ⟨hg', (mem_filter.1 r).2.comb t' 1 (-1)
          fun y _ => by push_cast; ring⟩))
    have inP : ∀ g ∈ P z, ∀ g' ∈ P z, g ≠ g' → ¬ Two G Q g g' := by
      intro g hg g' hg' hne t
      exact hd g' hg' (mem_filter.2 ⟨(mem_filter.1 hg').1, (mem_filter.1 hg).2.comb (two g g' hne t) 1 1
        fun y _ => by push_cast; ring⟩)
    have inN : ∀ g ∈ N z, ∀ g' ∈ N z, g ≠ g' → ¬ Two G Q g g' := by
      intro g hg g' hg' hne t
      exact hd g' (mem_filter.2 ⟨(mem_filter.1 hg').1, (mem_filter.1 hg).2.comb (two g g' hne t) 1 (-1)
        fun y _ => by push_cast; ring⟩) hg'
    have side : ∀ S ⊆ C z, (∀ g ∈ S, ∀ g' ∈ S, g ≠ g' → ¬ Two G Q g g') →
        ∀ g ∈ S, S.card + (k + 1 + j - m) ≤ (NB G Q g).card + 1 := by
      intro S hS h g hg
      have h1 : S.erase g ∪ (Q \ C z) ⊆ NB G Q g := by
        intro y hy
        rcases mem_union.1 hy with r | r
        · have r := mem_erase.1 r
          exact mem_filter.2 ⟨mem_erase.2 ⟨r.1, CQ z (hS r.2)⟩, h g hg y r.2 (Ne.symm r.1)⟩
        · have r := mem_sdiff.1 r
          exact mem_filter.2 ⟨mem_erase.2 ⟨fun c => r.2 (c ▸ hS hg), r.1⟩, outC g (hS hg) y r.1 r.2⟩
      have h2 := card_le_card h1
      rw [card_union_of_disjoint (disjoint_left.2 fun y hy hy' =>
        (mem_sdiff.1 hy').2 (hS (mem_erase.1 hy).2)), card_erase_of_mem hg,
        card_sdiff_of_subset (CQ z), hq] at h2
      have : 1 ≤ S.card := card_pos.2 ⟨g, hg⟩
      lia
    have far : ∀ g ∈ Q \ C z, m ≤ (NB G Q g).card := by
      intro g hg
      have r := mem_sdiff.1 hg
      refine card_le_card fun y hy => mem_filter.2 ⟨mem_erase.2 ⟨fun c => r.2 (c ▸ hy), CQ z hy⟩, fun t => ?_⟩
      obtain ⟨x, x1, x2, x3, x4⟩ := t
      exact outC y hy g r.1 r.2 ⟨x, x1, x3.symm, x2.symm, fun g' h h' => (x4 g' h h').symm⟩
    have s1 := card_nsmul_le_sum (P z) (fun g => (NB G Q g).card + 1) _ (side (P z) subset_union_left inP)
    have s2 := card_nsmul_le_sum (N z) (fun g => (NB G Q g).card + 1) _ (side (N z) subset_union_right inN)
    have s3 := card_nsmul_le_sum (Q \ C z) (fun g => (NB G Q g).card) _ far
    have s4 : ∑ g ∈ Q, (NB G Q g).card = ∑ g ∈ P z, (NB G Q g).card + ∑ g ∈ N z, (NB G Q g).card
        + ∑ g ∈ Q \ C z, (NB G Q g).card := by
      rw [← sum_union hdis, add_comm]; exact (sum_sdiff (CQ z)).symm
    rw [sum_add_distrib] at s1 s2
    simp only [sum_const, smul_eq_mul, mul_one] at s1 s2 s3
    rw [card_sdiff_of_subset (CQ z), hq] at s3
    have := hA (P z).card (N z).card (k + 1 + j - m) (by lia) hc
    rw [hAB] at this
    linarith
  -- now twice every vertex of the class is a combination
  obtain ⟨g0, g1, g2⟩ := hd
  have dbl0 : InL G Q fun y => 2 * dl z y := (mem_filter.1 g1).2.comb (mem_filter.1 g2).2 1 1
    fun y _ => by push_cast; ring
  have dbl : ∀ g ∈ C z, InL G Q fun y => 2 * dl g y := by
    intro g hg
    rcases mem_union.1 hg with r | r
    · exact dbl0.comb (mem_filter.1 r).2 1 (-2) fun y _ => by push_cast; ring
    · exact (mem_filter.1 r).2.comb dbl0 2 (-1) fun y _ => by push_cast; ring
  -- one of them has a small missing degree
  obtain ⟨g, hgC, hgE⟩ : ∃ g ∈ C z, e G k Q g ≤ E := by
    by_contra c; push Not at c
    have h1 : ∀ g ∈ C z, (((E + 1) * E : ℕ) : ℚ) ≤ e G k Q g * e G k Q g - e G k Q g := by
      intro g hg
      have h2 := c g hg
      obtain ⟨r, hr⟩ := eZ (G := G) (k := k) (Q := Q) g
      rw [hr] at h2 ⊢
      have h3 : (E : ℤ) + 1 ≤ r := by have : (E : ℤ) < r := by exact_mod_cast h2
                                      lia
      have h4 : ((E : ℤ) + 1) * E ≤ r * r - r := by nlinarith
      exact_mod_cast h4
    have h2 := card_nsmul_le_sum (C z) _ _ h1
    have h3 := h2.trans ((sum_le_sum_of_subset_of_nonneg (CQ z) fun g _ _ => ee_nonneg g).trans sE')
    rw [nsmul_eq_mul] at h3
    have h4 : m * ((E + 1) * E) ≤ (k + 1 + j) * j := by exact_mod_cast h3
    have := hE m (by lia)
    lia
  have hgQ := CQ z hgC
  obtain ⟨l, l1, l2, l3⟩ := dbl g hgC
  have hl : Inv G Q g fun w => l w / 2 := by
    refine ⟨fun w hw => by simp [l2 w hw], fun y hy => ?_⟩
    have := l3 y hy
    simp_rw [mul_div_assoc']; rw [← sum_div, this]; unfold dl
    by_cases r : y = g <;> simp [r]
  set n := rw' G k Q g fun w => l w / 2 with hndef
  have n2 : ∀ y, IsZ ((2 : ℤ) * n y) := fun y =>
    rwZ (G := G) (k := k) (Q := Q) 2 (h := g) (ℓ := fun w => l w / 2)
      (fun w => by have := l1 w; push_cast; rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℚ) ≠ 0)]) y
  have hnot : ¬ ∀ y, IsZ (n y) := fun c => hno g hgQ ⟨_, hl, c⟩
  have f1 : ∀ x, x ∉ Q → n x = a G g x := fun x hx => r1 hM hl hx
  have f2 : ∀ x, x ∉ Q → ∑ y, n y * BB G k Q y x + n x = 1 := fun x hx => r2 hM hgQ hl hx
  let Y := Q.filter fun y => ¬ IsZ (n y)
  have YQ : Y ⊆ Q := filter_subset _ _
  have Yne : Y.Nonempty := by
    push Not at hnot
    obtain ⟨y, hy⟩ := hnot
    refine ⟨y, mem_filter.2 ⟨?_, hy⟩⟩
    by_contra c; exact hy (by rw [f1 y c]; exact IsZ.int _)
  have half : ∀ y ∈ Y, 1 / 4 ≤ n y * n y := by
    intro y hy
    have hy := (mem_filter.1 hy).2
    obtain ⟨r, hr⟩ := n2 y
    have : r ≠ 0 := by
      rintro rfl; apply hy; refine ⟨0, ?_⟩; push_cast at hr ⊢; linarith
    have : (1 : ℤ) ≤ r * r := by
      rcases lt_or_gt_of_ne this with h | h <;> nlinarith
    have h1 : (1 : ℚ) ≤ r * r := by exact_mod_cast this
    have h2 : n y = r / 2 := by push_cast at hr; linarith
    rw [h2]; nlinarith
  have norm : ∑ y ∈ Q, n y * n y + n g = e G k Q g := by
    have q3 := r4 hM hn hgQ hl hl hgQ
    rw [ite_eq_left rfl, ← sum_add_sum_compl Q] at q3
    have q4 : ∑ y ∈ Qᶜ, n y * n y = o G Q g := sum_congr rfl fun x hx => by
      rw [f1 x (mem_compl.1 hx)]; exact_mod_cast a_sq G g x
    change ∑ y ∈ Q, n y * n y + ∑ y ∈ Qᶜ, n y * n y + n g = _ at q3
    rw [q4] at q3; unfold e; linarith
  have Yc : Y.card ≤ 4 * E + 2 := by
    have h1 : ∑ y ∈ Y.erase g, n y * n y ≤ ∑ y ∈ Q.erase g, n y * n y :=
      sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ YQ) fun y _ _ => mul_self_nonneg _
    have h2 := card_nsmul_le_sum (Y.erase g) (fun y => n y * n y) (1 / 4)
      fun y hy => half y (mem_erase.1 hy).2
    rw [nsmul_eq_mul] at h2
    rw [← add_sum_erase _ _ hgQ] at norm
    have h3 : -(1 / 4) ≤ n g * n g + n g := by nlinarith [sq_nonneg (n g + 1 / 2)]
    have h4 : ((Y.erase g).card : ℚ) ≤ 4 * E + 1 := by linarith
    have h5 : (Y.erase g).card ≤ 4 * E + 1 := by exact_mod_cast h4
    have := pred_card_le_card_erase (s := Y) (a := g)
    lia
  have Yo : ∀ y ∈ Y, o G Q y ≤ Y.card - 1 := by
    intro y hy
    have hyQ := YQ hy
    have h1 : o G Q y ≤ ∑ g' ∈ Y.erase y, sh G Q y g' := by
      unfold sh; rw [sum_comm]; simp_rw [← mul_sum]
      refine sum_le_sum fun x hx => ?_
      have hx := mem_compl.1 hx
      rcases aq (G := G) y x with c | c
      · simp [c]
      rw [c, one_mul]
      have hyx := aq_adj (G := G) (x := y) (y := x) (by rw [c]; norm_num)
      obtain ⟨g', hg', c'⟩ : ∃ g' ∈ Y.erase y, G.Adj x g' := by
        by_contra r; push Not at r
        apply (mem_filter.1 hy).2
        have t := f2 x hx
        rw [← add_sum_erase _ _ (mem_univ y), BB_out (Or.inr hx), c, mul_one] at t
        have : n y = 1 - n x - ∑ w ∈ univ.erase y, n w * BB G k Q w x := by linarith
        rw [this]
        refine ((IsZ.int 1).sub (by rw [f1 x hx]; exact IsZ.int _)).sub (IsZ.sum _ _ fun w hw => ?_)
        by_cases s : w ∈ Y
        · have : ¬ G.Adj w x := fun s' => r w (mem_erase.2 ⟨(mem_erase.1 hw).1, s⟩) s'.symm
          rw [BB_out (Or.inr hx)]; simp only [a, this, ite_false]; exact ⟨0, by simp⟩
        · have : IsZ (n w) := by
            by_cases s' : w ∈ Q
            · by_contra s''; exact s (mem_filter.2 ⟨s', s''⟩)
            · rw [f1 w s']; exact IsZ.int _
          exact this.mul (BBZ _ _)
      have := single_le_sum (f := fun g => (a G x g : ℚ)) (fun g _ => aq_nonneg x g) hg'
      simp only [a_adj G c'] at this; exact_mod_cast this
    have h2 : ∑ g' ∈ Y.erase y, sh G Q y g' ≤ ∑ g' ∈ Y.erase y, 1 :=
      sum_le_sum fun g' hg' => sh_le hM (Ne.symm (mem_erase.1 hg').1)
    rw [sum_const, card_erase_of_mem hy, nsmul_eq_mul, mul_one, Nat.cast_sub (card_pos.2 ⟨y, hy⟩)] at h2
    push_cast at h2; linarith
  obtain ⟨b1, b2⟩ := hY Y.card (card_pos.2 Yne) Yc
  have h1 : ∀ y ∈ Y, (((k + 1 - Y.card) * (k - Y.card) : ℕ) : ℚ) ≤ e G k Q y * e G k Q y - e G k Q y := by
    intro y hy
    have h2 := Yo y hy
    have h3 : (Y.card : ℚ) ≤ k := by exact_mod_cast b1
    have h4 : (k : ℚ) + 1 - Y.card ≤ e G k Q y := by unfold e; linarith
    rw [Nat.cast_mul, Nat.cast_sub (by lia), Nat.cast_sub b1]; push_cast
    nlinarith
  have h2 := card_nsmul_le_sum Y _ _ h1
  have h3 := h2.trans ((sum_le_sum_of_subset_of_nonneg YQ fun g _ _ => ee_nonneg g).trans sE')
  rw [nsmul_eq_mul] at h3
  have h4 : Y.card * ((k + 1 - Y.card) * (k - Y.card)) ≤ (k + 1 + j) * j := by exact_mod_cast h3
  lia

/-- **Filling in up to `k+1+J` vertices**, when the numbers allow it. -/
theorem fill_more (hk : 6 ≤ k) (hn : Fintype.card V = k ^ 2 + 1) (J E : ℕ)
    (hA : ∀ j ≤ J, ∀ A B c : ℕ, A + B + c = k + 1 + j → c ≤ 2 * j + 1 →
      (k + 1 + j) * (2 * j + 1) + A + B < A * (A + c) + B * (B + c) + c * (A + B))
    (hE : ∀ j ≤ J, ∀ m : ℕ, k ≤ m + j → (k + 1 + j) * j < m * ((E + 1) * E))
    (hY : ∀ j ≤ J, ∀ y : ℕ, 1 ≤ y → y ≤ 4 * E + 2 →
      y ≤ k ∧ (k + 1 + j) * j < y * ((k + 1 - y) * (k - y))) :
    ∀ (q : ℕ) (G : SimpleGraph V) (Q : Finset V), Q.card = q → q ≤ k + 1 + J →
      (∀ x, x ∉ Q → ∀ y, y ∉ Q → M G k x y = 0) →
      ∃ H : SimpleGraph V, H.IsRegularOfDegree k ∧ (∀ x, Fin H x) ∧
        ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  intro q
  induction q with
  | zero => intro G Q hq _ hM; exact fill hM hn (Or.inl (by lia))
  | succ q ih =>
    intro G Q hq hJ hM
    by_cases c : q + 1 ≤ k + 1
    · exact fill hM hn (Or.inr ⟨by lia, hk⟩)
    obtain ⟨j, hj⟩ : ∃ j, q + 1 = k + 1 + j := ⟨q + 1 - (k + 1), by lia⟩
    obtain ⟨z, hz, hr⟩ := some_ready hM hn j E (hq.trans hj) (hA j (by lia)) (hE j (by lia))
      (hY j (by lia))
    obtain ⟨G', h1, h2⟩ := put_back hM hn hz hr
    obtain ⟨H, h3, h4, h5⟩ := ih G' (Q.erase z) (by rw [card_erase_of_mem hz, hq]; rfl) (by lia) h1
    refine ⟨H, h3, h4, fun x y h => (h5 x y ?_).trans (h2 x y h)⟩
    exact h.imp (fun h c => h (mem_erase.1 c).2) (fun h c => h (mem_erase.1 c).2)

/-- **Degree 57, 75 vertices**, in the form used elsewhere -/
theorem fill75' (hn : Fintype.card V = 3250) (hQ : Q.card ≤ 75)
    (hM : ∀ x, x ∉ Q → ∀ y, y ∉ Q → M G 57 x y = 0) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree 57 ∧ (∀ x, Fin H x) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  refine fill_more (k := 57) (by norm_num) (by rw [hn]; norm_num) 17 6 ?_ ?_ ?_ Q.card G Q rfl hQ hM
  · intro j hj A B c h1 h2
    have h3 : (A + B) * (A + B) ≤ 2 * (A * A + B * B) := by nlinarith [sq_nonneg ((A : ℤ) - B), sq_nonneg (A - B), two_mul_le_add_sq A B]
    obtain ⟨m, hm⟩ : ∃ m, m = A + B := ⟨_, rfl⟩
    have h4 : 2 * ((57 + 1 + j) * (2 * j + 1)) + 2 * m < m * m + 4 * (c * m) := by
      have : m = 57 + 1 + j - c := by lia
      subst this
      clear h1 h3 hm
      interval_cases j <;> interval_cases c <;> norm_num
    rw [hm] at h4
    nlinarith
  · intro j hj m hm
    have : (57 + 1 + j) * j < (57 - j) * ((6 + 1) * 6) := by interval_cases j <;> norm_num
    exact this.trans_le (Nat.mul_le_mul_right _ (by lia))
  · intro j hj y h1 h2
    have : (57 + 1 + j) * j ≤ 75 * 17 := Nat.mul_le_mul (by lia) hj
    refine ⟨by lia, this.trans_lt ?_⟩
    clear this hj
    interval_cases y <;> norm_num

end Finished

namespace Finished

open Finset SimpleGraph Classical

/-- **Degree 57.** A graph on 3250 vertices in which everything is right outside some 75 vertices
becomes a Moore graph after changing edges among those vertices. -/
theorem fill75 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Q : Finset V}
    (hn : Fintype.card V = 3250) (hQ : Q.card ≤ 75)
    (hd : ∀ x, x ∉ Q → G.degree x = 57)
    (h : ∀ x, x ∉ Q → ∀ y, y ∉ Q → x ≠ y → ∑ z, a G x z * a G z y + a G x y = 1) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree 57 ∧ (∀ x, Fin H x) ∧
      ∀ x y, x ∉ Q ∨ y ∉ Q → (H.Adj x y ↔ G.Adj x y) := by
  refine fill75' hn hQ fun x hx y hy => ?_
  by_cases c : x = y
  · subst c
    have : ∑ z, a G x z * a G z x = 57 := by
      have e1 : ∑ z, a G x z = 57 := by
        unfold a; rw [sum_boole, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree, hd x hx]; rfl
      rw [← e1]; exact sum_congr rfl fun z _ => by rw [a_symm G z x, a_sq]
    unfold M; rw [this, a_self]; simp
  · unfold M; rw [h x hx y hy c]; simp [c]

end Finished
