import LargeDiameter.Graph

/-!
# Graphs that take turns at the Moore rule

`Turn d M N`: for every ordered pair `(u, v)` exactly one thing happens, once: `u = v`, or a walk
in `M` from `u` to `v` of length `2, …, d` that never turns back, or an edge of `N`.
For `d ≥ 3` every endless sequence of graphs, each completed by the next, settles at one graph,
which is a tree or the cycle with `2d + 1` vertices.
-/

open Finset

namespace LargeDiameter

variable {V : Type*} [Fintype V] [DecidableEq V]

def Turn (d : ℕ) (M N : SimpleGraph V) [DecidableRel M.Adj] [DecidableRel N.Adj] : Prop :=
  ∀ u v, nw M 0 u v + ∑ i ∈ Ico 2 (d + 1), nw M i u v + (if N.Adj u v then 1 else 0) = 1

variable {G M N : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel M.Adj] [DecidableRel N.Adj]

lemma nw_one_eq (u v : V) : nw G 1 u v = if G.Adj u v then 1 else 0 := by simp [nw, nb]

lemma upTo_split {d : ℕ} (hd : 1 ≤ d) (u v : V) :
    upTo G d u v = nw G 0 u v + ∑ i ∈ Ico 2 (d + 1), nw G i u v + (if G.Adj u v then 1 else 0) := by
  rw [upTo, ← sum_range_add_sum_Ico _ (by omega : 2 ≤ d + 1), ← nw_one_eq, sum_range_succ,
    sum_range_one]
  ring

/-- Either `d ≥ 3`, or `d = 2` and there are no triangles. -/
def Ok (d : ℕ) (M : SimpleGraph V) : Prop := 3 ≤ d ∨ (d = 2 ∧ M.CliqueFree 3)

lemma Ok.two_le {d : ℕ} {M : SimpleGraph V} (h : Ok d M) : 2 ≤ d := by
  rcases h with h | h
  · omega
  · exact h.1.ge

/-- Under `Ok d M` an edge of `M` is never also covered by a longer walk. -/
lemma edge_free {d : ℕ} (hd : Ok d M) (h : Turn d M N) {u v : V} (huv : M.Adj u v) {i : ℕ}
    (h2 : 2 ≤ i) (hi : i ≤ d) : nw M i u v = 0 := by
  by_contra hne
  have hd2 := hd.two_le
  have one : ∀ j a b, 2 ≤ j → j ≤ d → nw M j a b ≤ 1 ∧ (1 ≤ nw M j a b → a ≠ b) := by
    intro j a b hj hjd
    have h1 : nw M j a b ≤ ∑ i ∈ Ico 2 (d + 1), nw M i a b :=
      single_le_sum (f := fun i => nw M i a b) (fun _ _ => Nat.zero_le _)
        (mem_Ico.2 ⟨hj, by omega⟩)
    have h2 := h a b
    refine ⟨by omega, fun hp hab => ?_⟩
    have : nw M 0 a b = 1 := by simp [nw, hab]
    omega
  have two : ∀ j a b, 3 ≤ j → j ≤ d → 1 ≤ nw M j a b → 1 ≤ nw M 2 a b → False := by
    intro j a b hj hjd p q
    have h1 : ∑ i ∈ ({2, j} : Finset ℕ), nw M i a b ≤ ∑ i ∈ Ico 2 (d + 1), nw M i a b :=
      sum_le_sum_of_subset (by intro x; simp only [mem_insert, mem_singleton, mem_Ico]; omega)
    rw [sum_pair (by omega)] at h1
    have h2 := h a b
    omega
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  simp only [nw] at hne
  obtain ⟨w, hw, hwv⟩ := exists_ne_zero_of_sum_ne_zero hne
  have huw : M.Adj u w := by simpa using hw
  -- the walk `w, …, v` has length `i + 1` and does not start towards `u`
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · -- a triangle closes up in three steps
    have hv : M.Adj w v := by
      by_contra hc
      apply hwv
      simp only [nb]
      refine sum_eq_zero fun y hy => ite_eq_right ?_
      rintro rfl
      exact hc (by simpa using (mem_erase.1 hy).2)
    rcases hd with hd | ⟨-, hfree⟩
    swap
    · exact hfree {u, w, v} (SimpleGraph.is3Clique_triple_iff.2 ⟨huw, huv, hv⟩)
    have h3 : 1 ≤ nw M 3 u u := by
      have a1 : 1 ≤ nb M 2 u w u := by
        have b1 : 1 ≤ nb M 1 w v u := by
          simp only [nb]
          exact le_trans (by simp) (single_le_sum (f := fun y => if y = u then 1 else 0)
            (fun _ _ => Nat.zero_le _)
            (mem_erase.2 ⟨huw.ne, by simpa using huv.symm⟩ : u ∈ (M.neighborFinset v).erase w))
        exact b1.trans (single_le_sum (f := fun y => nb M 1 w y u) (fun _ _ => Nat.zero_le _)
          (mem_erase.2 ⟨huv.ne', by simpa using hv⟩))
      exact a1.trans (single_le_sum (f := fun y => nb M 2 u y u) (fun _ _ => Nat.zero_le _)
        (by simpa using huw))
    exact (one 3 u u (by omega) hd).2 h3 rfl
  · have hle : nb M (i + 1) u w v ≤ nw M (i + 1) w v :=
      sum_le_sum_of_subset (erase_subset _ _)
    have hpos : 1 ≤ nb M (i + 1) u w v := Nat.one_le_iff_ne_zero.2 hwv
    have hnv : w ≠ v := (one (i + 1) w v (by omega) (by omega)).2 (hpos.trans hle)
    have via : 1 ≤ nb M 1 w u v := by
      simp only [nb]
      exact le_trans (by simp) (single_le_sum (f := fun y => if y = v then 1 else 0)
        (fun _ _ => Nat.zero_le _)
        (mem_erase.2 ⟨hnv.symm, by simpa using huv⟩ : v ∈ (M.neighborFinset u).erase w))
    have split : ∀ j, nb M (j + 1) u w v + nb M j w u v = nw M (j + 1) w v := fun j => by
      rw [nw_split huw]
    rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · obtain rfl : i = 1 := by omega
      have e1 : nb M (1 + 1) u w v + nb M 1 w u v = nw M 2 w v := split 1
      have e2 := (one 2 w v (by omega) (by omega)).1
      omega
    · exact two (i + 1) w v (by omega) (by omega) (hpos.trans hle) (by
        have e1 : nb M (1 + 1) u w v + nb M 1 w u v = nw M 2 w v := split 1
        omega)

lemma upTo_le_one {d : ℕ} (hd : Ok d M) (h : Turn d M N) (u v : V) : upTo M d u v ≤ 1 := by
  rw [upTo_split (by have := hd.two_le; omega)]
  have h1 := h u v
  by_cases huv : M.Adj u v
  · rw [sum_eq_zero fun i hi => edge_free hd h huv (mem_Ico.1 hi).1 (by have := (mem_Ico.1 hi).2; omega)]
    simp [nw, huv, huv.ne]
  · simp [huv]; omega

lemma sum_adj (u : V) : ∑ v, (if G.Adj u v then 1 else 0) = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter]

lemma sum_turn {d : ℕ} (hd : 1 ≤ d) (h : Turn d M N) (u : V) :
    ∑ v, upTo M d u v + N.degree u = Fintype.card V + M.degree u := by
  have h1 := sum_congr rfl fun v (_ : v ∈ univ) => h u v
  rw [sum_add_distrib, sum_adj] at h1
  rw [sum_congr rfl fun v _ => upTo_split hd u v, sum_add_distrib, sum_adj]
  simp at h1 ⊢; omega

/-- Degrees can only grow along the sequence. -/
lemma degree_le {d : ℕ} (hd : Ok d M) (h : Turn d M N) (u : V) : M.degree u ≤ N.degree u := by
  have h1 := sum_turn (by have := hd.two_le; omega) h u
  have h2 : ∑ v, upTo M d u v ≤ Fintype.card V :=
    (sum_le_sum fun v _ => upTo_le_one hd h u v).trans (by simp)
  omega

/-- If no degree grows, the two graphs are equal, with one walk of length at most `d` between
any two vertices. -/
lemma settled {d : ℕ} (hd : Ok d M) (h : Turn d M N) (hdeg : ∀ u, N.degree u ≤ M.degree u) :
    M = N ∧ ∀ u v, upTo M d u v = 1 := by
  have hone : ∀ u v, upTo M d u v = 1 := by
    intro u v
    have h1 := sum_turn (by have := hd.two_le; omega) h u
    have h2 := hdeg u
    have h3 : ∑ v, upTo M d u v = ∑ _v : V, 1 :=
      le_antisymm (sum_le_sum fun v _ => upTo_le_one hd h u v) (by simp; omega)
    exact (sum_eq_sum_iff_of_le fun v _ => upTo_le_one hd h u v).1 h3 v (mem_univ v)
  refine ⟨?_, hone⟩
  ext u v
  have h1 := h u v
  have h2 := hone u v
  rw [upTo_split (by have := hd.two_le; omega)] at h2
  by_cases a : M.Adj u v <;> by_cases b : N.Adj u v
  · exact iff_of_true a b
  · rw [ite_eq_left a] at h2; rw [ite_eq_right b] at h1; omega
  · rw [ite_eq_right a] at h2; rw [ite_eq_left b] at h1; omega
  · exact iff_of_false a b

/-- **Endless sequences settle.** -/
theorem eventually_settled {d : ℕ} (M : ℕ → SimpleGraph V) (hd : ∀ i, Ok d (M i))
    [∀ i, DecidableRel (M i).Adj] (h : ∀ i, Turn d (M i) (M (i + 1))) :
    ∃ n, (∀ i, n ≤ i → M i = M n) ∧ ∀ u v, upTo (M n) d u v = 1 := by
  let f : ℕ → ℕ := fun i => ∑ u, (M i).degree u
  have mono : Monotone f := monotone_nat_of_le_succ fun i => sum_le_sum fun u _ => degree_le (hd _) (h i) u
  have bdd : ∀ i, f i ≤ ∑ _u : V, Fintype.card V := fun i =>
    sum_le_sum fun u _ => ((M i).degree_lt_card_verts u).le
  obtain ⟨n, hn⟩ : ∃ n, ∀ i, n ≤ i → f i = f n := by
    have hfin : (Set.range f).Finite := (Set.finite_Iic _).subset (by rintro _ ⟨i, rfl⟩; exact bdd i)
    obtain ⟨n, hn⟩ : ∃ n, ∀ i, f i ≤ f n := by
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Set.exists_max_image _ id hfin ⟨_, ⟨0, rfl⟩⟩
      exact ⟨n, fun i => hn _ ⟨i, rfl⟩⟩
    exact ⟨n, fun i hi => le_antisymm (hn i) (mono hi)⟩
  have step : ∀ i, n ≤ i → M i = M (i + 1) ∧ ∀ u v, upTo (M i) d u v = 1 := by
    intro i hi
    refine settled (hd i) (h i) fun u => ?_
    have e : f i = f (i + 1) := by rw [hn i hi, hn (i + 1) (by omega)]
    exact ((sum_eq_sum_iff_of_le fun u _ => degree_le (hd _) (h i) u).1 e u (mem_univ u)).ge
  refine ⟨n, fun i hi => ?_, (step n le_rfl).2⟩
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => rw [← (step i hi).1, ih]

/-- **Cycles of graphs are constant.** If the sequence repeats, all its graphs are equal. -/
theorem cycle_constant {d m : ℕ} (hm : 0 < m) (M : ℕ → SimpleGraph V) (hd : ∀ i, Ok d (M i))
    [∀ i, DecidableRel (M i).Adj] (h : ∀ i, Turn d (M i) (M (i + 1)))
    (hper : ∀ i, M (i + m) = M i) : ∀ i, M i = M 0 := by
  obtain ⟨n, hn, -⟩ := eventually_settled M hd h
  have per : ∀ k i, M (i + k * m) = M i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro i; rw [add_mul, one_mul, ← add_assoc, hper, ih]
  intro i
  have := Nat.le_mul_of_pos_right n hm
  rw [← per n i, hn _ (by omega), ← hn (0 + n * m) (by omega), per]

/-! ### One walk of length at most `d` between any two vertices -/

/-- Extending a walk at its far end. -/
lemma nb_end : ∀ i x u v, G.Adj x u →
    ∑ w ∈ G.neighborFinset v, nb G (i + 1) x u w + nb G i x u v
      = nb G (i + 2) x u v + G.degree v * nb G i x u v := by
  intro i
  induction i with
  | zero =>
    intro x u v hx
    have e1 : ∑ w ∈ G.neighborFinset v, nb G 1 x u w
        = ∑ w ∈ (G.neighborFinset u).erase x, if G.Adj w v then 1 else 0 := by
      simp only [nb]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      simp [G.adj_comm]
    rw [e1]
    by_cases huv : u = v
    · subst huv
      have e2 : nb G 2 x u u = 0 := by
        simp only [nb]
        refine sum_eq_zero fun w _ => sum_eq_zero fun y hy => ite_eq_right (mem_erase.1 hy).1
      rw [e2]
      have e3 : ∑ w ∈ (G.neighborFinset u).erase x, (if G.Adj w u then 1 else 0)
          = ((G.neighborFinset u).erase x).card := by
        rw [card_eq_sum_ones]
        exact sum_congr rfl fun w hw => ite_eq_left (by simpa [G.adj_comm] using (mem_erase.1 hw).2)
      have hmem : x ∈ G.neighborFinset u := by simpa using hx.symm
      have := card_erase_add_one hmem
      rw [G.card_neighborFinset_eq_degree] at this
      simp [e3, nb]; simpa using this
    · simp only [nb, huv, ite_false, add_zero, mul_zero]
      refine sum_congr rfl fun w _ => ?_
      simp [Ne.symm huv]
  | succ i ih =>
    intro x u v _
    have := sum_congr rfl fun y (hy : y ∈ (G.neighborFinset u).erase x) =>
      ih u y v (by simpa using (mem_erase.1 hy).2)
    rw [sum_add_distrib, sum_add_distrib, sum_comm, ← mul_sum] at this
    exact this

lemma nw_end (i : ℕ) (u v : V) :
    ∑ w ∈ G.neighborFinset v, nw G (i + 2) u w + nw G (i + 1) u v
      = nw G (i + 3) u v + G.degree v * nw G (i + 1) u v := by
  have := sum_congr rfl fun y (hy : y ∈ G.neighborFinset u) => nb_end i u y v (by simpa using hy)
  rw [sum_add_distrib, sum_add_distrib, sum_comm, ← mul_sum] at this
  exact this

lemma nw_end_one (u v : V) :
    ∑ w ∈ G.neighborFinset v, nw G 1 u w = nw G 2 u v + G.degree v * nw G 0 u v := by
  have e1 : ∑ w ∈ G.neighborFinset v, nw G 1 u w
      = ∑ w ∈ G.neighborFinset u, if G.Adj w v then 1 else 0 := by
    simp only [nw, nb]; rw [sum_comm]
    exact sum_congr rfl fun w _ => by simp [G.adj_comm]
  rw [e1]
  by_cases huv : u = v
  · subst huv
    have e2 : nw G 2 u u = 0 := by
      simp only [nw, nb]
      exact sum_eq_zero fun w _ => sum_eq_zero fun y hy => ite_eq_right (mem_erase.1 hy).1
    rw [e2, sum_congr rfl fun w hw => ite_eq_left (by simpa [G.adj_comm] using hw)]
    simp [nw]
  · simp only [nw, nb, huv, ite_false, add_zero, mul_zero]
    exact sum_congr rfl fun w _ => by simp [Ne.symm huv]

/-- Walks of length up to `n + 1`, extended at the far end. -/
lemma upTo_end (n : ℕ) (u v : V) :
    ∑ w ∈ G.neighborFinset v, upTo G (n + 1) u w + upTo G n u v
      = upTo G (n + 2) u v + G.degree v * upTo G n u v := by
  have e : ∀ m a, upTo G (m + 1) u a = upTo G m u a + nw G (m + 1) u a := by
    intro m a; simp [upTo, sum_range_succ]
  induction n with
  | zero =>
    have h0 : ∑ w ∈ G.neighborFinset v, nw G 0 u w = nw G 1 u v := by
      simp [nw, nb, G.adj_comm]
    have z : ∀ a, upTo G 0 u a = nw G 0 u a := by intro a; simp [upTo]
    rw [sum_congr rfl fun w _ => e 0 w, sum_add_distrib, nw_end_one, e 1, e 0]
    simp only [z]; rw [h0]; ring
  | succ n ih =>
    have h1 := nw_end (G := G) n u v
    rw [sum_congr rfl fun w _ => e (n + 1) w, sum_add_distrib, e (n + 2) v, e n v]
    linarith

lemma upTo_start (n : ℕ) (u v : V) :
    ∑ w ∈ G.neighborFinset u, upTo G (n + 1) w v + upTo G n u v
      = upTo G (n + 2) u v + G.degree u * upTo G n u v := by
  have e : ∀ m a, upTo G (m + 1) a v = upTo G m a v + nw G (m + 1) a v := by
    intro m a; simp [upTo, sum_range_succ]
  have more : ∀ i, ∑ w ∈ G.neighborFinset u, nw G (i + 2) w v + nw G (i + 1) u v
      = nw G (i + 3) u v + G.degree u * nw G (i + 1) u v := by
    intro i
    rw [sum_congr rfl fun w hw => nw_split (by simpa using hw) (i + 1) v, sum_add_distrib]
    have : ∀ w ∈ G.neighborFinset u, nb G (i + 1) w u v
        + nb G i u w v = ∑ y ∈ G.neighborFinset u, nb G i u y v := fun w hw => sum_erase_add _ _ hw
    have h2 := sum_congr rfl this
    rw [sum_add_distrib, sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree] at h2
    simp only [nw] at h2 ⊢
    linarith
  induction n with
  | zero =>
    have h0 : ∑ w ∈ G.neighborFinset u, nw G 0 w v = nw G 1 u v := by simp [nw, nb]
    have h1 : ∑ w ∈ G.neighborFinset u, nw G 1 w v = nw G 2 u v + G.degree u * nw G 0 u v := by
      rw [sum_congr rfl fun w hw => nw_split (by simpa using hw) 0 v, sum_add_distrib]
      congr 1
      simp [nb, nw]
    have z : ∀ a, upTo G 0 a v = nw G 0 a v := by intro a; simp [upTo]
    rw [sum_congr rfl fun w _ => e 0 w, sum_add_distrib, h1, e 1, e 0]
    simp only [z]; rw [h0]; ring
  | succ n ih =>
    have h1 := more n
    rw [sum_congr rfl fun w _ => e (n + 1) w, sum_add_distrib, e (n + 2) u, e n u]
    linarith

section One

variable {d : ℕ} (U : ∀ u v, upTo G d u v = 1)
include U

lemma last_step (hd : 1 ≤ d) {u v : V} :
    (nw G (d + 1) u v ≠ 0 → nw G d u v ≠ 0) ∧
    (nw G d u v ≠ 0 → G.degree v = 1 + nw G (d + 1) u v ∧ G.degree u = 1 + nw G (d + 1) u v) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have e : ∀ m, upTo G (m + 1) u v = upTo G m u v + nw G (m + 1) u v := by
    intro m; simp [upTo, sum_range_succ]
  have h1 := upTo_end (G := G) n u v
  have h2 := upTo_start (G := G) n u v
  rw [sum_congr rfl fun w _ => U u w, e (n + 1), U] at h1
  rw [sum_congr rfl fun w _ => U w v, e (n + 1), U] at h2
  have h3 := e n
  rw [U] at h3
  simp only [sum_const, smul_eq_mul, mul_one, G.card_neighborFinset_eq_degree] at h1 h2
  rcases (by omega : upTo G n u v = 0 ∧ nw G (n + 1) u v = 1 ∨ upTo G n u v = 1 ∧ nw G (n + 1) u v = 0)
    with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a] at h1 h2
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · rw [a] at h1 h2
    exact ⟨fun _ => by omega, fun _ => by omega⟩

omit U in
lemma nb_walk : ∀ i x u v, nb G i x u v ≠ 0 → ∃ p : G.Walk u v, p.length = i := by
  intro i
  induction i with
  | zero =>
    intro x u v h
    have : u = v := by by_contra hc; exact h (by simp [nb, hc])
    subst this; exact ⟨.nil, rfl⟩
  | succ i ih =>
    intro x u v h
    obtain ⟨w, hw, hwv⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨p, hp⟩ := ih u w v hwv
    exact ⟨.cons (by simpa using (mem_erase.1 hw).2) p, by simp [hp]⟩

lemma walk_le (u v : V) : ∃ p : G.Walk u v, p.length ≤ d := by
  have h : upTo G d u v ≠ 0 := by rw [U]; exact one_ne_zero
  obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero h
  have hi := mem_range.1 hi
  cases i with
  | zero =>
    have : u = v := by by_contra hc; exact h (by simp [nw, hc])
    subst this; exact ⟨.nil, by simp⟩
  | succ i =>
    obtain ⟨w, hw, hwv⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨p, hp⟩ := nb_walk i u w v hwv
    exact ⟨.cons (by simpa using hw) p, by simp [hp]; omega⟩

lemma conn [Nonempty V] : G.Connected :=
  ⟨fun u v => ⟨(walk_le U u v).choose⟩⟩

lemma dist_le_of (u v : V) : G.dist u v ≤ d := by
  obtain ⟨p, hp⟩ := walk_le U u v
  exact (SimpleGraph.dist_le p).trans hp

omit U in
lemma go_on (h2 : ∀ v, 2 ≤ G.degree v) : ∀ i x u, G.Adj x u → ∃ v, nb G i x u v ≠ 0 := by
  intro i
  induction i with
  | zero => intro x u _; exact ⟨u, by simp [nb]⟩
  | succ i ih =>
    intro x u hx
    have hc : 0 < ((G.neighborFinset u).erase x).card := by
      rw [card_erase_of_mem (by simpa using hx.symm), G.card_neighborFinset_eq_degree]
      have := h2 u; omega
    obtain ⟨w, hw⟩ := card_pos.1 hc
    obtain ⟨v, hv⟩ := ih u w (by simpa using (mem_erase.1 hw).2)
    exact ⟨v, fun h0 => hv (sum_eq_zero_iff.1 h0 w hw)⟩

/-- With no vertex of degree at most one, all degrees are equal. -/
lemma degree_eq [Nonempty V] (hd : 1 ≤ d) (h2 : ∀ v, 2 ≤ G.degree v) (u v : V) :
    G.degree u = G.degree v := by
  have adj : ∀ {u w}, G.Adj u w → G.degree u = G.degree w := by
    intro u w huw
    obtain ⟨v, hv⟩ := go_on h2 d u w huw
    have a : nw G (d + 1) u v ≠ 0 := fun h0 => hv (sum_eq_zero_iff.1 h0 w (by simpa using huw))
    have b : nw G d w v ≠ 0 := by
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
      have := nw_split huw n v
      omega
    have a' := (last_step U hd).2 ((last_step U hd).1 a)
    have b' := (last_step U hd).2 b
    omega
  obtain ⟨p⟩ := (conn U).preconnected u v
  induction p with
  | nil => rfl
  | cons h _ ih => exact (adj h).trans ih

omit U in
lemma sum_nb_eq {q : ℕ} (hdeg : ∀ v, G.degree v = q + 1) :
    ∀ i x u, G.Adj x u → ∑ v, nb G i x u v = q ^ i := by
  intro i
  induction i with
  | zero => intro x u _; simp [nb]
  | succ i ih =>
    intro x u hx
    simp only [nb]
    rw [sum_comm, sum_congr rfl fun w hw => ih u w (by simpa using (mem_erase.1 hw).2), sum_const,
      card_erase_of_mem (by simpa using hx.symm), G.card_neighborFinset_eq_degree, hdeg]
    simp [pow_succ']

lemma card_eq_moore [Nonempty V] {q : ℕ} (hdeg : ∀ v, G.degree v = q + 1) :
    Fintype.card V = 1 + (q + 1) * ∑ i ∈ range d, q ^ i := by
  obtain ⟨u⟩ := ‹Nonempty V›
  have h : ∑ v, upTo G d u v = Fintype.card V := by simp [U]
  rw [← h]
  simp only [upTo]
  rw [sum_comm, sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp [nw]
  · refine sum_congr rfl fun i _ => ?_
    simp only [nw]
    rw [sum_comm, sum_congr rfl fun w hw => sum_nb_eq hdeg i u w (by simpa using hw)]
    simp [hdeg]

omit U in
lemma sum_deg (u : V) (m : ℕ) : ∑ v, G.degree v * upTo G m u v + 2
    = ∑ v, upTo G (m + 1) u v + ∑ v, upTo G m u v := by
  induction m with
  | zero =>
    have e : ∀ v, upTo G 1 u v = nw G 0 u v + (if G.Adj u v then 1 else 0) := by
      intro v; rw [← nw_one_eq]; simp [upTo, sum_range_succ]
    simp only [e, sum_add_distrib, sum_adj]
    simp [upTo, nw]; ring
  | succ m ih =>
    have h := sum_congr rfl fun v (_ : v ∈ univ) => upTo_end (G := G) m u v
    rw [sum_add_distrib, sum_add_distrib] at h
    have sw : ∑ v, ∑ w ∈ G.neighborFinset v, upTo G (m + 1) u w
        = ∑ w, G.degree w * upTo G (m + 1) u w := by
      simp only [SimpleGraph.neighborFinset_eq_filter, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_adj w, sum_mul]
      exact sum_congr rfl fun v _ => by simp [G.adj_comm]
    rw [sw] at h
    have h' : ∑ v, upTo G (m + 1 + 1) u v = ∑ v, upTo G (m + 2) u v := rfl
    omega

/-- A vertex of degree at most one forces a tree. -/
lemma tree_of_leaf [Nonempty V] (hd : 1 ≤ d) {u : V} (hu : G.degree u ≤ 1) : G.IsTree := by
  have h0 : ∀ v, nw G (d + 1) u v = 0 := by
    intro v
    by_contra h
    have := ((last_step U hd).2 ((last_step U hd).1 h)).2
    omega
  have h1 := sum_deg (G := G) u d
  have e : ∀ v, upTo G (d + 1) u v = 1 := by
    intro v
    have : upTo G (d + 1) u v = upTo G d u v + nw G (d + 1) u v := by simp [upTo, sum_range_succ]
    rw [this, h0, U]
  simp only [U, e, mul_one, G.sum_degrees_eq_twice_card_edges] at h1
  simp at h1
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨conn U, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  omega

/-- **Exactly one walk of length at most `d ≥ 3` between any two vertices**, among walks that
never turn back: the graph is a tree, or the cycle with `2d + 1` vertices. -/
theorem classify [Nonempty V] (hd : 3 ≤ d) :
    (G.IsTree ∧ ∃ u, G.degree u ≤ 1) ∨
      (G.Connected ∧ (∀ v, G.degree v = 2) ∧ Fintype.card V = 2 * d + 1) := by
  by_cases h : ∃ u, G.degree u ≤ 1
  · obtain ⟨u, hu⟩ := h
    exact .inl ⟨tree_of_leaf U (by omega) hu, u, hu⟩
  right
  push Not at h
  obtain ⟨u⟩ := ‹Nonempty V›
  have : Nonempty V := ⟨u⟩
  obtain ⟨q, hq⟩ : ∃ q, G.degree u = q + 1 := ⟨G.degree u - 1, by have := h u; omega⟩
  have hreg : ∀ v, G.degree v = q + 1 := fun v => by rw [← hq]; exact degree_eq U (by omega) h v u
  have hcard := card_eq_moore U hreg
  have hq1 : q = 1 := by
    have h2 := h u
    by_contra hne
    have := moore_diameter_le_two (G := G) (k := q + 1) (d := d) (by omega)
      (fun v => (hreg v).le) (conn U) (dist_le_of U) (by simpa using hcard.ge)
    omega
  subst hq1
  exact ⟨conn U, hreg, by rw [hcard]; simp; ring⟩

end One

/-- **Graphs taking turns at diameter `d ≥ 3`.** In an endless sequence of graphs on a finite
vertex set, each completed by the next, all graphs are equal from some point on. The final graph
has all distances at most `d`, and it is a tree or the cycle with `2d + 1` vertices. -/
theorem taking_turns [Nonempty V] {d : ℕ} (hd : 3 ≤ d) (M : ℕ → SimpleGraph V)
    [∀ i, DecidableRel (M i).Adj] (h : ∀ i, Turn d (M i) (M (i + 1))) :
    ∃ n, (∀ i, n ≤ i → M i = M n) ∧ (∀ u v, (M n).dist u v ≤ d) ∧ ((M n).IsTree ∨
      ((M n).Connected ∧ (∀ v, (M n).degree v = 2) ∧ Fintype.card V = 2 * d + 1)) := by
  obtain ⟨n, hn, U⟩ := eventually_settled M (fun _ => .inl hd) h
  exact ⟨n, hn, dist_le_of U, (classify U hd).imp_left And.left⟩

/-- No endless sequence contains a graph with all degrees at least three. -/
theorem no_taking_turns [Nonempty V] {d : ℕ} (hd : 3 ≤ d) (M : ℕ → SimpleGraph V)
    [∀ i, DecidableRel (M i).Adj] (h : ∀ i, Turn d (M i) (M (i + 1)))
    {j : ℕ} (hj : ∀ v, 3 ≤ (M j).degree v) : False := by
  obtain ⟨n, hn, U⟩ := eventually_settled M (fun _ => .inl hd) h
  have mono : ∀ v, Monotone fun i => (M i).degree v := fun v =>
    monotone_nat_of_le_succ fun i => degree_le (.inl hd) (h i) v
  have e := hn (max j n) (le_max_right _ _)
  have U' : ∀ u v, upTo (M (max j n)) d u v = 1 := by
    intro u v; have := U u v; convert this
  have big : ∀ v, 3 ≤ (M (max j n)).degree v := fun v => (hj v).trans (mono v (le_max_left _ _))
  rcases classify U' hd with ⟨-, u, hu⟩ | ⟨-, hu, -⟩
  · have := big u; omega
  · obtain ⟨u⟩ := ‹Nonempty V›
    have := big u; have := hu u; omega

/-- Two graphs completing each other at `d ≥ 3` are equal. No regularity is assumed. -/
theorem two_graphs_equal {d : ℕ} (hd : 3 ≤ d) (h1 : Turn d M N) (h2 : Turn d N M) : M = N :=
  (settled (.inl hd) h1 fun u => degree_le (.inl hd) h2 u).1

/-- At diameter two the same holds for graphs without triangles. -/
theorem two_graphs_equal_of_triangle_free (hM : M.CliqueFree 3) (hN : N.CliqueFree 3)
    (h1 : Turn 2 M N) (h2 : Turn 2 N M) : M = N :=
  (settled (.inr ⟨rfl, hM⟩) h1 fun u => degree_le (.inr ⟨rfl, hN⟩) h2 u).1

end LargeDiameter
