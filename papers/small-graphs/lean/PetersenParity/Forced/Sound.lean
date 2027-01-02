import PetersenParity.Forced.Search
/-! # The search is right -/
set_option linter.unusedSectionVars false
namespace PetersenParity.Forced
open PetersenParity Finset

theorem tb_eq (r i : ℕ) : tb r i = Nat.testBit r i := by
  have h1 : tb r i = Nat.beq ((r >>> i) &&& 1) 1 := rfl
  rw [h1, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (r >>> i) with h | h <;> rw [h] <;> rfl

theorem blt_lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Eq.mp Nat.blt_eq h
theorem rw'_eq (A i : ℕ) : rw' A i = row A i := rfl
theorem bit_eq (i : ℕ) : bit i = 2 ^ i := rfl
theorem tb_rw {A i j : ℕ} : tb (rw' A i) j = true ↔ j < 64 ∧ adj A i j = true := by
  rw [tb_eq, rw'_eq, testBit_row]
theorem tb_lor {a b i : ℕ} : tb (Nat.lor a b) i = true ↔ tb a i = true ∨ tb b i = true := by
  simp only [tb_eq]; rw [show Nat.lor a b = a ||| b from rfl, Nat.testBit_or, Bool.or_eq_true]
theorem tb_bit {a i : ℕ} : tb (bit a) i = true ↔ a = i := by
  rw [tb_eq, bit_eq, Nat.testBit_two_pow]; simp
theorem tb_del {a b i : ℕ} : tb (del a b) i = true ↔ tb a i = true ∧ tb b i = false := by
  simp only [tb_eq, del]; rw [show Nat.xor a (Nat.land a b) = a ^^^ (a &&& b) from rfl, Nat.testBit_xor, Nat.testBit_and]
  cases Nat.testBit a i <;> cases Nat.testBit b i <;> simp

theorem top {r : ℕ} (h : Nat.beq r 0 = false) : tb r (Nat.log2 r) = true := by
  have : r ≠ 0 := by rintro rfl; exact Bool.noConfusion h
  rw [tb_eq]; exact Nat.testBit_log2 this

theorem tb_xor {r i j : ℕ} (h : tb r i = true) : tb (Nat.xor r (bit i)) j = true ↔ tb r j = true ∧ j ≠ i := by
  simp only [tb_eq, bit_eq] at *
  rw [show Nat.xor r (2 ^ i) = r ^^^ 2 ^ i from rfl, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e : i = j
  · subst e; simp [h]
  · simp [e, Ne.symm e]

theorem anyB_spec {p : ℕ → Bool} {f : ℕ} : ∀ {r : ℕ}, anyB p f r = true → ∃ i, tb r i = true ∧ p i = true := by
  induction f with
  | zero => intro r h; exact Bool.noConfusion h
  | succ f ih =>
    intro r h
    have e : anyB p (f + 1) r = cd (Nat.beq r 0) false
      (force (Nat.log2 r) fun i => cd (p i) true (force (Nat.xor r (bit i)) (anyB p f))) := rfl
    rw [e] at h
    simp only [force_eq] at h
    cases h0 : Nat.beq r 0
    · rw [h0, cd_false] at h
      by_cases hp : p (Nat.log2 r) = true
      · exact ⟨_, top h0, hp⟩
      · rw [Bool.not_eq_true] at hp; rw [hp] at h
        obtain ⟨i, hi, h⟩ := ih h
        exact ⟨i, ((tb_xor (top h0)).1 hi).1, h⟩
    · rw [h0] at h; exact Bool.noConfusion h

theorem allN_iff {p : ℕ → Bool} {n : ℕ} : allN p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    have : allN p (n + 1) = cd (p n) (allN p n) false := rfl
    rw [this]
    constructor
    · intro h i hi
      by_cases hp : p n = true
      · rw [hp] at h
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q | rfl
        · exact ih.1 h i q
        · exact hp
      · rw [Bool.not_eq_true] at hp; rw [hp] at h; exact Bool.noConfusion h
    · intro h; rw [h n (by omega)]; exact ih.2 fun i hi => h i (by omega)

theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : sumN f (n + 1) = f n + sumN f n := rfl
    rw [this, sum_range_succ, ih, add_comm]

theorem cnt_eq {f : ℕ} : ∀ {r : ℕ} (s : Finset ℕ), (∀ i, tb r i = true ↔ i ∈ s) → cnt f r = min f s.card := by
  induction f with
  | zero => intro r s _; simp [cnt]
  | succ f ih =>
    intro r s hs
    have e : cnt (f + 1) r = cd (Nat.beq r 0) 0 (Nat.succ (force (Nat.xor r (bit (Nat.log2 r))) (cnt f))) := rfl
    rw [e, force_eq]
    cases h0 : Nat.beq r 0
    · have h1 := (hs _).1 (top h0)
      rw [cd_false, ih (s.erase (Nat.log2 r)) fun i => by rw [tb_xor (top h0), hs, mem_erase, and_comm], card_erase_of_mem h1]
      have := card_pos.2 ⟨_, h1⟩
      omega
    · have : r = 0 := Nat.eq_of_beq_eq_true h0
      subst this
      have : s = ∅ := eq_empty_of_forall_notMem fun i hi => by have := (hs i).2 hi; rw [tb_eq] at this; simp at this
      rw [this]; simp

theorem one_spec {o i j : ℕ} (h : one o = true) (hi : tb o i = true) (hj : tb o j = true) : i = j := by
  have h : cd (Nat.beq o 0) true (Nat.beq o (Nat.pow 2 (Nat.log2 o))) = true := by
    rw [one] at h; cases o <;> exact h
  by_cases h0 : o = 0
  · subst h0; rw [tb_eq] at hi; simp at hi
  have : Nat.beq o 0 = false := by cases o with
    | zero => exact absurd rfl h0
    | succ => rfl
  rw [this] at h
  have h : o = bit (Nat.log2 o) := Nat.eq_of_beq_eq_true h
  rw [h, tb_bit] at hi hj; exact hi.symm.trans hj

theorem tb_orB {g : ℕ → ℕ} {f w : ℕ} : ∀ {r : ℕ}, tb (orB g f r) w = true → ∃ i, tb r i = true ∧ tb (g i) w = true := by
  induction f with
  | zero => intro r h; rw [show orB g 0 r = 0 from rfl, tb_eq] at h; simp at h
  | succ f ih =>
    intro r h
    have e : orB g (f + 1) r = cd (Nat.beq r 0) 0
      (force (Nat.log2 r) fun i => Nat.lor (g i) (force (Nat.xor r (bit i)) (orB g f))) := rfl
    rw [e] at h
    simp only [force_eq] at h
    cases h0 : Nat.beq r 0
    · rw [h0, cd_false, tb_lor] at h
      rcases h with h | h
      · exact ⟨_, top h0, h⟩
      · obtain ⟨i, hi, h⟩ := ih h
        exact ⟨i, ((tb_xor (top h0)).1 hi).1, h⟩
    · rw [h0, cd_true, tb_eq] at h; simp at h

theorem tb_sp {A r w : ℕ} (h : tb (sp A r) w = true) : ∃ i, tb r i = true ∧ tb (rw' A i) w = true := tb_orB h

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- `x` has exactly two neighbours. -/
def Two (H : SimpleGraph W) [DecidableRel H.Adj] (x : W) : Prop := H.degree x = 2
/-- At most one neighbour of `s` besides `t` has more than two neighbours. -/
def End (H : SimpleGraph W) [DecidableRel H.Adj] (s t : W) : Prop := ∃ a, ∀ w, H.Adj s w → w ≠ t → w = a ∨ Two H w

/-- A pattern that the second rule does not reduce, with the bounds used in the search. -/
structure Stiff (H : SimpleGraph W) [DecidableRel H.Adj] (d nmax ex : ℕ) (b : Bool) : Prop where
  g5 : Girth5 H
  two_le : 2 ≤ d
  deg : ∀ w, d ≤ H.degree w
  card : Fintype.card W ≤ nmax
  line : ∀ s t, H.Adj s t → End H s t → End H t s → False
  sum : b = true → ∑ w, (H.degree w - 2) ≤ ex

/-- The state `m, P, A, S` is a part of `H` that starts at the point `o`. -/
structure Part (H : SimpleGraph W) [DecidableRel H.Adj] (o : W) (φ : ℕ → W) (m P A S : ℕ) : Prop extends Draws H φ m A where
  zero : φ 0 = o
  full : ∀ i < m, tb P i = true → ∀ w, H.Adj (φ i) w → ∃ j < m, Forced.adj A i j = true ∧ φ j = w
  small : ∀ i, tb S i = true → i < m ∧ Two H (φ i)
  fin : ∀ i, m ≤ i → tb P i = false
  reach : ∀ C : Set W, (∀ a ∈ C, ∀ b, H.Adj a b → b ∈ C) → o ∈ C → ∀ i < m, φ i ∈ C

variable {d nmax ex : ℕ} {b : Bool} {o : W} {φ : ℕ → W} {m P A S : ℕ}

theorem Part.okEnd (h : Part H o φ m P A S) {s t : ℕ} (hs : s < m) (hP : tb P s = true) (hk : okEnd A S s t = true) :
    End H (φ s) (φ t) := by
  rw [Forced.okEnd, force_eq, force_eq] at hk
  have hk : one (del (rw' A s) (Nat.lor S (bit t))) = true := hk
  have key : ∀ w, H.Adj (φ s) w → w ≠ φ t → (∃ j, tb (del (rw' A s) (Nat.lor S (bit t))) j = true ∧ φ j = w) ∨ Two H w := by
    intro w hw ne
    obtain ⟨j, hj, a, rfl⟩ := h.full s hs hP w hw
    by_cases q : tb S j = true
    · exact Or.inr (h.small j q).2
    · refine Or.inl ⟨j, tb_del.2 ⟨tb_rw.2 ⟨lt_of_lt_of_le hj h.le, a⟩, ?_⟩, rfl⟩
      rw [← Bool.not_eq_true, tb_lor, tb_bit]
      rintro (q' | rfl)
      · exact q q'
      · exact ne rfl
  by_cases e : ∃ j, tb (del (rw' A s) (Nat.lor S (bit t))) j = true
  · obtain ⟨j, hj⟩ := e
    refine ⟨φ j, fun w hw ne => ?_⟩
    rcases key w hw ne with ⟨i, hi, rfl⟩ | q
    · exact Or.inl (congrArg φ (one_spec hk hi hj))
    · exact Or.inr q
  · refine ⟨φ t, fun w hw ne => ?_⟩
    rcases key w hw ne with ⟨i, hi, rfl⟩ | q
    · exact absurd ⟨i, hi⟩ e
    · exact Or.inr q

theorem cond_split {p q r : Bool} (h : cd p q r = true) : (p = true ∧ q = true) ∨ (p = false ∧ r = true) := by
  cases p
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl ⟨rfl, h⟩

theorem cond_and {p q : Bool} (h : cd p q false = true) : p = true ∧ q = true := by
  cases p
  · exact Bool.noConfusion h
  · exact ⟨rfl, h⟩

theorem tb_land {a b i : ℕ} : tb (Nat.land a b) i = true ↔ tb a i = true ∧ tb b i = true := by
  simp only [tb_eq]; rw [show Nat.land a b = a &&& b from rfl, Nat.testBit_and, Bool.and_eq_true]

theorem Part.okLine (hH : Stiff H d nmax ex b) (h : Part H o φ m P A S) {s t : ℕ} (hs : tb P s = true) (ht : tb P t = true)
    (ha : adj A s t = true) (ht64 : t < 64) (hk : okLine A S s t = true) : False := by
  obtain ⟨hs', ht', e⟩ := h.adj s t ht64 ha
  obtain ⟨h1, h2⟩ := cond_and hk
  exact hH.line _ _ e (h.okEnd hs' hs h1) (h.okEnd ht' ht h2)

theorem Part.loose2 (hH : Stiff H d nmax ex b) (h : Part H o φ m P A S) {s : ℕ} (hs : tb P s = true)
    (hk : loose2 P A S s = true) : False := by
  rw [Forced.loose2, force_eq] at hk
  obtain ⟨t, h3, hk⟩ := anyB_spec hk
  obtain ⟨h3, h4⟩ := tb_land.1 h3
  exact h.okLine hH hs h4 (tb_rw.1 h3).2 (tb_rw.1 h3).1 hk

theorem Part.loose (hH : Stiff H d nmax ex b) (h : Part H o φ m P A S) {u : ℕ} {c : Bool} (hu : tb P u = true)
    (hk : loose P A S u c = true) : False := by
  rw [Forced.loose, force_eq] at hk
  obtain ⟨s, h1, hk⟩ := anyB_spec hk
  obtain ⟨h1, h2⟩ := tb_land.1 h1
  rcases cond_split hk with ⟨hk, -⟩ | ⟨-, hk⟩
  · exact h.okLine hH hu h2 (tb_rw.1 h1).2 (tb_rw.1 h1).1 hk
  · exact h.loose2 hH h2 (cond_and hk).2

theorem End.of_two {x y : W} (hx : Two H x) (hy : H.Adj x y) : End H x y := by
  have : (H.neighborFinset x).card = 2 := by rw [H.card_neighborFinset_eq_degree]; exact hx
  obtain ⟨a, b, hab, e⟩ := card_eq_two.1 this
  have h : ∀ w, H.Adj x w ↔ w = a ∨ w = b := fun w => by rw [← H.mem_neighborFinset, e]; simp
  rcases (h y).1 hy with rfl | rfl
  · exact ⟨b, fun w hw ne => Or.inl (((h w).1 hw).resolve_left ne)⟩
  · exact ⟨a, fun w hw ne => Or.inl (((h w).1 hw).resolve_right ne)⟩

theorem Part.cnt_eq (h : Draws H φ m A) {i : ℕ} :
    cnt 16 (rw' A i) = min 16 ((range m).filter fun j => tb (rw' A i) j = true).card :=
  Forced.cnt_eq _ fun j => by
    rw [mem_filter, mem_range]
    exact ⟨fun q => ⟨(h.adj _ _ (tb_rw.1 q).1 (tb_rw.1 q).2).2.1, q⟩, fun q => q.2⟩

theorem Part.cnt_le (h : Part H o φ m P A S) {i : ℕ} : cnt 16 (rw' A i) ≤ H.degree (φ i) := by
  rw [Part.cnt_eq h.toDraws, ← H.card_neighborFinset_eq_degree]
  refine (min_le_right _ _).trans (card_le_card_of_injOn φ (fun j hj => ?_) fun j hj j' hj' e => ?_)
  · obtain ⟨hj, q⟩ := mem_filter.1 hj
    have q := tb_rw.1 q
    simpa using (h.adj _ _ q.1 q.2).2.2
  · exact h.inj _ (by simpa using (mem_filter.1 hj).1) _ (by simpa using (mem_filter.1 hj').1) e

theorem Part.low (hH : Stiff H d nmax ex b) (h : Part H o φ m P A S) (i : ℕ) :
    low d P A S i ≤ H.degree (φ i) - 2 := by
  have h1 := h.cnt_le (i := i)
  have h2 := hH.deg (φ i)
  have h3 := hH.two_le
  rw [Forced.low, force_eq, force_eq, low2]
  have e : Nat.sub (cnt 16 (rw' A i)) 2 = cnt 16 (rw' A i) - 2 := rfl
  have e' : Nat.sub d 2 = d - 2 := rfl
  rw [e, e']
  cases tb P i
  · rw [cd_false]
    cases hc : Nat.beq (cnt 16 (rw' A i) - 2) 0
    · rw [cd_false]; omega
    · rw [cd_true]
      cases ht : three P A S i (rw' A i)
      · rw [cd_false]; omega
      · rw [cd_true]
        rw [Forced.three, force_eq] at ht
        obtain ⟨y, a1, ht⟩ := anyB_spec ht
        obtain ⟨a2, ht⟩ := cond_and ht
        have a := h.adj _ _ (tb_rw.1 a1).1 (tb_rw.1 a1).2
        have : ¬ Two H (φ i) := fun q => by
          rcases cond_split ht with ⟨ht, -⟩ | ⟨-, ht⟩
          · exact hH.line _ _ a.2.2 (End.of_two q a.2.2) (h.okEnd a.2.1 a2 ht)
          · have h' : Part H o φ m P A (Nat.lor S (bit i)) := { h with
              small := fun j hj => by
                rcases tb_lor.1 hj with hj | hj
                · exact h.small j hj
                · rw [← tb_bit.1 hj]; exact ⟨a.1, q⟩ }
            exact h'.loose2 hH a2 ht
        unfold Two at this; omega
  · rw [cd_true]; omega

/-- The bounds add up. -/
theorem Part.sum_le (hH : Stiff H d nmax ex b) (h : Part H o φ m P A S) (hb : b = true) {u : ℕ} (hu : u < m) :
    (sumN (Forced.low d P A S) m - Forced.low d P A S u) + (H.degree (φ u) - 2) ≤ ex ∧ sumN (Forced.low d P A S) m ≤ ex := by
  have hu' : u ∈ range m := by simpa using hu
  have h1 : ∑ i ∈ range m, (H.degree (φ i) - 2) ≤ ex := by
    refine le_trans ?_ (hH.sum hb)
    rw [← sum_image (s := range m) (g := φ) (f := fun w => H.degree w - 2) (fun i hi j hj e =>
      h.inj i (by simpa using hi) j (by simpa using hj) e)]
    exact sum_le_sum_of_subset (subset_univ _)
  have h2 : ∀ i ∈ range m, Forced.low d P A S i ≤ H.degree (φ i) - 2 := fun i _ => h.low hH i
  rw [sumN_eq]
  have h3 := sum_le_sum h2
  rw [← add_sum_erase _ _ hu'] at h1 h3 ⊢
  have h4 : ∑ i ∈ (range m).erase u, Forced.low d P A S i ≤ ∑ i ∈ (range m).erase u, (H.degree (φ i) - 2) :=
    sum_le_sum fun i hi => h2 i (mem_of_mem_erase hi)
  refine ⟨?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]; omega
  · have := h2 u hu'; omega

/-- The state after the neighbours of `u` among the drawn points are known. -/
structure Mid (H : SimpleGraph W) (φ : ℕ → W) (m A u B : ℕ) : Prop extends Draws H φ m B where
  mono : ∀ i j, j < 64 → Forced.adj A i j = true → Forced.adj B i j = true
  all : ∀ w < m, H.Adj (φ u) (φ w) → Forced.adj B u w = true

theorem subs_sound (g : Girth5 H) {u : ℕ} {k : ℕ → Bool} {Q : Prop} (hu : u < m) (hA : Draws H φ m A)
    (hk : ∀ B, Mid H φ m A u B → k B = true → Q) : ∀ n ≤ m, ∀ B C, Draws H φ m B →
    (∀ i j, j < 64 → adj A i j = true → adj B i j = true) →
    (∀ w < m, n ≤ w → H.Adj (φ u) (φ w) → adj B u w = true) →
    (∀ w < n, tb C w = false → H.Adj (φ u) (φ w) → adj B u w = true) → subs A u k n B C = true → Q := by
  have le := hA.le
  intro n
  induction n with
  | zero => intro _ B C h1 h2 h3 _ h5; exact hk B ⟨h1, h2, fun w hw => h3 w hw (by omega)⟩ h5
  | succ n ih =>
    intro hn B C h1 h2 h3 h4 h5
    have e : subs A u k (n + 1) B C = cd (tb C n) (cd (subs A u k n B C) (force (force (rw' A n) (subs2 A C)) fun C' =>
      force (addE B u n) fun B' => subs A u k n B' C') false) (subs A u k n B C) := rfl
    rw [e] at h5
    simp only [force_eq] at h5
    have skip : (H.Adj (φ u) (φ n) → adj B u n = true) → subs A u k n B C = true → Q := fun h q =>
      ih (by omega) B C h1 h2 (fun w hw hw' a => by
        rcases Nat.lt_or_eq_of_le hw' with q | rfl
        · exact h3 w hw q a
        · exact h a) (fun w hw => h4 w (by omega)) q
    rcases cond_split h5 with ⟨hC, h5⟩ | ⟨hC, h5⟩
    · obtain ⟨h6, h7⟩ := cond_and h5
      by_cases a : H.Adj (φ u) (φ n)
      · have mono : ∀ i j, j < 64 → adj B i j = true → adj (addE B u n) i j = true := fun i j hj q =>
          (adj_addE (by omega) (by omega) hj).2 (Or.inl q)
        have un : adj (addE B u n) u n = true := (adj_addE (by omega) (by omega) (by omega)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        refine ih (by omega) _ _ (h1.addE hu (by omega) a) (fun i j hj q => mono i j hj (h2 i j hj q)) (fun w hw hw' q => ?_)
          (fun w hw hw' q => ?_) h7
        · rcases Nat.lt_or_eq_of_le hw' with p | rfl
          · exact mono _ _ (by omega) (h3 w hw p q)
          · exact un
        · have hw6 : w < 64 := by omega
          by_cases c1 : tb (rw' A n) w = true
          · exact (g.tri q (hA.adj n w hw6 (tb_rw.1 c1).2).2.2.symm a.symm).elim
          by_cases c2 : tb (sp A (rw' A n)) w = true
          · obtain ⟨x, p1, p2⟩ := tb_sp c2
            have p1 := (tb_rw.1 p1).2
            have p2 := (tb_rw.1 p2).2
            have hx := (hA.adj _ _ hw6 p2).1
            have ne : φ n ≠ φ w := fun e => by have := h1.inj n (by omega) w (by omega) e; omega
            have : u = x := h1.inj u hu x hx (g.uniq ne a q (hA.adj _ _ (by omega) p1).2.2.symm (hA.adj _ _ hw6 p2).2.2)
            subst this
            exact mono _ _ hw6 (h2 _ _ hw6 p2)
          · refine mono _ _ hw6 (h4 w (by omega) ?_ q)
            rw [Bool.not_eq_true] at c1 c2
            by_contra c3
            rw [Bool.not_eq_false] at c3
            have c4 : tb (subs2 A C (rw' A n)) w = true := tb_del.2 ⟨tb_del.2 ⟨c3, c1⟩, c2⟩
            rw [hw'] at c4; exact Bool.noConfusion c4
      · exact skip (fun q => absurd q a) h6
    · exact skip (h4 n (by omega) hC) h5

theorem cand_sound (g : Girth5 H) (h : Part H o φ m P A S) {u P' : ℕ} (hu : u < m)
    (hP' : ∀ i, tb P' i = true → tb P i = true ∨ i = u) :
    ∀ w < m, tb (cand m A P' u) w = false → H.Adj (φ u) (φ w) → adj A u w = true := by
  intro w hw hc a
  have le := h.le
  have w6 : w < 64 := by omega
  by_contra na
  have big : tb (Nat.sub (bit m) 1) w = true := by
    rw [tb_eq, bit_eq, show Nat.sub (2 ^ m) 1 = 2 ^ m - 1 from rfl, Nat.testBit_two_pow_sub_one]; simpa using hw
  have np : tb P' w = false := by
    rw [← Bool.not_eq_true]; intro q
    rcases hP' w q with q | rfl
    · obtain ⟨j, hj, e, e'⟩ := h.full w hw q _ a.symm
      have := h.inj j hj u hu e'
      subst this
      exact na (h.sym _ _ w6 (by omega) e)
    · exact H.irrefl a
  have n1 : tb (rw' A u) w = false := by
    rw [← Bool.not_eq_true]; exact fun q => na (tb_rw.1 q).2
  have n2 : tb (sp A (rw' A u)) w = false := by
    rw [← Bool.not_eq_true]; intro q
    obtain ⟨x, p1, p2⟩ := tb_sp q
    exact g.tri (h.adj _ _ (tb_rw.1 p1).1 (tb_rw.1 p1).2).2.2 (h.adj _ _ w6 (tb_rw.1 p2).2).2.2 a.symm
  have n3 : tb (sp A (sp A (rw' A u))) w = false := by
    rw [← Bool.not_eq_true]; intro q
    obtain ⟨y, p1, p2⟩ := tb_sp q
    obtain ⟨x, p3, p4⟩ := tb_sp p1
    have hy := (h.adj _ _ w6 (tb_rw.1 p2).2).1
    have hx := (h.adj _ _ (by omega) (tb_rw.1 p4).2).1
    have p2 := (tb_rw.1 p2).2
    have p3 := (tb_rw.1 p3).2
    have p4 := (tb_rw.1 p4).2
    by_cases e : φ u = φ y
    · have := h.inj u hu y hy e
      subst this; exact na p2
    · have := h.inj x hx w hw (g.uniq e (h.adj _ _ (by omega) p3).2.2.symm (h.adj _ _ (by omega) p4).2.2 a.symm
        (h.adj _ _ w6 p2).2.2.symm)
      subst this; exact na p3
  rw [cand] at hc
  simp only [force_eq, cand2] at hc
  exact absurd (tb_del.2 ⟨tb_del.2 ⟨tb_del.2 ⟨tb_del.2 ⟨big, np⟩, n1⟩, n2⟩, n3⟩) (by rw [hc]; decide)

/-- New neighbours of `u` get the next numbers. -/
theorem extend (h : Draws H φ m A) {u : ℕ} (hu : u < m) (N : Finset W) (hN : ∀ w ∈ N, H.Adj (φ u) w ∧ ∀ i < m, φ i ≠ w)
    (hm : m + N.card ≤ 64) : ∃ ψ : ℕ → W, Draws H ψ (m + N.card) (addNew A u m N.card) ∧ (∀ i < m, ψ i = φ i) ∧
      (∀ w ∈ N, ∃ j < m + N.card, adj (addNew A u m N.card) u j = true ∧ ψ j = w) ∧
      (∀ i j, j < 64 → adj A i j = true → adj (addNew A u m N.card) i j = true) ∧
      (∀ i < m + N.card, i < m ∨ H.Adj (φ u) (ψ i)) := by
  induction N using Finset.induction_on with
  | empty => exact ⟨φ, h, fun _ _ => rfl, fun _ h => absurd h (notMem_empty _), fun _ _ _ h => h, fun i hi => Or.inl hi⟩
  | insert w N hw ih =>
    rw [card_insert_of_notMem hw] at hm ⊢
    obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := ih (fun x hx => hN x (mem_insert_of_mem hx)) (by omega)
    obtain ⟨a, b⟩ := hN w (mem_insert_self _ _)
    have hz : ∀ i < m + N.card, ψ i ≠ w := by
      intro i hi e
      by_cases q : i < m
      · exact b i q (h2 i q ▸ e)
      · -- `ψ i` is one of the points of `N`
        have hin : ∀ i < m + N.card, ¬ i < m → ψ i ∈ N := by
          intro i hi q
          have c1 : ((range (m + N.card)).filter fun i => ψ i ∈ N).card = N.card := by
            refine card_bij (fun i _ => ψ i) (fun i hi => (mem_filter.1 hi).2) (fun i hi j hj e => h1.inj i (by simpa using (mem_filter.1 hi).1) j
              (by simpa using (mem_filter.1 hj).1) e) fun x hx => ?_
            obtain ⟨j, hj, -, e⟩ := h3 x hx
            exact ⟨j, mem_filter.2 ⟨by simpa using hj, e ▸ hx⟩, e⟩
          have c2 : ((range (m + N.card)).filter fun i => ψ i ∈ N) ⊆ (range (m + N.card)).filter fun i => ¬ i < m := by
            intro i hi
            obtain ⟨hi, q⟩ := mem_filter.1 hi
            exact mem_filter.2 ⟨hi, fun p => (hN _ (mem_insert_of_mem q)).2 i p (h2 i p).symm⟩
          have c3 : ((range (m + N.card)).filter fun i => ¬ i < m).card = N.card := by
            have : (range (m + N.card)).filter (fun i => ¬ i < m) = Ico m (m + N.card) := by ext i; simp [mem_Ico]; omega
            rw [this, Nat.card_Ico]; omega
          have c4 := eq_of_subset_of_card_le c2 (by rw [c1, c3])
          have : i ∈ (range (m + N.card)).filter fun i => ψ i ∈ N := by rw [c4]; exact mem_filter.2 ⟨by simpa using hi, q⟩
          exact (mem_filter.1 this).2
        exact hw (e ▸ hin i hi q)
    let χ : ℕ → W := fun i => if i = m + N.card then w else ψ i
    have χe : ∀ i, i ≠ m + N.card → χ i = ψ i := fun i hi => ite_eq_right hi
    have χn : χ (m + N.card) = w := ite_eq_left rfl
    have χu : χ u = φ u := (χe u (by omega)).trans (h2 u hu)
    have h6 : Draws H χ (m + N.card + 1) (addE (addNew A u m N.card) u (m + N.card)) :=
      (h1.push (by omega) hz).addE (x := u) (y := m + N.card) (by omega) (by omega) (by
        change H.Adj (χ u) (χ (m + N.card)); rw [χu, χn]; exact a)
    have mono : ∀ i j, j < 64 → adj (addNew A u m N.card) i j = true → adj (addE (addNew A u m N.card) u (m + N.card)) i j = true :=
      fun i j hj q => (adj_addE (by omega) (by omega) hj).2 (Or.inl q)
    refine ⟨χ, h6, fun i hi => (χe i (by omega)).trans (h2 i hi), fun x hx => ?_, fun i j hj q => mono i j hj (h4 i j hj q), fun i hi => ?_⟩
    · rcases mem_insert.1 hx with rfl | hx
      · exact ⟨m + N.card, by omega, (adj_addE (by omega) (by omega) (by omega)).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), χn⟩
      · obtain ⟨j, hj, q, e⟩ := h3 x hx
        exact ⟨j, by omega, mono _ _ (by omega) q, (χe j (by omega)).trans e⟩
    · by_cases q : i = m + N.card
      · subst q; rw [χn]; exact Or.inr a
      · rw [χe i q]; exact h5 i (by omega)

theorem cond_split' {p : Bool} {a b i : ℕ} (h : tb (cd p a b) i = true) : (p = true ∧ tb a i = true) ∨ tb b i = true := by
  cases p
  · exact Or.inr h
  · exact Or.inl ⟨rfl, h⟩

/-- **The search is right.** If it succeeds, the part `m, P, A, S` of `H` extends to a complete component of `H` that passes
the test `leaf`, or to a part in the list `tab`. -/
theorem go_sound (T : Par) (hH : Stiff H T.d T.nmax T.ex T.b) (hn : T.nmax ≤ 16) {Q : Prop}
    (hleaf : ∀ m P A S φ, Part H o φ m P A S → (∀ i < m, tb P i = true) → T.leaf m A = true → Q)
    (htab : ∀ m P A S φ, Part H o φ m P A S → T.tab m P A S = true → Q) (f : ℕ) :
    ∀ m P A S φ, Part H o φ m P A S → go T f m P A S = true → Q := by
  induction f with
  | zero => intro m P A S φ h hg; exact htab m P A S φ h hg
  | succ f ih =>
    intro m P A S φ h hg
    obtain ⟨leaf, tab, d, nmax, ex, b⟩ := T
    dsimp only at hH hn hleaf htab
    have e : go ⟨leaf, tab, d, nmax, ex, b⟩ (f + 1) m P A S =
      cd (Nat.beq (Nat.succ P) (bit m)) (leaf m A) (
      force (cd b (sumN (low d P A S) m) 0) fun E => cd (Nat.blt ex E) true <|
      force (pick m P A) fun u' => force (Nat.mod u' 64) fun u => cd (Nat.blt u m) (cd (tb P u) false <|
      force (Nat.lor P (bit u)) fun P' => force (Nat.sub E (low d P A S u)) fun e =>
      force (cand m A P' u) fun C => subs A u (fun B => force (cnt 16 (rw' B u)) fun c => allN (fun j =>
        force (Nat.add c j) fun q =>
        cd (Nat.blt q d) true <| cd (cd b (Nat.blt ex (Nat.add e (Nat.sub q 2))) false) true <|
        force (addNew B u m j) fun B' => force (Nat.add m j) fun m' =>
        force (cd (Nat.beq q 2) (Nat.lor S (bit u)) S) fun S' =>
        cd (loose P' B' S' u (Nat.beq q 2)) true (go ⟨leaf, tab, d, nmax, ex, b⟩ f m' P' B' S')) (Nat.sub (Nat.succ nmax) m)) m A C) false) := rfl
    rw [e] at hg
    clear e
    simp only [force_eq] at hg
    rcases cond_split hg with ⟨h1, hg⟩ | ⟨-, hg⟩
    · refine hleaf m P A S φ h (fun i hi => ?_) hg
      have : P + 1 = 2 ^ m := Nat.eq_of_beq_eq_true h1
      rw [tb_eq, show P = 2 ^ m - 1 by omega, Nat.testBit_two_pow_sub_one]; simpa using hi
    generalize hu0 : Nat.mod (pick m P A) 64 = u at hg
    rcases cond_split hg with ⟨h1, -⟩ | ⟨-, hg⟩
    · exfalso
      have h1 : ex < cd b (sumN (low d P A S) m) 0 := blt_lt h1
      cases b
      · exact absurd h1 (by simp)
      · rw [cd_true] at h1
        by_cases hm : 0 < m
        · have := (h.sum_le hH rfl hm).2; omega
        · have : m = 0 := by omega
          subst this; rw [sumN_eq, range_zero, sum_empty] at h1; omega
    obtain ⟨hu, hg⟩ := cond_and hg
    have hu : u < m := blt_lt hu
    rcases cond_split hg with ⟨-, hg⟩ | ⟨hPu, hg⟩
    · exact Bool.noConfusion hg
    have le := h.le
    have hP' : ∀ i, tb (Nat.lor P (bit u)) i = true → tb P i = true ∨ i = u := fun i q => by
      rcases tb_lor.1 q with q | q
      · exact Or.inl q
      · exact Or.inr (tb_bit.1 q).symm
    have hPu' : tb (Nat.lor P (bit u)) u = true := tb_lor.2 (Or.inr (tb_bit.2 rfl))
    refine subs_sound hH.g5 hu h.toDraws (fun B hB hk => ?_) m le_rfl A _ h.toDraws (fun _ _ _ q => q) (fun w hw q => absurd hw (by omega))
      (cand_sound hH.g5 h hu hP') hg
    -- the neighbours of `u`
    have bound : ∀ (ψ : ℕ → W) (r : ℕ), (∀ i < r, ∀ j < r, ψ i = ψ j → i = j) → r ≤ nmax := fun ψ r hψ => by
      refine le_trans ?_ hH.card
      have := card_le_card_of_injOn (s := range r) (t := univ) ψ (fun _ _ => mem_univ _) fun i hi j hj e =>
        hψ i (by simpa using hi) j (by simpa using hj) e
      simpa using this
    let old := (range m).filter fun i => tb (rw' B u) i = true
    let N := H.neighborFinset (φ u) \ old.image φ
    have hold : old.image φ ⊆ H.neighborFinset (φ u) := fun w hw => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hw
      have := (tb_rw.1 (mem_filter.1 hi).2)
      simpa using (hB.adj _ _ this.1 this.2).2.2
    have hN : ∀ w ∈ N, H.Adj (φ u) w ∧ ∀ i < m, φ i ≠ w := fun w hw => by
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hw
      have h1 : H.Adj (φ u) w := by simpa using h1
      refine ⟨h1, ?_⟩
      rintro i hi rfl
      exact h2 (mem_image.2 ⟨i, mem_filter.2 ⟨by simpa using hi, tb_rw.2 ⟨by omega, hB.all i hi h1⟩⟩, rfl⟩)
    have hdeg : cnt 16 (rw' B u) + N.card = H.degree (φ u) := by
      have h1 : old.card ≤ 16 := (card_filter_le _ _).trans (by rw [card_range]; exact (bound φ m h.inj).trans hn)
      rw [Part.cnt_eq hB.toDraws, min_eq_right h1, ← H.card_neighborFinset_eq_degree, ← card_sdiff_add_card_eq_card hold, add_comm]
      congr 1
      exact (card_image_of_injOn fun i hi j hj e => h.inj i (by simpa using (mem_filter.1 hi).1) j (by simpa using (mem_filter.1 hj).1) e).symm
    have hmN : m + N.card ≤ nmax := by
      have : ((range m).image φ ∪ N).card ≤ Fintype.card W := card_le_univ _
      rw [card_union_of_disjoint, card_image_of_injOn, card_range] at this
      · exact this.trans hH.card
      · exact fun i hi j hj e => h.inj i (by simpa using hi) j (by simpa using hj) e
      · rw [disjoint_left]; intro w hw hw'
        obtain ⟨i, hi, e⟩ := mem_image.1 hw
        exact (hN w hw').2 i (by simpa using hi) e
    obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := extend hB.toDraws hu N hN (by omega)
    have hk := allN_iff.1 hk N.card (by rw [show Nat.sub (Nat.succ nmax) m = nmax + 1 - m from rfl]; omega)
    have hq : Nat.add (cnt 16 (rw' B u)) N.card = H.degree (φ u) := hdeg
    rw [hq] at hk
    rcases cond_split hk with ⟨c1, -⟩ | ⟨-, hk⟩
    · exact absurd (blt_lt c1) (by have := hH.deg (φ u); omega)
    rcases cond_split hk with ⟨c1, -⟩ | ⟨-, hk⟩
    · exfalso
      cases b
      · exact Bool.noConfusion c1
      · rw [cd_true] at c1
        have c1 : ex < (sumN (low d P A S) m - low d P A S u) + (H.degree (φ u) - 2) := blt_lt c1
        have := (h.sum_le hH rfl hu).1; omega
    have part : Part H o ψ (m + N.card) (Nat.lor P (bit u)) (addNew B u m N.card)
        (cd (Nat.beq (H.degree (φ u)) 2) (Nat.lor S (bit u)) S) := by
      have ψu : ψ u = φ u := h2 u hu
      refine ⟨h1, (h2 0 (by omega)).trans h.zero, fun i hi q w hw => ?_, fun i q => ?_, fun i hi => ?_, fun C hC ho i hi => ?_⟩
      · by_cases e : i = u
        · subst e
          rw [ψu] at hw
          by_cases hw' : w ∈ N
          · exact h3 w hw'
          · have : w ∈ old.image φ := by
              by_contra c; exact hw' (mem_sdiff.2 ⟨by simpa using hw, c⟩)
            obtain ⟨j, hj, rfl⟩ := mem_image.1 this
            have hj' := tb_rw.1 (mem_filter.1 hj).2
            have hjm : j < m := by simpa using (mem_filter.1 hj).1
            exact ⟨j, by omega, h4 _ _ hj'.1 hj'.2, h2 j hjm⟩
        · have q := (hP' i q).resolve_right e
          by_cases him : i < m
          · rw [h2 i him] at hw
            obtain ⟨j, hj, a, rfl⟩ := h.full i him q w hw
            exact ⟨j, by omega, h4 _ _ (by omega) (hB.mono _ _ (by omega) a), h2 j hj⟩
          · exact absurd q (by rw [Bool.not_eq_true]; exact h.fin i (by omega))
      · have old : tb S i = true → i < m + N.card ∧ Two H (ψ i) := fun q => by
          obtain ⟨a, b⟩ := h.small i q
          exact ⟨by omega, by rw [h2 i a]; exact b⟩
        rcases cond_split' q with ⟨c, q⟩ | q
        · rcases tb_lor.1 q with q | q
          · exact old q
          · have : u = i := tb_bit.1 q
            subst this
            exact ⟨by omega, by rw [ψu]; exact Nat.eq_of_beq_eq_true c⟩
        · exact old q
      · rw [← Bool.not_eq_true]; intro q
        rcases hP' i q with q | q
        · rw [h.fin i (by omega)] at q; exact Bool.noConfusion q
        · omega
      · rcases h5 i hi with q | q
        · rw [h2 i q]; exact h.reach C hC ho i q
        · exact hC _ (h.reach C hC ho u hu) _ q
    rcases cond_split hk with ⟨c1, -⟩ | ⟨-, hk⟩
    · exact (part.loose hH hPu' c1).elim
    · exact ih _ _ _ _ ψ part hk
end PetersenParity.Forced
