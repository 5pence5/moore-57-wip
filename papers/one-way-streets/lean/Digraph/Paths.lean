import Digraph.Machine

/-! # Guarding shortest paths, for roads up to a given length

`Wk L D m u w`: there is a walk of total length `m` from the junction `u` to `w` along roads of length at
most `L` (in either direction) that avoids the junctions in `D`. -/

namespace Chase
open Finset

section Paths
variable {P : Type} [Finite P] {H : SimpleGraph P} {B : Set P}

/-- Joined by a road of length `l`, in one direction or the other. -/
def Er (H : SimpleGraph P) (B : Set P) (l : ℕ) (u v : B) : Prop := Road H B l (u : P) v ∨ Road H B l (v : P) u

lemma Er.symm {l : ℕ} {u v : B} (h : Er H B l u v) : Er H B l v u := Or.symm h

lemma Er.pos {l : ℕ} {u v : B} (h : Er H B l u v) : 0 < l := by
  rcases h with ⟨r, _, rfl, _⟩ | ⟨r, _, rfl, _⟩ <;> omega

lemma Er.dist {l : ℕ} {u v : B} (h : Er H B l u v) : H.dist (u : P) v ≤ l := by
  rcases h with h | h
  · exact dist_road h
  · rw [SimpleGraph.dist_comm]; exact dist_road h

inductive Wk (H : SimpleGraph P) (B : Set P) (L : ℕ) (D : Finset B) (u : B) : ℕ → B → Prop
  | nil : u ∉ D → Wk H B L D u 0 u
  | snoc {m l : ℕ} {y w : B} : Wk H B L D u m y → Er H B l y w → l ≤ L → w ∉ D → Wk H B L D u (m + l) w

variable {L : ℕ} {D : Finset B}

lemma Wk.dist (hH : H.Connected) {u w : B} {m : ℕ} (h : Wk H B L D u m w) : H.dist (u : P) w ≤ m := by
  induction h with
  | nil => simp
  | snoc _ h _ _ ih => exact (hH.dist_triangle).trans (Nat.add_le_add ih h.dist)

open Classical in
/-- Distance along such walks. -/
noncomputable def wd (H : SimpleGraph P) (B : Set P) (L : ℕ) (D : Finset B) (u w : B) : ℕ :=
  sInf {m | Wk H B L D u m w}

lemma wd_le {u w : B} {m : ℕ} (h : Wk H B L D u m w) : wd H B L D u w ≤ m := Nat.sInf_le h

lemma wd_mem {u w : B} {m : ℕ} (h : Wk H B L D u m w) : Wk H B L D u (wd H B L D u w) w :=
  Nat.sInf_mem (s := {m | Wk H B L D u m w}) ⟨m, h⟩

/-- What a cop needs to guard the set `X` of junctions: a walk `q` in `H` and, for every junction, the place on
it where she should be. -/
structure PG (H : SimpleGraph P) (B : Set P) where
  L : ℕ
  D : Finset B
  X : Finset B
  N : ℕ
  f : B → ℕ
  q : ℕ → P
  f_le : ∀ y, f y ≤ N
  lip : ∀ l ≤ L, ∀ y ∉ D, ∀ z ∉ D, Er H B l y z → f z ≤ f y + l
  step : ∀ i, Mv H (q i) (q (i + 1))
  hit : ∀ z ∈ X, q (f z) = z

variable [DecidableEq B]

/-- A shortest walk as a path in `H`, with the junctions on it. -/
lemma shortest (hH : H.Connected) {u w : B} {m : ℕ} (h : Wk H B L D u m w) (hm : m = wd H B L D u w) :
    ∃ (X : Finset B) (q : ℕ → P), (∀ i, Mv H (q i) (q (i + 1))) ∧ (∀ i ≥ m, q i = w) ∧ m ≤ L * (#X - 1) ∧ 0 < #X ∧
      ∀ x ∈ X, x ∉ D ∧ wd H B L D u x ≤ m ∧ (∃ m', Wk H B L D u m' x) ∧ q (wd H B L D u x) = x := by
  induction h with
  | nil hu =>
    refine ⟨{u}, fun _ => u, fun _ => Or.inl rfl, fun _ _ => rfl, by simp, by simp, fun x hx => ?_⟩
    rw [mem_singleton] at hx
    subst hx
    exact ⟨hu, hm.symm.le, ⟨0, .nil hu⟩, rfl⟩
  | @snoc m l y w hy he hl hw ih =>
    have h1 : m = wd H B L D u y := by
      have h2 := wd_le hy
      have h3 := wd_le (.snoc (wd_mem hy) he hl hw)
      omega
    obtain ⟨X, q, h2, h3, h4, h5, h6⟩ := ih h1
    have hlp := he.pos
    have hwX : w ∉ X := fun h => by have := (h6 w h).2.1; omega
    refine ⟨insert w X, fun i => if i ≤ m then q i else go hH (y : P) w (i - m), fun i => ?_, fun i hi => ?_, ?_,
      by simp, fun x hx => ?_⟩
    · by_cases h7 : i + 1 ≤ m
      · simp only [if_pos h7, if_pos (show i ≤ m by omega)]; exact h2 i
      · by_cases h8 : i ≤ m
        · obtain rfl : i = m := by omega
          simp only [if_pos le_rfl, if_neg h7, h3 i le_rfl]
          have := go_step hH (y : P) w 0
          rw [go_zero] at this
          rwa [show i + 1 - i = 0 + 1 by omega]
        · simp only [if_neg h7, if_neg h8]
          rw [show i + 1 - m = (i - m) + 1 by omega]
          exact go_step hH _ _ _
    · dsimp only
      rw [if_neg (by omega)]
      exact go_end hH (he.dist.trans (by omega))
    · rw [card_insert_of_notMem hwX, show #X + 1 - 1 = (#X - 1) + 1 by omega, mul_add, mul_one]
      omega
    · rcases mem_insert.1 hx with rfl | hx
      · refine ⟨hw, hm.symm.le, ⟨_, .snoc hy he hl hw⟩, ?_⟩
        dsimp only
        rw [← hm, if_neg (by omega)]
        exact go_end hH (he.dist.trans (by omega))
      · obtain ⟨h7, h8, h9, h10⟩ := h6 x hx
        refine ⟨h7, by omega, h9, ?_⟩
        dsimp only
        rw [if_pos h8]; exact h10

/-- All walks along roads of length `≤ L` outside `D` stay within `h L`. -/
def Small (H : SimpleGraph P) (B : Set P) (h L : ℕ) (D : Finset B) : Prop :=
  ∀ u w m, Wk H B L D u m w → H.dist (u : P) w ≤ h * L

open Classical in
lemma exists_pg (hH : H.Connected) {h : ℕ} (hs : ¬ Small H B h L D) :
    ∃ g : PG H B, g.L = L ∧ g.D = D ∧ h ≤ #g.X ∧ Disjoint g.X D ∧ g.X.Nonempty := by
  simp only [Small, not_forall, not_le] at hs
  obtain ⟨u, w, m, h1, h2⟩ := hs
  have h1' := wd_mem h1
  obtain ⟨X, q, h3, h4, h5, h6, h7⟩ := shortest hH h1' rfl
  have h8 := h1'.dist hH
  have h9 : h < #X := by
    have : h * L < L * (#X - 1) := by omega
    rw [mul_comm] at this
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  refine ⟨⟨L, D, X, wd H B L D u w, fun y => if ∃ m, Wk H B L D u m y then min (wd H B L D u y) (wd H B L D u w) else
    wd H B L D u w, q, fun y => ?_, fun l hl y hy z hz he => ?_, h3, fun z hz => ?_⟩, rfl, rfl, h9.le,
    disjoint_left.2 fun x hx => (h7 x hx).1, card_pos.1 h6⟩
  · split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  · have hiff : (∃ m, Wk H B L D u m y) ↔ ∃ m, Wk H B L D u m z :=
      ⟨fun ⟨m, h⟩ => ⟨_, .snoc h he hl hz⟩, fun ⟨m, h⟩ => ⟨_, .snoc h he.symm hl hy⟩⟩
    by_cases hyy : ∃ m, Wk H B L D u m y
    · simp only [if_pos hyy, if_pos (hiff.1 hyy)]
      obtain ⟨m, hm⟩ := hyy
      have := wd_le (.snoc (wd_mem hm) he hl hz)
      omega
    · simp only [if_neg hyy, if_neg fun h => hyy (hiff.2 h)]
      omega
  · obtain ⟨h10, h11, h12, h13⟩ := h7 z hz
    rw [if_pos h12, min_eq_left h11, h13]

/-- All junctions guarded by a list of guards. -/
def cov : List (PG H B) → Finset B
  | [] => ∅
  | g :: l => g.X ∪ cov l

/-- Each guard may rely on those further down the list. -/
def Okl (h : ℕ) : List (PG H B) → Prop
  | [] => True
  | g :: l => g.D = cov l ∧ Disjoint g.X g.D ∧ h ≤ #g.X ∧ Okl h l

lemma Okl.card {h : ℕ} : ∀ {l : List (PG H B)}, Okl h l → h * l.length ≤ #(cov l)
  | [], _ => by simp [cov]
  | g :: l, ⟨h1, h2, h3, h4⟩ => by
    have := Okl.card h4
    rw [cov, card_union_of_disjoint (h1 ▸ h2), List.length_cons, mul_add]
    omega

variable [Fintype B]

lemma extend (hH : H.Connected) {h : ℕ} (L : ℕ) : ∀ (k : ℕ) (l : List (PG H B)), Fintype.card B - #(cov l) ≤ k → Okl h l →
    (∀ g ∈ l, L ≤ g.L) → ∃ l', l <:+ l' ∧ Okl h l' ∧ (∀ g ∈ l', L ≤ g.L) ∧ Small H B h L (cov l')
  | k, l, hk, h1, h2 => by
    by_cases hs : Small H B h L (cov l)
    · exact ⟨l, List.suffix_refl l, h1, h2, hs⟩
    obtain ⟨g, h3, h4, h5, h6, h7⟩ := exists_pg hH hs
    have h8 : #(cov (g :: l)) = #g.X + #(cov l) := card_union_of_disjoint h6
    have h9 := h7.card_pos
    have h10 := card_le_univ (cov (g :: l))
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨l', h11, h12⟩ := extend hH L k (g :: l) (by omega) ⟨h4, h4 ▸ h6, h5, h1⟩ fun g' hg' => by
        rcases List.mem_cons.1 hg' with rfl | hg'
        · exact h3.ge
        · exact h2 g' hg'
      exact ⟨l', (List.suffix_cons g l).trans h11, h12⟩

/-- **Path guards for all lengths.** -/
lemma exists_guard_list (hH : H.Connected) (h W : ℕ) : ∃ l : List (PG H B), Okl h l ∧
    ∀ L ≤ W, ∃ l', l' <:+ l ∧ (∀ g ∈ l', L ≤ g.L) ∧ Small H B h L (cov l') := by
  have key : ∀ k, ∃ l : List (PG H B), Okl h l ∧ (∀ g ∈ l, W + 1 - k ≤ g.L) ∧
      ∀ L ≤ W, W + 1 - k ≤ L → ∃ l', l' <:+ l ∧ (∀ g ∈ l', L ≤ g.L) ∧ Small H B h L (cov l') := fun k => by
    induction k with
    | zero => exact ⟨[], trivial, by simp, fun L h1 h2 => by omega⟩
    | succ k ih =>
      obtain ⟨l, h1, h2, h3⟩ := ih
      obtain ⟨l', h4, h5, h6, h7⟩ := extend hH (W + 1 - (k + 1)) _ l le_rfl h1 fun g hg => by have := h2 g hg; omega
      refine ⟨l', h5, h6, fun L h8 h9 => ?_⟩
      by_cases h10 : W + 1 - k ≤ L
      · obtain ⟨l₁, h11, h12⟩ := h3 L h8 h10
        exact ⟨l₁, h11.trans h4, h12⟩
      · obtain rfl : L = W + 1 - (k + 1) := by omega
        exact ⟨l', List.suffix_refl _, h6, h7⟩
  obtain ⟨l, h1, -, h3⟩ := key (W + 1)
  exact ⟨l, h1, fun L hL => h3 L hL (by omega)⟩

/-! ### Keeping up -/

/-- One move of the guard, by at most `l`, from place `e` towards place `t`. -/
def tow (e t l : ℕ) : ℕ := if t ≤ e then max t (e - l) else min t (e + l)

lemma tow_le (e t l : ℕ) : tow e t l ≤ e + l ∧ e ≤ tow e t l + l := by unfold tow; split_ifs <;> omega

/-- A guard who always moves towards her place is there from some time on. -/
lemma keep_up {e t l : ℕ → ℕ} {N : ℕ} (hN : ∀ n, t n ≤ N) (hl : ∀ n, 0 < l n) (h1 : ∀ n, t (n + 1) ≤ t n + l n)
    (h2 : ∀ n, t n ≤ t (n + 1) + l n) (he : ∀ n, e (n + 1) = tow (e n) (t (n + 1)) (l n)) :
    ∃ n₀, ∀ n ≥ n₀, e n = t n := by
  have hkeep : ∀ n, e n = t n → e (n + 1) = t (n + 1) := fun n h => by
    rw [he, tow]; have := h1 n; have := h2 n; split_ifs <;> omega
  by_contra! hno
  have hne : ∀ n, e n ≠ t n := fun n h => by
    obtain ⟨m, hm, h3⟩ := hno n
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have : ∀ k, e (n + k) = t (n + k) := fun k => by
      induction k with
      | zero => exact h
      | succ k ih => exact hkeep _ ih
    exact h3 (this k)
  rcases lt_or_gt_of_ne (hne 0) with h | h
  · have : ∀ n, e n < t n ∧ n ≤ e n := fun n => by
      induction n with
      | zero => exact ⟨h, Nat.zero_le _⟩
      | succ n ih =>
        have a := h1 n; have b := h2 n; have c := he n; have d := hne (n + 1); have f := hl n
        unfold tow at c; split_ifs at c <;> omega
    have a := this (N + 1); have b := hN (N + 1); omega
  · have : ∀ n, t n < e n ∧ e n + n ≤ e 0 := fun n => by
      induction n with
      | zero => exact ⟨h, le_rfl⟩
      | succ n ih =>
        have a := h1 n; have b := h2 n; have c := he n; have d := hne (n + 1); have f := hl n
        unfold tow at c; split_ifs at c <;> omega
    have a := this (e 0 + 1); omega

lemma PG.dist (hH : H.Connected) (g : PG H B) (i : ℕ) : ∀ k, H.dist (g.q i) (g.q (i + k)) ≤ k
  | 0 => by simp
  | k + 1 => by
    have h1 := PG.dist hH g i k
    have h2 := hH.dist_triangle (u := g.q i) (v := g.q (i + k)) (w := g.q (i + k + 1))
    have h3 : H.dist (g.q (i + k)) (g.q (i + k + 1)) ≤ 1 := by
      rcases g.step (i + k) with h | h
      · rw [← h]; simp
      · exact (SimpleGraph.dist_eq_one_iff_adj.2 h).le
    rw [← add_assoc]; omega

lemma PG.dist_le (hH : H.Connected) (g : PG H B) {i j k : ℕ} (h1 : i ≤ j + k) (h2 : j ≤ i + k) :
    H.dist (g.q i) (g.q j) ≤ k := by
  rcases le_total i j with h | h
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (g.dist hH i a).trans (by omega)
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [SimpleGraph.dist_comm]
    exact (g.dist hH j a).trans (by omega)

/-- From some time on a robber who uses only roads of length `≤ L` avoids all junctions guarded by guards of
level at least `L`. -/
lemma avoid (hH : H.Connected) {h L : ℕ} {v : ℕ → B} {l : ℕ → ℕ} (hr : ∀ n, Road H B (l n) (v n : P) (v (n + 1)))
    {n₁ : ℕ} (hL : ∀ n ≥ n₁, l n ≤ L) : ∀ (gs : List (PG H B)), Okl h gs → (∀ g ∈ gs, L ≤ g.L) →
    (∀ g ∈ gs, ∃ e : ℕ → ℕ, (∀ n, e (n + 1) = tow (e n) (g.f (v (n + 1))) (l n)) ∧
      ∀ n, l n < H.dist (g.q (e n)) (v (n + 1))) → ∃ n₀, ∀ n ≥ n₀, v n ∉ cov gs
  | [], _, _, _ => ⟨0, fun _ _ => by simp [cov]⟩
  | g :: gs, ⟨h1, _, _, h2⟩, h3, h4 => by
    obtain ⟨n₀, h5⟩ := avoid hH hr hL gs h2 (fun g hg => h3 g (List.mem_cons_of_mem _ hg))
      fun g hg => h4 g (List.mem_cons_of_mem _ hg)
    obtain ⟨e, h6, h7⟩ := h4 g List.mem_cons_self
    have h8 := h3 g List.mem_cons_self
    set a := max n₀ n₁
    have hE : ∀ n, Er H B (l n) (v n) (v (n + 1)) := fun n => Or.inl (hr n)
    have hD : ∀ n, v (a + n) ∉ g.D := fun n => h1 ▸ h5 _ (by omega)
    obtain ⟨n₂, h9⟩ := keep_up (e := fun n => e (a + n)) (t := fun n => g.f (v (a + n))) (l := fun n => l (a + n))
      (N := g.N) (fun n => g.f_le _) (fun n => (hE _).pos)
      (fun n => g.lip _ ((hL _ (by omega)).trans h8) _ (hD n) _ (hD (n + 1)) (hE _))
      (fun n => g.lip _ ((hL _ (by omega)).trans h8) _ (hD (n + 1)) _ (hD n) (hE _).symm)
      (fun n => h6 (a + n))
    refine ⟨a + n₂ + 1, fun n hn hmem => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = a + k + 1 := ⟨n - a - 1, by omega⟩
    rcases mem_union.1 hmem with h10 | h10
    · have h11 := h7 (a + k)
      have h12 := h9 k (by omega)
      rw [h12] at h11
      have h13 := g.dist_le hH (i := g.f (v (a + k))) (j := g.f (v (a + k + 1))) (k := l (a + k))
        (g.lip _ ((hL _ (by omega)).trans h8) _ (hD (k + 1)) _ (hD k) (hE _).symm)
        (g.lip _ ((hL _ (by omega)).trans h8) _ (hD k) _ (hD (k + 1)) (hE _))
      rw [g.hit _ h10] at h13
      omega
    · exact h5 _ (by omega) h10

end Paths
end Chase
