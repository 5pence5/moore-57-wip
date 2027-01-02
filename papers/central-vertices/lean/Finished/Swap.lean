import Finished.Main

/-!
# One edge swap in a Moore graph leaves exactly `4k - 6` vertices unfinished
-/

namespace Finished

open Finset SimpleGraph Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- remove the edges `ab`, `cd` and add `ac`, `bd` -/
def swap (G : SimpleGraph V) (a b c d : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((G.Adj x y ∧ s(x, y) ≠ s(a, b) ∧ s(x, y) ≠ s(c, d)) ∨
    s(x, y) = s(a, c) ∨ s(x, y) = s(b, d))
  symm := ⟨fun x y h => by rw [Sym2.eq_swap, G.adj_comm]; exact ⟨h.1.symm, h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem swap_two (a b c d : V) : swap G a b c d = swap G b a d c := by
  ext x y; simp only [swap, Sym2.eq_swap (a := b) (b := a), Sym2.eq_swap (a := d) (b := c)]; tauto

theorem swap_pairs (a b c d : V) : swap G a b c d = swap G c d a b := by
  ext x y; simp only [swap, Sym2.eq_swap (a := c) (b := a), Sym2.eq_swap (a := d) (b := b)]; tauto

/-- two edges with no edge between them -/
structure Apart (G : SimpleGraph V) (a b c d : V) : Prop where
  ab : G.Adj a b
  cd : G.Adj c d
  ac : ¬ G.Adj a c
  ad : ¬ G.Adj a d
  bc : ¬ G.Adj b c
  bd : ¬ G.Adj b d

namespace Apart
variable {a b c d : V} (h : Apart G a b c d)
include h
theorem two : Apart G b a d c := ⟨h.ab.symm, h.cd.symm, h.bd, h.bc, h.ad, h.ac⟩
theorem pairs : Apart G c d a b :=
  ⟨h.cd, h.ab, fun e => h.ac e.symm, fun e => h.bc e.symm, fun e => h.ad e.symm, fun e => h.bd e.symm⟩
theorem nac : a ≠ c := by rintro rfl; exact h.ad h.cd
theorem nad : a ≠ d := by rintro rfl; exact h.ac h.cd.symm
theorem nbc : b ≠ c := h.two.nad
theorem nbd : b ≠ d := h.two.nac

/-- away from the four vertices nothing changes -/
theorem other {x : V} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (hd : x ≠ d) (y : V) :
    (swap G a b c d).Adj x y ↔ G.Adj x y := by
  simp only [swap, ne_eq, Sym2.eq_iff]
  constructor
  · tauto
  · intro e; exact ⟨e.ne, by tauto⟩

theorem at_a (y : V) : (swap G a b c d).Adj a y ↔ (G.Adj a y ∧ y ≠ b) ∨ y = c := by
  have h1 := h.nac; have h2 := h.nad; have h3 := h.ab.ne
  simp only [swap, ne_eq, Sym2.eq_iff]
  constructor
  · rintro ⟨_, h | h | h⟩ <;> tauto
  · rintro (⟨e, hy⟩ | rfl)
    · exact ⟨e.ne, by tauto⟩
    · exact ⟨h1, by tauto⟩

theorem at_b (y : V) : (swap G a b c d).Adj b y ↔ (G.Adj b y ∧ y ≠ a) ∨ y = d := by
  rw [swap_two]; exact h.two.at_a y
theorem at_c (y : V) : (swap G a b c d).Adj c y ↔ (G.Adj c y ∧ y ≠ d) ∨ y = a := by
  rw [swap_pairs]; exact h.pairs.at_a y
theorem at_d (y : V) : (swap G a b c d).Adj d y ↔ (G.Adj d y ∧ y ≠ c) ∨ y = b := by
  rw [swap_pairs]; exact h.pairs.at_b y

theorem deg_a (hr : G.IsRegularOfDegree k) : (swap G a b c d).degree a = k := by
  have e : (swap G a b c d).neighborFinset a = insert c ((G.neighborFinset a).erase b) := by
    ext y; simp only [mem_neighborFinset, h.at_a, mem_insert, mem_erase]; tauto
  rw [← card_neighborFinset_eq_degree, e, card_insert_of_notMem (by simp [h.ac]),
    card_erase_of_mem (by simp [h.ab]), card_neighborFinset_eq_degree, hr a]
  have := G.degree_pos_iff_exists_adj a |>.2 ⟨b, h.ab⟩
  rw [hr a] at this; lia

theorem regular (hr : G.IsRegularOfDegree k) : (swap G a b c d).IsRegularOfDegree k := by
  intro x
  by_cases ha : x = a
  · subst ha; convert h.deg_a hr
  by_cases hb : x = b
  · subst hb; have := h.two.deg_a hr; rw [← swap_two] at this; convert this
  by_cases hc : x = c
  · subst hc; have := h.pairs.deg_a hr; rw [← swap_pairs] at this; convert this
  by_cases hd : x = d
  · subst hd; have := h.pairs.two.deg_a hr; rw [← swap_two, ← swap_pairs] at this; convert this
  rw [← hr x, ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1; ext y; simp only [mem_neighborFinset]; exact h.other ha hb hc hd y

variable (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1) (hM : ∀ x, Fin G x)
include hr hn hM

theorem unfinished {x : V} (h1 : G.Adj x a) (h2 : ¬ G.Adj x d) : ¬ Fin (swap G a b c d) x := by
  intro hf
  by_cases hxb : x = b
  · subst hxb
    rcases hf a h.ab.ne with e | ⟨z, e1, e2⟩
    · rw [h.at_b] at e; rcases e with e | e
      · exact e.2 rfl
      · exact h.nad e
    · rw [h.at_b] at e1; rw [SimpleGraph.adj_comm, h.at_a] at e2
      rcases e1 with e1 | rfl <;> rcases e2 with e2 | e2
      · exact no_tri hr hn (hM x) h1 e1.1 e2.1
      · subst e2; exact h.bc e1.1
      · exact h.ad e2.1
      · exact h.cd.ne e2.symm
  · have hxa : x ≠ a := h1.ne
    have hxc : x ≠ c := by rintro rfl; exact h.ac h1.symm
    have hxd : x ≠ d := by rintro rfl; exact h.ad h1.symm
    have ho := h.other hxa hxb hxc hxd
    rcases hf b (Ne.symm hxb) with e | ⟨z, e1, e2⟩
    · rw [ho] at e; exact no_tri hr hn (hM x) h1 e h.ab
    · rw [ho] at e1; rw [SimpleGraph.adj_comm, h.at_b] at e2
      rcases e2 with e2 | rfl
      · exact e2.2 (one_walk hr hn (hM x) hxb e1 e2.1.symm h1 h.ab)
      · exact h2 e1

theorem finished_far {x : V} (ha : ¬ G.Adj x a) (hb : ¬ G.Adj x b) (hc : ¬ G.Adj x c)
    (hd : ¬ G.Adj x d) : Fin (swap G a b c d) x := by
  have ho := h.other (x := x) (by rintro rfl; exact hb h.ab) (by rintro rfl; exact ha h.ab.symm)
    (by rintro rfl; exact hd h.cd) (by rintro rfl; exact hc h.cd.symm)
  intro y hy
  rcases hM x y hy with e | ⟨z, e1, e2⟩
  · exact Or.inl ((ho y).2 e)
  · refine Or.inr ⟨z, (ho z).2 e1, (h.other ?_ ?_ ?_ ?_ y).2 e2⟩ <;> rintro rfl <;> contradiction

theorem finished_mid {x : V} (ha : G.Adj x a) (hd : G.Adj x d) : Fin (swap G a b c d) x := by
  have ho := h.other (x := x) ha.ne (by rintro rfl; exact h.bd hd)
    (by rintro rfl; exact h.ac ha.symm) hd.ne
  intro y hy
  rcases hM x y hy with e | ⟨z, e1, e2⟩
  · exact Or.inl ((ho y).2 e)
  by_cases za : z = a
  · subst za
    by_cases yb : y = b
    · subst yb; exact Or.inr ⟨d, (ho d).2 hd, (h.at_d _).2 (Or.inr rfl)⟩
    · exact Or.inr ⟨z, (ho z).2 e1, (h.at_a y).2 (Or.inl ⟨e2, yb⟩)⟩
  by_cases zd : z = d
  · subst zd
    by_cases yc : y = c
    · subst yc; exact Or.inr ⟨a, (ho a).2 ha, (h.at_a _).2 (Or.inr rfl)⟩
    · exact Or.inr ⟨z, (ho z).2 e1, (h.at_d y).2 (Or.inl ⟨e2, yc⟩)⟩
  have zb : z ≠ b := by rintro rfl; exact no_tri hr hn (hM x) ha e1 h.ab
  have zc : z ≠ c := by rintro rfl; exact no_tri hr hn (hM x) e1 hd h.cd
  exact Or.inr ⟨z, (ho z).2 e1, (h.other za zb zc zd y).2 e2⟩

/-- the unfinished vertices after the swap -/
theorem set_eq : B (swap G a b c d) = symmDiff (G.neighborFinset a) (G.neighborFinset d) ∪
    symmDiff (G.neighborFinset b) (G.neighborFinset c) := by
  ext x
  rw [mem_B]
  simp only [mem_union, mem_symmDiff, mem_neighborFinset, G.adj_comm _ x]
  constructor
  · intro hf
    by_contra hc
    apply hf
    by_cases ha : G.Adj x a
    · exact h.finished_mid hr hn hM ha (by tauto)
    by_cases hb : G.Adj x b
    · rw [swap_two]; exact h.two.finished_mid hr hn hM hb (by tauto)
    exact h.finished_far hr hn hM ha hb (by tauto) (by tauto)
  · rintro ((e | e) | (e | e))
    · exact h.unfinished hr hn hM e.1 e.2
    · rw [swap_pairs, swap_two]; exact h.pairs.two.unfinished hr hn hM e.1 e.2
    · rw [swap_two]; exact h.two.unfinished hr hn hM e.1 e.2
    · rw [swap_pairs]; exact h.pairs.unfinished hr hn hM e.1 e.2

omit h in
theorem common {x y : V} (hxy : x ≠ y) (hn' : ¬ G.Adj x y) :
    ∃ m, G.neighborFinset x ∩ G.neighborFinset y = {m} := by
  rcases hM x y hxy.symm with e | ⟨m, e1, e2⟩
  · exact absurd e hn'
  refine ⟨m, ?_⟩
  ext z; simp only [mem_inter, mem_neighborFinset, mem_singleton]
  constructor
  · rintro ⟨e3, e4⟩; exact one_walk hr hn (hM x) hxy e3 e4.symm e1 e2
  · rintro rfl; exact ⟨e1, e2.symm⟩

omit h in
theorem card_diff {x y : V} (hxy : x ≠ y) (hn' : ¬ G.Adj x y) :
    (symmDiff (G.neighborFinset x) (G.neighborFinset y)).card + 2 = 2 * k := by
  obtain ⟨m, hm⟩ := common hr hn hM hxy hn'
  have h1 := card_sdiff_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  have h2 := card_sdiff_add_card_inter (G.neighborFinset y) (G.neighborFinset x)
  rw [inter_comm, hm, card_singleton, card_neighborFinset_eq_degree, hr] at h2
  rw [hm, card_singleton, card_neighborFinset_eq_degree, hr] at h1
  have h3 : (symmDiff (G.neighborFinset x) (G.neighborFinset y)).card = _ :=
    card_union_of_disjoint disjoint_sdiff_sdiff
  lia

/-- **Theorem.** After the swap exactly `4k - 6` vertices are unfinished. -/
theorem card_eq : (B (swap G a b c d)).card + 6 = 4 * k := by
  rw [h.set_eq hr hn hM]
  have h1 := card_diff hr hn hM h.nad h.ad
  have h2 := card_diff hr hn hM h.nbc h.bc
  have h3 := card_union_add_card_inter (symmDiff (G.neighborFinset a) (G.neighborFinset d))
    (symmDiff (G.neighborFinset b) (G.neighborFinset c))
  obtain ⟨m, hm⟩ := common hr hn hM h.nac h.ac
  obtain ⟨n, hn'⟩ := common hr hn hM h.nbd h.bd
  have tab : ∀ x, G.Adj a x → G.Adj b x → False := fun x e1 e2 => no_tri hr hn (hM x) e1.symm e2.symm h.ab
  have tcd : ∀ x, G.Adj c x → G.Adj d x → False := fun x e1 e2 => no_tri hr hn (hM x) e1.symm e2.symm h.cd
  have hm' := fun x => Finset.ext_iff.1 hm x
  have hn'' := fun x => Finset.ext_iff.1 hn' x
  simp only [mem_inter, mem_neighborFinset, mem_singleton] at hm' hn''
  have h4 : symmDiff (G.neighborFinset a) (G.neighborFinset d) ∩
      symmDiff (G.neighborFinset b) (G.neighborFinset c) = {m, n} := by
    ext x
    have := tab x; have := tcd x
    simp only [mem_inter, mem_symmDiff, mem_neighborFinset, mem_insert, mem_singleton, ← hm', ← hn'']
    tauto
  have h5 : m ≠ n := by
    rintro rfl; exact tab m ((hm' m).2 rfl).1 ((hn'' m).2 rfl).1
  rw [h4, card_pair h5] at h3
  lia

end Apart

/-- a Moore graph of degree at least three has two edges with no edge between them -/
theorem exists_apart (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1)
    (hM : ∀ x, Fin G x) (hk : 3 ≤ k) : ∃ a b c d, Apart G a b c d := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by lia)
  obtain ⟨a⟩ := this
  have big : ∀ x, ∀ S : Finset V, S.card < k → ∃ y, G.Adj x y ∧ y ∉ S := by
    intro x S hS
    rw [← hr x, ← card_neighborFinset_eq_degree] at hS
    obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card hS
    exact ⟨y, by simpa using hy, hy'⟩
  obtain ⟨b, hab, _⟩ := big a ∅ (by simp; lia)
  obtain ⟨z, haz, hz⟩ := big a {b} (by simp; lia)
  obtain ⟨c, hzc, hc⟩ := big z {a} (by simp; lia)
  simp only [mem_singleton] at hz hc
  have hac : ¬ G.Adj a c := no_tri hr hn (hM z) haz.symm hzc
  have hbc : ¬ G.Adj b c := fun e => hz (one_walk hr hn (hM a) (Ne.symm hc) haz hzc hab e)
  have hne : b ≠ c := by rintro rfl; exact hac hab
  obtain ⟨m, hm⟩ := Apart.common hr hn hM hne hbc
  obtain ⟨d, hcd, hd⟩ := big c {z, m} (lt_of_le_of_lt (card_le_two) (by lia))
  simp only [mem_insert, mem_singleton, not_or] at hd
  refine ⟨a, b, c, d, hab, hcd, hac, fun e => ?_, hbc, fun e => ?_⟩
  · exact hd.1 (one_walk hr hn (hM a) (Ne.symm hc) e hcd.symm haz hzc)
  · have : d ∈ G.neighborFinset b ∩ G.neighborFinset c := by simp [e, hcd]
    rw [hm, mem_singleton] at this; exact hd.2 this

/-- From a Moore graph of degree `k ≥ 3` one gets a `k`-regular graph on the same vertices with
exactly `4k - 6` unfinished vertices. -/
theorem near_moore (hr : G.IsRegularOfDegree k) (hn : Fintype.card V = k ^ 2 + 1)
    (hM : ∀ x, Fin G x) (hk : 3 ≤ k) :
    ∃ H : SimpleGraph V, H.IsRegularOfDegree k ∧ (B H).card + 6 = 4 * k := by
  obtain ⟨a, b, c, d, h⟩ := exists_apart hr hn hM hk
  exact ⟨swap G a b c d, h.regular hr, h.card_eq hr hn hM⟩

/-- `H` is a Moore graph of degree 57: 57-regular on 3250 vertices, and every vertex reaches every
other in at most two steps. -/
def Moore57 (H : SimpleGraph (_root_.Fin 3250)) : Prop :=
  H.IsRegularOfDegree 57 ∧ ∀ x y, y ≠ x → H.Adj x y ∨ ∃ z, H.Adj x z ∧ H.Adj z y

/-- **The implication.** Suppose every 57-regular graph on 3250 vertices has either no unfinished
vertex or at least 223. Then there is no Moore graph of degree 57. -/
theorem target (bound : ∀ H : SimpleGraph (_root_.Fin 3250), H.IsRegularOfDegree 57 →
    (B H).card = 0 ∨ 223 ≤ (B H).card) : ¬ ∃ H, Moore57 H := by
  rintro ⟨H, hr, hM⟩
  obtain ⟨H', hr', hc⟩ := near_moore hr (by simp) hM (by norm_num)
  rcases bound H' hr' with h | h <;> lia

end Finished
