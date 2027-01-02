import Mathlib

/-! # Longest cycles and the vertices they miss -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

/-- `l` lists a walk from `a` to `b`. -/
structure Pth (G : SimpleGraph V) (l : List V) (a b : V) : Prop where
  chain : l.IsChain G.Adj
  head : l.head? = some a
  last : l.getLast? = some b

theorem Pth.append {l m : List V} {a b c d : V} (h : Pth G l a b) (e : G.Adj b c)
    (h' : Pth G m c d) : Pth G (l ++ m) a d := by
  refine ⟨List.isChain_append.2 ⟨h.chain, h'.chain, ?_⟩, ?_, ?_⟩
  · intro x hx y hy
    rw [h.last] at hx; rw [h'.head] at hy
    cases hx; cases hy; exact e
  · simp [List.head?_append, h.head]
  · simp [List.getLast?_append, h'.last]

theorem Pth.reverse {l : List V} {a b : V} (h : Pth G l a b) : Pth G l.reverse b a :=
  ⟨List.isChain_reverse.2 (h.chain.imp fun _ _ e => e.symm), by simp [h.last], by simp [h.head]⟩

theorem Pth.single (a : V) : Pth G [a] a a := ⟨by simp, rfl, rfl⟩

/-- `c` runs round a cycle with `L` vertices, and no longer cycle passes through all of them. -/
structure Long (G : SimpleGraph V) (c : ℕ → V) (L : ℕ) : Prop where
  per : ∀ t, c (t + L) = c t
  inj : ∀ i j, i < L → j < L → c i = c j → i = j
  adj : ∀ t, G.Adj (c t) (c (t + 1))
  three : 3 ≤ L
  max : ∀ l a b, (∀ t, c t ∈ l) → l.Nodup → 3 ≤ l.length → Pth G l a b → G.Adj b a → l.length ≤ L

/-- `n` consecutive vertices starting at `c x` -/
def seg (c : ℕ → V) (x n : ℕ) : List V := (List.range n).map fun i => c (x + i)

theorem seg_add (c : ℕ → V) (x m n : ℕ) : seg c x (m + n) = seg c x m ++ seg c (x + m) n := by
  simp [seg, List.range_add, Function.comp_def, add_assoc]

@[simp] theorem length_seg (c : ℕ → V) (x n : ℕ) : (seg c x n).length = n := by simp [seg]

namespace Long
variable {c : ℕ → V} {L : ℕ} (h : Long G c L)
include h

theorem mod (t : ℕ) : c (t % L) = c t := Function.Periodic.map_mod_nat h.per t

theorem eq_iff {i j : ℕ} : c i = c j ↔ i % L = j % L := by
  have := h.three
  rw [← h.mod i, ← h.mod j]
  exact ⟨h.inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), fun e => by rw [e]⟩

theorem shift (s : ℕ) : Long G (fun t => c (t + s)) L where
  per t := by rw [show t + L + s = t + s + L by ring]; exact h.per _
  inj i j hi hj e := by
    have := h.eq_iff.1 e
    have := (Nat.ModEq.add_right_cancel' s (this : i + s ≡ j + s [MOD L]))
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  adj t := by rw [show t + 1 + s = t + s + 1 by ring]; exact h.adj _
  three := h.three
  max l a b hl := h.max l a b fun t => by
    obtain ⟨n, hn⟩ : ∃ n, t + n * L = (t + n * L - s) + s ∧ s ≤ t + n * L := ⟨s, by
      have := h.three; have : s ≤ s * L := Nat.le_mul_of_pos_right _ (by omega)
      constructor <;> omega⟩
    have := hl (t + n * L - s)
    rw [← hn.1] at this
    rwa [show c (t + n * L) = c t by rw [← h.mod, Nat.add_mul_mod_self_right, h.mod]] at this

theorem seg_pth (x n : ℕ) : Pth G (seg c x (n + 1)) (c x) (c (x + n)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [seg, List.isChain_map, List.isChain_iff_getElem]
    intro i hi
    simpa [add_assoc] using h.adj (x + i)
  · simp [seg, List.range_succ_eq_map]
  · simp [seg, List.range_succ]

theorem seg_nodup (x : ℕ) : (seg c x L).Nodup := by
  rw [seg, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj e
  rw [List.mem_range] at hi hj
  have := h.eq_iff.1 e
  have := (Nat.ModEq.add_left_cancel' x (this : x + i ≡ x + j [MOD L]))
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/-- `L` consecutive vertices are all of them. -/
theorem mem_all (x t : ℕ) : c t ∈ seg c x L := by
  have h3 := h.three
  refine List.mem_map.2 ⟨(t + x * (L - 1)) % L, List.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
  rw [h.eq_iff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  rw [show x + (t + x * (m + 1 - 1)) = t + x * (m + 1) by rw [Nat.add_sub_cancel]; ring,
    Nat.add_mul_mod_self_right]

end Long

/-- `H` is a set of vertices off the cycle, joined to each other by paths inside `H`. -/
structure Off (G : SimpleGraph V) (c : ℕ → V) (H : V → Prop) : Prop where
  off : ∀ x, H x → ∀ t, c t ≠ x
  link : ∀ x y, H x → H y → ∃ Q, Pth G Q x y ∧ Q.Nodup ∧ ∀ z ∈ Q, H z

theorem Off.shift {c : ℕ → V} {H : V → Prop} (o : Off G c H) (s : ℕ) :
    Off G (fun t => c (t + s)) H := ⟨fun x hx t => o.off x hx _, o.link⟩

theorem mem_seg {c : ℕ → V} {x n : ℕ} {z : V} (hz : z ∈ seg c x n) : ∃ t, c t = z := by
  simp only [seg, List.mem_map] at hz
  obtain ⟨i, _, rfl⟩ := hz
  exact ⟨_, rfl⟩

section moves
variable {c : ℕ → V} {L : ℕ} {H : V → Prop} (h : Long G c L) (o : Off G c H)
include h o

/-- A closed list that uses all of the cycle and part of `H` cannot exist. -/
theorem no_longer {l Q : List V} {x : ℕ} {a b p q : V} (hl : Pth G l a b) (e : G.Adj b a)
    (hQ : Pth G Q p q) (nQ : Q.Nodup) (iQ : ∀ z ∈ Q, H z) (T : List V) (nT : T.Nodup)
    (hT : ∀ z ∈ T, (∀ t, c t ≠ z) ∧ ¬ H z)
    (perm : l.Perm (seg c x L ++ (Q ++ T))) : False := by
  have h3 := h.three
  have n : l.Nodup := by
    rw [perm.nodup_iff, List.nodup_append]
    refine ⟨h.seg_nodup x, ?_, ?_⟩
    · rw [List.nodup_append]
      exact ⟨nQ, nT, fun a ha b hb e => (hT b hb).2 (e ▸ iQ a ha)⟩
    · intro a ha b hb e
      obtain ⟨t, ht⟩ := mem_seg ha
      rcases List.mem_append.1 hb with hb | hb
      · exact o.off b (iQ b hb) t (ht.trans e)
      · exact (hT b hb).1 t (ht.trans e)
  have q0 : 0 < Q.length := by
    rcases Q with _ | _
    · have := hQ.head; simp at this
    · simp
  have len := perm.length_eq
  simp only [List.length_append, length_seg] at len
  have := h.max l a b (fun t => by
    rw [perm.mem_iff, List.mem_append]; left
    have := h.mem_all x t
    exact this) n (by omega) hl e
  omega

/-- The vertex after a neighbour of `H` is not itself a neighbour of `H`. -/
theorem succ_not {u : ℕ} {x y : V} (hx : H x) (hy : H y) (e : G.Adj (c u) x)
    (e' : G.Adj (c (u + 1)) y) : False := by
  obtain ⟨Q, hQ, nQ, iQ⟩ := o.link x y hx hy
  have h3 := h.three
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have s := h.seg_pth (u + 1) n
  rw [show u + 1 + n = u + (n + 1) by ring, h.per] at s
  exact no_longer h o (s.append e hQ) e'.symm hQ nQ iQ [] (by simp) (by simp)
    (x := u + 1) (by simp)

/-- The path that leaves the cycle at `c w`, runs through `H` and returns backwards. -/
theorem switch {u w : ℕ} {x y : V} (uw : u < w) (wu : w < u + L) (hx : H x) (hy : H y)
    (e : G.Adj (c u) x) (e' : G.Adj (c w) y) :
    ∃ l Q p q, Pth G l (c (u + 1)) (c (w + 1)) ∧ Pth G Q p q ∧ Q.Nodup ∧ (∀ z ∈ Q, H z) ∧
      l.Perm (seg c (u + 1) L ++ Q) := by
  obtain ⟨Q, hQ, nQ, iQ⟩ := o.link y x hy hx
  obtain ⟨m, rfl⟩ : ∃ m, w = u + 1 + m := ⟨w - u - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, L = (m + 1) + (n + 1) := ⟨L - m - 2, by omega⟩
  have s := h.seg_pth (u + 1) m
  have s' := (h.seg_pth (u + 1 + (m + 1)) n).reverse
  rw [show u + 1 + (m + 1) + n = u + (m + 1 + (n + 1)) by ring, h.per] at s'
  refine ⟨_, Q, _, _, (s.append e' hQ).append e.symm s', hQ, nQ, iQ, ?_⟩
  rw [seg_add c (u + 1) (m + 1) (n + 1), List.append_assoc, List.append_assoc]
  refine List.Perm.append_left _ ?_
  exact List.perm_append_comm.trans (List.Perm.append_right _ (List.reverse_perm _))

/-- Successors of neighbours of `H` are not adjacent. -/
theorem succ_indep {u w : ℕ} {x y : V} (uw : u < w) (wu : w < u + L) (hx : H x) (hy : H y)
    (e : G.Adj (c u) x) (e' : G.Adj (c w) y) : ¬ G.Adj (c (u + 1)) (c (w + 1)) := by
  intro a
  obtain ⟨l, Q, p, q, hl, hQ, nQ, iQ, pr⟩ := switch h o uw wu hx hy e e'
  exact no_longer h o hl a.symm hQ nQ iQ [] (by simp) (by simp) (by simpa using pr)

/-- A vertex off the cycle and off `H` is adjacent to at most one successor. -/
theorem succ_off {u w : ℕ} {x y z : V} (uw : u < w) (wu : w < u + L) (hx : H x) (hy : H y)
    (e : G.Adj (c u) x) (e' : G.Adj (c w) y) (hz : ∀ t, c t ≠ z) (nz : ¬ H z)
    (a : G.Adj (c (u + 1)) z) (a' : G.Adj (c (w + 1)) z) : False := by
  obtain ⟨l, Q, p, q, hl, hQ, nQ, iQ, pr⟩ := switch h o uw wu hx hy e e'
  refine no_longer h o (hl.append a' (Pth.single z)) a.symm hQ nQ iQ [z] (by simp)
    (by simpa using ⟨hz, nz⟩) (x := u + 1) ?_
  rw [← List.append_assoc]
  exact pr.append_right _

/-- Lemma 2.1(c): walking along the cycle, the neighbours among the successors move backwards.
Here `c 0`, `c 1` are consecutive, and `q < p` are positions after them. -/
theorem backwards {p q : ℕ} {x y : V} (q2 : 2 ≤ q) (qp : q < p) (pL : p < L) (hx : H x)
    (hy : H y) (e : G.Adj (c (q - 1)) x) (e' : G.Adj (c (p - 1)) y)
    (a : G.Adj (c q) (c 0)) (a' : G.Adj (c p) (c 1)) : False := by
  obtain ⟨Q, hQ, nQ, iQ⟩ := o.link x y hx hy
  obtain ⟨i, rfl⟩ : ∃ i, q = i + 2 := ⟨q - 2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, p = i + 2 + (j + 1) := ⟨p - i - 3, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, L = i + 2 + (j + 1) + n := ⟨L - (i + j + 3), by omega⟩
  have s1 := h.seg_pth 1 i
  have s2 := (h.seg_pth (i + 2) j).reverse
  have s3 := (h.seg_pth (i + 2 + (j + 1)) n).reverse
  rw [show i + 2 + (j + 1) + n = 0 + (i + 2 + (j + 1) + n) by ring, h.per] at s3
  rw [show i + 2 - 1 = 1 + i by omega] at e
  rw [show i + 2 + (j + 1) - 1 = i + 2 + j by omega] at e'
  refine no_longer h o (((s1.append e hQ).append e'.symm s2).append a s3) a' hQ nQ iQ []
    (by simp) (by simp) (x := 1) ?_
  rw [show i + 2 + (j + 1) + n = (i + 1) + ((j + 1) + (n + 1)) by ring,
    seg_add c 1 (i + 1), seg_add c _ (j + 1),
    show 1 + (i + 1) = i + 2 by ring, List.append_nil]
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  rw [← List.append_assoc (seg c (i + 2) (j + 1))]
  refine List.perm_append_comm.trans (List.Perm.append_right _ ?_)
  exact (List.reverse_perm _).append (List.reverse_perm _)

end moves

/-! ### Existence -/

section exist
variable [Fintype V] [DecidableEq V]

/-- There is a longest cycle among those through a given vertex `z`. -/
theorem exists_long_through (z : V) {l : List V} {a b : V} (hz : z ∈ l) (n : l.Nodup)
    (h3 : 3 ≤ l.length) (p : Pth G l a b) (e : G.Adj b a) :
    ∃ c L, Long G c L ∧ ∃ t, c t = z := by
  classical
  let P : ℕ → Prop := fun m => ∃ l : List V, ∃ a b, z ∈ l ∧ l.Nodup ∧ 3 ≤ l.length ∧
    Pth G l a b ∧ G.Adj b a ∧ l.length = m
  have bd : ∀ m, P m → m ≤ Fintype.card V := by
    rintro m ⟨l, _, _, _, n, _, _, _, rfl⟩
    exact n.length_le_card
  have h0 : P l.length := ⟨l, a, b, hz, n, h3, p, e, rfl⟩
  obtain ⟨l', a', b', hz', n', h3', p', e', he⟩ := Nat.findGreatest_spec (P := P) (bd _ h0) h0
  have mx := fun m (hm : P m) => Nat.le_findGreatest (P := P) (bd _ hm) hm
  rw [← he] at mx
  have pos : 0 < l'.length := by omega
  refine ⟨fun t => l'[t % l'.length]'(Nat.mod_lt _ pos), l'.length, ⟨?_, ?_, ?_, h3', ?_⟩, ?_⟩
  · intro t; simp
  · intro i j hi hj e
    have := (List.Nodup.getElem_inj_iff n').1 e
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  · intro t
    have lt := Nat.mod_lt t pos
    by_cases q : t % l'.length + 1 < l'.length
    · have := List.isChain_iff_getElem.1 p'.chain _ q
      have r : (t + 1) % l'.length = t % l'.length + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < l'.length by omega), Nat.mod_eq_of_lt q]
      simpa [r] using this
    · have r : (t + 1) % l'.length = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < l'.length by omega),
          show t % l'.length + 1 = l'.length by omega, Nat.mod_self]
      have r' : t % l'.length = l'.length - 1 := by omega
      have h1 := p'.head; have h2 := p'.last
      rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at h1
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at h2
      obtain ⟨_, h1⟩ := h1; obtain ⟨_, h2⟩ := h2
      simp only [r, r', h1, h2]; exact e'
  · intro l a b hl n h p e
    obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hz'
    have := hl i
    simp only [Nat.mod_eq_of_lt hi, ei] at this
    exact mx _ ⟨l, a, b, this, n, h, p, e, rfl⟩
  · obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hz'
    exact ⟨i, by simp only [Nat.mod_eq_of_lt hi, ei]⟩

theorem exists_long {l : List V} {a b : V} (n : l.Nodup) (h3 : 3 ≤ l.length) (p : Pth G l a b)
    (e : G.Adj b a) : ∃ c L, Long G c L := by
  obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos (by omega : 0 < l.length)
  obtain ⟨c, L, h, _⟩ := exists_long_through z hz n h3 p e
  exact ⟨c, L, h⟩

/-- A longest cycle through every vertex is a Hamilton cycle. -/
theorem Long.isHamiltonian {c : ℕ → V} {L : ℕ} (h : Long G c L) (s : ∀ x, ∃ t, c t = x) :
    G.IsHamiltonian := by
  have h3 := h.three
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have p := h.seg_pth 0 n
  have ne : seg c 0 (n + 1) ≠ [] := by intro e; have := congrArg List.length e; simp at this
  let w := Walk.ofSupport (seg c 0 (n + 1)) ne p.chain
  have hw : w.support = seg c 0 (n + 1) := Walk.support_ofSupport ne p.chain
  have h1 : (seg c 0 (n + 1)).head ne = c 0 := by
    have := p.head; rwa [List.head?_eq_some_head ne, Option.some_inj] at this
  have h2 : (seg c 0 (n + 1)).getLast ne = c (0 + n) := by
    have := p.last; rwa [List.getLast?_eq_some_getLast ne, Option.some_inj] at this
  have ad : G.Adj ((seg c 0 (n + 1)).getLast ne) ((seg c 0 (n + 1)).head ne) := by
    rw [h1, h2]
    have := h.adj (0 + n)
    rwa [show 0 + n + 1 = 0 + (n + 1) by ring, h.per] at this
  have hp : w.IsHamiltonian := by
    intro x
    rw [hw]
    refine List.count_eq_one_of_mem (h.seg_nodup 0) ?_
    obtain ⟨t, rfl⟩ := s x
    rw [← h.mod t]
    exact List.mem_map.2 ⟨t % (n + 1), List.mem_range.2 (Nat.mod_lt _ (by omega)), by simp⟩
  have cyc : (Walk.cons ad w).IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card]
    refine ⟨by simpa using hp, ?_⟩
    have := (h.seg_nodup 0).length_le_card
    rw [Nat.card_eq_fintype_card]
    simp at this; omega
  exact cyc.isHamiltonian

end exist

/-- The vertices that can be reached from `h` off the cycle. -/
def Comp (G : SimpleGraph V) (c : ℕ → V) (h x : V) : Prop :=
  ∃ (a : h ∈ (Set.range c)ᶜ) (b : x ∈ (Set.range c)ᶜ),
    (G.induce (Set.range c)ᶜ).Reachable ⟨h, a⟩ ⟨x, b⟩

theorem comp_off (c : ℕ → V) (h : V) : Off G c (Comp G c h) where
  off x hx t e := by obtain ⟨_, b, _⟩ := hx; exact b ⟨t, e⟩
  link x y hx hy := by
    classical
    obtain ⟨a, b, r⟩ := hx
    obtain ⟨_, b', r'⟩ := hy
    obtain ⟨p⟩ := r.symm.trans r'
    let p' := p.toPath.1
    refine ⟨p'.support.map Subtype.val, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [List.isChain_map]
      exact p'.isChain_adj_support.imp fun _ _ h => h
    · rw [List.head?_map, List.head?_eq_some_head p'.support_ne_nil]; simp
    · rw [List.getLast?_map, List.getLast?_eq_some_getLast p'.support_ne_nil]; simp
    · exact p.toPath.2.support_nodup.map Subtype.val_injective
    · intro z hz
      obtain ⟨⟨z, hz'⟩, hm, rfl⟩ := List.mem_map.1 hz
      exact ⟨a, hz', r.trans ⟨p'.takeUntil _ hm⟩⟩

theorem comp_self {c : ℕ → V} {h : V} (hh : ∀ t, c t ≠ h) : Comp G c h h := by
  have a : h ∈ (Set.range c)ᶜ := by rintro ⟨t, e⟩; exact hh t e
  exact ⟨a, a, Reachable.refl _⟩

theorem comp_step {c : ℕ → V} {h x y : V} (hx : Comp G c h x) (e : G.Adj x y)
    (hy : ∀ t, c t ≠ y) : Comp G c h y := by
  obtain ⟨a, b, r⟩ := hx
  have b' : y ∈ (Set.range c)ᶜ := by rintro ⟨t, e⟩; exact hy t e
  exact ⟨a, b', r.trans (Adj.reachable (show (G.induce (Set.range c)ᶜ).Adj ⟨x, b⟩ ⟨y, b'⟩ from e))⟩

end HamSRG
