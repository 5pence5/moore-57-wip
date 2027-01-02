import DensePieces.Crowding
/-! # The list of five graphs

A Moore graph of degree `k ≥ 16` contains, as an induced subgraph, the Petersen graph or one of four graphs
`W₁, …, W₄` on 15 vertices. -/
set_option linter.unusedSectionVars false
namespace DensePieces
namespace FiveGraphs

/-- The graph on `Fin n` with a given list of edges. -/
def mk (n : ℕ) (l : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.1, j.1) ∈ l ∨ (j.1, i.1) ∈ l)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) (l : List (ℕ × ℕ)) : DecidableRel (mk n l).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i.1, j.1) ∈ l ∨ (j.1, i.1) ∈ l)))

/-- The Petersen graph. -/
def petersen : SimpleGraph (Fin 10) := mk 10 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 7), (7, 9), (9, 6), (6, 8), (8, 5)]
/-- 15 vertices, 23 edges. -/
def W₁ : SimpleGraph (Fin 15) := mk 15 [(0, 1), (0, 5), (0, 10), (1, 6), (1, 11), (2, 3), (2, 7), (2, 12), (3, 4), (3, 8), (3, 13), (4, 9), (4, 14), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9), (10, 12), (10, 13), (11, 13), (11, 14), (12, 14)]
/-- 15 vertices, 23 edges. -/
def W₂ : SimpleGraph (Fin 15) := mk 15 [(0, 1), (0, 5), (0, 10), (1, 6), (1, 11), (2, 3), (2, 7), (2, 12), (3, 4), (3, 8), (3, 13), (4, 9), (4, 14), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9), (10, 13), (10, 14), (11, 12), (11, 13), (12, 14)]
/-- `W₁` with one more edge. -/
def W₃ : SimpleGraph (Fin 15) := mk 15 [(0, 1), (0, 5), (0, 10), (1, 6), (1, 11), (2, 3), (2, 7), (2, 12), (3, 4), (3, 8), (3, 13), (4, 9), (4, 14), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9), (10, 12), (10, 13), (11, 13), (11, 14), (12, 14), (9, 10)]
/-- `W₁` with two more edges. -/
def W₄ : SimpleGraph (Fin 15) := mk 15 [(0, 1), (0, 5), (0, 10), (1, 6), (1, 11), (2, 3), (2, 7), (2, 12), (3, 4), (3, 8), (3, 13), (4, 9), (4, 14), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9), (10, 12), (10, 13), (11, 13), (11, 14), (12, 14), (6, 12), (7, 11)]

instance : DecidableRel petersen.Adj := inferInstanceAs (DecidableRel (mk _ _).Adj)
instance : DecidableRel W₁.Adj := inferInstanceAs (DecidableRel (mk _ _).Adj)
instance : DecidableRel W₂.Adj := inferInstanceAs (DecidableRel (mk _ _).Adj)
instance : DecidableRel W₃.Adj := inferInstanceAs (DecidableRel (mk _ _).Adj)
instance : DecidableRel W₄.Adj := inferInstanceAs (DecidableRel (mk _ _).Adj)

/-- `G` has an induced subgraph that is the Petersen graph or one of `W₁, …, W₄`. -/
def HasListed {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (petersen ↪g G) ∨ Nonempty (W₁ ↪g G) ∨ Nonempty (W₂ ↪g G) ∨ Nonempty (W₃ ↪g G) ∨ Nonempty (W₄ ↪g G)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k n : ℕ}

/-- Any two vertices of `H` are joined by a walk of length at most four that never turns back. -/
def Near (H : SimpleGraph (Fin n)) : Prop := ∀ i j, i ≠ j → H.Adj i j ∨ (∃ x, H.Adj i x ∧ H.Adj x j) ∨
  (∃ x, H.Adj i x ∧ ∃ y, H.Adj x y ∧ H.Adj y j ∧ i ≠ y ∧ x ≠ j) ∨
  (∃ x, H.Adj i x ∧ ∃ y, H.Adj x y ∧ i ≠ y ∧ ∃ z, H.Adj y z ∧ H.Adj z j ∧ x ≠ z ∧ y ≠ j)

/-- Two vertices of `H` that are neither adjacent nor in `l` are joined by such a walk of length two or three. -/
def Close (H : SimpleGraph (Fin n)) (l : List (ℕ × ℕ)) : Prop := ∀ i j, i ≠ j → H.Adj i j ∨
  (∃ x, H.Adj i x ∧ H.Adj x j) ∨ (∃ x, H.Adj i x ∧ ∃ y, H.Adj x y ∧ H.Adj y j ∧ i ≠ y ∧ x ≠ j) ∨
  (i.1, j.1) ∈ l ∨ (j.1, i.1) ∈ l

instance (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : Decidable (Near H) := by unfold Near; infer_instance
instance (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (l : List (ℕ × ℕ)) : Decidable (Close H l) := by
  unfold Close; infer_instance

section
variable (hG : Five G k) {H : SimpleGraph (Fin n)} {f : Fin n → V}
include hG

theorem inj_of_near (hf : ∀ i j, H.Adj i j → G.Adj (f i) (f j))
    (hl : ∀ x i j, H.Adj x i → H.Adj x j → i ≠ j → f i ≠ f j) (hn : Near H) : Function.Injective f := by
  intro i j hij
  by_contra h
  rcases hn i j h with h1 | ⟨x, h1, h2⟩ | ⟨x, h1, y, h2, h3, h4, h5⟩ | ⟨x, h1, y, h2, h4, z, h3, h5, h6, h7⟩
  · exact (hf _ _ h1).ne hij
  · exact hl x i j h1.symm h2 h hij
  · exact hG.tri (hf _ _ h1) (hf _ _ h2) (hij ▸ hf _ _ h3)
  · exact hl x i y h1.symm h2 h4 (hG.uniq (hl y x z h2.symm h3 h6) (hf _ _ h1) (hij ▸ (hf _ _ h5).symm)
      (hf _ _ h2.symm) (hf _ _ h3))

theorem not_adj_of_close (hf : ∀ i j, H.Adj i j → G.Adj (f i) (f j)) (hi : Function.Injective f)
    {l : List (ℕ × ℕ)} (hc : Close H l)
    (hl : ∀ i j : Fin n, (i.1, j.1) ∈ l → ¬ G.Adj (f i) (f j)) (i j : Fin n) : G.Adj (f i) (f j) ↔ H.Adj i j := by
  refine ⟨fun h => ?_, hf i j⟩
  have hij : i ≠ j := by rintro rfl; exact h.ne rfl
  rcases hc i j hij with h1 | ⟨x, h1, h2⟩ | ⟨x, h1, y, h2, h3, h4, h5⟩ | h1 | h1
  · exact h1
  · exact (hG.tri (hf _ _ h1) (hf _ _ h2) h.symm).elim
  · exact (h4 (hi (hG.uniq (hi.ne h5) (hf _ _ h1) h (hf _ _ h2.symm) (hf _ _ h3)))).elim
  · exact (hl i j h1 h).elim
  · exact (hl j i h1 h.symm).elim

theorem embed {m : ℕ} {W : SimpleGraph (Fin m)} (hf : ∀ i j, H.Adj i j → G.Adj (f i) (f j))
    (hi : Function.Injective f) {l : List (ℕ × ℕ)} (hc : Close H l)
    (hl : ∀ i j : Fin n, (i.1, j.1) ∈ l → ¬ G.Adj (f i) (f j)) (g : Fin m → Fin n)
    (hg : ∀ i j, (g i = g j → i = j) ∧ (H.Adj (g i) (g j) ↔ W.Adj i j)) : Nonempty (W ↪g G) :=
  ⟨⟨⟨fun i => f (g i), fun i j h => (hg i j).1 (hi h)⟩, fun {i j} =>
    (not_adj_of_close hG hf hi hc hl _ _).trans (hg i j).2⟩⟩
end

/-- Edges of an edge `0 1`, a path `2 3 4` and two pentagons `5 … 9`, `10 … 14` in the same position. -/
def same : List (ℕ × ℕ) := [(0, 1), (2, 3), (3, 4), (0, 5), (2, 6), (4, 7), (1, 8), (3, 9), (0, 10), (2, 11), (4, 12), (1, 13), (3, 14), (5, 6), (6, 7), (7, 8), (8, 9), (9, 5), (10, 11), (11, 12), (12, 13), (13, 14), (14, 10)]
/-- The same with the second pentagon in the opposite position. -/
def opp : List (ℕ × ℕ) := [(0, 1), (2, 3), (3, 4), (0, 5), (2, 6), (4, 7), (1, 8), (3, 9), (0, 10), (2, 11), (4, 12), (1, 13), (3, 14), (5, 6), (6, 7), (7, 8), (8, 9), (9, 5), (10, 12), (12, 11), (11, 13), (13, 14), (14, 10)]

section
variable (hG : Five G k)
include hG

set_option maxHeartbeats 2000000 in
theorem listed_same {a b c d e p q r s t p' q' r' s' t' : V} (h : Pat G a b c d e p q r s t)
    (hz : ¬ G.Adj b c ∧ ¬ G.Adj a e) (h' : Pat G a b c d e p' q' r' s' t')
    (n : p ≠ p' ∧ q ≠ q' ∧ r ≠ r' ∧ s ≠ s') : HasListed G := by
  have nt : t ≠ t' := by
    rintro rfl; exact n.1 (hG.uniq h.n2.2.1 h.ap.symm h.tp.symm h'.ap.symm h'.tp.symm)
  obtain ⟨n1, n2, n3, n4, n5⟩ := hG.pat_ne h
  obtain ⟨m1, m2, m3, m4, m5⟩ := hG.pat_ne h'
  obtain ⟨N1, N2, N3, N4⟩ := n
  have nn1 := h.n1
  have nn2 := h.n2
  have mm1 := h'.n1
  have mm2 := h'.n2
  set f : Fin 15 → V := ![a, b, c, d, e, p, q, r, s, t, p', q', r', s', t'] with hf
  have base : ∀ i j, (mk 15 same).Adj i j → G.Adj (f i) (f j) := by
    have key : ∀ e ∈ same, ∃ i j : Fin 15, e = (i.1, j.1) ∧ G.Adj (f i) (f j) := by
      simp only [same, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨0, 1, rfl, h.ab⟩,
        ⟨2, 3, rfl, h.cd⟩,
        ⟨3, 4, rfl, h.de⟩,
        ⟨0, 5, rfl, h.ap⟩,
        ⟨2, 6, rfl, h.cq⟩,
        ⟨4, 7, rfl, h.er⟩,
        ⟨1, 8, rfl, h.bs⟩,
        ⟨3, 9, rfl, h.dt⟩,
        ⟨0, 10, rfl, h'.ap⟩,
        ⟨2, 11, rfl, h'.cq⟩,
        ⟨4, 12, rfl, h'.er⟩,
        ⟨1, 13, rfl, h'.bs⟩,
        ⟨3, 14, rfl, h'.dt⟩,
        ⟨5, 6, rfl, h.pq⟩,
        ⟨6, 7, rfl, h.qr⟩,
        ⟨7, 8, rfl, h.rs⟩,
        ⟨8, 9, rfl, h.st⟩,
        ⟨9, 5, rfl, h.tp⟩,
        ⟨10, 11, rfl, h'.pq⟩,
        ⟨11, 12, rfl, h'.qr⟩,
        ⟨12, 13, rfl, h'.rs⟩,
        ⟨13, 14, rfl, h'.st⟩,
        ⟨14, 10, rfl, h'.tp⟩⟩
    have key' : ∀ i j : Fin 15, (i.1, j.1) ∈ same → G.Adj (f i) (f j) := by
      intro i j h1
      obtain ⟨i', j', h2, h3⟩ := key _ h1
      rw [Prod.mk.injEq] at h2
      rwa [Fin.ext h2.1, Fin.ext h2.2]
    rintro i j ⟨-, h1 | h1⟩
    exacts [key' i j h1, (key' j i h1).symm]
  have inj : Function.Injective f := by
    refine inj_of_near hG base ?_ (H := mk 15 same) (by decide +kernel)
    have D : ∀ x i j : Fin 15, (mk 15 same).Adj x i → (mk 15 same).Adj x j → i < j → (i.1, j.1) ∈ ([(0, 6), (0, 8), (0, 9), (0, 11), (0, 13), (0, 14), (1, 5), (1, 7), (1, 9), (1, 10), (1, 12), (1, 14), (2, 4), (2, 5), (2, 7), (2, 9), (2, 10), (2, 12), (2, 14), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (3, 11), (3, 12), (3, 13), (4, 6), (4, 8), (4, 9), (4, 11), (4, 13), (4, 14), (5, 7), (5, 8), (5, 10), (6, 8), (6, 9), (6, 11), (7, 9), (7, 12), (8, 13), (9, 14), (10, 12), (10, 13), (11, 13), (11, 14), (12, 14)] : List (ℕ × ℕ)) := by
      decide +kernel
    have key : ∀ e ∈ ([(0, 6), (0, 8), (0, 9), (0, 11), (0, 13), (0, 14), (1, 5), (1, 7), (1, 9), (1, 10), (1, 12), (1, 14), (2, 4), (2, 5), (2, 7), (2, 9), (2, 10), (2, 12), (2, 14), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (3, 11), (3, 12), (3, 13), (4, 6), (4, 8), (4, 9), (4, 11), (4, 13), (4, 14), (5, 7), (5, 8), (5, 10), (6, 8), (6, 9), (6, 11), (7, 9), (7, 12), (8, 13), (9, 14), (10, 12), (10, 13), (11, 13), (11, 14), (12, 14)] : List (ℕ × ℕ)), ∃ i j : Fin 15, e = (i.1, j.1) ∧ f i ≠ f j := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨0, 6, rfl, by change a ≠ q; grind⟩,
        ⟨0, 8, rfl, by change a ≠ s; grind⟩,
        ⟨0, 9, rfl, by change a ≠ t; grind⟩,
        ⟨0, 11, rfl, by change a ≠ q'; grind⟩,
        ⟨0, 13, rfl, by change a ≠ s'; grind⟩,
        ⟨0, 14, rfl, by change a ≠ t'; grind⟩,
        ⟨1, 5, rfl, by change b ≠ p; grind⟩,
        ⟨1, 7, rfl, by change b ≠ r; grind⟩,
        ⟨1, 9, rfl, by change b ≠ t; grind⟩,
        ⟨1, 10, rfl, by change b ≠ p'; grind⟩,
        ⟨1, 12, rfl, by change b ≠ r'; grind⟩,
        ⟨1, 14, rfl, by change b ≠ t'; grind⟩,
        ⟨2, 4, rfl, by change c ≠ e; grind⟩,
        ⟨2, 5, rfl, by change c ≠ p; grind⟩,
        ⟨2, 7, rfl, by change c ≠ r; grind⟩,
        ⟨2, 9, rfl, by change c ≠ t; grind⟩,
        ⟨2, 10, rfl, by change c ≠ p'; grind⟩,
        ⟨2, 12, rfl, by change c ≠ r'; grind⟩,
        ⟨2, 14, rfl, by change c ≠ t'; grind⟩,
        ⟨3, 5, rfl, by change d ≠ p; grind⟩,
        ⟨3, 6, rfl, by change d ≠ q; grind⟩,
        ⟨3, 7, rfl, by change d ≠ r; grind⟩,
        ⟨3, 8, rfl, by change d ≠ s; grind⟩,
        ⟨3, 10, rfl, by change d ≠ p'; grind⟩,
        ⟨3, 11, rfl, by change d ≠ q'; grind⟩,
        ⟨3, 12, rfl, by change d ≠ r'; grind⟩,
        ⟨3, 13, rfl, by change d ≠ s'; grind⟩,
        ⟨4, 6, rfl, by change e ≠ q; grind⟩,
        ⟨4, 8, rfl, by change e ≠ s; grind⟩,
        ⟨4, 9, rfl, by change e ≠ t; grind⟩,
        ⟨4, 11, rfl, by change e ≠ q'; grind⟩,
        ⟨4, 13, rfl, by change e ≠ s'; grind⟩,
        ⟨4, 14, rfl, by change e ≠ t'; grind⟩,
        ⟨5, 7, rfl, by change p ≠ r; grind⟩,
        ⟨5, 8, rfl, by change p ≠ s; grind⟩,
        ⟨5, 10, rfl, by change p ≠ p'; grind⟩,
        ⟨6, 8, rfl, by change q ≠ s; grind⟩,
        ⟨6, 9, rfl, by change q ≠ t; grind⟩,
        ⟨6, 11, rfl, by change q ≠ q'; grind⟩,
        ⟨7, 9, rfl, by change r ≠ t; grind⟩,
        ⟨7, 12, rfl, by change r ≠ r'; grind⟩,
        ⟨8, 13, rfl, by change s ≠ s'; grind⟩,
        ⟨9, 14, rfl, by change t ≠ t'; grind⟩,
        ⟨10, 12, rfl, by change p' ≠ r'; grind⟩,
        ⟨10, 13, rfl, by change p' ≠ s'; grind⟩,
        ⟨11, 13, rfl, by change q' ≠ s'; grind⟩,
        ⟨11, 14, rfl, by change q' ≠ t'; grind⟩,
        ⟨12, 14, rfl, by change r' ≠ t'; grind⟩⟩
    have key' : ∀ x i j : Fin 15, (mk 15 same).Adj x i → (mk 15 same).Adj x j → i < j → f i ≠ f j := by
      intro x i j h1 h2 h3
      obtain ⟨i', j', h4, h5⟩ := key _ (D x i j h1 h2 h3)
      rw [Prod.mk.injEq] at h4
      rwa [Fin.ext h4.1, Fin.ext h4.2]
    intro x i j h1 h2 h3
    rcases lt_or_gt_of_ne h3 with h4 | h4
    exacts [key' x i j h1 h2 h4, (key' x j i h2 h1 h4).symm]
  have add : ∀ l : List (ℕ × ℕ), (∀ i j : Fin 15, (i.1, j.1) ∈ l → G.Adj (f i) (f j)) →
      ∀ i j, (mk 15 (same ++ l)).Adj i j → G.Adj (f i) (f j) := by
    rintro l hl i j ⟨hij, h1 | h1⟩ <;> rcases List.mem_append.1 h1 with h1 | h1
    · exact base i j ⟨hij, .inl h1⟩
    · exact hl i j h1
    · exact base i j ⟨hij, .inr h1⟩
    · exact (hl j i h1).symm
  have four : ∀ i j x y : Fin 15, i ≠ j → x ≠ y → G.Adj (f x) (f i) → G.Adj (f x) (f j) → G.Adj (f y) (f i) →
      G.Adj (f y) (f j) → False := fun i j x y hij hxy h1 h2 h3 h4 => hxy (inj (hG.uniq (inj.ne hij) h1 h2 h3 h4))
  have z1 : ¬ G.Adj (f 0) (f 4) := hz.2
  have z2 : ¬ G.Adj (f 1) (f 2) := hz.1
  by_cases c0 : G.Adj (f 5) (f 12) <;> by_cases c1 : G.Adj (f 6) (f 13) <;> by_cases c2 : G.Adj (f 7) (f 10) <;> by_cases c3 : G.Adj (f 8) (f 11)
  · exact four 5 13 12 6 (by decide) (by decide) c0.symm (base 12 13 (by decide)) (base 6 5 (by decide)) c1 |>.elim
  · exact four 5 13 12 6 (by decide) (by decide) c0.symm (base 12 13 (by decide)) (base 6 5 (by decide)) c1 |>.elim
  · exact four 5 13 12 6 (by decide) (by decide) c0.symm (base 12 13 (by decide)) (base 6 5 (by decide)) c1 |>.elim
  · exact four 5 13 12 6 (by decide) (by decide) c0.symm (base 12 13 (by decide)) (base 6 5 (by decide)) c1 |>.elim
  · exact four 7 11 10 8 (by decide) (by decide) c2.symm (base 10 11 (by decide)) (base 8 7 (by decide)) c3 |>.elim
  · refine .inr (.inr (.inr (.inr (embed hG (H := mk 15 (same ++ [(5, 12), (7, 10)])) (add _ ?_) inj (l := [(0, 4), (1, 2), (6, 13), (8, 11)]) (by decide +kernel) ?_ ![1, 0, 4, 3, 2, 8, 5, 7, 9, 6, 13, 10, 12, 14, 11] (by decide +kernel)))))
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 5) h1, Fin.ext (a := j) (b := 12) h2]; exact c0
      · rw [Fin.ext (a := i) (b := 7) h1, Fin.ext (a := j) (b := 10) h2]; exact c2
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 0) h1, Fin.ext (a := j) (b := 4) h2]; exact z1
      · rw [Fin.ext (a := i) (b := 1) h1, Fin.ext (a := j) (b := 2) h2]; exact z2
      · rw [Fin.ext (a := i) (b := 6) h1, Fin.ext (a := j) (b := 13) h2]; exact c1
      · rw [Fin.ext (a := i) (b := 8) h1, Fin.ext (a := j) (b := 11) h2]; exact c3
  · refine .inl (embed hG (H := mk 15 (same ++ [(5, 12), (8, 11)])) (add _ ?_) inj (l := [(0, 4), (1, 2), (6, 13), (7, 10)]) (by decide +kernel) ?_ ![2, 3, 4, 7, 6, 11, 9, 12, 8, 5] (by decide +kernel))
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 5) h1, Fin.ext (a := j) (b := 12) h2]; exact c0
      · rw [Fin.ext (a := i) (b := 8) h1, Fin.ext (a := j) (b := 11) h2]; exact c3
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 0) h1, Fin.ext (a := j) (b := 4) h2]; exact z1
      · rw [Fin.ext (a := i) (b := 1) h1, Fin.ext (a := j) (b := 2) h2]; exact z2
      · rw [Fin.ext (a := i) (b := 6) h1, Fin.ext (a := j) (b := 13) h2]; exact c1
      · rw [Fin.ext (a := i) (b := 7) h1, Fin.ext (a := j) (b := 10) h2]; exact c2
  · refine .inr (.inr (.inr (.inl (embed hG (H := mk 15 (same ++ [(5, 12)])) (add _ ?_) inj (l := [(0, 4), (1, 2), (6, 13), (7, 10), (8, 11)]) (by decide +kernel) ?_ ![0, 1, 2, 3, 4, 10, 13, 11, 14, 12, 5, 8, 6, 9, 7] (by decide +kernel)))))
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 5) h1, Fin.ext (a := j) (b := 12) h2]; exact c0
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 0) h1, Fin.ext (a := j) (b := 4) h2]; exact z1
      · rw [Fin.ext (a := i) (b := 1) h1, Fin.ext (a := j) (b := 2) h2]; exact z2
      · rw [Fin.ext (a := i) (b := 6) h1, Fin.ext (a := j) (b := 13) h2]; exact c1
      · rw [Fin.ext (a := i) (b := 7) h1, Fin.ext (a := j) (b := 10) h2]; exact c2
      · rw [Fin.ext (a := i) (b := 8) h1, Fin.ext (a := j) (b := 11) h2]; exact c3
  · exact four 7 11 10 8 (by decide) (by decide) c2.symm (base 10 11 (by decide)) (base 8 7 (by decide)) c3 |>.elim
  · refine .inl (embed hG (H := mk 15 (same ++ [(6, 13), (7, 10)])) (add _ ?_) inj (l := [(0, 4), (1, 2), (5, 12), (8, 11)]) (by decide +kernel) ?_ ![2, 3, 4, 7, 6, 11, 14, 12, 10, 13] (by decide +kernel))
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 6) h1, Fin.ext (a := j) (b := 13) h2]; exact c1
      · rw [Fin.ext (a := i) (b := 7) h1, Fin.ext (a := j) (b := 10) h2]; exact c2
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 0) h1, Fin.ext (a := j) (b := 4) h2]; exact z1
      · rw [Fin.ext (a := i) (b := 1) h1, Fin.ext (a := j) (b := 2) h2]; exact z2
      · rw [Fin.ext (a := i) (b := 5) h1, Fin.ext (a := j) (b := 12) h2]; exact c0
      · rw [Fin.ext (a := i) (b := 8) h1, Fin.ext (a := j) (b := 11) h2]; exact c3
  · refine .inr (.inr (.inr (.inr (embed hG (H := mk 15 (same ++ [(6, 13), (8, 11)])) (add _ ?_) inj (l := [(0, 4), (1, 2), (5, 12), (7, 10)]) (by decide +kernel) ?_ ![0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 13, 11, 14, 12] (by decide +kernel)))))
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 6) h1, Fin.ext (a := j) (b := 13) h2]; exact c1
      · rw [Fin.ext (a := i) (b := 8) h1, Fin.ext (a := j) (b := 11) h2]; exact c3
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 0) h1, Fin.ext (a := j) (b := 4) h2]; exact z1
      · rw [Fin.ext (a := i) (b := 1) h1, Fin.ext (a := j) (b := 2) h2]; exact z2
      · rw [Fin.ext (a := i) (b := 5) h1, Fin.ext (a := j) (b := 12) h2]; exact c0
      · rw [Fin.ext (a := i) (b := 7) h1, Fin.ext (a := j) (b := 10) h2]; exact c2
  · refine .inr (.inr (.inr (.inl (embed hG (H := mk 15 (same ++ [(6, 13)])) (add _ ?_) inj (l := [(0, 4), (1, 2), (5, 12), (7, 10), (8, 11)]) (by decide +kernel) ?_ ![1, 0, 4, 3, 2, 8, 5, 7, 9, 6, 13, 10, 12, 14, 11] (by decide +kernel)))))
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 6) h1, Fin.ext (a := j) (b := 13) h2]; exact c1
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 0) h1, Fin.ext (a := j) (b := 4) h2]; exact z1
      · rw [Fin.ext (a := i) (b := 1) h1, Fin.ext (a := j) (b := 2) h2]; exact z2
      · rw [Fin.ext (a := i) (b := 5) h1, Fin.ext (a := j) (b := 12) h2]; exact c0
      · rw [Fin.ext (a := i) (b := 7) h1, Fin.ext (a := j) (b := 10) h2]; exact c2
      · rw [Fin.ext (a := i) (b := 8) h1, Fin.ext (a := j) (b := 11) h2]; exact c3
  · exact four 7 11 10 8 (by decide) (by decide) c2.symm (base 10 11 (by decide)) (base 8 7 (by decide)) c3 |>.elim
  · refine .inr (.inr (.inr (.inl (embed hG (H := mk 15 (same ++ [(7, 10)])) (add _ ?_) inj (l := [(0, 4), (1, 2), (5, 12), (6, 13), (8, 11)]) (by decide +kernel) ?_ ![0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 13, 11, 14, 12] (by decide +kernel)))))
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 7) h1, Fin.ext (a := j) (b := 10) h2]; exact c2
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 0) h1, Fin.ext (a := j) (b := 4) h2]; exact z1
      · rw [Fin.ext (a := i) (b := 1) h1, Fin.ext (a := j) (b := 2) h2]; exact z2
      · rw [Fin.ext (a := i) (b := 5) h1, Fin.ext (a := j) (b := 12) h2]; exact c0
      · rw [Fin.ext (a := i) (b := 6) h1, Fin.ext (a := j) (b := 13) h2]; exact c1
      · rw [Fin.ext (a := i) (b := 8) h1, Fin.ext (a := j) (b := 11) h2]; exact c3
  · refine .inr (.inr (.inr (.inl (embed hG (H := mk 15 (same ++ [(8, 11)])) (add _ ?_) inj (l := [(0, 4), (1, 2), (5, 12), (6, 13), (7, 10)]) (by decide +kernel) ?_ ![1, 0, 4, 3, 2, 13, 10, 12, 14, 11, 8, 5, 7, 9, 6] (by decide +kernel)))))
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 8) h1, Fin.ext (a := j) (b := 11) h2]; exact c3
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 0) h1, Fin.ext (a := j) (b := 4) h2]; exact z1
      · rw [Fin.ext (a := i) (b := 1) h1, Fin.ext (a := j) (b := 2) h2]; exact z2
      · rw [Fin.ext (a := i) (b := 5) h1, Fin.ext (a := j) (b := 12) h2]; exact c0
      · rw [Fin.ext (a := i) (b := 6) h1, Fin.ext (a := j) (b := 13) h2]; exact c1
      · rw [Fin.ext (a := i) (b := 7) h1, Fin.ext (a := j) (b := 10) h2]; exact c2
  · refine .inr (.inl (embed hG (H := mk 15 (same ++ [])) (add _ ?_) inj (l := [(0, 4), (1, 2), (5, 12), (6, 13), (7, 10), (8, 11)]) (by decide +kernel) ?_ ![0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 13, 11, 14, 12] (by decide +kernel)))
    · simp
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext (a := i) (b := 0) h1, Fin.ext (a := j) (b := 4) h2]; exact z1
      · rw [Fin.ext (a := i) (b := 1) h1, Fin.ext (a := j) (b := 2) h2]; exact z2
      · rw [Fin.ext (a := i) (b := 5) h1, Fin.ext (a := j) (b := 12) h2]; exact c0
      · rw [Fin.ext (a := i) (b := 6) h1, Fin.ext (a := j) (b := 13) h2]; exact c1
      · rw [Fin.ext (a := i) (b := 7) h1, Fin.ext (a := j) (b := 10) h2]; exact c2
      · rw [Fin.ext (a := i) (b := 8) h1, Fin.ext (a := j) (b := 11) h2]; exact c3


set_option maxHeartbeats 2000000 in
theorem listed_opp {a b c d e p q r s t p' q' r' s' t' : V} (h : Pat G a b c d e p q r s t)
    (h' : Pat G a b e d c p' r' q' s' t') (n : p ≠ p' ∧ q ≠ q' ∧ r ≠ r' ∧ s ≠ s') : HasListed G := by
  have nt : t ≠ t' := by
    rintro rfl; exact n.1 (hG.uniq h.n2.2.1 h.ap.symm h.tp.symm h'.ap.symm h'.tp.symm)
  obtain ⟨n1, n2, n3, n4, n5⟩ := hG.pat_ne h
  obtain ⟨m1, m2, m3, m4, m5⟩ := hG.pat_ne h'
  obtain ⟨N1, N2, N3, N4⟩ := n
  have nn1 := h.n1
  have nn2 := h.n2
  have mm1 := h'.n1
  have mm2 := h'.n2
  set f : Fin 15 → V := ![a, b, c, d, e, p, q, r, s, t, p', q', r', s', t'] with hf
  have base : ∀ i j, (mk 15 opp).Adj i j → G.Adj (f i) (f j) := by
    have key : ∀ e ∈ opp, ∃ i j : Fin 15, e = (i.1, j.1) ∧ G.Adj (f i) (f j) := by
      simp only [opp, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨0, 1, rfl, h.ab⟩,
        ⟨2, 3, rfl, h.cd⟩,
        ⟨3, 4, rfl, h.de⟩,
        ⟨0, 5, rfl, h.ap⟩,
        ⟨2, 6, rfl, h.cq⟩,
        ⟨4, 7, rfl, h.er⟩,
        ⟨1, 8, rfl, h.bs⟩,
        ⟨3, 9, rfl, h.dt⟩,
        ⟨0, 10, rfl, h'.ap⟩,
        ⟨2, 11, rfl, h'.er⟩,
        ⟨4, 12, rfl, h'.cq⟩,
        ⟨1, 13, rfl, h'.bs⟩,
        ⟨3, 14, rfl, h'.dt⟩,
        ⟨5, 6, rfl, h.pq⟩,
        ⟨6, 7, rfl, h.qr⟩,
        ⟨7, 8, rfl, h.rs⟩,
        ⟨8, 9, rfl, h.st⟩,
        ⟨9, 5, rfl, h.tp⟩,
        ⟨10, 12, rfl, h'.pq⟩,
        ⟨12, 11, rfl, h'.qr⟩,
        ⟨11, 13, rfl, h'.rs⟩,
        ⟨13, 14, rfl, h'.st⟩,
        ⟨14, 10, rfl, h'.tp⟩⟩
    have key' : ∀ i j : Fin 15, (i.1, j.1) ∈ opp → G.Adj (f i) (f j) := by
      intro i j h1
      obtain ⟨i', j', h2, h3⟩ := key _ h1
      rw [Prod.mk.injEq] at h2
      rwa [Fin.ext h2.1, Fin.ext h2.2]
    rintro i j ⟨-, h1 | h1⟩
    exacts [key' i j h1, (key' j i h1).symm]
  have inj : Function.Injective f := by
    refine inj_of_near hG base ?_ (H := mk 15 opp) (by decide +kernel)
    have D : ∀ x i j : Fin 15, (mk 15 opp).Adj x i → (mk 15 opp).Adj x j → i < j → (i.1, j.1) ∈ ([(0, 6), (0, 8), (0, 9), (0, 12), (0, 13), (0, 14), (1, 5), (1, 7), (1, 9), (1, 10), (1, 11), (1, 14), (2, 4), (2, 5), (2, 7), (2, 9), (2, 12), (2, 13), (2, 14), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (3, 11), (3, 12), (3, 13), (4, 6), (4, 8), (4, 9), (4, 10), (4, 11), (4, 14), (5, 7), (5, 8), (5, 10), (6, 8), (6, 9), (6, 11), (7, 9), (7, 12), (8, 13), (9, 14), (10, 11), (10, 13), (11, 14), (12, 13), (12, 14)] : List (ℕ × ℕ)) := by
      decide +kernel
    have key : ∀ e ∈ ([(0, 6), (0, 8), (0, 9), (0, 12), (0, 13), (0, 14), (1, 5), (1, 7), (1, 9), (1, 10), (1, 11), (1, 14), (2, 4), (2, 5), (2, 7), (2, 9), (2, 12), (2, 13), (2, 14), (3, 5), (3, 6), (3, 7), (3, 8), (3, 10), (3, 11), (3, 12), (3, 13), (4, 6), (4, 8), (4, 9), (4, 10), (4, 11), (4, 14), (5, 7), (5, 8), (5, 10), (6, 8), (6, 9), (6, 11), (7, 9), (7, 12), (8, 13), (9, 14), (10, 11), (10, 13), (11, 14), (12, 13), (12, 14)] : List (ℕ × ℕ)), ∃ i j : Fin 15, e = (i.1, j.1) ∧ f i ≠ f j := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨0, 6, rfl, by change a ≠ q; grind⟩,
        ⟨0, 8, rfl, by change a ≠ s; grind⟩,
        ⟨0, 9, rfl, by change a ≠ t; grind⟩,
        ⟨0, 12, rfl, by change a ≠ r'; grind⟩,
        ⟨0, 13, rfl, by change a ≠ s'; grind⟩,
        ⟨0, 14, rfl, by change a ≠ t'; grind⟩,
        ⟨1, 5, rfl, by change b ≠ p; grind⟩,
        ⟨1, 7, rfl, by change b ≠ r; grind⟩,
        ⟨1, 9, rfl, by change b ≠ t; grind⟩,
        ⟨1, 10, rfl, by change b ≠ p'; grind⟩,
        ⟨1, 11, rfl, by change b ≠ q'; grind⟩,
        ⟨1, 14, rfl, by change b ≠ t'; grind⟩,
        ⟨2, 4, rfl, by change c ≠ e; grind⟩,
        ⟨2, 5, rfl, by change c ≠ p; grind⟩,
        ⟨2, 7, rfl, by change c ≠ r; grind⟩,
        ⟨2, 9, rfl, by change c ≠ t; grind⟩,
        ⟨2, 12, rfl, by change c ≠ r'; grind⟩,
        ⟨2, 13, rfl, by change c ≠ s'; grind⟩,
        ⟨2, 14, rfl, by change c ≠ t'; grind⟩,
        ⟨3, 5, rfl, by change d ≠ p; grind⟩,
        ⟨3, 6, rfl, by change d ≠ q; grind⟩,
        ⟨3, 7, rfl, by change d ≠ r; grind⟩,
        ⟨3, 8, rfl, by change d ≠ s; grind⟩,
        ⟨3, 10, rfl, by change d ≠ p'; grind⟩,
        ⟨3, 11, rfl, by change d ≠ q'; grind⟩,
        ⟨3, 12, rfl, by change d ≠ r'; grind⟩,
        ⟨3, 13, rfl, by change d ≠ s'; grind⟩,
        ⟨4, 6, rfl, by change e ≠ q; grind⟩,
        ⟨4, 8, rfl, by change e ≠ s; grind⟩,
        ⟨4, 9, rfl, by change e ≠ t; grind⟩,
        ⟨4, 10, rfl, by change e ≠ p'; grind⟩,
        ⟨4, 11, rfl, by change e ≠ q'; grind⟩,
        ⟨4, 14, rfl, by change e ≠ t'; grind⟩,
        ⟨5, 7, rfl, by change p ≠ r; grind⟩,
        ⟨5, 8, rfl, by change p ≠ s; grind⟩,
        ⟨5, 10, rfl, by change p ≠ p'; grind⟩,
        ⟨6, 8, rfl, by change q ≠ s; grind⟩,
        ⟨6, 9, rfl, by change q ≠ t; grind⟩,
        ⟨6, 11, rfl, by change q ≠ q'; grind⟩,
        ⟨7, 9, rfl, by change r ≠ t; grind⟩,
        ⟨7, 12, rfl, by change r ≠ r'; grind⟩,
        ⟨8, 13, rfl, by change s ≠ s'; grind⟩,
        ⟨9, 14, rfl, by change t ≠ t'; grind⟩,
        ⟨10, 11, rfl, by change p' ≠ q'; grind⟩,
        ⟨10, 13, rfl, by change p' ≠ s'; grind⟩,
        ⟨11, 14, rfl, by change q' ≠ t'; grind⟩,
        ⟨12, 13, rfl, by change r' ≠ s'; grind⟩,
        ⟨12, 14, rfl, by change r' ≠ t'; grind⟩⟩
    have key' : ∀ x i j : Fin 15, (mk 15 opp).Adj x i → (mk 15 opp).Adj x j → i < j → f i ≠ f j := by
      intro x i j h1 h2 h3
      obtain ⟨i', j', h4, h5⟩ := key _ (D x i j h1 h2 h3)
      rw [Prod.mk.injEq] at h4
      rwa [Fin.ext h4.1, Fin.ext h4.2]
    intro x i j h1 h2 h3
    rcases lt_or_gt_of_ne h3 with h4 | h4
    exacts [key' x i j h1 h2 h4, (key' x j i h2 h1 h4).symm]
  exact .inr (.inr (.inl (embed hG base inj (l := []) (by decide +kernel) (by simp) ![0, 1, 2, 3, 4, 5, 8, 6, 9, 7, 10, 13, 11, 14, 12] (by decide +kernel))))

/-- The edges of a Petersen graph made from two pentagons that share a vertex. -/
def pet : List (ℕ × ℕ) := [(0, 1), (1, 2), (0, 6), (0, 8), (2, 7), (2, 9), (5, 1), (3, 6), (5, 3), (3, 9), (7, 4), (4, 5), (8, 4), (6, 7), (9, 8)]

set_option maxHeartbeats 2000000 in
theorem listed_share {a b c d e p q r s t p' q' r' s' t' : V} (h : Pat G a b c d e p q r s t)
    (h' : Pat G a b e d c p' r' q' s' t') (n : p = p' ∨ s = s') : HasListed G := by
  have U : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have e1 : t = t' := n.elim
    (fun i => U h.n2.2.2.2.2.2.2.2.2.2 h.dt.symm h.tp h'.dt.symm (i ▸ h'.tp))
    (fun i => U h.n2.2.2.2.2.2.2.2.2.1 h.dt.symm h.st.symm h'.dt.symm (i ▸ h'.st.symm))
  subst e1
  obtain rfl : p = p' := U h.n2.2.1 h.ap.symm h.tp.symm h'.ap.symm h'.tp.symm
  obtain rfl : s = s' := U h.n2.2.2.2.2.2.2.2.1 h.bs.symm h.st h'.bs.symm h'.st
  obtain ⟨n1, n2, n3, n4, n5⟩ := hG.pat_ne h
  obtain ⟨m1, m2, m3, m4, m5⟩ := hG.pat_ne h'
  have nn1 := h.n1
  have nn2 := h.n2
  have mm1 := h'.n1
  have mm2 := h'.n2
  have x1 : q ≠ r' := by rintro rfl; exact h.n1.2.2.2.1 (U h.n1.1 h.cq.symm h'.cq.symm h.cd.symm h.de)
  have x2 : r ≠ q' := by rintro rfl; exact h.n1.2.2.2.2.1 (U h.n1.1 h'.er.symm h.er.symm h.cd.symm h.de)
  have x3 : q ≠ q' := by rintro rfl; exact hG.tri h.pq h'.qr.symm h'.pq.symm
  have x4 : r ≠ r' := by rintro rfl; exact hG.tri h.qr h'.pq.symm h.pq
  set f : Fin 10 → V := ![c, d, e, p, s, t, q, r, q', r'] with hf
  have base : ∀ i j, (mk 10 pet).Adj i j → G.Adj (f i) (f j) := by
    have key : ∀ e ∈ pet, ∃ i j : Fin 10, e = (i.1, j.1) ∧ G.Adj (f i) (f j) := by
      simp only [pet, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨0, 1, rfl, h.cd⟩,
        ⟨1, 2, rfl, h.de⟩,
        ⟨0, 6, rfl, h.cq⟩,
        ⟨0, 8, rfl, h'.er⟩,
        ⟨2, 7, rfl, h.er⟩,
        ⟨2, 9, rfl, h'.cq⟩,
        ⟨5, 1, rfl, h.dt.symm⟩,
        ⟨3, 6, rfl, h.pq⟩,
        ⟨5, 3, rfl, h.tp⟩,
        ⟨3, 9, rfl, h'.pq⟩,
        ⟨7, 4, rfl, h.rs⟩,
        ⟨4, 5, rfl, h.st⟩,
        ⟨8, 4, rfl, h'.rs⟩,
        ⟨6, 7, rfl, h.qr⟩,
        ⟨9, 8, rfl, h'.qr⟩⟩
    have key' : ∀ i j : Fin 10, (i.1, j.1) ∈ pet → G.Adj (f i) (f j) := by
      intro i j h1
      obtain ⟨i', j', h2, h3⟩ := key _ h1
      rw [Prod.mk.injEq] at h2
      rwa [Fin.ext h2.1, Fin.ext h2.2]
    rintro i j ⟨-, h1 | h1⟩
    exacts [key' i j h1, (key' j i h1).symm]
  have inj : Function.Injective f := by
    refine inj_of_near hG base ?_ (H := mk 10 pet) (by decide +kernel)
    have D : ∀ x i j : Fin 10, (mk 10 pet).Adj x i → (mk 10 pet).Adj x j → i < j → (i.1, j.1) ∈ ([(0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 9), (1, 3), (1, 4), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (2, 6), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (4, 9), (5, 6), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)] : List (ℕ × ℕ)) := by
      decide +kernel
    have key : ∀ e ∈ ([(0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 9), (1, 3), (1, 4), (1, 6), (1, 7), (1, 8), (1, 9), (2, 3), (2, 4), (2, 5), (2, 6), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (4, 9), (5, 6), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)] : List (ℕ × ℕ)), ∃ i j : Fin 10, e = (i.1, j.1) ∧ f i ≠ f j := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨0, 2, rfl, by change c ≠ e; grind⟩,
        ⟨0, 3, rfl, by change c ≠ p; grind⟩,
        ⟨0, 4, rfl, by change c ≠ s; grind⟩,
        ⟨0, 5, rfl, by change c ≠ t; grind⟩,
        ⟨0, 7, rfl, by change c ≠ r; grind⟩,
        ⟨0, 9, rfl, by change c ≠ r'; grind⟩,
        ⟨1, 3, rfl, by change d ≠ p; grind⟩,
        ⟨1, 4, rfl, by change d ≠ s; grind⟩,
        ⟨1, 6, rfl, by change d ≠ q; grind⟩,
        ⟨1, 7, rfl, by change d ≠ r; grind⟩,
        ⟨1, 8, rfl, by change d ≠ q'; grind⟩,
        ⟨1, 9, rfl, by change d ≠ r'; grind⟩,
        ⟨2, 3, rfl, by change e ≠ p; grind⟩,
        ⟨2, 4, rfl, by change e ≠ s; grind⟩,
        ⟨2, 5, rfl, by change e ≠ t; grind⟩,
        ⟨2, 6, rfl, by change e ≠ q; grind⟩,
        ⟨2, 8, rfl, by change e ≠ q'; grind⟩,
        ⟨3, 4, rfl, by change p ≠ s; grind⟩,
        ⟨3, 7, rfl, by change p ≠ r; grind⟩,
        ⟨3, 8, rfl, by change p ≠ q'; grind⟩,
        ⟨4, 6, rfl, by change s ≠ q; grind⟩,
        ⟨4, 9, rfl, by change s ≠ r'; grind⟩,
        ⟨5, 6, rfl, by change t ≠ q; grind⟩,
        ⟨5, 7, rfl, by change t ≠ r; grind⟩,
        ⟨5, 8, rfl, by change t ≠ q'; grind⟩,
        ⟨5, 9, rfl, by change t ≠ r'; grind⟩,
        ⟨6, 8, rfl, by change q ≠ q'; grind⟩,
        ⟨6, 9, rfl, by change q ≠ r'; grind⟩,
        ⟨7, 8, rfl, by change r ≠ q'; grind⟩,
        ⟨7, 9, rfl, by change r ≠ r'; grind⟩⟩
    have key' : ∀ x i j : Fin 10, (mk 10 pet).Adj x i → (mk 10 pet).Adj x j → i < j → f i ≠ f j := by
      intro x i j h1 h2 h3
      obtain ⟨i', j', h4, h5⟩ := key _ (D x i j h1 h2 h3)
      rw [Prod.mk.injEq] at h4
      rwa [Fin.ext h4.1, Fin.ext h4.2]
    intro x i j h1 h2 h3
    rcases lt_or_gt_of_ne h3 with h4 | h4
    exacts [key' x i j h1 h2 h4, (key' x j i h2 h1 h4).symm]
  exact .inl (embed hG base inj (l := []) (by decide +kernel) (by simp) ![0, 1, 2, 7, 6, 8, 5, 9, 4, 3] (by decide +kernel))

end
end FiveGraphs

open FiveGraphs in
/-- **The list of five graphs.** A Moore graph of degree `k ≥ 16` contains, as an induced subgraph, the Petersen
graph or one of the graphs `W₁, …, W₄` on 15 vertices. -/
theorem five_graphs {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : 16 ≤ k) (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 1) (hgirth : 5 ≤ G.egirth) :
    HasListed G := by
  by_contra hD
  have hG := Five.of_girth hreg hgirth
  have h := hG.crowding_gen True (fun h hz h' n => hD (listed_same hG h (hz trivial) h' n))
    (fun h h' n => hD (listed_opp hG h h' n)) (fun h h' n => hD (listed_share hG h h' n))
  have h0 := hG.card_lost
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e1 : 16 + m - 1 = 15 + m := by omega
  have e2 : 16 + m - 2 = 14 + m := by omega
  have hl : (Five.lost G).card = 0 := by
    have : 1 + (16 + m) + (16 + m) * (16 + m - 1) = Fintype.card V := by rw [hcard, e1]; ring
    rw [this] at h0; omega
  rw [hl, hcard] at h
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, ite_true] at h
  rw [e1, e2] at h
  have h' : ((16 + m) ^ 2 + 1) * (16 + m) * (2 * ((15 + m) * (15 + m) * (14 + m) * (14 + m))) ≤
      ((16 + m) ^ 2 + 1) * (16 + m) * (((16 + m) ^ 2 + 1) * (16 + m) * (16 + m) +
        2 * ((16 + m) * (16 + m) * (16 + m)) + 4 * ((15 + m) * (15 + m) * (14 + m))) := by
    linarith
  have h'' := Nat.le_of_mul_le_mul_left h' (by positivity)
  ring_nf at h''
  nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)]

theorem five_graphs_57 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth) :
    FiveGraphs.HasListed G := five_graphs G (by norm_num) hreg hcard hgirth
end DensePieces
