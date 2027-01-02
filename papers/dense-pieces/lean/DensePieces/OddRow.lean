import DensePieces.FiveGraphs
/-! # No Petersen graph forces one graph on 15 vertices

Fix an edge `x₀ x₁` of a Moore graph of degree `k`. For a path `x₀ x₁ x₂ x₃ x₄` with `x₀`, `x₄` not adjacent, count the
pentagons that complete it to a Petersen graph minus the edge `x₀ x₄`. If `x₀ x₁` is in no Petersen graph, these numbers
add up to `k - 2` over the `k - 2` choices of `x₄`. If they were all one, the `k - 2` choices of `x₃` for given
`x₀, x₁, x₄` would fall into pairs, so `k` would be even. So for odd `k` some path has two pentagons, and together they
form the graph `U`. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace DensePieces
namespace OddRow
open FiveGraphs

/-- The path `0 1 2 3 4` with two pentagons `5 7 9 6 8` and `10 12 14 11 13`, where `i` is joined to `i + 5` and `i + 10`. -/
def edges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (0, 10), (1, 11), (2, 12), (3, 13), (4, 14), (5, 7), (7, 9), (9, 6), (6, 8), (8, 5), (10, 12), (12, 14), (14, 11), (11, 13), (13, 10)]
/-- 15 vertices, 24 edges. -/
def U : SimpleGraph (Fin 15) := mk 15 edges
/-- `U` with one more edge. -/
def U₁ : SimpleGraph (Fin 15) := mk 15 (edges ++ [(9, 10)])
/-- `U` with two more edges. -/
def U₂ : SimpleGraph (Fin 15) := mk 15 (edges ++ [(5, 14), (9, 10)])
instance : DecidableRel U.Adj := inferInstanceAs (DecidableRel (mk _ _).Adj)
instance : DecidableRel U₁.Adj := inferInstanceAs (DecidableRel (mk _ _).Adj)
instance : DecidableRel U₂.Adj := inferInstanceAs (DecidableRel (mk _ _).Adj)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

section
variable (hG : Five G k)
include hG

/-- `embed`, keeping the values. -/
theorem embed_at {m n : ℕ} {H : SimpleGraph (Fin n)} {W : SimpleGraph (Fin m)} {f : Fin n → V}
    (hf : ∀ i j, H.Adj i j → G.Adj (f i) (f j)) (hi : Function.Injective f) {l : List (ℕ × ℕ)} (hc : Close H l)
    (hl : ∀ i j : Fin n, (i.1, j.1) ∈ l → ¬ G.Adj (f i) (f j)) (g : Fin m → Fin n)
    (hg : ∀ i j, (g i = g j → i = j) ∧ (H.Adj (g i) (g j) ↔ W.Adj i j)) : ∃ e : W ↪g G, ∀ i, e i = f (g i) :=
  ⟨⟨⟨fun i => f (g i), fun i j h => (hg i j).1 (hi h)⟩, fun {i j} =>
    (not_adj_of_close hG hf hi hc hl _ _).trans (hg i j).2⟩, fun _ => rfl⟩

/-- Two disjoint pentagons on one path form `U`, `U₁` or `U₂`, as an induced subgraph. -/
theorem listed {a b c d e p q r s t p' q' r' s' t' : V} (h : Pat G a b c d e p q r s t) (hb : G.Adj b c)
    (hac : a ≠ c) (hbd : b ≠ d) (hz : ¬ G.Adj a e) (h' : Pat G a b c d e p' q' r' s' t')
    (n : p ≠ p' ∧ q ≠ q' ∧ r ≠ r' ∧ s ≠ s' ∧ t ≠ t') :
    (∃ f : U ↪g G, f 0 = a ∧ f 1 = b) ∨ (∃ f : U₁ ↪g G, f 0 = a ∧ f 1 = b) ∨ (∃ f : U₂ ↪g G, f 0 = a ∧ f 1 = b) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := hG.pat_ne h
  obtain ⟨m1, m2, m3, m4, m5⟩ := hG.pat_ne h'
  obtain ⟨N1, N2, N3, N4, N5⟩ := n
  have nn1 := h.n1
  have nn2 := h.n2
  have mm1 := h'.n1
  have mm2 := h'.n2
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have b1 : b ≠ q := by rintro rfl; exact T h.ab h.pq.symm h.ap.symm
  have b2 : b ≠ q' := by rintro rfl; exact T h.ab h'.pq.symm h'.ap.symm
  have b3 : c ≠ s := by rintro rfl; exact T h.cd h.dt h.st.symm
  have b4 : c ≠ s' := by rintro rfl; exact T h.cd h'.dt h'.st.symm
  set f : Fin 15 → V := ![a, b, c, d, e, p, s, q, t, r, p', s', q', t', r'] with hf
  have base : ∀ i j, (mk 15 edges).Adj i j → G.Adj (f i) (f j) := by
    have key : ∀ e ∈ edges, ∃ i j : Fin 15, e = (i.1, j.1) ∧ G.Adj (f i) (f j) := by
      simp only [edges, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨0, 1, rfl, h.ab⟩, ⟨1, 2, rfl, hb⟩, ⟨2, 3, rfl, h.cd⟩, ⟨3, 4, rfl, h.de⟩, ⟨0, 5, rfl, h.ap⟩, ⟨1, 6, rfl, h.bs⟩, ⟨2, 7, rfl, h.cq⟩, ⟨3, 8, rfl, h.dt⟩, ⟨4, 9, rfl, h.er⟩, ⟨0, 10, rfl, h'.ap⟩, ⟨1, 11, rfl, h'.bs⟩, ⟨2, 12, rfl, h'.cq⟩, ⟨3, 13, rfl, h'.dt⟩, ⟨4, 14, rfl, h'.er⟩, ⟨5, 7, rfl, h.pq⟩, ⟨7, 9, rfl, h.qr⟩, ⟨9, 6, rfl, h.rs⟩, ⟨6, 8, rfl, h.st⟩, ⟨8, 5, rfl, h.tp⟩, ⟨10, 12, rfl, h'.pq⟩, ⟨12, 14, rfl, h'.qr⟩, ⟨14, 11, rfl, h'.rs⟩, ⟨11, 13, rfl, h'.st⟩, ⟨13, 10, rfl, h'.tp⟩⟩
    have key' : ∀ i j : Fin 15, (i.1, j.1) ∈ edges → G.Adj (f i) (f j) := by
      intro i j h1
      obtain ⟨i', j', h2, h3⟩ := key _ h1
      rw [Prod.mk.injEq] at h2
      rwa [Fin.ext h2.1, Fin.ext h2.2]
    rintro i j ⟨-, h1 | h1⟩
    exacts [key' i j h1, (key' j i h1).symm]
  have inj : Function.Injective f := by
    refine inj_of_near hG base ?_ (H := mk 15 edges) (by decide +kernel)
    have D : ∀ x i j : Fin 15, (mk 15 edges).Adj x i → (mk 15 edges).Adj x j → i < j → (i.1, j.1) ∈ ([(0, 2), (0, 6), (0, 7), (0, 8), (0, 11), (0, 12), (0, 13), (1, 3), (1, 5), (1, 7), (1, 8), (1, 9), (1, 10), (1, 12), (1, 13), (1, 14), (2, 4), (2, 5), (2, 6), (2, 8), (2, 9), (2, 10), (2, 11), (2, 13), (2, 14), (3, 5), (3, 6), (3, 7), (3, 9), (3, 10), (3, 11), (3, 12), (3, 14), (4, 6), (4, 7), (4, 8), (4, 11), (4, 12), (4, 13), (5, 6), (5, 9), (5, 10), (6, 7), (6, 11), (7, 8), (7, 12), (8, 9), (8, 13), (9, 14), (10, 11), (10, 14), (11, 12), (12, 13), (13, 14)] : List (ℕ × ℕ)) := by
      decide +kernel
    have key : ∀ e ∈ ([(0, 2), (0, 6), (0, 7), (0, 8), (0, 11), (0, 12), (0, 13), (1, 3), (1, 5), (1, 7), (1, 8), (1, 9), (1, 10), (1, 12), (1, 13), (1, 14), (2, 4), (2, 5), (2, 6), (2, 8), (2, 9), (2, 10), (2, 11), (2, 13), (2, 14), (3, 5), (3, 6), (3, 7), (3, 9), (3, 10), (3, 11), (3, 12), (3, 14), (4, 6), (4, 7), (4, 8), (4, 11), (4, 12), (4, 13), (5, 6), (5, 9), (5, 10), (6, 7), (6, 11), (7, 8), (7, 12), (8, 9), (8, 13), (9, 14), (10, 11), (10, 14), (11, 12), (12, 13), (13, 14)] : List (ℕ × ℕ)), ∃ i j : Fin 15, e = (i.1, j.1) ∧ f i ≠ f j := by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨0, 2, rfl, by change a ≠ c; grind⟩,
        ⟨0, 6, rfl, by change a ≠ s; grind⟩,
        ⟨0, 7, rfl, by change a ≠ q; grind⟩,
        ⟨0, 8, rfl, by change a ≠ t; grind⟩,
        ⟨0, 11, rfl, by change a ≠ s'; grind⟩,
        ⟨0, 12, rfl, by change a ≠ q'; grind⟩,
        ⟨0, 13, rfl, by change a ≠ t'; grind⟩,
        ⟨1, 3, rfl, by change b ≠ d; grind⟩,
        ⟨1, 5, rfl, by change b ≠ p; grind⟩,
        ⟨1, 7, rfl, by change b ≠ q; grind⟩,
        ⟨1, 8, rfl, by change b ≠ t; grind⟩,
        ⟨1, 9, rfl, by change b ≠ r; grind⟩,
        ⟨1, 10, rfl, by change b ≠ p'; grind⟩,
        ⟨1, 12, rfl, by change b ≠ q'; grind⟩,
        ⟨1, 13, rfl, by change b ≠ t'; grind⟩,
        ⟨1, 14, rfl, by change b ≠ r'; grind⟩,
        ⟨2, 4, rfl, by change c ≠ e; grind⟩,
        ⟨2, 5, rfl, by change c ≠ p; grind⟩,
        ⟨2, 6, rfl, by change c ≠ s; grind⟩,
        ⟨2, 8, rfl, by change c ≠ t; grind⟩,
        ⟨2, 9, rfl, by change c ≠ r; grind⟩,
        ⟨2, 10, rfl, by change c ≠ p'; grind⟩,
        ⟨2, 11, rfl, by change c ≠ s'; grind⟩,
        ⟨2, 13, rfl, by change c ≠ t'; grind⟩,
        ⟨2, 14, rfl, by change c ≠ r'; grind⟩,
        ⟨3, 5, rfl, by change d ≠ p; grind⟩,
        ⟨3, 6, rfl, by change d ≠ s; grind⟩,
        ⟨3, 7, rfl, by change d ≠ q; grind⟩,
        ⟨3, 9, rfl, by change d ≠ r; grind⟩,
        ⟨3, 10, rfl, by change d ≠ p'; grind⟩,
        ⟨3, 11, rfl, by change d ≠ s'; grind⟩,
        ⟨3, 12, rfl, by change d ≠ q'; grind⟩,
        ⟨3, 14, rfl, by change d ≠ r'; grind⟩,
        ⟨4, 6, rfl, by change e ≠ s; grind⟩,
        ⟨4, 7, rfl, by change e ≠ q; grind⟩,
        ⟨4, 8, rfl, by change e ≠ t; grind⟩,
        ⟨4, 11, rfl, by change e ≠ s'; grind⟩,
        ⟨4, 12, rfl, by change e ≠ q'; grind⟩,
        ⟨4, 13, rfl, by change e ≠ t'; grind⟩,
        ⟨5, 6, rfl, by change p ≠ s; grind⟩,
        ⟨5, 9, rfl, by change p ≠ r; grind⟩,
        ⟨5, 10, rfl, by change p ≠ p'; grind⟩,
        ⟨6, 7, rfl, by change s ≠ q; grind⟩,
        ⟨6, 11, rfl, by change s ≠ s'; grind⟩,
        ⟨7, 8, rfl, by change q ≠ t; grind⟩,
        ⟨7, 12, rfl, by change q ≠ q'; grind⟩,
        ⟨8, 9, rfl, by change t ≠ r; grind⟩,
        ⟨8, 13, rfl, by change t ≠ t'; grind⟩,
        ⟨9, 14, rfl, by change r ≠ r'; grind⟩,
        ⟨10, 11, rfl, by change p' ≠ s'; grind⟩,
        ⟨10, 14, rfl, by change p' ≠ r'; grind⟩,
        ⟨11, 12, rfl, by change s' ≠ q'; grind⟩,
        ⟨12, 13, rfl, by change q' ≠ t'; grind⟩,
        ⟨13, 14, rfl, by change t' ≠ r'; grind⟩⟩
    have key' : ∀ x i j : Fin 15, (mk 15 edges).Adj x i → (mk 15 edges).Adj x j → i < j → f i ≠ f j := by
      intro x i j h1 h2 h3
      obtain ⟨i', j', h4, h5⟩ := key _ (D x i j h1 h2 h3)
      rw [Prod.mk.injEq] at h4
      rwa [Fin.ext h4.1, Fin.ext h4.2]
    intro x i j h1 h2 h3
    rcases lt_or_gt_of_ne h3 with h4 | h4
    exacts [key' x i j h1 h2 h4, (key' x j i h2 h1 h4).symm]
  have add : ∀ l : List (ℕ × ℕ), (∀ i j : Fin 15, (i.1, j.1) ∈ l → G.Adj (f i) (f j)) →
      ∀ i j, (mk 15 (edges ++ l)).Adj i j → G.Adj (f i) (f j) := by
    rintro l hl i j ⟨hij, h1 | h1⟩ <;> rcases List.mem_append.1 h1 with h1 | h1
    · exact base i j ⟨hij, .inl h1⟩
    · exact hl i j h1
    · exact base i j ⟨hij, .inr h1⟩
    · exact (hl j i h1).symm
  have via : ∀ {W : SimpleGraph (Fin 15)} {g : Fin 15 → Fin 15}, (∃ e : W ↪g G, ∀ i, e i = f (g i)) → g 0 = 0 → g 1 = 1 →
      ∃ e : W ↪g G, e 0 = a ∧ e 1 = b := by
    rintro W g ⟨e, he⟩ h0 h1
    exact ⟨e, by rw [he, h0]; rfl, by rw [he, h1]; rfl⟩
  have z : ¬ G.Adj (f 0) (f 4) := hz
  have pick : ∀ (P : V → V → Prop) (i j u v : Fin 15), (i.1, j.1) = (u.1, v.1) → P (f u) (f v) → P (f i) (f j) := by
    intro P i j u v h1 h2
    rw [Prod.mk.injEq] at h1
    rwa [Fin.ext h1.1, Fin.ext h1.2]
  by_cases c0 : G.Adj (f 5) (f 14) <;> by_cases c1 : G.Adj (f 9) (f 10)
  · refine .inr (.inr (via (embed_at hG (H := mk 15 (edges ++ [(5, 14), (9, 10)])) (add _ ?_) inj (l := [(0, 4)]) (by decide +kernel) ?_ id (by decide +kernel)) rfl rfl))
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h1 | h1
      exacts [pick _ i j 5 14 h1 c0, pick _ i j 9 10 h1 c1]
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      exact pick (fun x y => ¬ G.Adj x y) i j 0 4 h1 z
  · refine .inr (.inl (via (embed_at hG (H := mk 15 (edges ++ [(5, 14)])) (add _ ?_) inj (l := [(0, 4), (9, 10)]) (by decide +kernel) ?_ ![0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 5, 6, 7, 8, 9] (by decide +kernel)) rfl rfl))
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      exact pick _ i j 5 14 h1 c0
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h1 | h1
      exacts [pick (fun x y => ¬ G.Adj x y) i j 0 4 h1 z, pick (fun x y => ¬ G.Adj x y) i j 9 10 h1 c1]
  · refine .inr (.inl (via (embed_at hG (H := mk 15 (edges ++ [(9, 10)])) (add _ ?_) inj (l := [(0, 4), (5, 14)]) (by decide +kernel) ?_ id (by decide +kernel)) rfl rfl))
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      exact pick _ i j 9 10 h1 c1
    · intro i j h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with h1 | h1
      exacts [pick (fun x y => ¬ G.Adj x y) i j 0 4 h1 z, pick (fun x y => ¬ G.Adj x y) i j 5 14 h1 c0]
  · refine .inl (via (embed_at hG (H := mk 15 edges) base inj (l := [(0, 4), (5, 14), (9, 10)]) (by decide +kernel) ?_ id (by decide +kernel)) rfl rfl)
    intro i j h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h1 | h1 | h1
    exacts [pick (fun x y => ¬ G.Adj x y) i j 0 4 h1 z, pick (fun x y => ¬ G.Adj x y) i j 5 14 h1 c0,
      pick (fun x y => ¬ G.Adj x y) i j 9 10 h1 c1]

/-- If the ends of the path are adjacent, the path and the pentagon form a Petersen graph. -/
theorem pet_at {a b c d e p q r s t : V} (h : Pat G a b c d e p q r s t) (hb : G.Adj b c)
    (hac : a ≠ c) (hbd : b ≠ d) (hz : G.Adj a e) :
    ∃ f : FiveGraphs.petersen ↪g G, ∀ i, f i = (![a, b, c, d, e, p, s, q, t, r] : Fin 10 → V) i := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := hG.pat_ne h
  have nn1 := h.n1
  have nn2 := h.n2
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have ad : a ≠ d := by rintro rfl; exact T h.ab hb h.cd
  have be : b ≠ e := by rintro rfl; exact T hb h.cd h.de
  have b5 : e ≠ p := by rintro rfl; exact T h.de h.tp.symm h.dt.symm
  have b6 : a ≠ r := by rintro rfl; exact T h.ap h.pq h.qr
  have b1 : b ≠ q := by rintro rfl; exact T h.ab h.pq.symm h.ap.symm
  have b3 : c ≠ s := by rintro rfl; exact T h.cd h.dt h.st.symm
  have hH : ∀ i j, FiveGraphs.petersen.Adj i j → G.Adj ((![a, b, c, d, e, p, s, q, t, r] : Fin 10 → V) i) ((![a, b, c, d, e, p, s, q, t, r] : Fin 10 → V) j) := by
    have hba := h.ab.symm; have hcb := hb.symm; have hdc := h.cd.symm; have hed := h.de.symm; have hea := hz.symm
    have i1 := h.ap.symm; have i2 := h.bs.symm; have i3 := h.cq.symm; have i4 := h.dt.symm; have i5 := h.er.symm
    have i6 := h.pq.symm; have i7 := h.qr.symm; have i8 := h.rs.symm; have i9 := h.st.symm; have i0 := h.tp.symm
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, -, -⟩ := h
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | (exact absurd hij (by decide)) | assumption
  have hi : Function.Injective (![a, b, c, d, e, p, s, q, t, r] : Fin 10 → V) := by
    refine inj_of_near hG hH ?_ (H := FiveGraphs.petersen) (by decide +kernel)
    intro x i j h1 h2 h3
    have h4 : ¬ FiveGraphs.petersen.Adj i j ∧ i ≠ j := ⟨fun h4 => by revert x i j; decide, h3⟩
    clear h1 h2 h3 x
    fin_cases i <;> fin_cases j <;> first | (exact absurd h4 (by decide)) | (simp; grind)
  exact embed_at hG (H := FiveGraphs.petersen) (W := FiveGraphs.petersen) hH hi (l := []) (by decide +kernel) (by simp) id (by decide +kernel)

theorem pet_of_pat {a b c d e p q r s t : V} (h : Pat G a b c d e p q r s t) (hb : G.Adj b c)
    (hac : a ≠ c) (hbd : b ≠ d) (hz : G.Adj a e) :
    ∃ f : FiveGraphs.petersen ↪g G, f 0 = a ∧ f 1 = b :=
  (pet_at hG h hb hac hbd hz).imp fun _ hf => ⟨hf 0, hf 1⟩
end


section
variable (hG : Five G k) (hex : ∀ p q, p ≠ q → ¬ G.Adj p q → ∃ w, G.Adj w p ∧ G.Adj w q)
include hG

theorem far {a b c d : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : a ≠ c) (h5 : b ≠ d) :
    a ≠ d ∧ ¬ G.Adj a d := by
  constructor
  · rintro rfl; exact hG.tri h1 h2 h3
  · intro h; exact h5 (hG.uniq h4 h1.symm h2 h.symm h3.symm)

theorem card_two_out {v x y : V} (hx : G.Adj v x) (hy : G.Adj v y) (hxy : x ≠ y) :
    (((G.neighborFinset v).erase x).erase y).card = k - 2 := by
  have h := hG.regular v
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  rw [Finset.card_erase_of_mem (by simp [hy, hxy.symm]), Finset.card_erase_of_mem (by simp [hx]), h]; omega

include hex

/-- The pentagon built from `y₂ y₄ y₁ x₁` and `x₃`. -/
theorem built {y2 y4 y1 x1 x2 x3 x0 x4 y3 y0 : V} (h1 : G.Adj y2 y4) (h2 : G.Adj y4 y1) (h3 : G.Adj y1 x1)
    (h4 : y2 ≠ y1) (h5 : y4 ≠ x1) (w1 : G.Adj x2 y2) (w2 : G.Adj x2 x1) (h6 : G.Adj x2 x3) (h7 : x3 ≠ y2) (h8 : x3 ≠ x1)
    (u1 : G.Adj y3 x3) (u2 : G.Adj y3 y1) (v1 : G.Adj y0 y2) (v2 : G.Adj y0 y3) (s1 : G.Adj x0 x1) (s2 : G.Adj x0 y0)
    (t1 : G.Adj x4 x3) (t2 : G.Adj x4 y4) :
    Pat G x0 x1 x2 x3 x4 y0 y2 y4 y1 y3 ∧ x0 ≠ x2 ∧ x1 ≠ x3 := by
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have W : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have S : ∀ {a b}, G.Adj a b → G.Adj b a := fun h => h.symm
  have e1 : x2 ≠ y4 := by rintro rfl; exact T h2 h3 (S w2)
  have e2 : x2 ≠ y1 := by rintro rfl; exact T h1 h2 w1
  have e3 : x1 ≠ y2 := by rintro rfl; exact T h1 h2 h3
  have e4 : y1 ≠ x3 := by rintro rfl; exact T h3 (S w2) h6
  have e5 : y4 ≠ x3 := by rintro rfl; exact T h1 (S h6) w1
  have e6 : y3 ≠ x2 := by rintro rfl; exact T h3 (S w2) u2
  have e7 : y3 ≠ x1 := by rintro rfl; exact h8 (by exact (T (S w2) h6 (S u1)).elim)
  have e8 : y3 ≠ y2 := by rintro rfl; exact T h1 h2 (S u2)
  have e9 : y3 ≠ y4 := by rintro rfl; exact h7 (W e1 (S h6) u1.symm (S w1) h1)
  have d1 : y0 ≠ x2 := by rintro rfl; exact T h6 (S u1) (S v2)
  have d2 : y0 ≠ x3 := by rintro rfl; exact T h6 v1 (S w1)
  have d3 : y0 ≠ x1 := by rintro rfl; exact T w2 v1 (S w1)
  have d4 : y0 ≠ y1 := by rintro rfl; exact T h1 h2 v1
  have d5 : y0 ≠ y4 := by rintro rfl; exact T h2 (S u2) (S v2)
  have f1 : x0 ≠ x2 := by rintro rfl; exact T s2 v1 (S w1)
  have f2 : x0 ≠ y1 := by rintro rfl; exact T s2 v2 u2
  have f3 : x0 ≠ y2 := by rintro rfl; exact T s1 (S w2) w1
  have f4 : x0 ≠ y3 := by rintro rfl; exact T s1 (S h3) (S u2)
  have g1 : x4 ≠ x2 := by rintro rfl; exact T h1 (S t2) w1
  have g2 : x4 ≠ y3 := by rintro rfl; exact T h2 (S u2) t2
  have g3 : x4 ≠ y2 := by rintro rfl; exact T t1 (S h6) w1
  have g4 : x4 ≠ y1 := by rintro rfl; exact T t1 (S u1) u2
  exact ⟨⟨s1, h6, S t1, v1, h1, h2, S u2, S v2, s2, w1, t2, S h3, S u1,
    ⟨g1.symm, d3, f2.symm, h7.symm, e5, e6, g2.symm⟩,
    f3, f4, d1.symm, e1, g3, g4, h5.symm, e7.symm, e4.symm, d2.symm⟩, f1, h8.symm⟩

/-- Given `a b c d`, each neighbour `y ≠ b, d` of `c` belongs to one pentagon. So if no path starting with `a b` has
two pentagons, and no such pentagon closes to a Petersen graph, then every path starting with `a b` has one. -/
theorem every {a b : V} (hP : ∀ {c d e p q r s t : V}, Pat G a b c d e p q r s t → G.Adj b c → a ≠ c → b ≠ d → ¬ G.Adj a e)
    (hU : ∀ {c d e p q r s t p' q' r' s' t' : V}, Pat G a b c d e p q r s t → G.Adj b c → a ≠ c → b ≠ d →
      Pat G a b c d e p' q' r' s' t' → p = p' ∧ q = q' ∧ r = r' ∧ s = s' ∧ t = t')
    {c d e : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d e) (n1 : a ≠ c) (n2 : b ≠ d)
    (n3 : c ≠ e) (n4 : ¬ G.Adj a e) : ∃ p q r s t, Pat G a b c d e p q r s t := by
  classical
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  obtain ⟨g1, g2⟩ := far hG h1 h2 h3 n1 n2
  obtain ⟨w1, w2⟩ := com_spec (hex a d g1 g2)
  set A := ((G.neighborFinset c).erase b).erase d with hA
  set B := ((G.neighborFinset d).erase c).erase (com G a d) with hB
  have cw : c ≠ com G a d := by intro h; rw [← h] at w1; exact T h1 h2 w1
  have cAB : A.card = B.card := by rw [card_two_out hG h2.symm h3 n2, card_two_out hG h3.symm w2.symm cw]
  have key : ∀ y ∈ A, ∃ x p r s t, Pat G a b c d x p y r s t := by
    intro y hy
    simp only [hA, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨k1, k2, k3⟩ := hy
    obtain ⟨a1, a2⟩ := far hG h1 h2 k3 n1 k2.symm
    obtain ⟨v0, v1⟩ := com_spec (hex a y a1 a2)
    set p := com G a y
    have pc : p ≠ c := by rintro h; rw [h] at v0; exact T h1 h2 v0
    have pb : p ≠ b := by rintro h; rw [h] at v1; exact T v1 k3.symm h2.symm
    obtain ⟨a3, a4⟩ := far hG v1 k3.symm h3 pc k1
    obtain ⟨v2, u1⟩ := com_spec (hex p d a3 a4)
    set t := com G p d
    have ta : t ≠ a := by rintro h; rw [h] at u1; exact g2 u1
    have ty : t ≠ y := by rintro h; rw [h] at u1; exact T u1 h3.symm k3
    obtain ⟨a5, a6⟩ := far hG v2 v0 h1 ta pb
    obtain ⟨u2, s3⟩ := com_spec (hex t b a5 a6)
    set s := com G t b
    have sp : s ≠ p := by rintro h; rw [h] at s3; exact T h1 s3.symm v0
    obtain ⟨a7, a8⟩ := far hG u2 v2 v1 sp ty
    obtain ⟨r1, r2⟩ := com_spec (hex s y a7 a8)
    set r := com G s y
    have rc : r ≠ c := by rintro h; rw [h] at r1; exact T h2 r1 s3
    have rb : r ≠ b := by rintro h; rw [h] at r2; exact T r2 k3.symm h2.symm
    obtain ⟨a9, a0⟩ := far hG r2 k3.symm h3 rc k1
    obtain ⟨t1, t2⟩ := com_spec (hex r d a9 a0)
    exact ⟨_, p, r, s, t, (built hG hex r2.symm r1 s3 a7.symm rb k3 h2.symm h3 k1.symm n2.symm u1 u2.symm v1 v2.symm h1 v0.symm t2 t1).1⟩
  choose! F P R S Q hF using key
  have maps : Set.MapsTo F A B := by
    intro y hy
    have h := hF y hy
    simp only [hB, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    refine ⟨⟨h.de, h.n1.1.symm⟩, fun h9 => ?_⟩
    rw [← h9] at w1
    exact hP h h2 n1 n2 w1.symm
  have inj : Set.InjOn F A := by
    intro y hy y' hy' i
    have h := hF y hy
    have h' := hF y' hy'
    rw [← i] at h'
    exact (hU h h2 n1 n2 h').2.1
  have mem : e ∈ (B : Set V) := by
    simp only [hB, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    refine ⟨⟨h4, n3.symm⟩, ?_⟩
    rintro rfl
    exact n4 w1.symm
  obtain ⟨y, hy, i⟩ := Finset.surjOn_of_injOn_of_card_le F maps inj cAB.ge mem
  have h := hF y hy
  rw [i] at h
  exact ⟨_, _, _, _, _, h⟩

/-- **If the edge `ab` is in no Petersen graph, some path starting with it has two pentagons**, when the degree is odd. -/
theorem two_pentagons (hk : Odd k) (hk3 : 3 ≤ k) {a b : V} (ab : G.Adj a b)
    (hP : ∀ {c d e p q r s t : V}, Pat G a b c d e p q r s t → G.Adj b c → a ≠ c → b ≠ d → ¬ G.Adj a e) :
    ∃ c d e p q r s t p' q' r' s' t' : V, Pat G a b c d e p q r s t ∧ G.Adj b c ∧ a ≠ c ∧ b ≠ d ∧
      Pat G a b c d e p' q' r' s' t' ∧ ¬ (p = p' ∧ q = q' ∧ r = r' ∧ s = s' ∧ t = t') := by
  classical
  by_contra hcon
  have hU : ∀ {c d e p q r s t p' q' r' s' t' : V}, Pat G a b c d e p q r s t → G.Adj b c → a ≠ c → b ≠ d →
      Pat G a b c d e p' q' r' s' t' → p = p' ∧ q = q' ∧ r = r' ∧ s = s' ∧ t = t' := by
    intro c d e p q r s t p' q' r' s' t' h1 h2 h3 h4 h5
    by_contra h6
    exact hcon ⟨c, d, e, p, q, r, s, t, p', q', r', s', t', h1, h2, h3, h4, h5, h6⟩
  have T : ∀ {x y z}, G.Adj x y → G.Adj y z → G.Adj z x → False := hG.tri
  have W : ∀ {p q w w'}, p ≠ q → G.Adj w p → G.Adj w q → G.Adj w' p → G.Adj w' q → w = w' := hG.uniq
  have nb : ∀ v (s : Finset V), s.card < k → ∃ x, G.Adj v x ∧ x ∉ s := by
    intro v s hs
    have h := hG.regular v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
    obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card (h ▸ hs : s.card < (G.neighborFinset v).card)
    exact ⟨x, by simpa using hx, hx'⟩
  -- a vertex `e` at distance two from both ends of the edge `a b`
  obtain ⟨c, bc, hc⟩ := nb b {a} (by simp; omega)
  obtain ⟨d, cd, hd⟩ := nb c {b} (by simp; omega)
  have ac : a ≠ c := by rintro rfl; simp at hc
  have bd : b ≠ d := by rintro rfl; simp at hd
  obtain ⟨ad, nad⟩ := far hG ab bc cd ac bd
  obtain ⟨e, de, he⟩ := nb d {c, com G a d} ((Finset.card_le_two).trans_lt (by omega))
  have ce : c ≠ e := by rintro rfl; simp at he
  obtain ⟨be, nbe⟩ := far hG bc cd de bd ce
  have nae : ¬ G.Adj a e := by
    intro h
    obtain ⟨g1, g2⟩ := com_spec (hex a d ad nad)
    exact he (by simp [W ad h.symm de.symm g1 g2])
  have ae : a ≠ e := by rintro rfl; exact nbe ab.symm
  clear hc hd he ad nad ac bd bc cd de ce c d
  obtain ⟨w1, w2⟩ := com_spec (hex a e ae nae)
  obtain ⟨m1, m2⟩ := com_spec (hex b e be nbe)
  set w := com G a e
  set m := com G b e
  have wm : w ≠ m := by intro h; rw [h] at w1; exact T ab m1.symm w1
  set R := ((G.neighborFinset e).erase w).erase m with hR
  have cR : R.card = k - 2 := card_two_out hG w2.symm m2.symm wm
  have facts : ∀ x ∈ R, G.Adj e x ∧ ∃ c, G.Adj b c ∧ G.Adj c x ∧ a ≠ c ∧ b ≠ x ∧ c ≠ e := by
    intro x hx
    simp only [hR, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
    obtain ⟨x1, x2, x3⟩ := hx
    have bx : b ≠ x := by rintro rfl; exact nbe x3.symm
    have nbx : ¬ G.Adj b x := fun h => x1 (W be h.symm x3.symm m1 m2)
    obtain ⟨c1, c2⟩ := com_spec (hex b x bx nbx)
    refine ⟨x3, _, c1.symm, c2, ?_, bx, ?_⟩
    · intro h; rw [← h] at c2; exact x2 (W ae c2.symm x3.symm w1 w2)
    · intro h; rw [h] at c1; exact nbe c1.symm
  have pent : ∀ x ∈ R, ∃ y, ∃ c p q s t, Pat G a b c x e p q y s t ∧ G.Adj b c ∧ a ≠ c ∧ b ≠ x := by
    intro x hx
    obtain ⟨x3, c, f1, f2, f3, f4, f5⟩ := facts x hx
    obtain ⟨p, q, r, s, t, h⟩ := every hG hex hP hU ab f1 f2 x3.symm f3 f4 f5 nae
    exact ⟨r, c, p, q, s, t, h, f1, f3, f4⟩
  choose! σ hσ using pent
  have inR : ∀ x ∈ R, σ x ∈ R := by
    intro x hx
    obtain ⟨c, p, q, s, t, h, f1, f3, f4⟩ := hσ x hx
    simp only [hR, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
    refine ⟨?_, ?_, h.er⟩
    · intro i; rw [← i] at m1; exact T m1 h.bs h.rs.symm
    · intro i; rw [← i] at w1
      exact (hG.pat_ne h).1 (W h.n2.1 h.ap.symm h.pq w1 h.qr.symm)
  have back : ∀ x ∈ R, σ (σ x) = x := by
    intro x hx
    obtain ⟨c, p, q, s, t, h, f1, f3, f4⟩ := hσ x hx
    obtain ⟨c', p', q', s', t', h', f1', f3', f4'⟩ := hσ _ (inR x hx)
    obtain ⟨n1, n2, n3, n4, n5⟩ := hG.pat_ne h
    obtain ⟨ce, pb, sa, qd, rd, tc, te⟩ := h.n1
    obtain ⟨aq, at', cp, cr, eq, es, br, bt, ds, dp⟩ := h.n2
    have bq : b ≠ q := by rintro rfl; exact T h.ab h.pq.symm h.ap.symm
    have i1 : c' = s := W f4' f1'.symm h'.cd h.bs.symm h.rs.symm
    subst i1
    have h2 : Pat G a b c' (σ x) e p t x c q :=
      ⟨ab, h.rs.symm, h.er.symm, h.tp.symm, h.dt.symm, h.cd.symm, h.cq, h.pq.symm, h.ap, h.st, h.de.symm, f1, h.qr.symm,
        ⟨es.symm, pb, f3.symm, n3.symm, rd.symm, n2, eq.symm⟩,
        ⟨at', aq, n4, ds.symm, te.symm, ce.symm, f4, bq, cr.symm, n1.symm⟩⟩
    exact (hU h' f1' f3' f4' h2).2.2.1
  have ne : ∀ x ∈ R, σ x ≠ x := by
    intro x hx
    obtain ⟨c, p, q, s, t, h, -⟩ := hσ x hx
    exact h.n1.2.2.2.2.1
  have h2 : ∑ _x ∈ R, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun x _ => σ x) (fun _ _ => by decide) (fun x hx _ => ne x hx) (fun x hx => inR x hx)
      (fun x hx => back x hx)
  rw [Finset.sum_const, cR, nsmul_one, ZMod.natCast_eq_zero_iff] at h2
  obtain ⟨j, rfl⟩ := hk
  omega
end
end OddRow

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
/-- In a Moore graph any two distinct vertices that are not adjacent have a common neighbour. -/
theorem Five.exists_common (hG : Five G k) (hk : 1 ≤ k) (hn : Fintype.card V = k ^ 2 + 1) (p q : V) (h1 : p ≠ q)
    (h2 : ¬ G.Adj p q) : ∃ w, G.Adj w p ∧ G.Adj w q := by
  by_contra h3
  have h0 := hG.card_lost
  have hl : 0 < (Five.lost G).card :=
    Finset.card_pos.2 ⟨⟨p, q⟩, by simp only [Five.lost, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h2, h3⟩⟩
  have : 1 + k + k * (k - 1) = Fintype.card V := by
    rw [hn]; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel]; ring
  rw [this] at h0; omega

end

/-- **In a Moore graph of odd degree `k ≥ 3`, every edge lies in an induced Petersen graph, or is the edge `0 1` of an
induced `U`, possibly with one or two further edges.** -/
theorem edge_petersen_or_U {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : Odd k) (hk3 : 3 ≤ k) (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 1) (hgirth : 5 ≤ G.egirth)
    {a b : V} (ab : G.Adj a b) :
    (∃ f : FiveGraphs.petersen ↪g G, f 0 = a ∧ f 1 = b) ∨ (∃ f : OddRow.U ↪g G, f 0 = a ∧ f 1 = b) ∨
      (∃ f : OddRow.U₁ ↪g G, f 0 = a ∧ f 1 = b) ∨ (∃ f : OddRow.U₂ ↪g G, f 0 = a ∧ f 1 = b) := by
  by_contra hcon
  rw [not_or] at hcon
  have hG := Five.of_girth hreg hgirth
  have hex : ∀ p q, p ≠ q → ¬ G.Adj p q → ∃ w, G.Adj w p ∧ G.Adj w q := hG.exists_common (by omega) hcard
  have hP : ∀ {c d e p q r s t : V}, Pat G a b c d e p q r s t → G.Adj b c → a ≠ c → b ≠ d → ¬ G.Adj a e :=
    fun h h1 h2 h3 h4 => hcon.1 (OddRow.pet_of_pat hG h h1 h2 h3 h4)
  obtain ⟨c, d, e, p, q, r, s, t, p', q', r', s', t', h, h1, h2, h3, h', h4⟩ :=
    OddRow.two_pentagons hG hex hk hk3 ab hP
  refine hcon.2 (OddRow.listed hG h h1 h2 h3 (hP h h1 h2 h3) h' ⟨?_, ?_, ?_, ?_, ?_⟩) <;> intro i <;> apply h4
  · exact hG.pat_eq h h' (.inl i)
  · exact hG.pat_eq h h' (.inr (.inl i))
  · exact hG.pat_eq h h' (.inr (.inr (.inl i)))
  · exact hG.pat_eq h h' (.inr (.inr (.inr i)))
  · subst i
    exact hG.pat_eq h h' (.inl (hG.uniq h.n2.2.1 h.ap.symm h.tp.symm h'.ap.symm h'.tp.symm))

/-- **A Moore graph of odd degree `k ≥ 3` has an induced subgraph that is the Petersen graph, or the graph `U` on 15
vertices with none, one or two further edges.** -/
theorem petersen_or_U {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : Odd k) (hk3 : 3 ≤ k) (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 1) (hgirth : 5 ≤ G.egirth) :
    Nonempty (FiveGraphs.petersen ↪g G) ∨ Nonempty (OddRow.U ↪g G) ∨ Nonempty (OddRow.U₁ ↪g G) ∨ Nonempty (OddRow.U₂ ↪g G) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by rw [hcard]; positivity)
  obtain ⟨a⟩ := this
  obtain ⟨b, ab⟩ : ∃ b, G.Adj a b := by
    have h := hreg a
    exact (G.degree_pos_iff_exists_adj a).1 (by omega)
  exact (edge_petersen_or_U G hk hk3 hreg hcard hgirth ab).imp (fun ⟨f, _⟩ => ⟨f⟩)
    (Or.imp (fun ⟨f, _⟩ => ⟨f⟩) (Or.imp (fun ⟨f, _⟩ => ⟨f⟩) (fun ⟨f, _⟩ => ⟨f⟩)))

/-- The degree-57 case. -/
theorem petersen_or_U_57 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 57) (hcard : Fintype.card V = 57 ^ 2 + 1) (hgirth : 5 ≤ G.egirth) :
    Nonempty (FiveGraphs.petersen ↪g G) ∨ Nonempty (OddRow.U ↪g G) ∨ Nonempty (OddRow.U₁ ↪g G) ∨ Nonempty (OddRow.U₂ ↪g G) :=
  petersen_or_U G (by decide) (by norm_num) hreg hcard hgirth
end DensePieces
