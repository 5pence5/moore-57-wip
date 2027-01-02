import HamiltonSRG.OneRun
import HamiltonSRG.OneCycles

/-! # Strongly regular graphs with `μ = 1` and triangles: branches, cliques and matchings -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open SimpleGraph Finset

/-- Colour classes of equal size `q`. -/
theorem colouring {V β : Type*} [DecidableEq V] [DecidableEq β] (N : Finset V) (g : V → β) (q : ℕ)
    (h : ∀ x ∈ N, #{y ∈ N | g y = g x} = q) :
    ∃ (t : ℕ) (f : V → ℕ), q * t = #N ∧ (∀ x ∈ N, f x < t) ∧
      (∀ x ∈ N, ∀ y ∈ N, f x = f y ↔ g x = g y) ∧ ∀ j < t, #{y ∈ N | f y = j} = q := by
  classical
  let C := N.image g
  let e := C.equivFin
  let f : V → ℕ := fun x => if h : g x ∈ C then (e ⟨g x, h⟩ : ℕ) else 0
  have hf : ∀ x (hx : x ∈ N), f x = e ⟨g x, mem_image_of_mem g hx⟩ := fun x hx => by
    simp only [f]; rw [dite_eq_left (mem_image_of_mem g hx)]
  have hh : ∀ x ∈ N, ∀ y ∈ N, f x = f y ↔ g x = g y := by
    intro x hx y hy
    rw [hf x hx, hf y hy, Fin.val_inj, e.apply_eq_iff_eq, Subtype.mk.injEq]
  have hc : ∀ j < #C, #{y ∈ N | f y = j} = q := by
    intro j hj
    obtain ⟨⟨c, hc⟩, ec⟩ := e.surjective ⟨j, hj⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    have fx : f x = j := by rw [hf x hx, ec]
    rw [← h x hx]; congr 1
    apply filter_congr
    intro y hy; rw [← fx, hh y hy x hx]
  have lt : ∀ x ∈ N, f x < #C := fun x hx => by rw [hf x hx]; exact (e _).2
  refine ⟨#C, f, ?_, lt, hh, hc⟩
  rw [card_eq_sum_card_fiberwise (f := f) (t := range #C) (fun x hx => by simpa using lt x hx),
    sum_congr rfl (fun j hj => hc j (mem_range.1 hj))]
  simp [mul_comm]

/-- Order a coloured set so that the colours run `0, 1, …, t-1, 0, 1, …`. -/
theorem arrange {V : Type*} [DecidableEq V] [Nonempty V] (N : Finset V) (f : V → ℕ) (q t : ℕ)
    (lt : ∀ x ∈ N, f x < t) (hc : ∀ j < t, #{y ∈ N | f y = j} = q) :
    ∃ a : ℕ → V, (∀ i < q * t, a i ∈ N ∧ f (a i) = i % t) ∧
      (∀ i < q * t, ∀ j < q * t, a i = a j → i = j) ∧ ∀ x ∈ N, ∃ i < q * t, a i = x := by
  classical
  have : ∀ j, ∃ b : ℕ → V, j < t → (∀ i < q, b i ∈ N ∧ f (b i) = j) ∧
      (∀ i < q, ∀ i' < q, b i = b i' → i = i') ∧ ∀ x ∈ N, f x = j → ∃ i < q, b i = x := by
    intro j
    by_cases hj : j < t
    · let e := ({y ∈ N | f y = j} : Finset V).equivFinOfCardEq (hc j hj)
      refine ⟨fun i => if h : i < q then (e.symm ⟨i, h⟩ : V) else Classical.arbitrary V,
        fun _ => ⟨?_, ?_, ?_⟩⟩
      · intro i hi
        simp only [hi, dite_true]
        exact mem_filter.1 (e.symm ⟨i, hi⟩).2
      · intro i hi i' hi' h
        simp only [hi, hi', dite_true] at h
        simpa using e.symm.injective (Subtype.ext h)
      · intro x hx fx
        refine ⟨e ⟨x, mem_filter.2 ⟨hx, fx⟩⟩, (e _).2, ?_⟩
        simp
    · exact ⟨fun _ => Classical.arbitrary V, fun h => absurd h hj⟩
  choose b hb using this
  have key : ∀ i < q * t, i % t < t ∧ i / t < q := by
    intro i hi
    have t0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · simp [h] at hi
      · exact h
    exact ⟨Nat.mod_lt _ t0, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  refine ⟨fun i => b (i % t) (i / t), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := key i hi
    exact (hb _ h1).1 _ h2
  · intro i hi j hj e
    obtain ⟨h1, h2⟩ := key i hi
    obtain ⟨h3, h4⟩ := key j hj
    have a := ((hb _ h1).1 _ h2).2
    have c := ((hb _ h3).1 _ h4).2
    simp only at e
    rw [e, c] at a
    rw [← a] at e
    have d := (hb _ h3).2.1 _ h2 _ h4 e
    rw [← Nat.div_add_mod i t, ← Nat.div_add_mod j t, d, a]
  · intro x hx
    have h := lt x hx
    obtain ⟨i, hi, e⟩ := (hb _ h).2.2 x hx rfl
    refine ⟨f x + t * i, ?_, ?_⟩
    · nlinarith
    · simp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt h, zero_add, e]

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {v k l : ℕ}

section
variable (hs : G.IsSRGWith v k l 1)
include hs

theorem one_ex {p q : V} (ne : p ≠ q) (na : ¬ G.Adj p q) : ∃ w, G.Adj w p ∧ G.Adj w q := by
  have := hs.of_not_adj ne na
  obtain ⟨⟨w, hw⟩, -⟩ := Fintype.card_eq_one_iff.1 this
  rw [mem_commonNeighbors] at hw
  exact ⟨w, hw.1.symm, hw.2.symm⟩

theorem one_uniq {p q w w' : V} (ne : p ≠ q) (na : ¬ G.Adj p q) (h1 : G.Adj w p) (h2 : G.Adj w q)
    (h3 : G.Adj w' p) (h4 : G.Adj w' q) : w = w' := by
  have := hs.of_not_adj ne na
  have := Fintype.card_le_one_iff.1 this.le ⟨w, h1.symm, h2.symm⟩ ⟨w', h3.symm, h4.symm⟩
  exact congrArg Subtype.val this

/-- Neighbourhoods are unions of separate cliques. -/
theorem nb_trans {c x y z : V} (hx : G.Adj c x) (hy : G.Adj c y) (hz : G.Adj c z) (xy : G.Adj x y)
    (yz : G.Adj y z) (xz : x ≠ z) : G.Adj x z := by
  by_contra na
  exact hy.ne (one_uniq hs xz na hx hz xy.symm yz)

/-- The neighbours of `c` are coloured so that two of them are adjacent exactly when they have the
same colour, and each colour is used `l + 1` times. -/
theorem nb_colour (c : V) : ∃ (t : ℕ) (f : V → ℕ), (l + 1) * t = k ∧ (∀ x, G.Adj c x → f x < t) ∧
    (∀ x y, G.Adj c x → G.Adj c y → x ≠ y → (f x = f y ↔ G.Adj x y)) ∧
    ∀ j < t, #{y ∈ G.neighborFinset c | f y = j} = l + 1 := by
  let N := G.neighborFinset c
  let g : V → Finset V := fun x => {y ∈ N | y = x ∨ G.Adj x y}
  have hg : ∀ x ∈ N, ∀ y ∈ N, g x = g y ↔ x = y ∨ G.Adj x y := by
    intro x hx y hy
    have hx' := (G.mem_neighborFinset _ _).1 hx
    have hy' := (G.mem_neighborFinset _ _).1 hy
    constructor
    · intro e
      have : y ∈ g x := by rw [e]; simp [g, hy]
      rcases (mem_filter.1 this).2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (rfl | h)
      · rfl
      · ext z
        simp only [g, mem_filter]
        refine and_congr_right fun hz => ?_
        have hz' := (G.mem_neighborFinset _ _).1 hz
        constructor
        · rintro (rfl | a)
          · exact Or.inr h.symm
          · by_cases e : z = y
            · exact Or.inl e
            · exact Or.inr (nb_trans hs hy' hx' hz' h.symm a (Ne.symm e))
        · rintro (rfl | a)
          · exact Or.inr h
          · by_cases e : z = x
            · exact Or.inl e
            · exact Or.inr (nb_trans hs hx' hy' hz' h a (Ne.symm e))
  have hc : ∀ x ∈ N, #{y ∈ N | g y = g x} = l + 1 := by
    intro x hx
    have hx' := (G.mem_neighborFinset _ _).1 hx
    have e : ({y ∈ N | g y = g x} : Finset V) = insert x (N ∩ G.neighborFinset x) := by
      ext y
      simp only [mem_filter, mem_insert, mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨hy, h⟩
        rcases (hg y hy x hx).1 h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hy, h.symm⟩
      · rintro (rfl | ⟨hy, h⟩)
        · exact ⟨hx, rfl⟩
        · exact ⟨hy, (hg y hy x hx).2 (Or.inr h.symm)⟩
    rw [e, card_insert_of_notMem (by simp)]
    have := hs.of_adj c x hx'
    rw [← Set.toFinset_card] at this
    rw [← this]; congr 2; ext y; simp [N, mem_commonNeighbors]
  obtain ⟨t, f, h1, h2, h3, h4⟩ := colouring N g (l + 1) hc
  have hN : #N = k := by rw [G.card_neighborFinset_eq_degree, hs.regular.degree_eq]
  refine ⟨t, f, h1.trans hN, fun x hx => h2 x ((G.mem_neighborFinset _ _).2 hx), ?_, h4⟩
  intro x y hx hy ne
  have hx := (G.mem_neighborFinset c _).2 hx
  have hy := (G.mem_neighborFinset c _).2 hy
  rw [h3 x hx y hy, hg x hx y hy]
  simp [ne]

end

open Classical in
/-- The common neighbour of `b` and `x`. -/
noncomputable def mate (G : SimpleGraph V) (b x : V) : V :=
  if h : ∃ w, G.Adj w x ∧ G.Adj w b then h.choose else x

/-- The leaves at the neighbour `a` of the root `r`. -/
def Leaf (G : SimpleGraph V) (r a x : V) : Prop := G.Adj a x ∧ x ≠ r ∧ ¬ G.Adj r x

section
variable (hs : G.IsSRGWith v k l 1) {r a b : V}
include hs

theorem leaf_na (ha : G.Adj r a) (hb : G.Adj r b) (ab : a ≠ b) {x : V}
    (hx : Leaf G r a x) : b ≠ x ∧ ¬ G.Adj b x := by
  refine ⟨fun e => hx.2.2 (e ▸ hb), fun h => ab ?_⟩
  exact one_uniq hs (Ne.symm hx.2.1) hx.2.2 ha.symm hx.1 hb.symm h

theorem mate_spec (ha : G.Adj r a) (hb : G.Adj r b) (ab : a ≠ b) {x : V}
    (hx : Leaf G r a x) : G.Adj (mate G b x) x ∧ G.Adj (mate G b x) b := by
  have := leaf_na hs ha hb ab hx
  have h := one_ex hs this.1.symm (fun h => this.2 h.symm)
  unfold mate
  rw [dite_eq_left h]
  exact h.choose_spec

theorem mate_eq (ha : G.Adj r a) (hb : G.Adj r b) (ab : a ≠ b) {x w : V}
    (hx : Leaf G r a x) (h1 : G.Adj w x) (h2 : G.Adj w b) : mate G b x = w := by
  have := leaf_na hs ha hb ab hx
  have h := mate_spec hs ha hb ab hx
  exact one_uniq hs this.1.symm (fun h => this.2 h.symm) h.1 h.2 h1 h2

theorem mate_leaf (ha : G.Adj r a) (hb : G.Adj r b) (ab : a ≠ b) (na : ¬ G.Adj a b) {x : V}
    (hx : Leaf G r a x) : Leaf G r b (mate G b x) := by
  have h := mate_spec hs ha hb ab hx
  refine ⟨h.2.symm, ?_, ?_⟩
  · intro e; rw [e] at h; exact hx.2.2 h.1
  · intro e
    have := one_uniq hs (Ne.symm hx.2.1) hx.2.2 ha.symm hx.1 e.symm h.1
    rw [← this] at h
    exact na h.2

theorem mate_mate (ha : G.Adj r a) (hb : G.Adj r b) (ab : a ≠ b) (na : ¬ G.Adj a b) {x : V}
    (hx : Leaf G r a x) : mate G a (mate G b x) = x :=
  mate_eq hs hb ha ab.symm (mate_leaf hs ha hb ab na hx) (mate_spec hs ha hb ab hx).1.symm hx.1.symm

/-- Two matching edges do not join the same two cliques. -/
theorem mate_simple (ha : G.Adj r a) (hb : G.Adj r b) (ab : a ≠ b) (na : ¬ G.Adj a b) {x y : V}
    (hx : Leaf G r a x) (hy : Leaf G r a y) (xy : G.Adj x y) :
    ¬ G.Adj (mate G b x) (mate G b y) := by
  intro h
  have sx := mate_spec hs ha hb ab hx
  have sy := mate_spec hs ha hb ab hy
  have lx := mate_leaf hs ha hb ab na hx
  have ly := mate_leaf hs ha hb ab na hy
  have n1 : x ≠ mate G b y := fun e => by
    have := (leaf_na hs ha hb ab hx).2
    rw [e] at this; exact this sy.2.symm
  have n2 : ¬ G.Adj x (mate G b y) := fun e => by
    have := mate_eq hs ha hb ab hx e.symm sy.2
    exact h.ne this
  have := one_uniq hs n1 n2 xy.symm sy.1.symm sx.1 h
  have := (leaf_na hs ha hb ab hy).2
  rw [‹y = _›] at this
  exact this sx.2.symm

end
end HamSRG
