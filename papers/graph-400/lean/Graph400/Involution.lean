import Mathlib

/-!
# A strongly regular graph with parameters (400,21,2,1) has no symmetry of order two

`MuOne G`: two different vertices that are not joined have exactly one common neighbour.
-/

open Finset

namespace MuOneGraph

open Classical in
/-- the common neighbour (for equal or joined vertices: an arbitrary value) -/
noncomputable def cn {V : Type*} (G : SimpleGraph V) (v w : V) : V :=
  if h : ∃ c, G.Adj v c ∧ G.Adj w c then h.choose else v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- two different unjoined vertices have exactly one common neighbour -/
def MuOne (G : SimpleGraph V) : Prop :=
  ∀ v w, v ≠ w → ¬ G.Adj v w → ∃! c, G.Adj v c ∧ G.Adj w c

variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem MuOne.uq (h : MuOne G) {v w c d : V} (hn : v ≠ w) (ha : ¬ G.Adj v w)
    (h1 : G.Adj v c) (h2 : G.Adj w c) (h3 : G.Adj v d) (h4 : G.Adj w d) : c = d :=
  (h v w hn ha).unique ⟨h1, h2⟩ ⟨h3, h4⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- common neighbours of a joined pair are joined -/
theorem MuOne.clique (h : MuOne G) {a b c d : V} (hab : G.Adj a b)
    (h1 : G.Adj a c) (h2 : G.Adj b c) (h3 : G.Adj a d) (h4 : G.Adj b d) (hcd : c ≠ d) :
    G.Adj c d := by
  by_contra hn
  exact hab.ne (h.uq hcd hn h1.symm h3.symm h2.symm h4.symm)

/-- neighbours of `a` off the line through `a` and `b` -/
def off (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Finset V :=
  univ.filter fun x => G.Adj a x ∧ x ≠ b ∧ ¬ G.Adj b x

theorem mem_off {a b x : V} : x ∈ off G a b ↔ G.Adj a x ∧ x ≠ b ∧ ¬ G.Adj b x := by
  simp [off]

/-- points neither on the line `ab` nor joined to a point of it -/
def grid (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : Finset V :=
  univ.filter fun z => ∀ p, (p = a ∨ p = b ∨ (G.Adj a p ∧ G.Adj b p)) → z ≠ p ∧ ¬ G.Adj z p

theorem mem_grid {a b z : V} : z ∈ grid G a b ↔
    ∀ p, (p = a ∨ p = b ∨ (G.Adj a p ∧ G.Adj b p)) → z ≠ p ∧ ¬ G.Adj z p := by
  simp [grid]

theorem grid_mk (h : MuOne G) {a b x y z : V} (hab : G.Adj a b) (hx : x ∈ off G a b)
    (hy : y ∈ off G b a) (hzx : G.Adj z x) (hzy : G.Adj z y) : z ∈ grid G a b := by
  rw [mem_off] at hx hy
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hxy : x ≠ y := fun e => hx3 (e ▸ hy1)
  have hza : ¬ G.Adj z a := fun e => by
    -- `z` and `b` have common neighbours `a`, `y`
    by_cases hzb : z = b
    · exact hx3 (hzb ▸ hzx)
    by_cases hj : G.Adj z b
    · exact hy3 (h.clique hj.symm hab.symm e hy1 hzy hy2.symm)
    · exact hy2 (h.uq hzb hj hzy hy1 e hab.symm)
  have hzb : ¬ G.Adj z b := fun e => by
    by_cases hza' : z = a
    · exact hy3 (hza' ▸ hzy)
    by_cases hj : G.Adj z a
    · exact hza hj
    · exact hx2 (h.uq hza' hj hzx hx1 e hab)
  rw [mem_grid]
  rintro p (rfl | rfl | ⟨hp1, hp2⟩)
  · exact ⟨fun e => hzb (e ▸ hab), hza⟩
  · exact ⟨fun e => hza (e ▸ hab.symm), hzb⟩
  · refine ⟨fun e => hza (e ▸ hp1.symm), fun e => ?_⟩
    have hz : z ≠ a := fun e' => hzb (e' ▸ hab)
    have : x = p := h.uq hz hza hzx hx1 e hp1
    exact hx3 (this ▸ hp2)

theorem grid_proj (h : MuOne G) {a b z : V} (hz : z ∈ grid G a b) :
    ∃ x ∈ off G a b, G.Adj z x := by
  rw [mem_grid] at hz
  obtain ⟨h1, h2⟩ := hz a (Or.inl rfl)
  obtain ⟨x, ⟨hx1, hx2⟩, -⟩ := h z a h1 h2
  refine ⟨x, mem_off.2 ⟨hx2, ?_, ?_⟩, hx1⟩
  · rintro rfl; exact (hz x (Or.inr (Or.inl rfl))).2 hx1
  · intro e; exact (hz x (Or.inr (Or.inr ⟨hx2, e⟩))).2 hx1

theorem grid_symm (a b : V) : grid G a b = grid G b a := by
  ext z; rw [mem_grid, mem_grid]
  constructor <;> intro hz p hp <;> apply hz <;> tauto

/-- the grid depends only on the line -/
theorem grid_line (h : MuOne G) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) : grid G a b = grid G a c := by
  ext z; rw [mem_grid, mem_grid]
  constructor <;> intro hz p hp <;> apply hz
  · rcases hp with rfl | rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hac, hbc⟩)
    · by_cases e : p = b
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨h1, h.clique hac hab hbc.symm h1 h2 (Ne.symm e)⟩)
  · rcases hp with rfl | rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hab, hbc.symm⟩)
    · by_cases e : p = c
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨h1, h.clique hab hac hbc h1 h2 (Ne.symm e)⟩)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cn_spec (h : MuOne G) {v w : V} (hn : v ≠ w) (ha : ¬ G.Adj v w) :
    G.Adj v (cn G v w) ∧ G.Adj w (cn G v w) := by
  have : ∃ c, G.Adj v c ∧ G.Adj w c := (h v w hn ha).exists
  rw [cn, dite_eq_left this]; exact this.choose_spec

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cn_eq (h : MuOne G) {v w c : V} (hn : v ≠ w) (ha : ¬ G.Adj v w)
    (h1 : G.Adj v c) (h2 : G.Adj w c) : cn G v w = c :=
  h.uq hn ha (cn_spec h hn ha).1 (cn_spec h hn ha).2 h1 h2

theorem grid_cn (h : MuOne G) {a b z : V} (hz : z ∈ grid G a b) :
    G.Adj z (cn G z a) ∧ cn G z a ∈ off G a b := by
  obtain ⟨x, hx, hzx⟩ := grid_proj h hz
  have h1 := mem_grid.1 hz a (Or.inl rfl)
  have e := cn_eq h h1.1 h1.2 hzx (mem_off.1 hx).1
  rw [e]
  exact ⟨hzx, hx⟩

/-- **Grid lemma.** Sums over the grid are double sums. -/
theorem sum_grid {M : Type*} [AddCommMonoid M] (h : MuOne G) {a b : V} (hab : G.Adj a b)
    (f : V → V → M) :
    ∑ z ∈ grid G a b, f (cn G z a) (cn G z b) = ∑ x ∈ off G a b, ∑ y ∈ off G b a, f x y := by
  rw [← Finset.sum_product']
  have key : ∀ {x y}, x ∈ off G a b → y ∈ off G b a → x ≠ y ∧ ¬ G.Adj x y := by
    intro x y hx hy
    rw [mem_off] at hx hy
    refine ⟨fun e => hx.2.2 (e ▸ hy.1), fun e => ?_⟩
    exact hx.2.1 (h.uq hy.2.1.symm hy.2.2 hx.1 e.symm hab hy.1.symm)
  refine Finset.sum_bij' (fun z _ => (cn G z a, cn G z b)) (fun p _ => cn G p.1 p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_product]
    exact ⟨(grid_cn h hz).2, (grid_cn h (grid_symm (G := G) a b ▸ hz)).2⟩
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_product] at hp
    obtain ⟨k1, k2⟩ := key hp.1 hp.2
    have := cn_spec h k1 k2
    exact grid_mk h hab hp.1 hp.2 this.1.symm this.2.symm
  · intro z hz
    have hx := grid_cn h hz
    have hy := grid_cn h (grid_symm (G := G) a b ▸ hz)
    obtain ⟨k1, k2⟩ := key hx.2 hy.2
    exact cn_eq h k1 k2 hx.1.symm hy.1.symm
  · rintro ⟨x, y⟩ hp
    rw [Finset.mem_product] at hp
    obtain ⟨k1, k2⟩ := key hp.1 hp.2
    have hs := cn_spec h k1 k2
    have hz := mem_grid.1 (grid_mk h hab hp.1 hp.2 hs.1.symm hs.2.symm)
    have ha := hz a (Or.inl rfl)
    have hb := hz b (Or.inr (Or.inl rfl))
    exact Prod.ext (cn_eq h ha.1 ha.2 hs.1.symm (mem_off.1 hp.1).1)
      (cn_eq h hb.1 hb.2 hs.2.symm (mem_off.1 hp.2).1)
  · intros; rfl

/-! ### An order-two symmetry -/

variable {τ : V → V}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cn_map (h : MuOne G) (hτ : ∀ v, τ (τ v) = v) (hG : ∀ v w, G.Adj v w → G.Adj (τ v) (τ w))
    {v w : V} (hn : v ≠ w) (ha : ¬ G.Adj v w) : cn G (τ v) (τ w) = τ (cn G v w) := by
  have hs := cn_spec h hn ha
  refine cn_eq h (fun e => hn ?_) (fun e => ha ?_) (hG _ _ hs.1) (hG _ _ hs.2)
  · rw [← hτ v, e, hτ]
  · have := hG _ _ e; rwa [hτ, hτ] at this

/-- **Three points of a fixed line.** If `a, b, c` are fixed points on a line and no neighbour
off the line is fixed, the number of points of the grid is a multiple of 8. -/
theorem eight_dvd (h : MuOne G) (hτ : ∀ v, τ (τ v) = v)
    (hG : ∀ v w, G.Adj v w → G.Adj (τ v) (τ w)) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (ha : τ a = a) (hb : τ b = b) (hc : τ c = c)
    (fa : ∀ x ∈ off G a b, τ x ≠ x) (fb : ∀ x ∈ off G b a, τ x ≠ x)
    (fc : ∀ x ∈ off G c a, τ x ≠ x) : 8 ∣ (grid G a b).card := by
  -- a sign on the moved points, changed by `τ`
  obtain ⟨g, hg1, hg⟩ : ∃ g : V → ℤ, (∀ x, g x = 1 ∨ g x = -1) ∧ ∀ x, τ x ≠ x → g (τ x) = - g x := by
    classical
    let e := Fintype.equivFin V
    refine ⟨fun x => if e x < e (τ x) then 1 else -1, fun x => by dsimp; split_ifs <;> simp, ?_⟩
    intro x hx
    have hne : e x ≠ e (τ x) := fun q => hx (e.injective q).symm
    dsimp only
    rw [hτ]
    rcases lt_or_gt_of_ne hne with q | q
    · rw [ite_eq_left q, ite_eq_right (not_lt.2 q.le)]
    · rw [ite_eq_left q, ite_eq_right (not_lt.2 q.le)]; simp
  have offτ : ∀ {p q x : V}, τ p = p → τ q = q → x ∈ off G p q → τ x ∈ off G p q := by
    intro p q x hp hq hx
    rw [mem_off] at hx ⊢
    refine ⟨by simpa [hp] using hG _ _ hx.1, fun e => hx.2.1 ?_, fun e => hx.2.2 ?_⟩
    · rw [← hτ x, e, hq]
    · simpa [hq, hτ] using hG _ _ e
  have sumoff : ∀ {p q : V}, τ p = p → τ q = q → (∀ x ∈ off G p q, τ x ≠ x) →
      ∑ x ∈ off G p q, g x = 0 := by
    intro p q hp hq hf
    refine Finset.sum_involution (fun x _ => τ x) ?_ ?_ ?_ ?_
    · intro x hx; rw [hg x (hf x hx)]; ring
    · intro x hx _; exact hf x hx
    · intro x hx; exact offτ hp hq hx
    · intro x _; exact hτ x
  have gridτ : ∀ z ∈ grid G a b, τ z ∈ grid G a b := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := grid_proj h hz
    obtain ⟨y, hy, hzy⟩ := grid_proj h (grid_symm (G := G) a b ▸ hz)
    exact grid_mk h hab (offτ ha hb hx) (offτ hb ha hy) (hG _ _ hzx) (hG _ _ hzy)
  have e1 := grid_line h hab hac hbc
  have e2 : grid G a b = grid G b c := by
    rw [grid_symm]; exact grid_line h hab.symm hbc hac
  have oab := grid_line h hab hac hbc
  -- the sign along each of the three points
  have hac' : ∀ x, x ∈ off G a c ↔ x ∈ off G a b := by
    intro x; rw [mem_off, mem_off]
    constructor
    · rintro ⟨q1, q2, q3⟩
      exact ⟨q1, fun e => q3 (e ▸ hbc.symm), fun e => q3 (h.clique hab hac hbc q1 e q2.symm)⟩
    · rintro ⟨q1, q2, q3⟩
      exact ⟨q1, fun e => q3 (e ▸ hbc), fun e => q3 (h.clique hac hab hbc.symm q1 e q2.symm)⟩
  have hbc' : ∀ x, x ∈ off G b c ↔ x ∈ off G b a := by
    intro x; rw [mem_off, mem_off]
    constructor
    · rintro ⟨q1, q2, q3⟩
      exact ⟨q1, fun e => q3 (e ▸ hac.symm), fun e => q3 (h.clique hab.symm hbc hac q1 e q2.symm)⟩
    · rintro ⟨q1, q2, q3⟩
      exact ⟨q1, fun e => q3 (e ▸ hac), fun e => q3 (h.clique hbc hab.symm hac.symm q1 e q2.symm)⟩
  have sa := sumoff ha hb fa
  have sb := sumoff hb ha fb
  have sac : ∑ x ∈ off G a c, g x = 0 := by rw [Finset.ext hac']; exact sa
  have sbc : ∑ x ∈ off G b c, g x = 0 := by rw [Finset.ext hbc']; exact sb
  let A : V → ℤ := fun z => g (cn G z a)
  let B : V → ℤ := fun z => g (cn G z b)
  let C : V → ℤ := fun z => g (cn G z c)
  have hA : ∑ z ∈ grid G a b, A z = 0 := by
    rw [sum_grid h hab (fun x _ => g x), Finset.sum_comm]
    simp [sa]
  have hB : ∑ z ∈ grid G a b, B z = 0 := by
    rw [sum_grid h hab (fun _ y => g y)]; simp [sb]
  have hC : ∑ z ∈ grid G a b, C z = 0 := by
    rw [e1, sum_grid h hac (fun _ y => g y)]; simp [sumoff hc ha fc]
  have hAB : ∑ z ∈ grid G a b, A z * B z = 0 := by
    rw [sum_grid h hab (fun x y => g x * g y)]; simp [← Finset.mul_sum, sb]
  have hAC : ∑ z ∈ grid G a b, A z * C z = 0 := by
    rw [e1, sum_grid h hac (fun x y => g x * g y)]; simp [← Finset.sum_mul, ← Finset.mul_sum, sac]
  have hBC : ∑ z ∈ grid G a b, B z * C z = 0 := by
    rw [e2, sum_grid h hbc (fun x y => g x * g y)]; simp [← Finset.sum_mul, ← Finset.mul_sum, sbc]
  have flip : ∀ {p q : V}, τ p = p → (∀ x ∈ off G p q, τ x ≠ x) →
      ∀ z ∈ grid G p q, g (cn G (τ z) p) = - g (cn G z p) := by
    intro p q hp hf z hz
    have h1 := mem_grid.1 hz p (Or.inl rfl)
    have := cn_map h hτ hG h1.1 h1.2
    rw [hp] at this
    rw [this, hg _ (hf _ (grid_cn h hz).2)]
  have hABC : ∑ z ∈ grid G a b, A z * B z * C z = 0 := by
    have hflip : ∀ z ∈ grid G a b, A (τ z) * B (τ z) * C (τ z) = -(A z * B z * C z) := by
      intro z hz
      have q1 : A (τ z) = - A z := flip ha fa z hz
      have q2 : B (τ z) = - B z := flip hb fb z (grid_symm (G := G) a b ▸ hz)
      have q3 : C (τ z) = - C z := flip hc fc z (by rw [grid_symm, ← e1]; exact hz)
      rw [q1, q2, q3]; ring
    refine Finset.sum_involution (fun z _ => τ z) ?_ ?_ gridτ (fun z _ => hτ z)
    · intro z hz; rw [hflip z hz]; ring
    · intro z hz hne e
      have := hflip z hz
      rw [e] at this
      exact hne (by linarith)
  have tot : ((grid G a b).card : ℤ) = ∑ z ∈ grid G a b, (1 + A z) * (1 + B z) * (1 + C z) := by
    have : ∀ z, (1 + A z) * (1 + B z) * (1 + C z)
        = 1 + A z + B z + C z + A z * B z + A z * C z + B z * C z + A z * B z * C z := by
      intro z; ring
    simp only [this, Finset.sum_add_distrib, hA, hB, hC, hAB, hAC, hBC, hABC]
    simp
  have : (8 : ℤ) ∣ (grid G a b).card := by
    rw [tot]
    refine Finset.dvd_sum fun z _ => ?_
    have i1 : A z = 1 ∨ A z = -1 := hg1 _
    have i2 : B z = 1 ∨ B z = -1 := hg1 _
    have i3 : C z = 1 ∨ C z = -1 := hg1 _
    rcases i1 with i1 | i1 <;> rcases i2 with i2 | i2 <;> rcases i3 with i3 | i3 <;>
      rw [i1, i2, i3] <;> norm_num
  exact_mod_cast this


/-! ### Counting fixed points -/

/-- the hypotheses on the graph, in counting form -/
structure G400 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  mu : MuOne G
  card : Fintype.card V = 400
  deg : ∀ a, (univ.filter fun x => G.Adj a x).card = 21
  lam : ∀ a b, G.Adj a b → (univ.filter fun x => G.Adj a x ∧ G.Adj b x).card = 2

theorem split_card (S : Finset V) (a b : V) (hab : G.Adj a b) (hb : b ∈ S)
    (hS : ∀ x, G.Adj a x → G.Adj b x → x ∈ S)
    (hl : (univ.filter fun x => G.Adj a x ∧ G.Adj b x).card = 2) :
    (S.filter fun x => G.Adj a x).card = (S.filter fun x => x ∈ off G a b).card + 3 := by
  have e : (S.filter fun x => G.Adj a x) =
      (S.filter fun x => x ∈ off G a b) ∪ insert b (univ.filter fun x => G.Adj a x ∧ G.Adj b x) := by
    ext x
    simp only [mem_filter, mem_union, mem_insert, mem_univ, true_and, mem_off]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : x = b
      · exact Or.inr (Or.inl h3)
      by_cases h4 : G.Adj b x
      · exact Or.inr (Or.inr ⟨h2, h4⟩)
      · exact Or.inl ⟨h1, h2, h3, h4⟩
    · rintro (h1 | rfl | h1)
      · exact ⟨h1.1, h1.2.1⟩
      · exact ⟨hb, hab⟩
      · exact ⟨hS x h1.1 h1.2, h1.1⟩
  rw [e, card_union_of_disjoint, card_insert_of_notMem, hl]
  · simp
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [mem_filter, mem_insert, mem_univ, true_and, mem_off] at h1 h2
    rcases h2 with h2 | h2
    · exact h1.2.2.1 h2
    · exact h1.2.2.2 h2.2

theorem off_card (h : G400 G) {a b : V} (hab : G.Adj a b) : (off G a b).card = 18 := by
  have := split_card univ a b hab (mem_univ _) (fun _ _ _ => mem_univ _) (h.lam a b hab)
  rw [h.deg, Finset.filter_mem_eq_inter, Finset.univ_inter] at this
  omega

theorem grid_card (h : G400 G) {a b : V} (hab : G.Adj a b) : (grid G a b).card = 324 := by
  have := sum_grid h.mu hab (fun _ _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, off_card h hab, off_card h hab.symm] at this
  simpa using this

/-- an order-two symmetry (possibly trivial) -/
structure Sym (G : SimpleGraph V) (τ : V → V) : Prop where
  inv : ∀ v, τ (τ v) = v
  adj : ∀ v w, G.Adj v w → G.Adj (τ v) (τ w)

/-- the fixed points -/
def Fix (τ : V → V) : Finset V := univ.filter fun x => τ x = x

omit [DecidableRel G.Adj] in
theorem mem_Fix {x : V} : x ∈ Fix τ ↔ τ x = x := by simp [Fix]

theorem fix_even (h : G400 G) (t : Sym G τ) : 2 ∣ (Fix τ).card := by
  have h1 : ∑ v : V, (if τ v = v then (0 : ZMod 2) else 1) = 0 := by
    refine Finset.sum_involution (fun v _ => τ v) ?_ ?_ (fun _ _ => mem_univ _) (fun v _ => t.inv v)
    · intro v _
      by_cases e : τ v = v
      · simp [e]
      · have e' : ¬ τ (τ v) = τ v := by rw [t.inv]; exact fun q => e q.symm
        rw [ite_eq_right e, ite_eq_right e']; decide
    · intro v _ hv e; exact hv (by simp [e])
  have h2 : ((univ.filter fun v => ¬ τ v = v).card : ZMod 2) = 0 := by
    rw [← h1, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases e : τ v = v <;> simp [e]
  have h3 := (ZMod.natCast_eq_zero_iff _ _).1 h2
  have h4 := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => τ v = v)
  rw [card_univ, h.card] at h4
  unfold Fix; omega

/-- a moved line has exactly 18 fixed points in its grid -/
theorem grid_moved (h : G400 G) (t : Sym G τ) {u : V} (hu : G.Adj u (τ u)) :
    ((grid G u (τ u)).filter fun z => τ z = z).card = 18 := by
  rw [Finset.card_filter]
  have hoff : ∀ x ∈ off G u (τ u), τ x ∈ off G (τ u) u := by
    intro x hx
    rw [mem_off] at hx ⊢
    refine ⟨t.adj _ _ hx.1, fun e => hx.2.1 ?_, fun e => hx.2.2 ?_⟩
    · rw [← t.inv x, e]
    · simpa [t.inv] using t.adj _ _ e
  have := sum_grid h.mu hu (fun x y => if y = τ x then 1 else 0)
  rw [Finset.sum_congr rfl (fun z hz => ?_), this]
  · rw [← off_card h hu, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_ite_eq' , ite_eq_left (hoff x hx)]
  · have h1 := mem_grid.1 hz u (Or.inl rfl)
    have h2 := grid_cn h.mu hz
    have h3 := grid_cn h.mu (grid_symm (G := G) u (τ u) ▸ hz)
    have : τ z = z ↔ cn G z (τ u) = τ (cn G z u) := by
      constructor
      · intro e; rw [← cn_map h.mu t.inv t.adj h1.1 h1.2, e]
      · intro e
        have hx := mem_off.1 h2.2
        have hy := mem_off.1 (hoff _ h2.2)
        have ne : cn G z u ≠ τ (cn G z u) := fun q => hx.2.2 (q ▸ hy.1)
        have na : ¬ G.Adj (cn G z u) (τ (cn G z u)) := fun q =>
          hx.2.1 (h.mu.uq hy.2.1.symm hy.2.2 hx.1 q.symm hu hy.1.symm)
        have k := t.adj _ _ h2.1
        have k' := t.adj _ _ (e ▸ h3.1)
        rw [t.inv] at k'
        exact h.mu.uq ne na k'.symm k.symm h2.1.symm (e ▸ h3.1).symm
    by_cases e : τ z = z
    · rw [ite_eq_left e, ite_eq_left (this.1 e)]
    · rw [ite_eq_right e, ite_eq_right (fun q => e (this.2 q))]

/-- two fixed points of a line: the fixed points of the grid form a rectangle -/
theorem grid_fixed (h : G400 G) (t : Sym G τ) {a b : V} (hab : G.Adj a b)
    (ha : τ a = a) (hb : τ b = b) :
    ((grid G a b).filter fun z => τ z = z).card =
      ((Fix τ).filter fun x => x ∈ off G a b).card * ((Fix τ).filter fun x => x ∈ off G b a).card := by
  have conv : ∀ p q : V, ((Fix τ).filter fun x => x ∈ off G p q).card
      = ∑ x ∈ off G p q, if τ x = x then 1 else 0 := by
    intro p q
    rw [← Finset.card_filter]; congr 1; ext x; simp [mem_Fix, and_comm]
  rw [conv, conv, Finset.sum_mul_sum, ← sum_grid h.mu hab
    (fun x y => (if τ x = x then 1 else 0) * (if τ y = y then 1 else 0)), Finset.card_filter]
  refine Finset.sum_congr rfl fun z hz => ?_
  have h1 := mem_grid.1 hz a (Or.inl rfl)
  have h1' := mem_grid.1 hz b (Or.inr (Or.inl rfl))
  have h2 := grid_cn h.mu hz
  have h3 := grid_cn h.mu (grid_symm (G := G) a b ▸ hz)
  have m1 := cn_map h.mu t.inv t.adj h1.1 h1.2
  have m2 := cn_map h.mu t.inv t.adj h1'.1 h1'.2
  rw [ha] at m1
  rw [hb] at m2
  by_cases e : τ z = z
  · rw [e] at m1 m2
    simp [e, ← m1, ← m2]
  · by_cases e1 : τ (cn G z a) = cn G z a
    · by_cases e2 : τ (cn G z b) = cn G z b
      · exfalso
        have hx := mem_off.1 h2.2
        have hy := mem_off.1 h3.2
        have ne : cn G z a ≠ cn G z b := fun q => hx.2.2 (q ▸ hy.1)
        have na : ¬ G.Adj (cn G z a) (cn G z b) := fun q =>
          hx.2.1 (h.mu.uq hy.2.1.symm hy.2.2 hx.1 q.symm hab hy.1.symm)
        have k := t.adj _ _ h2.1
        have k' := t.adj _ _ h3.1
        rw [e1] at k
        rw [e2] at k'
        exact e (h.mu.uq ne na k.symm k'.symm h2.1.symm h3.1.symm)
      · simp [e, e2]
    · simp [e, e1]

omit [DecidableEq V] in
/-- the two common neighbours of a joined pair -/
theorem G400.two (h : G400 G) [DecidableEq V] {a b c d x : V} (hab : G.Adj a b) (hcd : c ≠ d)
    (h1 : G.Adj a c) (h2 : G.Adj b c) (h3 : G.Adj a d) (h4 : G.Adj b d)
    (h5 : G.Adj a x) (h6 : G.Adj b x) : x = c ∨ x = d := by
  by_contra hn
  push Not at hn
  have : ({x, c, d} : Finset V) ⊆ univ.filter fun x => G.Adj a x ∧ G.Adj b x := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> simp [*]
  have q := Finset.card_le_card this
  rw [h.lam a b hab, Finset.card_eq_three.2 ⟨x, c, d, hn.1, hn.2, hcd, rfl⟩] at q
  omega

/-- **A line with two fixed points has all its points fixed.** -/
theorem line_full (h : G400 G) (t : Sym G τ) {a b u : V} (hab : G.Adj a b)
    (ha : τ a = a) (hb : τ b = b) (hau : G.Adj a u) (hbu : G.Adj b u) : τ u = u := by
  by_contra hu
  have hau' : G.Adj a (τ u) := by simpa [ha] using t.adj _ _ hau
  have hbu' : G.Adj b (τ u) := by simpa [hb] using t.adj _ _ hbu
  have huu : G.Adj u (τ u) := h.mu.clique hab hau hbu hau' hbu' (Ne.symm hu)
  have g1 := grid_moved h t huu
  have e : grid G u (τ u) = grid G a b := by
    rw [grid_line h.mu huu hau.symm hau'.symm, grid_symm, grid_line h.mu hau hab hbu.symm]
  rw [e, grid_fixed h t hab ha hb] at g1
  set A := (Fix τ).filter fun x => x ∈ off G a b with hA
  set B := (Fix τ).filter fun x => x ∈ off G b a with hB
  have hcount : (Fix τ).card = 2 + A.card + B.card + ((grid G a b).filter fun z => τ z = z).card := by
    have e : Fix τ = ((({a, b} : Finset V) ∪ A) ∪ B) ∪ ((grid G a b).filter fun z => τ z = z) := by
      ext z
      simp only [mem_union, mem_insert, mem_singleton, hA, hB, mem_filter, mem_Fix]
      constructor
      · intro hz
        by_contra hn
        push Not at hn
        obtain ⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩ := hn
        have two : ∀ {x}, G.Adj a x → G.Adj b x → τ x = x → False := by
          intro x q1 q2 q3
          rcases h.two hab (Ne.symm hu) hau hbu hau' hbu' q1 q2 with r | r
          · exact hu (r ▸ q3)
          · rw [r, t.inv] at q3; exact hu q3.symm
        have za : ¬ G.Adj a z := fun q => n3 hz (mem_off.2 ⟨q, n2, fun r => two q r hz⟩)
        have zb : ¬ G.Adj b z := fun q => n4 hz (mem_off.2 ⟨q, n1, fun r => two r q hz⟩)
        refine n5 (mem_grid.2 ?_) hz
        rintro p (rfl | rfl | ⟨q1, q2⟩)
        · exact ⟨n1, fun q => za q.symm⟩
        · exact ⟨n2, fun q => zb q.symm⟩
        · refine ⟨fun r => two q1 q2 (r ▸ hz), fun r => ?_⟩
          have r' : G.Adj z (τ p) := by simpa [hz] using t.adj _ _ r
          have : z = a ∨ z = b := by
            have hp : p ≠ τ p := fun s => two q1 q2 s.symm
            have q1' : G.Adj a (τ p) := by simpa [ha] using t.adj _ _ q1
            have q2' : G.Adj b (τ p) := by simpa [hb] using t.adj _ _ q2
            have hpp := h.mu.clique hab q1 q2 q1' q2' hp
            exact h.two hpp hab.ne q1.symm q1'.symm q2.symm q2'.symm r.symm r'.symm
          exact this.elim n1 n2
      · rintro (((( rfl | rfl) | hz) | hz) | hz)
        · exact ha
        · exact hb
        · exact hz.1
        · exact hz.1
        · exact hz.2
    have d1 : Disjoint ({a, b} : Finset V) A := by
      rw [Finset.disjoint_left]; intro x hx hx'
      simp only [mem_insert, mem_singleton] at hx
      have := mem_off.1 (mem_filter.1 hx').2
      rcases hx with rfl | rfl
      · exact G.irrefl this.1
      · exact this.2.1 rfl
    have d2 : Disjoint (({a, b} : Finset V) ∪ A) B := by
      rw [Finset.disjoint_left]; intro x hx hx'
      simp only [mem_union, mem_insert, mem_singleton] at hx
      have := mem_off.1 (mem_filter.1 hx').2
      rcases hx with (rfl | rfl) | hx
      · exact this.2.1 rfl
      · exact G.irrefl this.1
      · exact (mem_off.1 (mem_filter.1 hx).2).2.2 this.1
    have d3 : Disjoint ((({a, b} : Finset V) ∪ A) ∪ B) ((grid G a b).filter fun z => τ z = z) := by
      rw [Finset.disjoint_left]; intro x hx hx'
      simp only [mem_union, mem_insert, mem_singleton] at hx
      have hg := mem_grid.1 (mem_filter.1 hx').1
      rcases hx with ((rfl | rfl) | hx) | hx
      · exact (hg x (Or.inl rfl)).1 rfl
      · exact (hg x (Or.inr (Or.inl rfl))).1 rfl
      · exact (hg a (Or.inl rfl)).2 (mem_off.1 (mem_filter.1 hx).2).1.symm
      · exact (hg b (Or.inr (Or.inl rfl))).2 (mem_off.1 (mem_filter.1 hx).2).1.symm
    conv_lhs => rw [e]
    rw [card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1,
      Finset.card_pair hab.ne]
  rw [grid_fixed h t hab ha hb, ← hA, ← hB, g1] at hcount
  have hev := fix_even h t
  rw [hcount] at hev
  have hle : A.card ≤ 18 := Nat.le_of_dvd (by norm_num) ⟨_, g1.symm⟩
  clear_value A B
  generalize A.card = x at *
  generalize B.card = y at *
  interval_cases x <;> omega

/-- if some vertex is joined to its image, there are exactly 18 fixed points -/
theorem fix_eighteen (h : G400 G) (t : Sym G τ) {u : V} (hu : G.Adj u (τ u)) :
    (Fix τ).card = 18 := by
  have hne : τ u ≠ u := hu.ne'
  have nofix : ∀ p, G.Adj u p → G.Adj (τ u) p → τ p ≠ p := by
    intro p h1 h2 hp
    obtain ⟨c, d, hcd, hs⟩ := Finset.card_eq_two.1 (h.lam _ _ hu)
    have hc : G.Adj u c ∧ G.Adj (τ u) c := by
      have : c ∈ univ.filter fun x => G.Adj u x ∧ G.Adj (τ u) x := by rw [hs]; simp
      simpa using this
    have hd : G.Adj u d ∧ G.Adj (τ u) d := by
      have : d ∈ univ.filter fun x => G.Adj u x ∧ G.Adj (τ u) x := by rw [hs]; simp
      simpa using this
    obtain ⟨q, hq, hq1, hq2⟩ : ∃ q, q ≠ p ∧ G.Adj u q ∧ G.Adj (τ u) q := by
      by_cases e : c = p
      · exact ⟨d, fun r => hcd (e.trans r.symm), hd⟩
      · exact ⟨c, e, hc⟩
    have k1 := t.adj _ _ hq1
    have k2 := t.adj _ _ hq2
    rw [t.inv] at k2
    have hqf : τ q = q := by
      rcases h.two hu hq.symm h1 h2 hq1 hq2 k2 k1 with r | r
      · exact absurd (by rw [← t.inv q, r, hp]) hq
      · exact r
    exact hne (line_full h t (h.mu.clique hu hq1 hq2 h1 h2 hq) hqf hp hq1.symm h1.symm)
  rw [← grid_moved h t hu]
  congr 1; ext z
  rw [mem_Fix, mem_filter]
  refine ⟨fun hz => ⟨mem_grid.2 ?_, hz⟩, fun hz => hz.2⟩
  have zu : ¬ G.Adj z u := fun q => by
    have := t.adj _ _ q; rw [hz] at this
    exact nofix z q.symm this.symm hz
  rintro p (rfl | rfl | ⟨h1, h2⟩)
  · exact ⟨fun e => hne (e ▸ hz), zu⟩
  · refine ⟨fun e => hne ?_, fun q => zu ?_⟩
    · have k := hz
      rw [e, t.inv] at k; exact k.symm
    · have := t.adj _ _ q; rwa [hz, t.inv] at this
  · refine ⟨fun e => nofix p h1 h2 (e ▸ hz), fun q => ?_⟩
    have q' := t.adj _ _ q
    rw [hz] at q'
    have k1 := t.adj _ _ h1
    have k2 := t.adj _ _ h2
    rw [t.inv] at k2
    have hpp := h.mu.clique hu h1 h2 k2 k1 (Ne.symm (nofix p h1 h2))
    refine zu (h.mu.clique hpp q.symm q'.symm h1.symm k2.symm ?_)
    exact fun e => hne (e ▸ hz)

/-! ### The shape of the fixed points -/

/-- number of fixed neighbours -/
def dF (G : SimpleGraph V) [DecidableRel G.Adj] (τ : V → V) (p : V) : ℕ :=
  ((Fix τ).filter fun x => G.Adj p x).card

theorem dF_split (h : G400 G) (t : Sym G τ) {p w : V} (hpw : G.Adj p w) (hp : τ p = p)
    (hw : τ w = w) : dF G τ p = ((Fix τ).filter fun x => x ∈ off G p w).card + 3 :=
  split_card _ p w hpw (mem_Fix.2 hw)
    (fun _ h1 h2 => mem_Fix.2 (line_full h t hpw hp hw h1 h2)) (h.lam p w hpw)

omit [DecidableEq V] in
theorem cn_fix (h : G400 G) (t : Sym G τ) {p q : V} (hn : p ≠ q) (ha : ¬ G.Adj p q)
    (hp : τ p = p) (hq : τ q = q) : τ (cn G p q) = cn G p q := by
  rw [← cn_map h.mu t.inv t.adj hn ha, hp, hq]

/-- unjoined fixed points have equally many fixed neighbours -/
theorem dF_eq (h : G400 G) (t : Sym G τ) {p q : V} (hn : p ≠ q) (ha : ¬ G.Adj p q)
    (hp : τ p = p) (hq : τ q = q) : dF G τ p = dF G τ q := by
  have step : ∀ {p q : V}, p ≠ q → ¬ G.Adj p q → τ p = p → τ q = q → ∀ w, G.Adj p w → G.Adj q w →
      ∀ x ∈ (Fix τ).filter (fun x => x ∈ off G p w), x ≠ q ∧ ¬ G.Adj x q ∧
        cn G x q ∈ (Fix τ).filter (fun x => x ∈ off G q w) := by
    intro p q hn ha hp hq w h1 h2 x hx
    obtain ⟨hx0, hx⟩ := mem_filter.1 hx
    rw [mem_off] at hx
    have n1 : x ≠ q := fun e => ha (e ▸ hx.1)
    have n2 : ¬ G.Adj x q := fun e => hx.2.1 (h.mu.uq hn ha hx.1 e.symm h1 h2)
    have hs := cn_spec h.mu n1 n2
    refine ⟨n1, n2, mem_filter.2 ⟨mem_Fix.2 (cn_fix h t n1 n2 (mem_Fix.1 hx0) hq), mem_off.2
      ⟨hs.2, fun e => hx.2.2 (e ▸ hs.1).symm, fun e => ?_⟩⟩⟩
    have : p = cn G x q :=
      h.mu.uq hx.2.1 (fun e => hx.2.2 e.symm) hx.1.symm h1.symm hs.1 e
    exact ha (this ▸ hs.2).symm
  obtain ⟨w, ⟨h1, h2⟩, -⟩ := h.mu p q hn ha
  have hw : τ w = w := by
    have := cn_fix h t hn ha hp hq
    rwa [cn_eq h.mu hn ha h1 h2] at this
  rw [dF_split h t h1 hp hw, dF_split h t h2 hq hw]
  congr 1
  refine Finset.card_bij' (fun x _ => cn G x q) (fun y _ => cn G y p)
    (fun x hx => (step hn ha hp hq w h1 h2 x hx).2.2)
    (fun y hy => (step hn.symm (fun e => ha e.symm) hq hp w h2 h1 y hy).2.2) ?_ ?_
  · intro x hx
    have s := step hn ha hp hq w h1 h2 x hx
    have s' := step hn.symm (fun e => ha e.symm) hq hp w h2 h1 _ s.2.2
    exact cn_eq h.mu s'.1 s'.2.1 (cn_spec h.mu s.1 s.2.1).1.symm
      (mem_off.1 (mem_filter.1 hx).2).1
  · intro y hy
    have s := step hn.symm (fun e => ha e.symm) hq hp w h2 h1 y hy
    have s' := step hn ha hp hq w h1 h2 _ s.2.2
    exact cn_eq h.mu s'.1 s'.2.1 (cn_spec h.mu s.1 s.2.1).1.symm
      (mem_off.1 (mem_filter.1 hy).2).1

/-- counting the fixed points from one of them -/
theorem fix_count (h : G400 G) (t : Sym G τ) {p : V} (hp : τ p = p) :
    (Fix τ).card + 2 * dF G τ p = 1 + ∑ w ∈ (Fix τ).filter (fun x => G.Adj p x), dF G τ w := by
  have e1 : ∀ w ∈ (Fix τ).filter (fun x => G.Adj p x),
      dF G τ w = ((Fix τ).filter fun x => x ∈ off G w p).card + 3 := fun w hw =>
    dF_split h t (mem_filter.1 hw).2.symm (mem_Fix.1 (mem_filter.1 hw).1) hp
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have e2 : ((Fix τ).filter fun x => x ≠ p ∧ ¬ G.Adj p x).card =
      ∑ w ∈ (Fix τ).filter (fun x => G.Adj p x), ((Fix τ).filter fun x => x ∈ off G w p).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => cn G p x)
      (t := (Fix τ).filter (fun x => G.Adj p x))]
    · refine Finset.sum_congr rfl fun w hw => ?_
      congr 1; ext x
      simp only [mem_filter, mem_off]
      have hw' := (mem_filter.1 hw).2
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
        exact ⟨h1, (cn_spec h.mu h2.symm h3).2.symm, h2, h3⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨h1, h3, h4⟩, cn_eq h.mu h3.symm h4 hw' h2.symm⟩
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_Fix.2 (cn_fix h t h2.symm h3 hp (mem_Fix.1 h1)),
        (cn_spec h.mu h2.symm h3).1⟩
  rw [← e2]
  have e3 : Fix τ = insert p (((Fix τ).filter fun x => G.Adj p x) ∪
      ((Fix τ).filter fun x => x ≠ p ∧ ¬ G.Adj p x)) := by
    ext x
    simp only [mem_insert, mem_union, mem_filter]
    constructor
    · intro hx; tauto
    · rintro (rfl | hx | hx)
      · exact mem_Fix.2 hp
      · exact hx.1
      · exact hx.1
  have e4 : (Fix τ).card = dF G τ p + ((Fix τ).filter fun x => x ≠ p ∧ ¬ G.Adj p x).card + 1 := by
    conv_lhs => rw [e3]
    rw [card_insert_of_notMem, card_union_of_disjoint, dF]
    · rw [Finset.disjoint_left]; intro x h1 h2
      exact (mem_filter.1 h2).2.2 (mem_filter.1 h1).2
    · simp
  rw [e4, ← dF]; ring

/-- the fixed neighbours of a fixed point come in threes -/
theorem three_dvd (h : G400 G) (t : Sym G τ) {p : V} (hp : τ p = p) : 3 ∣ dF G τ p := by
  set S := (Fix τ).filter fun x => G.Adj p x with hS
  let L : V → Finset V := fun x => S.filter fun y => y = x ∨ G.Adj x y
  have hL : ∀ x ∈ S, ∀ y ∈ S, L x = L y ↔ x ∈ L y := by
    intro x hx y hy
    have px := (mem_filter.1 hx).2
    have py := (mem_filter.1 hy).2
    constructor
    · intro e; rw [← e]; exact mem_filter.2 ⟨hx, Or.inl rfl⟩
    · intro e
      rcases (mem_filter.1 e).2 with e | e
      · rw [e]
      · ext z
        simp only [L, mem_filter]
        refine and_congr_right fun hz => ?_
        have pz := (mem_filter.1 hz).2
        constructor
        · rintro (rfl | q)
          · exact Or.inr e
          · by_cases r : z = y
            · exact Or.inl r
            · exact Or.inr (h.mu.clique px py e.symm pz q (Ne.symm r))
        · rintro (rfl | q)
          · exact Or.inr e.symm
          · by_cases r : z = x
            · exact Or.inl r
            · exact Or.inr (h.mu.clique py px e pz q (Ne.symm r))
  have hc : ∀ y ∈ S, (L y).card = 3 := by
    intro y hy
    obtain ⟨y1, y2⟩ := mem_filter.1 hy
    have : L y = insert y (univ.filter fun x => G.Adj p x ∧ G.Adj y x) := by
      ext z
      simp only [L, hS, mem_filter, mem_insert, mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, q2⟩, q3 | q3⟩
        · exact Or.inl q3
        · exact Or.inr ⟨q2, q3⟩
      · rintro (rfl | q)
        · exact ⟨⟨y1, y2⟩, Or.inl rfl⟩
        · exact ⟨⟨mem_Fix.2 (line_full h t y2 hp (mem_Fix.1 y1) q.1 q.2), q.1⟩, Or.inr q.2⟩
    rw [this, card_insert_of_notMem (by simp), h.lam p y y2]
  change 3 ∣ S.card
  rw [Finset.card_eq_sum_card_image L S]
  refine Finset.dvd_sum fun b hb => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
  have : (S.filter fun x => L x = L y) = L y := by
    ext x
    rw [mem_filter]
    constructor
    · rintro ⟨q1, q2⟩; exact (hL x q1 y hy).1 q2
    · intro q; have q1 := (mem_filter.1 q).1; exact ⟨q1, (hL x q1 y hy).2 q⟩
  rw [this, hc y hy]

/-- either all fixed points have equally many fixed neighbours, or one is joined to all others -/
theorem regular_or_star (h : G400 G) (t : Sym G τ) :
    (∀ p q, τ p = p → τ q = q → dF G τ p = dF G τ q) ∨
    ∃ w, τ w = w ∧ ∀ x, τ x = x → x ≠ w → G.Adj w x := by
  by_contra hn
  push Not at hn
  obtain ⟨⟨p, q, hp, hq, hpq⟩, hs⟩ := hn
  obtain ⟨r, hr, r1, r2⟩ := hs p hp
  obtain ⟨r', hr', r1', r2'⟩ := hs q hq
  have e := dF_eq h t (Ne.symm r1) r2 hp hr
  have e' := dF_eq h t (Ne.symm r1') r2' hq hr'
  have adj : ∀ {x y}, τ x = x → τ y = y → dF G τ x ≠ dF G τ y → G.Adj x y := by
    intro x y hx hy hxy
    by_contra q
    exact hxy (dF_eq h t (fun e => hxy (e ▸ rfl)) q hx hy)
  have a1 := adj hp hq hpq
  have a2 := adj hr hq (by rw [← e]; exact hpq)
  have a3 := adj hp hr' (by rw [← e']; exact hpq)
  have a4 := adj hr hr' (by rw [← e, ← e']; exact hpq)
  exact r1' (h.mu.uq (Ne.symm r1) r2 a1 a2 a3 a4).symm

theorem fix_sq (h : G400 G) (t : Sym G τ) {p : V} (hp : τ p = p)
    (hr : ∀ p q, τ p = p → τ q = q → dF G τ p = dF G τ q) :
    (Fix τ).card + 2 * dF G τ p = 1 + dF G τ p * dF G τ p := by
  rw [fix_count h t hp, Finset.sum_congr rfl
    (fun w hw => hr w p (mem_Fix.1 (mem_filter.1 hw).1) hp), Finset.sum_const, smul_eq_mul, ← dF]

theorem star_deg {w : V} (hw : τ w = w) (hs : ∀ x, τ x = x → x ≠ w → G.Adj w x) :
    (Fix τ).card = dF G τ w + 1 := by
  have : Fix τ = insert w ((Fix τ).filter fun x => G.Adj w x) := by
    ext x
    simp only [mem_insert, mem_filter, mem_Fix]
    constructor
    · intro hx
      by_cases e : x = w
      · exact Or.inl e
      · exact Or.inr ⟨hx, hs x hx e⟩
    · rintro (rfl | hx)
      · exact hw
      · exact hx.1
  conv_lhs => rw [this]
  rw [card_insert_of_notMem (by simp), dF]

theorem dF_le (h : G400 G) (p : V) : dF G τ p ≤ 21 := by
  rw [← h.deg p]; exact Finset.card_le_card (Finset.filter_subset_filter _ (subset_univ _))

/-- **No vertex is joined to its image.** -/
theorem not_adj (h : G400 G) (t : Sym G τ) (u : V) : ¬ G.Adj u (τ u) := by
  intro hu
  have hf := fix_eighteen h t hu
  obtain ⟨p, hp⟩ : (Fix τ).Nonempty := by rw [← Finset.card_pos]; omega
  rw [mem_Fix] at hp
  rcases regular_or_star h t with hr | ⟨w, hw, hs⟩
  · have e := fix_sq h t hp hr
    have hle := dF_le (τ := τ) h p
    rw [hf] at e
    generalize dF G τ p = d at *
    interval_cases d <;> omega
  · have e := star_deg hw hs
    have := three_dvd h t hw
    omega

/-- each moved vertex has exactly one fixed neighbour -/
theorem moved_count (h : G400 G) (t : Sym G τ) :
    ∑ v ∈ Fix τ, (21 - dF G τ v) + (Fix τ).card = 400 := by
  have e1 : ∀ v ∈ Fix τ, 21 - dF G τ v =
      (Finset.bipartiteAbove (fun v x => G.Adj v x) (univ.filter fun x => ¬ τ x = x) v).card := by
    intro v _
    have := Finset.card_filter_add_card_filter_not
      (s := univ.filter fun x => G.Adj v x) (fun x => τ x = x)
    rw [h.deg v, Finset.filter_filter, Finset.filter_filter] at this
    have a1 : dF G τ v = (univ.filter fun x => G.Adj v x ∧ τ x = x).card := by
      rw [dF, Fix, Finset.filter_filter]; congr 1; ext x; simp [and_comm]
    have a2 : (Finset.bipartiteAbove (fun v x => G.Adj v x) (univ.filter fun x => ¬ τ x = x) v)
        = univ.filter fun x => G.Adj v x ∧ ¬ τ x = x := by
      rw [Finset.bipartiteAbove, Finset.filter_filter]; ext x; simp [and_comm]
    rw [a1, a2]; omega
  rw [Finset.sum_congr rfl e1, Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  have e2 : ∀ x ∈ univ.filter (fun x => ¬ τ x = x),
      (Finset.bipartiteBelow (fun v x => G.Adj v x) (Fix τ) x).card = 1 := by
    intro x hx
    have hx' : τ x ≠ x := (mem_filter.1 hx).2
    obtain ⟨c, ⟨h1, h2⟩, h3⟩ := h.mu x (τ x) (Ne.symm hx') (not_adj h t x)
    rw [Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext y
    simp only [Finset.bipartiteBelow, mem_filter, mem_Fix, mem_singleton]
    constructor
    · rintro ⟨y1, y2⟩
      refine h3 y ⟨y2.symm, ?_⟩
      have := t.adj _ _ y2; rw [y1] at this; exact this.symm
    · rintro rfl
      refine ⟨?_, h1.symm⟩
      have k1 := t.adj _ _ h1
      have k2 := t.adj _ _ h2
      rw [t.inv] at k2
      exact h3 _ ⟨k2, k1⟩
  rw [Finset.sum_congr rfl e2, ← Finset.card_eq_sum_ones]
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => τ x = x)
  rw [card_univ, h.card] at this
  rw [Fix]; omega

theorem trivial_of_G400 (h : G400 G) (t : Sym G τ) : ∀ v, τ v = v := by
  by_contra hn
  push Not at hn
  obtain ⟨u, hu⟩ := hn
  have hlt : (Fix τ).card < 400 := by
    rw [← h.card, ← card_univ]
    exact Finset.card_lt_card ⟨subset_univ _, fun q => hu (mem_Fix.1 (q (mem_univ u)))⟩
  have hm := moved_count h t
  have hev := fix_even h t
  obtain ⟨p, hp⟩ : (Fix τ).Nonempty := by
    by_contra e; rw [Finset.not_nonempty_iff_eq_empty] at e; rw [e] at hm; simp at hm
  rw [mem_Fix] at hp
  rcases regular_or_star h t with hr | ⟨w, hw, hs⟩
  · have e := fix_sq h t hp hr
    have hle := dF_le (τ := τ) h p
    rw [Finset.sum_congr rfl (fun v hv => by rw [hr v p (mem_Fix.1 hv) hp]), Finset.sum_const,
      smul_eq_mul] at hm
    generalize dF G τ p = d at *
    generalize (Fix τ).card = f at *
    interval_cases d <;> omega
  · have e := star_deg hw hs
    have hle := dF_le (τ := τ) h w
    have h3 : ∀ q ∈ (Fix τ).erase w, 21 - dF G τ q = 18 := by
      intro q hq
      obtain ⟨q1, q2⟩ := Finset.mem_erase.1 hq
      rw [mem_Fix] at q2
      have hwq := hs q q2 q1
      rw [dF_split h t hwq.symm q2 hw]
      have : ((Fix τ).filter fun x => x ∈ off G q w) = ∅ := by
        ext x
        simp only [mem_filter, mem_Fix, mem_off, Finset.notMem_empty, iff_false]
        rintro ⟨x1, _, x3, x4⟩
        exact x4 (hs x x1 x3)
      rw [this]; simp
    rw [← Finset.add_sum_erase _ _ (mem_Fix.2 hw), Finset.sum_congr rfl h3, Finset.sum_const,
      smul_eq_mul, Finset.card_erase_of_mem (mem_Fix.2 hw)] at hm
    have h21 : dF G τ w = 21 := by omega
    have full : ∀ x, G.Adj w x → τ x = x := by
      have : ((Fix τ).filter fun x => G.Adj w x) = univ.filter fun x => G.Adj w x :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter _ (subset_univ _))
          (by rw [h.deg w]; exact h21.ge)
      intro x hx
      have q : x ∈ univ.filter fun x => G.Adj w x := by simp [hx]
      rw [← this] at q
      exact mem_Fix.1 (mem_filter.1 q).1
    obtain ⟨a, ha⟩ : (univ.filter fun x => G.Adj w x).Nonempty := by
      rw [← Finset.card_pos, h.deg]; norm_num
    have ha : G.Adj w a := (mem_filter.1 ha).2
    obtain ⟨b, c, hbc, hset⟩ := Finset.card_eq_two.1 (h.lam _ _ ha)
    have hb : G.Adj w b ∧ G.Adj a b := by
      have : b ∈ univ.filter fun x => G.Adj w x ∧ G.Adj a x := by rw [hset]; simp
      simpa using this
    have hc : G.Adj w c ∧ G.Adj a c := by
      have : c ∈ univ.filter fun x => G.Adj w x ∧ G.Adj a x := by rw [hset]; simp
      simpa using this
    have hbc' : G.Adj b c := h.mu.clique ha hb.1 hb.2 hc.1 hc.2 hbc
    have nf : ∀ p q, G.Adj w p → G.Adj w q → G.Adj p q → ∀ x ∈ off G p q, τ x ≠ x := by
      intro p q k1 k2 k3 x hx e
      rw [mem_off] at hx
      have hxw : x ≠ w := fun r => hx.2.2 (r ▸ k2.symm)
      exact hx.2.2 (h.mu.clique k1 k2 k3 (hs x e hxw) hx.1 hx.2.1.symm)
    have := eight_dvd h.mu t.inv t.adj hb.2 hc.2 hbc' (full a ha) (full b hb.1) (full c hc.1)
      (nf a b ha hb.1 hb.2) (nf b a hb.1 ha hb.2.symm) (nf c a hc.1 ha hc.2.symm)
    rw [grid_card h hb.2] at this
    omega

omit [DecidableEq V] in
theorem g400_of_isSRG (h : G.IsSRGWith 400 21 2 1) : G400 G where
  mu := by
    intro v w hn ha
    have := h.of_not_adj hn ha
    obtain ⟨⟨c, hc⟩, hu⟩ := Fintype.card_eq_one_iff.1 this
    refine ⟨c, hc, fun y hy => ?_⟩
    exact congrArg Subtype.val (hu ⟨y, hy⟩)
  card := h.card
  deg := by
    intro a
    have := h.regular a
    rw [← this, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext x; simp
  lam := by
    intro a b hab
    have := h.of_adj a b hab
    rw [← this, ← Set.toFinset_card]
    congr 1; ext x; simp [SimpleGraph.mem_commonNeighbors]

/-- **A strongly regular graph with parameters (400,21,2,1) has no symmetry of order two.** -/
theorem no_involution (h : G.IsSRGWith 400 21 2 1) (φ : G ≃g G) (hφ : ∀ v, φ (φ v) = v) :
    ∀ v, φ v = v :=
  trivial_of_G400 (τ := φ) (g400_of_isSRG h) ⟨hφ, fun _ _ e => φ.map_adj_iff.2 e⟩

/-- its symmetry group has odd order -/
theorem aut_card_odd (h : G.IsSRGWith 400 21 2 1) : Odd (Nat.card (G ≃g G)) := by
  have : Finite (G ≃g G) := Finite.of_injective (fun φ => (φ : V → V)) DFunLike.coe_injective
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro hd
  obtain ⟨φ, hφ⟩ := exists_prime_orderOf_dvd_card' 2 hd
  have h2 : φ * φ = 1 := by rw [← sq, ← hφ]; exact pow_orderOf_eq_one φ
  have h1 : φ = 1 := by
    ext v; exact no_involution h φ (fun v => by
      have := congrArg (fun ψ : G ≃g G => ψ v) h2; exact this) v
  rw [h1, orderOf_one] at hφ
  omega

/-- the graph does not look the same from every vertex -/
theorem not_vertex_transitive (h : G.IsSRGWith 400 21 2 1) :
    ¬ ∀ v w : V, ∃ φ : G ≃g G, φ v = w := by
  intro ht
  have : Finite (G ≃g G) := Finite.of_injective (fun φ => (φ : V → V)) DFunLike.coe_injective
  have : Nonempty V := Fintype.card_pos_iff.1 (by rw [h.card]; norm_num)
  let v : V := Classical.arbitrary V
  let _ : MulAction (G ≃g G) V :=
    { smul := fun φ x => φ x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have horb : MulAction.orbit (G ≃g G) v = Set.univ :=
    Set.eq_univ_of_forall fun w => (ht v w)
  have h1 := Subgroup.index_dvd_card (MulAction.stabilizer (G ≃g G) v)
  rw [MulAction.index_stabilizer, horb, Set.ncard_univ, Nat.card_eq_fintype_card, h.card] at h1
  have h2 := aut_card_odd h
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd] at h2
  exact h2 (Dvd.dvd.trans (by norm_num) h1)

end MuOneGraph
