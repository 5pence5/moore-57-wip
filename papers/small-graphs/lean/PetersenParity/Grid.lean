import PetersenParity.Graph
import PetersenParity.Shared
/-! # The grid of an edge, and `c(u,v) = q_u q_v` -/
set_option linter.unusedSectionVars false
namespace PetersenParity
open Equiv Equiv.Perm
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
namespace Moore
variable (hG : Moore G k)
include hG

/-- The neighbours of `v` other than `u`, listed. -/
theorem exists_side {n : ℕ} (hk : k = 2 * n + 1) {u v : V} (h : G.Adj u v) :
    Nonempty (Fin (2 * n) ≃ {x // G.Adj v x ∧ x ≠ u}) := by
  refine ⟨(Fintype.equivFinOfCardEq ?_).symm⟩
  rw [Fintype.card_subtype]
  have h1 : ({x | G.Adj v x ∧ x ≠ u} : Finset V) = (G.neighborFinset v).erase u := by
    ext x; simp [and_comm]
  rw [h1, Finset.card_erase_of_mem (by simpa using h.symm), G.card_neighborFinset_eq_degree,
    hG.regular v, hk]; rfl

/-- The grid of an edge `uv`: rows are the other neighbours of `u`, columns those of `v`. -/
structure Grid {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (_hG : Moore G k) (u v : V)
    (K : Type*) where
  row : K ≃ {x // G.Adj u x ∧ x ≠ v}
  col : K ≃ {x // G.Adj v x ∧ x ≠ u}
  uv : G.Adj u v

variable {hG} in
def Grid.swap {u v : V} {K : Type*} (E : Grid hG u v K) : Grid hG v u K := ⟨E.col, E.row, E.uv.symm⟩

section
variable {hG} {u v : V} {K : Type*} (E : Grid hG u v K)

theorem Grid.row_far (a x : K) : Far G (E.row a).1 (E.col x).1 := by
  have ha := (E.row a).2; have hx := (E.col x).2; have huv := E.uv
  constructor
  · intro e; rw [e] at ha; exact hG.tri huv hx.1 ha.1.symm
  · intro e
    have := hG.uniq (w := u) (w' := (E.col x).1) ha.2 ha.1 huv e.symm hx.1.symm
    exact hx.2 this.symm

/-- the grid vertex in row `a` and column `x` -/
noncomputable def Grid.z (a x : K) : V := hG.cn (E.row a).1 (E.col x).1

theorem Grid.z_row (a x : K) : G.Adj (E.z a x) (E.row a).1 := (hG.cn_spec (E.row_far a x)).1
theorem Grid.z_col (a x : K) : G.Adj (E.z a x) (E.col x).1 := (hG.cn_spec (E.row_far a x)).2

theorem Grid.z_far_u (a x : K) : Far G u (E.z a x) := by
  have ha := (E.row a).2; have hx := (E.col x).2; have huv := E.uv
  have h1 := E.z_row a x; have h2 := E.z_col a x
  refine hG.far ?_ ha.1.symm h1.symm
  rintro e; rw [← e] at h2; exact hG.tri huv hx.1 h2.symm

theorem Grid.z_far_v (a x : K) : Far G v (E.z a x) := by
  have ha := (E.row a).2; have hx := (E.col x).2; have huv := E.uv
  have h1 := E.z_row a x; have h2 := E.z_col a x
  refine hG.far ?_ hx.1.symm h2.symm
  rintro e; rw [← e] at h1; exact hG.tri huv h1 ha.1.symm

theorem Grid.col_inj {y x x' : K} {w : V} (hw : Far G v w) (h1 : G.Adj w (E.col x).1)
    (h2 : G.Adj w (E.col x').1) : x = x' :=
  E.col.injective (Subtype.ext (hG.uniq hw.1 (E.col x).2.1.symm h1.symm (E.col x').2.1.symm h2.symm))

theorem Grid.row_inj {a a' : K} {w : V} (hw : Far G u w) (h1 : G.Adj w (E.row a).1)
    (h2 : G.Adj w (E.row a').1) : a = a' :=
  E.row.injective (Subtype.ext (hG.uniq hw.1 (E.row a).2.1.symm h1.symm (E.row a').2.1.symm h2.symm))

/-- every vertex far from both ends is a grid vertex -/
theorem Grid.exists_z {w : V} (h1 : Far G u w) (h2 : Far G v w) : ∃ a x, E.z a x = w := by
  have c1 := hG.cn_spec h1; have c2 := hG.cn_spec h2
  obtain ⟨a, ha⟩ := E.row.surjective ⟨hG.cn u w, c1.1.symm, fun e => h2.2 (e ▸ c1.2)⟩
  obtain ⟨x, hx⟩ := E.col.surjective ⟨hG.cn v w, c2.1.symm, fun e => h1.2 (e ▸ c2.2)⟩
  exact ⟨a, x, hG.cn_eq (E.row_far a x).1 (by rw [ha]; exact c1.2.symm) (by rw [hx]; exact c2.2.symm)⟩

theorem Grid.z_inj {a x b y : K} (h : E.z a x = E.z b y) : a = b ∧ x = y :=
  ⟨E.row_inj (E.z_far_u a x) (E.z_row a x) (h ▸ E.z_row b y),
   E.col_inj (y := x) (E.z_far_v a x) (E.z_col a x) (h ▸ E.z_col b y)⟩

theorem Grid.adj_ne {a x b y : K} (h : G.Adj (E.z a x) (E.z b y)) : a ≠ b ∧ x ≠ y := by
  constructor
  · rintro rfl; exact hG.tri h (E.z_row a y) (E.z_row a x).symm
  · rintro rfl; exact hG.tri h (E.z_col b x) (E.z_col a x).symm

/-- a grid vertex has a neighbour in every other row -/
theorem Grid.exists_adj {a b : K} (x : K) (hab : a ≠ b) : ∃ y, G.Adj (E.z a x) (E.z b y) := by
  have hb := (E.row b).2
  have hfar : Far G (E.z a x) (E.row b).1 := by
    constructor
    · intro e; exact (E.z_far_u a x).2 (by rw [e]; exact hb.1)
    · intro e; exact hab (E.row_inj (E.z_far_u a x) (E.z_row a x) e)
  have hc := hG.cn_spec hfar
  have hu : Far G u (hG.cn (E.z a x) (E.row b).1) := by
    refine hG.far ?_ hb.1.symm hc.2.symm
    intro e; rw [← e] at hc; exact (E.z_far_u a x).2 hc.1
  have hv : Far G v (hG.cn (E.z a x) (E.row b).1) := by
    constructor
    · intro e; rw [← e] at hc; exact (E.z_far_v a x).2 hc.1
    · intro e
      exact hb.2 (hG.uniq hu.1 hb.1.symm hc.2.symm E.uv.symm e)
  obtain ⟨b', y, hy⟩ := E.exists_z hu hv
  have : b' = b := E.row_inj hu (hy ▸ E.z_row b' y) hc.2
  subst this
  exact ⟨y, by rw [hy]; exact hc.1.symm⟩

theorem Grid.adj_col {a b x y y' : K} (h : G.Adj (E.z a x) (E.z b y))
    (h' : G.Adj (E.z a x) (E.z b y')) : y = y' := by
  have hne : E.z a x ≠ (E.row b).1 := by
    intro e; exact (E.z_far_u a x).2 (by rw [e]; exact (E.row b).2.1)
  exact (E.z_inj (hG.uniq hne h.symm (E.z_row b y) h'.symm (E.z_row b y'))).2

theorem Grid.z_swap (a x : K) : E.swap.z x a = E.z a x :=
  hG.cn_eq (E.row_far a x).1.symm (E.z_col a x) (E.z_row a x)

theorem Grid.adj_row {a b b' x y : K} (h : G.Adj (E.z a x) (E.z b y))
    (h' : G.Adj (E.z a x) (E.z b' y)) : b = b' :=
  E.swap.adj_col (a := x) (x := a) (b := y) (by simpa [E.z_swap] using h) (by simpa [E.z_swap] using h')

/-- Involutive return maps make the grid symmetric in the two columns. -/
theorem Grid.adj_symm (hI : InvolutiveAt G u v) {a x b y : K} (h : G.Adj (E.z a x) (E.z b y)) :
    G.Adj (E.z a y) (E.z b x) := by
  have hab := (E.adj_ne h).1
  obtain ⟨t, ht⟩ := E.exists_adj y hab
  have hx := (E.col x).2; have hy := (E.col y).2
  have := hI (E.row a).1 (E.row b).1 (E.col x).1 (E.z a x) (E.z b y) (E.col y).1 (E.z a y)
    (E.z b t) E.uv (E.row a).2.1 (E.row b).2.1 (E.row a).2.2.symm (E.row b).2.2.symm
    (fun e => hab (E.row.injective (Subtype.ext e))) hx.1 (E.z_row a x).symm (E.z_row b y).symm
    hy.1 (E.z_row a y).symm (E.z_row b t).symm hx.2 (E.z_col a x).symm h (E.z_col b y)
    (E.z_col a y).symm ht
  have : t = x := E.col_inj (y := x) (E.z_far_v b t) (E.z_col b t) this
  rwa [this] at ht

open Classical in
/-- column of the neighbour in row `b` of the grid vertex `(a,x)`; `x` itself if `a = b` -/
noncomputable def Grid.m (a b x : K) : K := if h : a ≠ b then (E.exists_adj x h).choose else x

theorem Grid.m_adj {a b : K} (x : K) (h : a ≠ b) : G.Adj (E.z a x) (E.z b (E.m a b x)) := by
  rw [Grid.m, dite_eq_left h]; exact (E.exists_adj x h).choose_spec

theorem Grid.m_self (a x : K) : E.m a a x = x := by simp [Grid.m]

theorem Grid.m_eq {a b x y : K} (h : G.Adj (E.z a x) (E.z b y)) : E.m a b x = y :=
  E.adj_col (E.m_adj x (E.adj_ne h).1) h

/-- the row permutation at a grid vertex, as a permutation of the index set -/
theorem Grid.row_bij [Finite K] (a x : K) : Function.Bijective (fun b => E.m a b x) := by
  rw [← Finite.injective_iff_bijective]
  intro b b' h
  simp only at h
  by_cases hb : a = b
  · subst hb
    by_contra hb'
    have := (E.adj_ne (E.m_adj x hb')).2
    rw [m_self] at h; exact this h
  · by_cases hb' : a = b'
    · subst hb'
      have := (E.adj_ne (E.m_adj x hb)).2
      rw [m_self] at h; exact absurd h.symm this
    · exact E.adj_row (E.m_adj x hb) (h ▸ E.m_adj x hb')

noncomputable def Grid.θ [Finite K] (a x : K) : Perm K := Equiv.ofBijective _ (E.row_bij a x)

theorem Grid.θ_apply [Finite K] (a x b : K) : E.θ a x b = E.m a b x := rfl

/-- All neighbours of `u`, with `v` listed as `none`. -/
noncomputable def Grid.allRow [DecidableEq K] : Option K ≃ Nb G u where
  toFun := fun o => o.elim ⟨v, E.uv⟩ (fun a => ⟨(E.row a).1, (E.row a).2.1⟩)
  invFun := fun x => if h : x.1 = v then none else some (E.row.symm ⟨x.1, x.2, h⟩)
  left_inv := by
    rintro (_ | a)
    · simp
    · simp [(E.row a).2.2]
  right_inv := by
    rintro ⟨x, hx⟩
    by_cases h : x = v
    · subst h; simp
    · simp [h]

/-- The transports at a grid vertex compose to the row permutation, up to one transposition. -/
theorem Grid.sign_pair [Fintype K] [DecidableEq K] : ∃ C : ℤˣ, ∀ a x,
    hG.s v (E.z a x) * hG.s u (E.z a x) = C * sign (E.θ a x) := by
  let eu := E.allRow
  let ev := E.swap.allRow
  let t : Option K ≃ Fin k := ev.trans (hG.fr v).symm
  let D : Perm (Option K) := (eu.trans (hG.fr u).symm).trans t.symm
  refine ⟨- sign D, fun a x => ?_⟩
  have h1 := E.z_far_v a x
  have h2 := E.z_far_u a x
  rw [hG.s_symm u, hG.s_far h1, hG.s_far h2.symm, ← sg_trans]
  set γ := (hG.β v (E.z a x) h1).trans (hG.β (E.z a x) u h2.symm) with hγ
  let g : Perm (Option K) := (ev.trans γ).trans eu.symm
  have e1 : hG.sg γ = sign g * sign D := by
    rw [mul_comm, ← Perm.sign_mul, sg, ← sign_permCongr t]
    congr 1
    ext1 i
    simp [t, D, g, Equiv.permCongr_apply]
  have hg : ∀ o o' y, (y : V) = hG.tr (E.z a x) (ev o).1 → hG.tr u y = (eu o').1 → g o = o' := by
    intro o o' y h h'
    show eu.symm (γ (ev o)) = o'
    rw [Equiv.symm_apply_eq]
    apply Subtype.ext
    rw [← h', h]; rfl
  have g0 : g none = some a := by
    refine hg _ _ (E.row a).1 ?_ ?_
    · exact (hG.tr_eq h2.1 (E.row a).2.1.symm (E.z_row a x).symm).symm
    · exact hG.tr_self (E.row a).2.1.symm
  have g1 : g (some x) = none := by
    refine hg _ _ (E.col x).1 ?_ ?_
    · exact (hG.tr_self (E.z_col a x).symm).symm
    · exact hG.tr_eq (E.col x).2.2 (E.col x).2.1 E.uv.symm
  have g2 : ∀ b, a ≠ b → g (some (E.m a b x)) = some b := by
    intro b hb
    have hm := E.m_adj x hb
    refine hg _ _ (E.z b (E.m a b x)) ?_ ?_
    · refine (hG.tr_eq ?_ (E.z_col b _) hm.symm).symm
      intro e
      exact h1.2 (by rw [← e]; exact (E.col _).2.1)
    · exact hG.tr_eq (E.z_far_u b _).1.symm (E.z_row b _).symm (E.row b).2.1.symm
  have e2 : (optionCongr (E.θ a x)).trans g = Equiv.swap none (some a) := by
    ext1 o
    rcases o with _ | b
    · simp [g0]
    · by_cases hb : a = b
      · subst hb; simp [θ_apply, m_self, g1]
      · simp [θ_apply, g2 b hb, swap_apply_of_ne_of_ne, Ne.symm hb]
  have e3 : sign g * sign (E.θ a x) = -1 := by
    have := congrArg sign e2
    rw [sign_trans, optionCongr_sign, sign_swap (by simp)] at this
    exact this
  have e4 : sign g = - sign (E.θ a x) := by
    have := congrArg (· * sign (E.θ a x)) e3
    simpa [mul_assoc] using this
  rw [e1, e4, mul_comm]; simp
end

/-- `q_u` is a product over the grid and one factor `g`. -/
theorem q_split {u v : V} {K : Type*} [Fintype K] (E : Grid hG u v K) :
    hG.q v = (∏ a, ∏ x, hG.s v (E.z a x)) * hG.g u v := by
  rw [q, g, ← Finset.prod_filter_mul_prod_filter_not _ (fun z => Far G u z)]
  congr 1
  · rw [← Fintype.prod_prod_type']
    symm
    refine Finset.prod_bij (fun p _ => E.z p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨a, x⟩ _; simpa using ⟨E.z_far_v a x, E.z_far_u a x⟩
    · rintro ⟨a, x⟩ _ ⟨b, y⟩ _ h
      obtain ⟨rfl, rfl⟩ := E.z_inj h; rfl
    · intro w hw
      rw [Finset.mem_filter, Finset.mem_filter] at hw
      obtain ⟨a, x, h⟩ := E.exists_z hw.2 hw.1.2
      exact ⟨(a, x), Finset.mem_univ _, h⟩
    · intros; rfl
  · refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1.1.symm⟩
      by_contra h3
      exact h2 ⟨by rintro rfl; exact h1.2 E.uv.symm, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hG.far h2.symm E.uv h1, fun h => h.2 h1⟩

/-- **Proposition 4.4.** `g_u(v) g_v(u) = q_u q_v` if the claws centred at `u` containing `v`
have involutive return maps. -/
theorem shared {n : ℕ} (hk : k = 2 * n + 1) {u v : V} (hI : InvolutiveAt G u v) (h : G.Adj u v) :
    hG.g u v * hG.g v u = hG.q u * hG.q v := by
  obtain ⟨row⟩ := hG.exists_side hk h.symm
  obtain ⟨col⟩ := hG.exists_side hk h
  let E : Grid hG u v (Fin (2 * n)) := ⟨row, col, h⟩
  obtain ⟨C, hC⟩ := E.sign_pair
  have hinv : ∀ a b x, E.m a b (E.m a b x) = x := by
    intro a b x
    by_cases hab : a = b
    · subst hab; rw [E.m_self, E.m_self]
    · exact E.m_eq (E.adj_symm hI (E.m_adj x hab))
  have hrows := prod_rows (n := n) (by simp)
    (fun a b => Function.Involutive.toPerm (E.m a b) (hinv a b)) E.θ
    (fun _ _ _ => rfl)
    (by
      intro a b
      ext1 x
      show E.m a b x = E.m b a x
      by_cases hab : a = b
      · subst hab; rfl
      · exact (E.m_eq (E.adj_symm hI (E.m_adj x hab)).symm).symm)
    (by intro a; ext1 x; exact E.m_self a x)
    (fun a b x => hinv a b x)
    (by intro a b x hab e; exact (E.adj_ne (E.m_adj x hab)).2 e.symm)
  have hY : (∏ a, ∏ x, hG.s v (E.z a x)) * (∏ a, ∏ x, hG.s u (E.z a x)) = 1 := by
    simp only [← Finset.prod_mul_distrib, hC]
    simp only [Finset.prod_mul_distrib, hrows]
    simp [pow_mul]
  have h1 := hG.q_split E
  have h2 := hG.q_split E.swap
  have h3 : (∏ a, ∏ x, hG.s u (E.swap.z a x)) = ∏ a, ∏ x, hG.s u (E.z a x) := by
    rw [Finset.prod_comm]; simp only [E.z_swap]
  rw [h3] at h2
  rw [h1, h2]
  calc _ = ((∏ a, ∏ x, hG.s v (E.z a x)) * (∏ a, ∏ x, hG.s u (E.z a x))) *
        (hG.g u v * hG.g v u) := by rw [hY, one_mul]
    _ = _ := by ac_rfl

end Moore
end PetersenParity
