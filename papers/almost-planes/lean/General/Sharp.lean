import General.Plane

/-!
# The bound `2n` is attained in every projective plane

Exchange two incidences of a projective plane: `p` on `a` and `q` on `b` become `p` on `b` and `q` on
`a`. The wrong points are those on exactly one of `a`, `b`, and the wrong lines are those through
exactly one of `p`, `q`. There are `2n` of each.
-/

namespace General
open Finset Classical

set_option linter.unusedSectionVars false

variable {P Λ : Type*} [Fintype P] [Fintype Λ] {I : P → Λ → Prop} {n : ℕ}

/-- change the four incidences between `p`, `q` and `a`, `b` -/
def swap (I : P → Λ → Prop) (p q : P) (a b : Λ) (x : P) (β : Λ) : Prop :=
  if (x = p ∨ x = q) ∧ (β = a ∨ β = b) then ¬ I x β else I x β

/-- `1` at `p`, `-1` at `q` -/
noncomputable def dd {X : Type*} (p q x : X) : ℤ := (if x = p then 1 else 0) - if x = q then 1 else 0

lemma sum_dd {X : Type*} [Fintype X] (p q : X) (f : X → ℤ) : ∑ x, dd p q x * f x = f p - f q := by
  simp [dd, sub_mul, sum_sub_distrib]

/-- the two exchanged incidences -/
structure Cross (I : P → Λ → Prop) (p q : P) (a b : Λ) : Prop where
  pa : I p a
  qb : I q b
  pb : ¬ I p b
  qa : ¬ I q a

lemma Cross.flip {p q : P} {a b : Λ} (c : Cross I p q a b) :
    Cross (fun β x => I x β) a b p q := ⟨c.pa, c.qb, c.qa, c.pb⟩

lemma swap_flip (p q : P) (a b : Λ) :
    swap (fun β x => I x β) a b p q = fun β x => swap I p q a b x β := by
  funext β x; simp only [swap, and_comm]

lemma Cross.b_swap {p q : P} {a b' : Λ} (c : Cross I p q a b') (x : P) (β : Λ) :
    b (swap I p q a b') x β = b I x β - dd p q x * dd a b' β := by
  have h1 : p ≠ q := fun e => c.qa (e ▸ c.pa)
  have h2 : a ≠ b' := fun e => c.pb (e ▸ c.pa)
  have := c.pa; have := c.qb; have := c.pb; have := c.qa
  unfold b swap dd
  by_cases x1 : x = p <;> by_cases x2 : x = q <;> by_cases y1 : β = a <;> by_cases y2 : β = b' <;>
    simp_all

lemma Cross.rows {p q : P} {a b' : Λ} (c : Cross I p q a b') (h : ∀ x, #{β | I x β} = n + 1)
    (x : P) : #{β | swap I p q a b' x β} = n + 1 := by
  have h1 : ∑ β, b (swap I p q a b') x β = n + 1 := by
    simp_rw [c.b_swap, sum_sub_distrib, ← mul_sum]
    have h2 := sum_dd a b' fun _ => 1
    simp only [mul_one, sub_self] at h2
    rw [h2, mul_zero, sub_zero]; unfold b; rw [sum_boole, h]; push_cast; rfl
  unfold b at h1; rw [sum_boole] at h1; exact_mod_cast h1

lemma Cross.reg {p q : P} {a b' : Λ} (c : Cross I p q a b') (h : Reg I n) :
    Reg (swap I p q a b') n :=
  ⟨h.cP, h.cL, c.rows h.rP, by
    have := c.flip.rows h.rL
    rwa [swap_flip] at this⟩

/-- the error after the exchange -/
lemma Cross.M_swap {p q : P} {a b' : Λ} (c : Cross I p q a b') (h0 : ∀ x y, M I n x y = 0)
    (x y : P) : M (swap I p q a b') n x y = 2 * (dd p q x * dd p q y)
      - dd p q x * (b I y a - b I y b') - dd p q y * (b I x a - b I x b') := by
  have h2 : a ≠ b' := fun e => c.pb (e ▸ c.pa)
  have e : ∑ β, b (swap I p q a b') x β * b (swap I p q a b') y β
      = ∑ β, b I x β * b I y β - dd p q x * ∑ β, dd a b' β * b I y β
        - dd p q y * ∑ β, dd a b' β * b I x β
        + dd p q x * dd p q y * ∑ β, dd a b' β * dd a b' β := by
    simp_rw [c.b_swap, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun β _ => by ring
  have h3 := h0 x y
  unfold M at h3 ⊢
  have h4 : dd a b' a - dd a b' b' = 2 := by simp [dd, h2, h2.symm]
  rw [e, sum_dd, sum_dd, sum_dd, h4]
  linear_combination h3

/-- everything is right -/
def IsPlane (I : P → Λ → Prop) (n : ℕ) : Prop :=
  Reg I n ∧ (∀ x y, x ≠ y → #{β | I x β ∧ I y β} = 1) ∧ ∀ β γ, β ≠ γ → #{x | I x β ∧ I x γ} = 1

lemma IsPlane.flip (h : IsPlane I n) : IsPlane (fun β x => I x β) n := ⟨h.1.flip, h.2.2, h.2.1⟩

lemma IsPlane.M0 (h : IsPlane I n) (x y : P) : M I n x y = 0 := by
  by_cases e : x = y
  · rw [e, h.1.M_self]
  · rw [M_ne e, h.2.1 x y e]; simp

lemma IsPlane.one_line (h : IsPlane I n) {a b' : Λ} (hab : a ≠ b') :
    #{x | I x a ∧ ¬ I x b'} = n := by
  have h1 := card_filter_add_card_filter_not (s := ({x | I x a} : Finset P)) fun x => I x b'
  rw [filter_filter, filter_filter, h.2.2 a b' hab, h.1.rL] at h1
  lia

lemma Cross.WP_card {p q : P} {a b' : Λ} (c : Cross I p q a b') (h : IsPlane I n) (hn : 2 ≤ n) :
    #(WP (swap I p q a b')) = 2 * n := by
  have h1 : p ≠ q := fun e => c.qa (e ▸ c.pa)
  have h2 : a ≠ b' := fun e => c.pb (e ▸ c.pa)
  have hpa := c.pa; have hqb := c.qb; have hpb := c.pb; have hqa := c.qa
  have e : WP (swap I p q a b') = ({x | I x a ∧ ¬ I x b'} : Finset P) ∪ ({x | I x b' ∧ ¬ I x a} : Finset P) := by
    -- another point on `a` only
    have k1 : 1 < #({x | I x a ∧ ¬ I x b'} : Finset P) := by rw [h.one_line h2]; lia
    obtain ⟨z, hz, hzp⟩ := exists_mem_ne k1 p
    simp only [mem_filter, mem_univ, true_and] at hz
    have hzq : z ≠ q := fun e => hqa (e ▸ hz.1)
    ext x
    rw [(c.reg h.1).mem_WP]
    simp_rw [c.M_swap h.M0]
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases x1 : x = p
    · subst x1
      exact iff_of_true ⟨z, by simp [dd, b, h1, hz, hzp, hzq]⟩ (Or.inl ⟨hpa, hpb⟩)
    by_cases x2 : x = q
    · subst x2
      exact iff_of_true ⟨z, by simp [dd, b, x1, hz, hzp, hzq]⟩ (Or.inr ⟨hqb, hqa⟩)
    have hx : dd p q x = 0 := by simp [dd, x1, x2]
    simp only [hx, zero_mul, mul_zero, sub_zero, zero_sub]
    constructor
    · rintro ⟨y, hy⟩
      by_contra c
      apply hy
      by_cases u : I x a <;> by_cases v : I x b' <;> simp_all [b]
    · intro hx
      refine ⟨p, ?_⟩
      rcases hx with hx | hx <;> simp [dd, b, h1, hx]
  rw [e, card_union_of_disjoint, h.one_line h2, h.one_line h2.symm]
  · ring
  · rw [disjoint_left]; intro x hx hy; simp_all

/-- **One exchange spoils exactly `2n` points and `2n` lines.** -/
theorem exchange {p q : P} {a b' : Λ} (c : Cross I p q a b') (h : IsPlane I n) (hn : 2 ≤ n) :
    Reg (swap I p q a b') n ∧ #(WP (swap I p q a b')) = 2 * n ∧ #(WL (swap I p q a b')) = 2 * n := by
  refine ⟨c.reg h.1, c.WP_card h hn, ?_⟩
  have := c.flip.WP_card h.flip hn
  rwa [swap_flip, WP_flip] at this

/-- Every projective plane has two incidences that can be exchanged. -/
theorem exists_cross (h : IsPlane I n) (hn : 2 ≤ n) : ∃ p q a b', Cross I p q a b' := by
  have : 0 < Fintype.card Λ := by rw [h.1.cL]; positivity
  have h2 : 1 < Fintype.card Λ := by rw [h.1.cL]; nlinarith
  obtain ⟨a, b', hab⟩ := Fintype.one_lt_card_iff.1 h2
  have k1 : 0 < #({x | I x a ∧ ¬ I x b'} : Finset P) := by rw [h.one_line hab]; lia
  have k2 : 0 < #({x | I x b' ∧ ¬ I x a} : Finset P) := by rw [h.one_line hab.symm]; lia
  obtain ⟨p, hp⟩ := card_pos.1 k1
  obtain ⟨q, hq⟩ := card_pos.1 k2
  simp only [mem_filter, mem_univ, true_and] at hp hq
  exact ⟨p, q, a, b', hp.1, hq.1, hp.2, hq.2⟩

/-- **`2n` is best possible** whenever a projective plane of order `n ≥ 2` exists. -/
theorem sharp (h : IsPlane I n) (hn : 2 ≤ n) :
    ∃ I' : P → Λ → Prop, Reg I' n ∧ #(WP I') = 2 * n ∧ #(WL I') = 2 * n := by
  obtain ⟨p, q, a, b', c⟩ := exists_cross h hn
  exact ⟨_, exchange c h hn⟩

end General
