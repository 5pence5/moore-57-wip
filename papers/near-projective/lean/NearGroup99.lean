import NearProjective

/-!
# A family of permutations that nearly multiplies like a group

`near_group`: `f : L → Perm L` with `f (f x y) = f x * f y` at nearly all points, distinct members
nearly disjoint, nearly commutative. Then nearly all of `L` embeds in an abelian group of nearly the
same size.
-/

open Finset

universe u

namespace NearProjective

variable {L : Type u} [Fintype L] [DecidableEq L]

lemma D_inv (p q : Equiv.Perm L) : D p⁻¹ q⁻¹ = D p q := by
  have h := D_left (p * q⁻¹) p⁻¹ q⁻¹
  rw [← D_left p p⁻¹ q⁻¹, ← D_right q, mul_inv_cancel, one_mul, inv_mul_cancel_right, D_comm]

/-- error of the product of `x` and `y` -/
def ee (f : L → Equiv.Perm L) (x y : L) : ℕ := D (f x * f y) (f (f x y))

/-- a family that multiplies nearly like a group -/
structure NearFam (f : L → Equiv.Perm L) (e : L) (Gd : L → Prop) [DecidablePred Gd] : Prop where
  ge : Gd e
  fe : f e = 1
  left : ∀ x, Gd x → 100 * ∑ z, ee f x z ≤ Fintype.card L ^ 2
  right : ∀ x, Gd x → 100 * ∑ z, ee f z x ≤ Fintype.card L ^ 2
  sep : ∀ x y, Gd x → Gd y → x ≠ y → 99 * Fintype.card L ≤ 100 * D (f x) (f y)
  few : 100 * #{x | ¬ Gd x} ≤ Fintype.card L
  comm : ∀ x, Gd x → 100 * #{y | f x y ≠ f y x} ≤ Fintype.card L

variable {f : L → Equiv.Perm L} {e : L} {Gd : L → Prop} [DecidablePred Gd]

lemma near_shift (x y z : L) :
    D (f x * (f y)⁻¹) (f (f x z) * (f (f y z))⁻¹) ≤ ee f x z + ee f y z := by
  have t := D_mul (f x * f z) (f (f x z)) (f y * f z)⁻¹ (f (f y z))⁻¹
  rw [D_inv] at t
  have : f x * f z * (f y * f z)⁻¹ = f x * (f y)⁻¹ := by group
  rwa [this] at t

lemma sum_perm (p : Equiv.Perm L) (F : L → ℕ) : ∑ z, F (p z) = ∑ z, F z := Equiv.sum_comp p F

lemma card_perm_bad (p : Equiv.Perm L) (B : L → Prop) [DecidablePred B] :
    #{z | B (p z)} = #{z | B z} := by
  rw [card_filter, card_filter]; exact Equiv.sum_comp p (fun z => if B z then 1 else 0)

/-- choose a shift with four small errors and good results -/
lemma pick (h : NearFam f e Gd) {x y x' y' : L} (hx : Gd x) (hy : Gd y) (hx' : Gd x') (hy' : Gd y')
    (p : Equiv.Perm L) :
    ∃ z, Gd (f x z) ∧ Gd (f y z) ∧ Gd (f x' (p z)) ∧ Gd (f y' (p z)) ∧
      24 * (ee f x z + ee f y z + (ee f x' (p z) + ee f y' (p z))) ≤ Fintype.card L := by
  classical
  set m := Fintype.card L with hm
  have hm0 : 0 < m := Fintype.card_pos_iff.2 ⟨e⟩
  let S : Finset L := {z | (Gd (f x z) ∧ Gd (f y z)) ∧ (Gd (f x' (p z)) ∧ Gd (f y' (p z)))}
  let B : Finset L := {x | ¬ Gd x}
  have hSc : #Sᶜ ≤ 4 * #B := by
    have hsub : Sᶜ ⊆ (({z | ¬ Gd (f x z)} : Finset L) ∪ ({z | ¬ Gd (f y z)} : Finset L)) ∪
        (({z | ¬ Gd ((f x' * p) z)} : Finset L) ∪ ({z | ¬ Gd ((f y' * p) z)} : Finset L)) := by
      intro z; simp only [S, mem_compl, mem_filter, mem_univ, true_and, mem_union]
      change ¬ _ → _ ∨ (¬ Gd (f x' (p z)) ∨ ¬ Gd (f y' (p z))); tauto
    have h1 := card_le_card hsub
    have h2 := card_union_le (({z | ¬ Gd (f x z)} : Finset L) ∪ ({z | ¬ Gd (f y z)} : Finset L))
      (({z | ¬ Gd ((f x' * p) z)} : Finset L) ∪ ({z | ¬ Gd ((f y' * p) z)} : Finset L))
    have h3 := card_union_le ({z | ¬ Gd (f x z)} : Finset L) ({z | ¬ Gd (f y z)} : Finset L)
    have h4 := card_union_le ({z | ¬ Gd ((f x' * p) z)} : Finset L)
      ({z | ¬ Gd ((f y' * p) z)} : Finset L)
    rw [card_perm_bad (f x) (fun u => ¬ Gd u), card_perm_bad (f y) (fun u => ¬ Gd u)] at h3
    rw [card_perm_bad (f x' * p) (fun u => ¬ Gd u), card_perm_bad (f y' * p) (fun u => ¬ Gd u)] at h4
    change _ ≤ 4 * #({x | ¬ Gd x} : Finset L)
    omega
  have hS : #S + #Sᶜ = m := card_add_card_compl S
  have hB : 100 * #B ≤ m := h.few
  have hs : 24 * ∑ z ∈ S, (ee f x z + ee f y z + (ee f x' (p z) + ee f y' (p z))) ≤ #S * m := by
    have h1 := sum_le_sum_of_subset (f := fun z =>
      ee f x z + ee f y z + (ee f x' (p z) + ee f y' (p z))) (subset_univ S)
    have h2 : ∑ z, (ee f x z + ee f y z + (ee f x' (p z) + ee f y' (p z))) =
        ∑ z, ee f x z + ∑ z, ee f y z + (∑ z, ee f x' z + ∑ z, ee f y' z) := by
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_perm p (fun u => ee f x' u),
        sum_perm p (fun u => ee f y' u)]
    have a1 := h.left x hx; have a2 := h.left y hy
    have a3 := h.left x' hx'; have a4 := h.left y' hy'
    rw [← hm] at a1 a2 a3 a4
    have h4 : 96 * m ≤ 100 * #S := by omega
    nlinarith
  have hne : S.Nonempty := by rw [← card_pos]; omega
  obtain ⟨z, hz, hE⟩ := exists_le_of_sum S _ 24 m hne hs
  have hz' := (mem_filter.1 hz).2
  exact ⟨z, hz'.1.1, hz'.1.2, hz'.2.1, hz'.2.2, hE⟩

lemma dich99 (h : NearFam f e Gd) {x y x' y' : L} (hx : Gd x) (hy : Gd y) (hx' : Gd x')
    (hy' : Gd y') :
    24 * D (f x * (f y)⁻¹) (f x' * (f y')⁻¹) ≤ Fintype.card L ∨
    94 * Fintype.card L ≤ 100 * D (f x * (f y)⁻¹) (f x' * (f y')⁻¹) := by
  set m := Fintype.card L with hm
  obtain ⟨z, g1, g2, g3, g4, hE⟩ := pick h hx hy hx' hy' ((f x')⁻¹ * f x)
  set z' := ((f x')⁻¹ * f x) z with hz'
  have hzz : f x' z' = f x z := by simp [hz']
  have a1 := near_shift (f := f) x y z
  have a2 := near_shift (f := f) x' y' z'
  rw [hzz] at a2
  have b := D_left (f (f x z)) (f (f y z))⁻¹ (f (f y' z'))⁻¹
  rw [D_inv] at b
  have t1 := D_tri (f x * (f y)⁻¹) (f (f x z) * (f (f y z))⁻¹) (f x' * (f y')⁻¹)
  have t2 := D_tri (f (f x z) * (f (f y z))⁻¹) (f (f x z) * (f (f y' z'))⁻¹) (f x' * (f y')⁻¹)
  have t3 := D_tri (f (f x z) * (f (f y z))⁻¹) (f x * (f y)⁻¹) (f (f x z) * (f (f y' z'))⁻¹)
  have t4 := D_tri (f x * (f y)⁻¹) (f x' * (f y')⁻¹) (f (f x z) * (f (f y' z'))⁻¹)
  have c1 := D_comm (f x * (f y)⁻¹) (f (f x z) * (f (f y z))⁻¹)
  have c2 := D_comm (f x' * (f y')⁻¹) (f (f x z) * (f (f y' z'))⁻¹)
  by_cases hu : f y z = f y' z'
  · left
    have b1 : D (f (f y z)) (f (f y' z')) = 0 := by rw [hu, D_self]
    omega
  · right; have := h.sep _ _ g2 g4 hu; rw [← hm] at this; omega

lemma prod99 (h : NearFam f e Gd) {x y x' y' : L} (hx : Gd x) (hy : Gd y) (hx' : Gd x')
    (hy' : Gd y') : ∃ a b, Gd a ∧ Gd b ∧
      24 * D (f x * (f y)⁻¹ * (f x' * (f y')⁻¹)) (f a * (f b)⁻¹) ≤ Fintype.card L := by
  obtain ⟨z, g1, g2, g3, g4, hE⟩ := pick h hx hy hx' hy' ((f x')⁻¹ * f y)
  set z' := ((f x')⁻¹ * f y) z with hz'
  have hzz : f x' z' = f y z := by simp [hz']
  refine ⟨f x z, f y' z', g1, g4, ?_⟩
  have a1 := near_shift (f := f) x y z
  have a2 := near_shift (f := f) x' y' z'
  rw [hzz] at a2
  have t := D_mul (f x * (f y)⁻¹) (f (f x z) * (f (f y z))⁻¹) (f x' * (f y')⁻¹)
    (f (f y z) * (f (f y' z'))⁻¹)
  have : f (f x z) * (f (f y z))⁻¹ * (f (f y z) * (f (f y' z'))⁻¹) =
      f (f x z) * (f (f y' z'))⁻¹ := by group
  rw [this] at t
  omega

/-- pairs of good elements -/
def PP (Gd : L → Prop) := {p : L × L // Gd p.1 ∧ Gd p.2}

/-- the permutation of a pair -/
def qq (f : L → Equiv.Perm L) (p : PP Gd) : Equiv.Perm L := f p.1.1 * (f p.1.2)⁻¹

/-- near equality -/
def st99 (h : NearFam f e Gd) : Setoid (PP Gd) where
  r p q := 24 * D (qq f p) (qq f q) ≤ Fintype.card L
  iseqv := ⟨fun p => by simp [D_self], fun {p q} H => by rwa [D_comm], fun {p q r} H K => by
    have := D_tri (qq f p) (qq f q) (qq f r)
    have h0 : 0 < Fintype.card L := Fintype.card_pos_iff.2 ⟨e⟩
    rcases dich99 h p.2.1 p.2.2 r.2.1 r.2.2 with H' | H'
    · exact H'
    · change 94 * _ ≤ 100 * D (qq f p) (qq f r) at H'
      omega⟩

theorem near_group (h : NearFam f e Gd) :
    ∃ (Q : Type u) (_ : CommGroup Q) (_ : Fintype Q) (φ : {x // Gd x} → Q),
      Function.Injective φ ∧
      (∀ a b : {x // Gd x}, ∀ hg : Gd (f a b), 2 * ee f a b < Fintype.card L →
        φ ⟨_, hg⟩ = φ a * φ b) ∧
      (∃ k, Fintype.card Q ≤ Fintype.card L + k ∧
        Fintype.card L ^ 2 * k ≤ 5 * ∑ x, ∑ y, ee f x y) := by
  classical
  set m := Fintype.card L with hm
  have hm0 : 0 < m := Fintype.card_pos_iff.2 ⟨e⟩
  let _ := st99 h
  let Q := Quotient (st99 h)
  let σ : Q → Equiv.Perm L := fun q => qq f q.out
  have hσ : ∀ p : PP Gd, 24 * D (σ ⟦p⟧) (qq f p) ≤ m := fun p =>
    Quotient.exact (Quotient.out_eq ⟦p⟧)
  have rel : ∀ p q : PP Gd, 100 * D (qq f p) (qq f q) < 94 * m → (⟦p⟧ : Q) = ⟦q⟧ := by
    intro p q H
    refine Quotient.sound ?_
    rcases dich99 h p.2.1 p.2.2 q.2.1 q.2.2 with H' | H'
    · exact H'
    · change 94 * m ≤ 100 * D (qq f p) (qq f q) at H'; omega
  have hσ1 : ∀ c d : Q, 100 * D (σ c) (σ d) < 94 * m → c = d := by
    intro c d H
    rw [← Quotient.out_eq c, ← Quotient.out_eq d]; exact rel _ _ H
  obtain ⟨G, hG⟩ := exists_group σ (m / 12) (fun c d H => hσ1 c d (by omega))
    (fun c d => by
      obtain ⟨a, b, ha, hb, H⟩ := prod99 h c.out.2.1 c.out.2.2 d.out.2.1 d.out.2.2
      refine ⟨⟦⟨(a, b), ha, hb⟩⟧, ?_⟩
      have t := D_tri (σ c * σ d) (f a * (f b)⁻¹) (σ ⟦⟨(a, b), ha, hb⟩⟧)
      have t2 := hσ ⟨(a, b), ha, hb⟩
      rw [D_comm] at t2
      change 24 * D (f a * (f b)⁻¹) _ ≤ m at t2
      change 24 * D (σ c * σ d) _ ≤ m at H
      omega)
    ⟨⟦⟨(e, e), h.ge, h.ge⟩⟧, by
      have := hσ ⟨(e, e), h.ge, h.ge⟩
      rw [D_comm]
      have h2 : qq f (⟨(e, e), h.ge, h.ge⟩ : PP Gd) = 1 := mul_inv_cancel _
      rw [h2] at this; omega⟩
    (fun c => by
      refine ⟨⟦⟨(c.out.1.2, c.out.1.1), c.out.2.2, c.out.2.1⟩⟧, ?_⟩
      have := hσ ⟨(c.out.1.2, c.out.1.1), c.out.2.2, c.out.2.1⟩
      have h2 : qq f (⟨(c.out.1.2, c.out.1.1), c.out.2.2, c.out.2.1⟩ : PP Gd) * σ c = 1 := by
        change f c.out.1.2 * (f c.out.1.1)⁻¹ * (f c.out.1.1 * (f c.out.1.2)⁻¹) = 1
        group
      rw [← h2, D_right]; omega)
  let _ := G
  have hG' : ∀ c d : Q, D (σ c * σ d) (σ (c * d)) ≤ m / 12 := hG
  have : Finite (PP Gd) := inferInstanceAs (Finite {p : L × L // Gd p.1 ∧ Gd p.2})
  have : Finite Q := Quotient.finite _
  let _ : Fintype Q := Fintype.ofFinite Q
  let φ : {x // Gd x} → Q := fun x => ⟦⟨(x.1, e), x.2, h.ge⟩⟧
  have hφ : ∀ x, 24 * D (σ (φ x)) (f x.1) ≤ m := fun x => by
    have := hσ ⟨(x.1, e), x.2, h.ge⟩
    have h2 : qq f (⟨(x.1, e), x.2, h.ge⟩ : PP Gd) = f x.1 := by
      change f x.1 * (f e)⁻¹ = _; rw [h.fe]; simp
    rwa [h2] at this
  -- products of images
  have near : ∀ a b : {x // Gd x}, 12 * D (σ (φ a * φ b)) (f a.1 * f b.1) ≤ 2 * m := fun a b => by
    have t1 := D_tri (σ (φ a * φ b)) (σ (φ a) * σ (φ b)) (f a.1 * f b.1)
    have t3 := D_mul (σ (φ a)) (f a.1) (σ (φ b)) (f b.1)
    have t5 := hφ a; have t6 := hφ b; have t7 := hG' (φ a) (φ b)
    rw [D_comm] at t7
    omega
  have hres : ∀ a b : {x // Gd x}, ∀ hg : Gd (f a b), 2 * ee f a b < m →
      φ ⟨_, hg⟩ = φ a * φ b := fun a b hg hE => by
    apply hσ1
    have t1 := D_tri (σ (φ ⟨_, hg⟩)) (f (f a b)) (σ (φ a * φ b))
    have t2 := D_tri (f (f a b)) (f a.1 * f b.1) (σ (φ a * φ b))
    have t3 := hφ ⟨_, hg⟩
    have t4 := near a b
    rw [D_comm] at t4
    have c : D (f (f a b)) (f a.1 * f b.1) = ee f a b := D_comm _ _
    change 24 * D _ (f (f a b)) ≤ m at t3
    omega
  have hφi : Function.Injective φ := fun a b hab => by
    by_contra hne
    have h1 := h.sep a.1 b.1 a.2 b.2 (fun hh => hne (Subtype.ext hh))
    have t := D_tri (f a.1) (σ (φ a)) (f b.1)
    have t5 := hφ a; have t6 := hφ b
    rw [D_comm] at t5; rw [hab] at t t5
    omega
  have hdiv : ∀ a b : {x // Gd x}, ⟦⟨(a.1, b.1), a.2, b.2⟩⟧ * φ b = φ a := fun a b => by
    apply hσ1
    have t1 := D_tri (σ (⟦⟨(a.1, b.1), a.2, b.2⟩⟧ * φ b)) (σ ⟦⟨(a.1, b.1), a.2, b.2⟩⟧ * σ (φ b))
      (σ (φ a))
    have t2 := D_tri (σ ⟦⟨(a.1, b.1), a.2, b.2⟩⟧ * σ (φ b)) (f a.1 * (f b.1)⁻¹ * f b.1) (σ (φ a))
    have t3 := D_mul (σ ⟦⟨(a.1, b.1), a.2, b.2⟩⟧) (f a.1 * (f b.1)⁻¹) (σ (φ b)) (f b.1)
    have t4 := hσ ⟨(a.1, b.1), a.2, b.2⟩
    have t5 := hφ a; have t6 := hφ b; have t7 := hG' ⟦⟨(a.1, b.1), a.2, b.2⟩⟧ (φ b)
    rw [D_comm] at t5 t7
    rw [inv_mul_cancel_right] at t2 t3
    change 24 * D _ (f a.1 * (f b.1)⁻¹) ≤ m at t4
    omega
  set X := Fintype.card {x // Gd x} with hXd
  set β := #({x | ¬ Gd x} : Finset L) with hβ
  have hX : X + β = m := by
    rw [hXd, Fintype.card_subtype, hm, ← card_univ,
      ← card_filter_add_card_filter_not (s := univ) Gd]
  have hb : 100 * β ≤ m := h.few
  have big : ∀ E : L → ℕ, 50 * ∑ z, E z ≤ m ^ 2 → 20 * #{z | 2 * m ≤ 5 * E z} ≤ m := by
    intro E hE
    have h1 : #{z | 2 * m ≤ 5 * E z} * (2 * m) ≤ 5 * ∑ z, E z := by
      rw [← smul_eq_mul, ← sum_const, mul_sum]
      exact (sum_le_sum fun z hz => (mem_filter.1 hz).2).trans
        (sum_le_sum_of_subset (subset_univ _))
    have : (20 * #{z | 2 * m ≤ 5 * E z}) * m ≤ m * m := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hm0
  have rep : ∀ q : Q, 92 * m ≤ 100 * #{p : {x // Gd x} × {x // Gd x} | q * φ p.2 = φ p.1} := by
    intro q
    obtain ⟨⟨⟨x, y⟩, hx, hy⟩, rfl⟩ := Quotient.exists_rep q
    change Gd x at hx; change Gd y at hy
    let B1 : Finset L := {z | 2 * m ≤ 5 * (ee f x z + ee f y z)}
    have hB1 : 20 * #B1 ≤ m := by
      apply big
      rw [sum_add_distrib]
      have := h.left x hx; have := h.left y hy
      rw [← hm] at *; omega
    let S : Finset L := {z | (Gd (f x z) ∧ Gd (f y z)) ∧ 5 * (ee f x z + ee f y z) < 2 * m}
    have hSc : #Sᶜ ≤ 2 * β + #B1 := by
      have hsub : Sᶜ ⊆ (({z | ¬ Gd (f x z)} : Finset L) ∪ ({z | ¬ Gd (f y z)} : Finset L)) ∪ B1 := by
        intro z
        simp only [S, B1, mem_compl, mem_filter, mem_univ, true_and, mem_union, ← not_lt]
        tauto
      have h1 := card_le_card hsub
      have h2 := card_union_le (({z | ¬ Gd (f x z)} : Finset L) ∪ ({z | ¬ Gd (f y z)} : Finset L)) B1
      have h3 := card_union_le ({z | ¬ Gd (f x z)} : Finset L) ({z | ¬ Gd (f y z)} : Finset L)
      rw [card_perm_bad (f x) (fun u => ¬ Gd u), card_perm_bad (f y) (fun u => ¬ Gd u)] at h3
      omega
    have hS : #S + #Sᶜ = m := card_add_card_compl S
    have hle : #S ≤ #{p : {x // Gd x} × {x // Gd x} |
        (⟦⟨(x, y), hx, hy⟩⟧ : Q) * φ p.2 = φ p.1} := by
      rw [← Fintype.card_coe S]
      refine card_le_card_of_injOn (s := (univ : Finset S)) (fun z =>
        (⟨f x z.1, (mem_filter.1 z.2).2.1.1⟩, ⟨f y z.1, (mem_filter.1 z.2).2.1.2⟩)) ?_ ?_
      · intro z _
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        rw [← hdiv ⟨f x z.1, (mem_filter.1 z.2).2.1.1⟩ ⟨f y z.1, (mem_filter.1 z.2).2.1.2⟩]
        congr 1
        apply rel
        have n2 := near_shift (f := f) x y z.1
        have := (mem_filter.1 z.2).2.2
        change 100 * D (f x * (f y)⁻¹) (f (f x z.1) * (f (f y z.1))⁻¹) < 94 * m
        omega
      · intro z _ z' _ hh
        exact Subtype.ext ((f x).injective (congrArg (fun p => p.1.1) hh))
    omega
  have hQ : 23 * Fintype.card Q ≤ 25 * m := by
    have h1 : ∑ q : Q, #{p : {x // Gd x} × {x // Gd x} | q * φ p.2 = φ p.1} ≤ X * X := by
      rw [hXd, ← Fintype.card_prod, ← card_univ]
      rw [card_eq_sum_card_fiberwise (f := fun p : {x // Gd x} × {x // Gd x} => φ p.1 * (φ p.2)⁻¹)
        (t := univ) (fun p _ => mem_univ _)]
      refine le_of_eq (sum_congr rfl fun q _ => ?_)
      congr 1; ext p; simp only [mem_filter, mem_univ, true_and]
      rw [mul_inv_eq_iff_eq_mul]; exact eq_comm
    have h2 : Fintype.card Q * (92 * m) ≤ 100 * (X * X) := by
      refine le_trans ?_ (Nat.mul_le_mul_left 100 h1)
      rw [mul_sum, ← smul_eq_mul (Fintype.card Q), ← card_univ, ← sum_const]
      exact sum_le_sum fun q _ => rep q
    have h3 : X * X ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    have h4 : (23 * Fintype.card Q) * m ≤ (25 * m) * m := by nlinarith
    exact Nat.le_of_mul_le_mul_right h4 hm0
  have cen : ∀ x g, φ x * g = g * φ x := by
    intro x
    let B1 : Finset L := {y | 2 * m ≤ 5 * (ee f x.1 y + ee f y x.1)}
    have hB : 20 * #B1 ≤ m := by
      apply big
      rw [sum_add_distrib]; have := h.left x.1 x.2; have := h.right x.1 x.2
      rw [← hm] at *; omega
    let B2 : Finset L := {y | f x.1 y ≠ f y x.1}
    have hB2 : 100 * #B2 ≤ m := h.comm x.1 x.2
    let B3 : Finset L := {y | ¬ Gd (f x.1 y)}
    have hB3 : #B3 = β := card_perm_bad (f x.1) (fun u => ¬ Gd u)
    have hc : X ≤ Nat.card (Subgroup.centralizer {φ x}) + (#B1 + #B2 + #B3) := by
      let S : Finset {x // Gd x} := {y | y.1 ∉ B1 ∪ B2 ∪ B3}
      have h1 : #S + #Sᶜ = X := card_add_card_compl S
      have h2 : #Sᶜ ≤ #(B1 ∪ B2 ∪ B3) :=
        card_le_card_of_injOn (fun y => y.1) (fun y hy => by
          by_contra hn
          exact (mem_compl.1 hy) (mem_filter.2 ⟨mem_univ _, hn⟩)) Subtype.val_injective.injOn
      have h3 := card_union_le (B1 ∪ B2) B3
      have h3' := card_union_le B1 B2
      have h4 : #S ≤ Nat.card (Subgroup.centralizer {φ x}) := by
        rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
        refine Nat.card_le_card_of_injective (fun y : S => (⟨φ y.1, ?_⟩ :
          Subgroup.centralizer {φ x})) ?_
        · rw [Subgroup.mem_centralizer_singleton_iff]
          change φ _ * φ _ = φ _ * φ _
          have hy := (mem_filter.1 y.2).2
          simp only [mem_union, not_or] at hy
          obtain ⟨⟨y1, y2⟩, y3⟩ := hy
          have y1' : 5 * (ee f x.1 y.1.1 + ee f y.1.1 x.1) < 2 * m := by
            by_contra hx; exact y1 (mem_filter.2 ⟨mem_univ _, not_lt.1 hx⟩)
          have y2' : f x.1 y.1.1 = f y.1.1 x.1 := by
            by_contra hx; exact y2 (mem_filter.2 ⟨mem_univ _, hx⟩)
          have y3' : Gd (f x.1 y.1.1) := by
            by_contra hx; exact y3 (mem_filter.2 ⟨mem_univ _, hx⟩)
          have y4 : Gd (f y.1.1 x.1) := y2' ▸ y3'
          have r1 := hres x y.1 y3' (by omega)
          have r2 := hres y.1 x y4 (by omega)
          have r3 : φ ⟨_, y3'⟩ = φ ⟨_, y4⟩ := congrArg φ (Subtype.ext y2')
          first
            | exact (r2.symm.trans r3.symm).trans r1
            | exact (r1.symm.trans r3).trans r2
        · intro y y' hh
          exact Subtype.ext (hφi (congrArg Subtype.val hh))
      omega
    have ht : Subgroup.centralizer {φ x} = ⊤ := by
      apply top_of_card
      rw [Nat.card_eq_fintype_card]; omega
    intro g
    have : g ∈ Subgroup.centralizer {φ x} := by rw [ht]; trivial
    have h9 : g * φ x = φ x * g := Subgroup.mem_centralizer_singleton_iff.1 this
    exact h9.symm
  have hcomm : ∀ a b : Q, a * b = b * a := by
    intro a b
    have hpos : 0 < #{p : {x // Gd x} × {x // Gd x} | a * φ p.2 = φ p.1} := by
      have := rep a; omega
    obtain ⟨p, hp⟩ := card_pos.1 hpos
    have hp' : a * φ p.2 = φ p.1 := (mem_filter.1 hp).2
    have ha : a = φ p.1 * (φ p.2)⁻¹ := by rw [← hp']; group
    have c1 : Commute (φ p.1) b := cen p.1 b
    have c2 : Commute (φ p.2)⁻¹ b := (show Commute (φ p.2) b from cen p.2 b).inv_left
    rw [ha]; exact c1.mul_left c2
  let M : Finset Q := {g | ∀ a b, φ a * φ b = g → m ≤ 4 * ee f a.1 b.1}
  have hM : Fintype.card Q ≤ m + #M := by
    have h1 : #M + #Mᶜ = Fintype.card Q := card_add_card_compl M
    have h2 : #Mᶜ ≤ m := by
      have hex : ∀ g : Q, g ∉ M → ∃ u, 12 * D (σ g) (f u) < 5 * m := by
        intro g hg
        simp only [M, mem_filter, mem_univ, true_and, not_forall, not_le] at hg
        obtain ⟨a, b, hab, hE⟩ := hg
        refine ⟨f a.1 b.1, ?_⟩
        have t := D_tri (σ g) (f a.1 * f b.1) (f (f a.1 b.1))
        have t4 := near a b
        rw [hab] at t4
        change 4 * D (f a.1 * f b.1) (f (f a.1 b.1)) < m at hE
        omega
      have : Nonempty L := ⟨e⟩
      choose! u hu using hex
      rw [hm, ← card_univ (α := L)]
      refine card_le_card_of_injOn u (fun _ _ => mem_univ _) ?_
      intro g hg g' hg' hh
      have hg1 := hu g (by simpa using hg)
      have hg2 := hu g' (by simpa using hg')
      apply hσ1
      have t := D_tri (σ g) (f (u g)) (σ g')
      rw [hh, D_comm (f (u g'))] at t
      rw [hh] at hg1
      omega
    omega
  have hMT : m ^ 2 * #M ≤ 5 * ∑ x, ∑ y, ee f x y := by
    let φe : {x // Gd x} ↪ Q := ⟨φ, hφi⟩
    have cnt : ∀ g : Q, 2 * X ≤ Fintype.card Q +
        #{p : {x // Gd x} × {x // Gd x} | φ p.1 * φ p.2 = g} := by
      intro g
      let A : Finset Q := univ.map φe
      let A' : Finset Q := univ.image (fun b => g * (φ b)⁻¹)
      have hA : #A = X := by rw [card_map, card_univ]
      have hA' : #A' = X := by
        rw [card_image_of_injective _ (fun a b hh => hφi (inv_injective (mul_left_cancel hh))),
          card_univ]
      have h1 := card_union_add_card_inter A A'
      have h2 : #(A ∪ A') ≤ Fintype.card Q := card_le_univ _
      have h3 : #(A ∩ A') ≤ #{p : {x // Gd x} × {x // Gd x} | φ p.1 * φ p.2 = g} := by
        refine card_le_card_of_surjOn (fun p => φ p.1) ?_
        intro c hc
        have hc' := mem_inter.1 hc
        obtain ⟨a, -, ha⟩ := mem_map.1 hc'.1
        obtain ⟨b, -, hb'⟩ := mem_image.1 hc'.2
        refine ⟨(a, b), ?_, ha⟩
        have ha' : φ a = c := ha
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        rw [ha', ← hb']; group
      omega
    have h1 : ∑ g ∈ M, ∑ p : {x // Gd x} × {x // Gd x} with φ p.1 * φ p.2 = g,
        4 * ee f p.1.1 p.2.1 ≤ 4 * ∑ x, ∑ y, ee f x y := by
      have h2 : ∑ g ∈ M, ∑ p : {x // Gd x} × {x // Gd x} with φ p.1 * φ p.2 = g,
          4 * ee f p.1.1 p.2.1 ≤ ∑ p : {x // Gd x} × {x // Gd x}, 4 * ee f p.1.1 p.2.1 := by
        rw [← sum_fiberwise univ (fun p : {x // Gd x} × {x // Gd x} => φ p.1 * φ p.2)]
        exact sum_le_sum_of_subset (subset_univ M)
      refine h2.trans ?_
      rw [← mul_sum]
      refine Nat.mul_le_mul_left _ ?_
      rw [← Fintype.sum_prod_type' (f := fun x y => ee f x y)]
      have hinj : Function.Injective
          (fun p : {x // Gd x} × {x // Gd x} => ((p.1.1, p.2.1) : L × L)) := by
        intro p q hh
        simp only [Prod.mk.injEq] at hh
        exact Prod.ext (Subtype.ext hh.1) (Subtype.ext hh.2)
      rw [← sum_image (s := univ) (f := fun p : L × L => ee f p.1 p.2)
        (g := fun p : {x // Gd x} × {x // Gd x} => ((p.1.1, p.2.1) : L × L)) hinj.injOn]
      exact sum_le_sum_of_subset (subset_univ _)
    have h3 : ∀ g ∈ M, 4 * m ^ 2 ≤ 5 * ∑ p : {x // Gd x} × {x // Gd x}
        with φ p.1 * φ p.2 = g, 4 * ee f p.1.1 p.2.1 := by
      intro g hg
      have h4 : #{p : {x // Gd x} × {x // Gd x} | φ p.1 * φ p.2 = g} * m ≤
          ∑ p : {x // Gd x} × {x // Gd x} with φ p.1 * φ p.2 = g,
            4 * ee f p.1.1 p.2.1 := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun p hp => (mem_filter.1 hg).2 p.1 p.2 (mem_filter.1 hp).2
      have h5 := cnt g
      have h6 : 4 * m ≤ 5 * #{p : {x // Gd x} × {x // Gd x} | φ p.1 * φ p.2 = g} := by omega
      nlinarith
    have h7 := sum_le_sum h3
    rw [sum_const, smul_eq_mul, ← mul_sum] at h7
    nlinarith
  exact ⟨Q, { G with mul_comm := hcomm }, inferInstance, φ, hφi, hres, #M, hM, hMT⟩

end NearProjective
