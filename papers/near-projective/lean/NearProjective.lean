import Mathlib

/-!
# Steiner loops that are nearly associative

Main theorem `near_power_of_two`: in a Steiner loop with `m` elements (a Steiner triple system on
`m - 1` points plus an identity), let `T` be the number of triples with `(xy)z ≠ x(yz)`.
Then some power of two `2^n` satisfies `m^2 * |m - 2^n| ≤ 192 * T`.
-/

open Finset

universe u

namespace NearProjective

/-! ### Distance between permutations -/
section Dist
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- number of points at which two permutations differ -/
def D (p q : Equiv.Perm L) : ℕ := #{z | p z ≠ q z}

lemma D_self (p : Equiv.Perm L) : D p p = 0 := by simp [D]
lemma D_comm (p q : Equiv.Perm L) : D p q = D q p := by
  unfold D; congr 1; ext z; simp [ne_comm]
lemma D_tri (p q r : Equiv.Perm L) : D p r ≤ D p q + D q r := by
  unfold D
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z; simp only [mem_filter, mem_univ, true_and, mem_union]
  intro h; by_contra h'; push Not at h'; exact h (h'.1.trans h'.2)
lemma D_left (r p q : Equiv.Perm L) : D (r * p) (r * q) = D p q := by
  unfold D; congr 1; ext z; simp
lemma D_right (r p q : Equiv.Perm L) : D (p * r) (q * r) = D p q := by
  unfold D
  rw [card_filter, card_filter]
  exact Equiv.sum_comp r (fun z => if p z ≠ q z then 1 else 0)
lemma D_mul (p p' q q' : Equiv.Perm L) : D (p * q) (p' * q') ≤ D p p' + D q q' := by
  have := D_tri (p * q) (p' * q) (p' * q')
  rw [D_right, D_left] at this; exact this
end Dist

/-! ### A separated set of permutations that is nearly closed is a group -/
section Build
variable {L Q : Type*} [Fintype L] [DecidableEq L]

/-- the group carried by a separated, nearly closed family -/
theorem exists_group (σ : Q → Equiv.Perm L) (δ : ℕ)
    (sep : ∀ c d, D (σ c) (σ d) ≤ 4 * δ → c = d)
    (hm : ∀ c d, ∃ r, D (σ c * σ d) (σ r) ≤ δ)
    (ho : ∃ o, D 1 (σ o) ≤ δ)
    (hi : ∀ c, ∃ r, D (σ r * σ c) 1 ≤ δ) :
    ∃ G : Group Q, ∀ c d : Q, D (σ c * σ d) (σ (G.mul c d)) ≤ δ := by
  choose mu hmu using hm
  obtain ⟨o, ho⟩ := ho
  choose iv hiv using hi
  let _ : Mul Q := ⟨mu⟩
  let _ : One Q := ⟨o⟩
  let _ : Inv Q := ⟨iv⟩
  have hmu' : ∀ c d : Q, D (σ c * σ d) (σ (c * d)) ≤ δ := hmu
  have ho' : D 1 (σ (1 : Q)) ≤ δ := ho
  have hiv' : ∀ c : Q, D (σ c⁻¹ * σ c) 1 ≤ δ := hiv
  refine ⟨Group.ofLeftAxioms ?_ ?_ ?_, hmu⟩
  · intro a b c
    apply sep
    have h1 := hmu' (a * b) c
    have h2 := D_right (σ c) (σ a * σ b) (σ (a * b))
    have h3 := hmu' a b
    have h4 := hmu' a (b * c)
    have h5 := D_left (σ a) (σ b * σ c) (σ (b * c))
    have h6 := hmu' b c
    rw [← mul_assoc] at h5
    have t1 := D_tri (σ (a * b * c)) (σ (a * b) * σ c) (σ (a * (b * c)))
    have t2 := D_tri (σ (a * b) * σ c) (σ a * σ b * σ c) (σ (a * (b * c)))
    have t3 := D_tri (σ a * σ b * σ c) (σ a * σ (b * c)) (σ (a * (b * c)))
    rw [D_comm (σ (a * b * c)) (σ (a * b) * σ c)] at t1
    have h2' := D_comm (σ (a * b) * σ c) (σ a * σ b * σ c)
    omega
  · intro a
    apply sep
    have h1 := hmu' 1 a
    have h2 := D_right (σ a) 1 (σ 1)
    have t := D_tri (σ (1 * a)) (σ 1 * σ a) (σ a)
    rw [one_mul] at h2
    rw [D_comm (σ (1 * a)) (σ 1 * σ a), D_comm (σ 1 * σ a) (σ a)] at t
    omega
  · intro a
    apply sep
    have h1 := hmu' a⁻¹ a
    have h2 := hiv' a
    have t := D_tri (σ (a⁻¹ * a)) (σ a⁻¹ * σ a) 1
    have t' := D_tri (σ (a⁻¹ * a)) 1 (σ 1)
    rw [D_comm (σ (a⁻¹ * a)) (σ a⁻¹ * σ a)] at t
    omega
end Build

lemma exists_le_of_sum {L : Type*} (S : Finset L) (E : L → ℕ) (k a : ℕ)
    (hS : S.Nonempty) (h : k * ∑ z ∈ S, E z ≤ #S * a) : ∃ z ∈ S, k * E z ≤ a := by
  by_contra hc; push Not at hc
  have := sum_lt_sum_of_nonempty hS hc
  rw [sum_const, ← mul_sum, smul_eq_mul] at this
  omega

lemma top_of_card {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (h : Nat.card G < 2 * Nat.card H) : H = ⊤ := by
  rw [← Subgroup.index_eq_one]
  have h1 := H.card_mul_index
  have h2 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  by_contra h3
  have : 2 ≤ H.index := by omega
  nlinarith

/-- some power of two is within a third -/
lemma near_pow (m : ℕ) (hm : 0 < m) : ∃ n : ℕ, 3 * |(m : ℤ) - 2 ^ n| ≤ m := by
  obtain ⟨n, h1, h2⟩ : ∃ n, 2 ^ n ≤ m ∧ m < 2 ^ (n + 1) :=
    ⟨Nat.log 2 m, Nat.pow_log_le_self 2 hm.ne', Nat.lt_pow_succ_log_self (by norm_num) m⟩
  have h1' : (2 : ℤ) ^ n ≤ m := by exact_mod_cast h1
  have h2' : (m : ℤ) < 2 ^ (n + 1) := by exact_mod_cast h2
  by_cases h : 2 * (m : ℤ) ≤ 3 * 2 ^ n
  · exact ⟨n, by rw [abs_of_nonneg (by linarith)]; linarith⟩
  · refine ⟨n + 1, ?_⟩
    rw [abs_of_neg (by linarith)]; rw [pow_succ] at *; linarith

/-! ### Steiner loops -/
structure IsSteinerLoop {L : Type*} (op : L → L → L) (e : L) : Prop where
  one : ∀ x, op e x = x
  comm : ∀ x y, op x y = op y x
  inv : ∀ x y, op x (op x y) = y

section Main
variable {L : Type*} [Fintype L] [DecidableEq L] {op : L → L → L} {e : L}

/-- number of triples that do not associate -/
def T (op : L → L → L) : ℕ := #{t : L × L × L | op (op t.1 t.2.1) t.2.2 ≠ op t.1 (op t.2.1 t.2.2)}

/-- translation by `x` -/
def f (h : IsSteinerLoop op e) (x : L) : Equiv.Perm L := ⟨op x, op x, h.inv x, h.inv x⟩

variable (h : IsSteinerLoop op e)
include h

lemma f_sq (x : L) : f h x * f h x = 1 := by ext z; exact h.inv x z
lemma f_e : f h e = 1 := by ext z; exact h.one z
lemma op_right_inj {x x' z : L} (hh : op x z = op x' z) : x = x' := by
  rw [h.comm x, h.comm x'] at hh; rw [← h.inv z x, hh, h.inv]
lemma D_f {x x' : L} (hh : x ≠ x') : D (f h x) (f h x') = Fintype.card L := by
  unfold D; rw [filter_true_of_mem]; · rfl
  intro z _ hz; exact hh (op_right_inj h hz)

/-- error of the product `x y` -/
def er (x y : L) : ℕ := D (f h x * f h y) (f h (op x y))

lemma sum_er : ∑ x, ∑ y, er h x y = T op := by
  unfold T er D
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [card_filter]
  refine sum_congr rfl fun z _ => ?_
  have : (f h x * f h y) z = op x (op y z) := rfl
  have h2 : f h (op x y) z = op (op x y) z := rfl
  rw [this, h2]
  simp only [ne_comm]

lemma near3 (x y z : L) :
    D (f h x * f h y * f h z) (f h (op x (op y z))) ≤ er h y z + er h x (op y z) := by
  have t := D_tri (f h x * (f h y * f h z)) (f h x * f h (op y z)) (f h (op x (op y z)))
  rw [D_left] at t; rw [mul_assoc]; exact t

lemma near2 (x y z : L) :
    D (f h x * f h y) (f h (op x (op y z)) * f h z) ≤ er h y z + er h x (op y z) := by
  have t := near3 h x y z
  rwa [← D_right (f h z), mul_assoc (f h (op x (op y z))), f_sq, mul_one]

/-- good elements -/
def Good (x : L) : Prop := 48 * ∑ y, er h x y ≤ Fintype.card L ^ 2 ∧
  48 * ∑ y, er h y x ≤ Fintype.card L ^ 2

omit [DecidableEq L] in
lemma sum_shift (x : L) (F : L → ℕ) : ∑ z, F (op x z) = ∑ z, F z := by
  classical
  exact Equiv.sum_comp (f h x) F

lemma good_e : Good h e := by
  constructor
  · have : ∀ y, er h e y = 0 := fun y => by
      unfold er; rw [f_e, one_mul, h.one, D_self]
    simp [this]
  · have : ∀ y, er h y e = 0 := fun y => by
      unfold er; rw [f_e, mul_one, h.comm, h.one, D_self]
    simp [this]

lemma dich {x y x' y' : L} (hx : Good h x) (hy : Good h y) (hx' : Good h x') (hy' : Good h y') :
    12 * D (f h x * f h y) (f h x' * f h y') ≤ Fintype.card L ∨
    11 * Fintype.card L ≤ 12 * D (f h x * f h y) (f h x' * f h y') := by
  set m := Fintype.card L with hm
  have hs : 12 * ∑ z ∈ (univ : Finset L), (er h y z + er h x (op y z) + (er h y' z + er h x' (op y' z)))
      ≤ #(univ : Finset L) * m := by
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_shift h y (fun w => er h x w),
      sum_shift h y' (fun w => er h x' w), card_univ, ← hm]
    have := hx.1; have := hy.1; have := hx'.1; have := hy'.1
    rw [← hm, pow_two] at *; omega
  obtain ⟨z, -, hz⟩ := exists_le_of_sum univ _ 12 m ⟨e, mem_univ _⟩ hs
  have a1 := near3 h x y z
  have a2 := near3 h x' y' z
  rw [← D_right (f h z)]
  by_cases hu : op x (op y z) = op x' (op y' z)
  · left
    have t := D_tri (f h x * f h y * f h z) (f h (op x (op y z))) (f h x' * f h y' * f h z)
    rw [D_comm (f h (op x (op y z)))] at t
    rw [← hu] at a2
    omega
  · right
    have b := D_f h hu
    have t := D_tri (f h (op x (op y z))) (f h x * f h y * f h z) (f h (op x' (op y' z)))
    have t2 := D_tri (f h x * f h y * f h z) (f h x' * f h y' * f h z) (f h (op x' (op y' z)))
    have c := D_comm (f h (op x (op y z))) (f h x * f h y * f h z)
    omega

end Main

/-! ### The group of a loop with few bad elements -/
section Few
variable {L : Type*} [Fintype L] [DecidableEq L] {op : L → L → L} {e : L}
variable (h : IsSteinerLoop op e)

open Classical in
/-- bad elements -/
noncomputable def Bad : Finset L := {x | ¬ Good h x}

open Classical in
lemma bad_count : Fintype.card L ^ 2 * #(Bad h) ≤ 96 * T op := by
  have h1 : ∑ x, (48 * ∑ y, er h x y + 48 * ∑ y, er h y x) = 96 * T op := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm (f := fun x y => er h y x), sum_er h]; ring
  rw [← h1, mul_comm, ← smul_eq_mul, ← sum_const]
  refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset (subset_univ (Bad h)))
  have : ¬ Good h x := by simpa [Bad] using hx
  unfold Good at this
  by_contra hc
  exact this ⟨by omega, by omega⟩

lemma product_near {x y x' y' : L} (hb : 6 * #(Bad h) ≤ Fintype.card L)
    (hx : Good h x) (hy : Good h y) (hx' : Good h x') (hy' : Good h y') :
    ∃ a b, Good h a ∧ Good h b ∧
      8 * D (f h x * f h y * (f h x' * f h y')) (f h a * f h b) ≤ Fintype.card L := by
  classical
  set m := Fintype.card L with hm
  have hm0 : 0 < m := Fintype.card_pos_iff.2 ⟨e⟩
  let w : L → L := fun z => op x' (op y' z)
  let a : L → L := fun z => op x (op y (w z))
  have ha : Function.Injective a :=
    (f h x).injective.comp ((f h y).injective.comp ((f h x').injective.comp (f h y').injective))
  let S : Finset L := {z | Good h z ∧ Good h (a z)}
  have hSc : #Sᶜ ≤ 2 * #(Bad h) := by
    have : Sᶜ ⊆ Bad h ∪ (Bad h).preimage a ha.injOn := by
      intro z; simp only [S, Bad, mem_compl, mem_filter, mem_univ, true_and, mem_union, mem_preimage]
      tauto
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    have := card_le_card_of_injOn a (s := (Bad h).preimage a ha.injOn) (t := Bad h)
      (fun z hz => by simpa using hz) ha.injOn
    omega
  have hS : #S + #Sᶜ = m := card_add_card_compl S
  have hs : 8 * ∑ z ∈ S, (er h y' z + er h x' (op y' z) + (er h y (w z) + er h x (op y (w z))))
      ≤ #S * m := by
    have h1 : ∑ z ∈ S, (er h y' z + er h x' (op y' z) + (er h y (w z) + er h x (op y (w z))))
        ≤ ∑ z, (er h y' z + er h x' (op y' z) + (er h y (w z) + er h x (op y (w z)))) :=
      sum_le_sum_of_subset (subset_univ S)
    rw [sum_add_distrib (s := univ), sum_add_distrib (s := univ), sum_add_distrib (s := univ), sum_shift h y' (fun u => er h x' u)] at h1
    have h2 : ∑ z, er h y (w z) = ∑ z, er h y z := by
      rw [sum_shift h y' (fun u => er h y (op x' u)), sum_shift h x' (fun u => er h y u)]
    have h3 : ∑ z, er h x (op y (w z)) = ∑ z, er h x z := by
      rw [sum_shift h y' (fun u => er h x (op y (op x' u))),
        sum_shift h x' (fun u => er h x (op y u)), sum_shift h y (fun u => er h x u)]
    rw [h2, h3] at h1
    have := hx.1; have := hy.1; have := hx'.1; have := hy'.1
    rw [← hm] at *
    have h4 : 2 * m ≤ 3 * #S := by omega
    nlinarith
  have hne : S.Nonempty := by rw [← card_pos]; omega
  obtain ⟨z, hz, hE⟩ := exists_le_of_sum S _ 8 m hne hs
  refine ⟨a z, z, (by simpa [S] using hz : _ ∧ _).2, (by simpa [S] using hz : _ ∧ _).1, ?_⟩
  have a1 := near2 h x' y' z
  have a2 := near3 h x y (w z)
  have t := D_tri (f h x * f h y * (f h x' * f h y')) (f h x * f h y * (f h (w z) * f h z))
    (f h (a z) * f h z)
  rw [D_left, ← mul_assoc (f h x * f h y) (f h (w z)), D_right] at t
  change D _ (f h (a z)) ≤ _ at a2
  change D _ (f h (w z) * f h z) ≤ _ at a1
  omega

/-- pairs of good elements, up to near equality of the product -/
def GP := {p : L × L // Good h p.1 ∧ Good h p.2}

/-- the permutation of a pair -/
def pp (p : GP h) : Equiv.Perm L := f h p.1.1 * f h p.1.2

lemma pp_dich (p q : GP h) : 12 * D (pp h p) (pp h q) ≤ Fintype.card L ∨
    11 * Fintype.card L ≤ 12 * D (pp h p) (pp h q) := dich h p.2.1 p.2.2 q.2.1 q.2.2

include h in
omit [DecidableEq L] in
lemma cardpos : 0 < Fintype.card L := Fintype.card_pos_iff.2 ⟨e⟩

/-- near equality -/
instance gs : Setoid (GP h) where
  r p q := 12 * D (pp h p) (pp h q) ≤ Fintype.card L
  iseqv := ⟨fun p => by simp [D_self], fun {p q} H => by rwa [D_comm], fun {p q r} H K => by
    have := D_tri (pp h p) (pp h q) (pp h r)
    have h0 : 0 < Fintype.card L := Fintype.card_pos_iff.2 ⟨e⟩
    rcases pp_dich h p r with H' | H' <;> omega⟩

lemma rel_of_lt {p q : GP h} (H : 12 * D (pp h p) (pp h q) < 11 * Fintype.card L) :
    (⟦p⟧ : Quotient (gs h)) = ⟦q⟧ := Quotient.sound <| by
  rcases pp_dich h p q with H' | H'
  · exact H'
  · omega

/-- **Structure.** With few bad elements, the good ones embed in an elementary abelian 2-group `Q`
of nearly the same size, and nearly all products are respected. -/
theorem few_bad {L : Type u} [Fintype L] [DecidableEq L] {op : L → L → L} {e : L}
    (h : IsSteinerLoop op e) (hb : 6 * #(Bad h) ≤ Fintype.card L) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Fintype Q) (φ : {x // Good h x} → Q) (n : ℕ),
      Fintype.card Q = 2 ^ n ∧ (∀ g : Q, g * g = 1) ∧ Function.Injective φ ∧
      Fintype.card L ^ 2 * #(Bad h) ≤ 96 * T op ∧
      Fintype.card L ≤ Fintype.card Q + #(Bad h) ∧
      (∃ k, Fintype.card Q ≤ Fintype.card L + k ∧ Fintype.card L ^ 2 * k ≤ 7 * T op) ∧
      Fintype.card L * Nat.card {p : {x // Good h x} × {x // Good h x} //
        ¬ ∃ hg : Good h (op p.1 p.2), φ ⟨_, hg⟩ = φ p.1 * φ p.2} ≤ 98 * T op ∧
      ∀ he : Good h e, φ ⟨e, he⟩ = 1 := by
  classical
  set m := Fintype.card L with hm
  have hm0 : 0 < m := cardpos h
  let Q := Quotient (gs h)
  let σ : Q → Equiv.Perm L := fun q => pp h q.out
  have hσ : ∀ p : GP h, 12 * D (σ ⟦p⟧) (pp h p) ≤ m := fun p => Quotient.exact (Quotient.out_eq ⟦p⟧)
  have hσ1 : ∀ c d : Q, 12 * D (σ c) (σ d) < 11 * m → c = d := by
    intro c d H
    rw [← Quotient.out_eq c, ← Quotient.out_eq d]; exact rel_of_lt h H
  have hge := good_e h
  obtain ⟨G, hG⟩ := exists_group σ (5 * m / 24) (fun c d H => hσ1 c d (by omega))
    (fun c d => by
      obtain ⟨a, b, ha, hb', H⟩ := product_near h hb c.out.2.1 c.out.2.2 d.out.2.1 d.out.2.2
      -- choose the class of (a, b); move to its representative
      have : ∃ r : Q, D (σ c * σ d) (σ r) ≤ 5 * m / 24 := by
        refine ⟨⟦⟨(a, b), ha, hb'⟩⟧, ?_⟩
        have t := D_tri (σ c * σ d) (f h a * f h b) (σ ⟦⟨(a, b), ha, hb'⟩⟧)
        have t2 := hσ ⟨(a, b), ha, hb'⟩
        rw [D_comm] at t2
        change 12 * D (f h a * f h b) _ ≤ m at t2
        change 8 * D (σ c * σ d) _ ≤ m at H
        omega
      exact this)
    ⟨⟦⟨(e, e), hge, hge⟩⟧, by
      have := hσ ⟨(e, e), hge, hge⟩
      rw [D_comm]
      have h2 : pp h ⟨(e, e), hge, hge⟩ = 1 := f_sq h e
      rw [h2] at this; omega⟩
    (fun c => by
      refine ⟨⟦⟨(c.out.1.2, c.out.1.1), c.out.2.2, c.out.2.1⟩⟧, ?_⟩
      have := hσ ⟨(c.out.1.2, c.out.1.1), c.out.2.2, c.out.2.1⟩
      have h2 : pp h ⟨(c.out.1.2, c.out.1.1), c.out.2.2, c.out.2.1⟩ * σ c = 1 := by
        change f h c.out.1.2 * f h c.out.1.1 * (f h c.out.1.1 * f h c.out.1.2) = 1
        rw [mul_assoc, ← mul_assoc (f h c.out.1.1), f_sq, one_mul, f_sq]
      rw [← h2, D_right]; omega)
  let _ := G
  have hG' : ∀ c d : Q, D (σ c * σ d) (σ (c * d)) ≤ 5 * m / 24 := hG
  have : Finite (GP h) := inferInstanceAs (Finite {p : L × L // Good h p.1 ∧ Good h p.2})
  have : Finite Q := Quotient.finite _
  have : Fintype Q := Fintype.ofFinite Q
  let φ : {x // Good h x} → Q := fun x => ⟦⟨(x.1, e), x.2, hge⟩⟧
  have hφ : ∀ x, 12 * D (σ (φ x)) (f h x.1) ≤ m := fun x => by
    have := hσ ⟨(x.1, e), x.2, hge⟩
    have h2 : pp h ⟨(x.1, e), x.2, hge⟩ = f h x.1 := by
      change f h x.1 * f h e = _; rw [f_e, mul_one]
    rwa [h2] at this
  have hφm : ∀ a b, φ a * φ b = ⟦⟨(a.1, b.1), a.2, b.2⟩⟧ := fun a b => by
    apply hσ1
    have t1 := D_tri (σ (φ a * φ b)) (σ (φ a) * σ (φ b)) (σ ⟦⟨(a.1, b.1), a.2, b.2⟩⟧)
    have t2 := D_tri (σ (φ a) * σ (φ b)) (f h a.1 * f h b.1) (σ ⟦⟨(a.1, b.1), a.2, b.2⟩⟧)
    have t3 := D_mul (σ (φ a)) (f h a.1) (σ (φ b)) (f h b.1)
    have t4 := hσ ⟨(a.1, b.1), a.2, b.2⟩
    have t5 := hφ a; have t6 := hφ b; have t7 := hG' (φ a) (φ b)
    rw [D_comm] at t4 t7
    change 12 * D (f h a.1 * f h b.1) _ ≤ m at t4
    omega
  have hφi : Function.Injective φ := fun a b hab => by
    by_contra hne
    have h1 := D_f h (fun hh => hne (Subtype.ext hh) : a.1 ≠ b.1)
    have t := D_tri (f h a.1) (σ (φ a)) (f h b.1)
    have t5 := hφ a; have t6 := hφ b
    rw [D_comm] at t5; rw [hab] at t t5
    omega
  have hsurj : ∀ q : Q, ∃ a b, φ a * φ b = q := fun q => by
    refine ⟨⟨_, q.out.2.1⟩, ⟨_, q.out.2.2⟩, ?_⟩
    rw [hφm]; exact Quotient.out_eq q
  have hX : Fintype.card {x // Good h x} + #(Bad h) = m := by
    rw [Fintype.card_subtype, hm, ← card_univ, ← card_filter_add_card_filter_not (s := univ) (Good h)]
    rfl
  set X := Fintype.card {x // Good h x} with hXd
  set β := #(Bad h) with hβ
  have hXr : Nat.card (Set.range φ) = X := by
    rw [Nat.card_range_of_injective hφi, Nat.card_eq_fintype_card]
  -- the number of z with a large error
  have big : ∀ E : L → ℕ, 24 * ∑ z, E z ≤ m ^ 2 → 22 * #{z | 11 * m ≤ 12 * E z} ≤ m := by
    intro E hE
    have h1 : #{z | 11 * m ≤ 12 * E z} * (11 * m) ≤ 12 * ∑ z, E z := by
      rw [← smul_eq_mul, ← sum_const, mul_sum]
      exact (sum_le_sum fun z hz => (mem_filter.1 hz).2).trans
        (sum_le_sum_of_subset (subset_univ _))
    have : (22 * #{z | 11 * m ≤ 12 * E z}) * m ≤ m * m := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hm0
  -- every element is a product of two images in many ways
  have rep : ∀ q : Q, 21 * m ≤ 22 * #{p : {x // Good h x} × {x // Good h x} | φ p.1 * φ p.2 = q}
      + 44 * β := by
    intro q
    obtain ⟨x, y, hxy⟩ := hsurj q
    let a : L → L := fun z => op x.1 (op y.1 z)
    have ha : Function.Injective a := (f h x.1).injective.comp (f h y.1).injective
    let B1 : Finset L := {z | 11 * m ≤ 12 * (er h y.1 z + er h x.1 (op y.1 z))}
    have hB1 : 22 * #B1 ≤ m := by
      apply big
      rw [sum_add_distrib, sum_shift h y.1 (fun u => er h x.1 u)]
      have := x.2.1; have := y.2.1
      rw [← hm] at *; omega
    let S : Finset L := {z | (Good h z ∧ Good h (a z)) ∧ 12 * (er h y.1 z + er h x.1 (op y.1 z)) < 11 * m}
    have hSc : #Sᶜ ≤ 2 * β + #B1 := by
      have : Sᶜ ⊆ (Bad h ∪ (Bad h).preimage a ha.injOn) ∪ B1 := by
        intro z
        simp only [S, B1, Bad, mem_compl, mem_filter, mem_univ, true_and, mem_union, mem_preimage,
          ← not_lt]
        tauto
      refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
      have h1 := card_union_le (Bad h) ((Bad h).preimage a ha.injOn)
      have := card_le_card_of_injOn a (s := (Bad h).preimage a ha.injOn) (t := Bad h)
        (fun z hz => by simpa using hz) ha.injOn
      omega
    have hS : #S + #Sᶜ = m := card_add_card_compl S
    have hle : #S ≤ #{p : {x // Good h x} × {x // Good h x} | φ p.1 * φ p.2 = q} := by
      rw [← Fintype.card_coe S]
      refine card_le_card_of_injOn (s := (univ : Finset S)) (fun z =>
        (⟨a z.1, (mem_filter.1 z.2).2.1.2⟩, ⟨z.1, (mem_filter.1 z.2).2.1.1⟩)) ?_ ?_
      · intro z _
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        rw [hφm, ← hxy, hφm]
        apply rel_of_lt
        have n2 := near2 h x.1 y.1 z.1
        rw [D_comm] at n2
        have := (mem_filter.1 z.2).2.2
        change 12 * D (f h (op x.1 (op y.1 z.1)) * f h z.1) (f h x.1 * f h y.1) < 11 * m
        omega
      · intro z _ z' _ hh
        exact Subtype.ext (congrArg (fun p => p.2.1) hh)
    omega
  have hQ : 5 * Fintype.card Q ≤ 6 * m := by
    have h1 : ∑ q : Q, #{p : {x // Good h x} × {x // Good h x} | φ p.1 * φ p.2 = q} = X * X := by
      rw [← card_eq_sum_card_fiberwise (fun p _ => mem_univ _), card_univ, Fintype.card_prod]
    have h2 : Fintype.card Q * (21 * m) ≤ 22 * (X * X) + Fintype.card Q * (44 * β) := by
      rw [← h1, mul_sum, ← smul_eq_mul (Fintype.card Q), ← smul_eq_mul (Fintype.card Q),
        ← card_univ, ← sum_const, ← sum_const, ← sum_add_distrib]
      exact sum_le_sum fun q _ => rep q
    by_contra hc; push Not at hc
    have h3 : 0 < 21 * m - 44 * β := by omega
    have h4 : Fintype.card Q * (21 * m - 44 * β) ≤ 22 * (X * X) := by
      rw [Nat.mul_sub]; omega
    have h5 : X = m - β := by omega
    have h6 : 6 * m * (21 * m - 44 * β) < 110 * (X * X) := by nlinarith
    zify [show 44 * β ≤ 21 * m by omega] at h6
    have h7 : (X : ℤ) = m - β := by omega
    rw [h7] at h6
    have : (6 : ℤ) * β ≤ m := by exact_mod_cast hb
    nlinarith [Int.natCast_nonneg β, mul_nonneg (Int.natCast_nonneg β) (sub_nonneg.2 this),
      mul_nonneg (Int.natCast_nonneg m) (sub_nonneg.2 this)]
  -- images commute with everything
  have cen : ∀ x g, φ x * g = g * φ x := by
    intro x
    have hB : 22 * #{y | 11 * m ≤ 12 * (er h x.1 y + er h y x.1)} ≤ m := by
      apply big
      rw [sum_add_distrib]; have := x.2.1; have := x.2.2
      rw [← hm] at *; omega
    have hc : X ≤ Nat.card (Subgroup.centralizer {φ x}) + #{y | 11 * m ≤ 12 * (er h x.1 y + er h y x.1)} := by
      let S : Finset {x // Good h x} := {y | 12 * (er h x.1 y.1 + er h y.1 x.1) < 11 * m}
      have h1 : #S + #Sᶜ = X := card_add_card_compl S
      have h2 : #Sᶜ ≤ #{y | 11 * m ≤ 12 * (er h x.1 y + er h y x.1)} :=
        card_le_card_of_injOn (fun y => y.1) (fun y hy => by
          simpa [S] using hy) Subtype.val_injective.injOn
      have h3 : #S ≤ Nat.card (Subgroup.centralizer {φ x}) := by
        rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
        refine Nat.card_le_card_of_injective (fun y : S => (⟨φ y.1, ?_⟩ :
          Subgroup.centralizer {φ x})) ?_
        · rw [Subgroup.mem_centralizer_singleton_iff]
          change φ _ * φ _ = φ _ * φ _
          rw [hφm, hφm]
          apply rel_of_lt
          have hy := (mem_filter.1 y.2).2
          have t := D_tri (f h y.1.1 * f h x.1) (f h (op y.1.1 x.1)) (f h x.1 * f h y.1.1)
          rw [D_comm (f h (op y.1.1 x.1))] at t
          change D _ _ ≤ er h y.1.1 x.1 + _ at t
          rw [h.comm y.1.1 x.1] at t
          change _ ≤ _ + er h x.1 y.1.1 at t
          first
            | (change 12 * D (f h y.1.1 * f h x.1) (f h x.1 * f h y.1.1) < 11 * m; omega)
            | (change 12 * D (f h x.1 * f h y.1.1) (f h y.1.1 * f h x.1) < 11 * m
               rw [D_comm]; omega)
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
  have one' : φ ⟨e, hge⟩ = 1 := by
    have : φ ⟨e, hge⟩ * φ ⟨e, hge⟩ = φ ⟨e, hge⟩ := hφm _ _
    simpa using this
  have sq1 : ∀ x, φ x * φ x = 1 := fun x => by
    rw [hφm, ← one']
    apply rel_of_lt
    have : D (f h x.1 * f h x.1) (f h e * f h e) = 0 := by rw [f_sq, f_sq, D_self]
    change 12 * D (f h x.1 * f h x.1) (f h e * f h e) < 11 * m
    omega
  have sq2 : ∀ g : Q, g * g = 1 := fun g => by
    obtain ⟨a, b, rfl⟩ := hsurj g
    rw [mul_assoc, ← mul_assoc (φ b), ← cen a (φ b), mul_assoc (φ a), sq1, mul_one, sq1]
  obtain ⟨n, hn⟩ : ∃ n, Nat.card Q = 2 ^ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact IsPGroup.iff_card.1 fun g => ⟨1, by rw [pow_one, pow_two, sq2]⟩
  rw [Nat.card_eq_fintype_card] at hn
  -- upper side: group elements with no good product
  let M : Finset Q := {g | ∀ a b, φ a * φ b = g → m ≤ 4 * er h a.1 b.1}
  have hM : Fintype.card Q ≤ m + #M := by
    have h1 : #M + #Mᶜ = Fintype.card Q := card_add_card_compl M
    have h2 : #Mᶜ ≤ m := by
      have hex : ∀ g : Q, g ∉ M → ∃ u, 3 * D (σ g) (f h u) < m := by
        intro g hg
        simp only [M, mem_filter, mem_univ, true_and, not_forall, not_le] at hg
        obtain ⟨a, b, hab, hE⟩ := hg
        refine ⟨op a.1 b.1, ?_⟩
        have t := D_tri (σ g) (f h a.1 * f h b.1) (f h (op a.1 b.1))
        have t4 := hσ ⟨(a.1, b.1), a.2, b.2⟩
        rw [← hφm, hab] at t4
        change 12 * D (σ g) (f h a.1 * f h b.1) ≤ m at t4
        change 4 * D (f h a.1 * f h b.1) (f h (op a.1 b.1)) < m at hE
        omega
      have : Nonempty L := ⟨e⟩
      choose! u hu using hex
      rw [hm, ← card_univ (α := L)]
      refine card_le_card_of_injOn u (fun _ _ => mem_univ _) ?_
      intro g hg g' hg' hh
      have hg1 := hu g (by simpa using hg)
      have hg2 := hu g' (by simpa using hg')
      apply hσ1
      have t := D_tri (σ g) (f h (u g)) (σ g')
      rw [hh, D_comm (f h (u g'))] at t
      rw [hh] at hg1
      omega
    omega
  have hMT : m ^ 2 * #M ≤ 7 * T op := by
    have h1 : ∑ g ∈ M, ∑ p : {x // Good h x} × {x // Good h x} with φ p.1 * φ p.2 = g,
        4 * er h p.1.1 p.2.1 ≤ 4 * T op := by
      have h2 : ∑ g ∈ M, ∑ p : {x // Good h x} × {x // Good h x} with φ p.1 * φ p.2 = g,
          4 * er h p.1.1 p.2.1 ≤ ∑ p : {x // Good h x} × {x // Good h x}, 4 * er h p.1.1 p.2.1 := by
        rw [← sum_fiberwise univ (fun p : {x // Good h x} × {x // Good h x} => φ p.1 * φ p.2)]
        exact sum_le_sum_of_subset (subset_univ M)
      refine h2.trans ?_
      rw [← mul_sum]
      refine Nat.mul_le_mul_left _ ?_
      rw [← sum_er h, ← Fintype.sum_prod_type' (f := fun x y => er h x y)]
      have hinj : Function.Injective
          (fun p : {x // Good h x} × {x // Good h x} => ((p.1.1, p.2.1) : L × L)) := by
        intro p q hh
        simp only [Prod.mk.injEq] at hh
        exact Prod.ext (Subtype.ext hh.1) (Subtype.ext hh.2)
      rw [← sum_image (s := univ) (f := fun p : L × L => er h p.1 p.2)
        (g := fun p : {x // Good h x} × {x // Good h x} => ((p.1.1, p.2.1) : L × L)) hinj.injOn]
      exact sum_le_sum_of_subset (subset_univ _)
    have h3 : ∀ g ∈ M, 13 * m ^ 2 ≤ 22 * ∑ p : {x // Good h x} × {x // Good h x}
        with φ p.1 * φ p.2 = g, 4 * er h p.1.1 p.2.1 := by
      intro g hg
      have h4 : #{p : {x // Good h x} × {x // Good h x} | φ p.1 * φ p.2 = g} * m ≤
          ∑ p : {x // Good h x} × {x // Good h x} with φ p.1 * φ p.2 = g,
            4 * er h p.1.1 p.2.1 := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun p hp => (mem_filter.1 hg).2 p.1 p.2 (mem_filter.1 hp).2
      have h5 := rep g
      have h6 : 13 * m ≤ 22 * #{p : {x // Good h x} × {x // Good h x} | φ p.1 * φ p.2 = g} := by
        omega
      nlinarith
    have h7 := sum_le_sum h3
    rw [sum_const, smul_eq_mul, ← mul_sum] at h7
    nlinarith
  have hXQ : X ≤ Fintype.card Q := Fintype.card_le_of_injective φ hφi
  have hbT : m ^ 2 * β ≤ 96 * T op := bad_count h
  refine ⟨Q, G, inferInstance, φ, n, hn, sq2, hφi, hbT, by omega, ⟨#M, hM, hMT⟩, ?_, fun _ => one'⟩
  let P := {x // Good h x} × {x // Good h x}
  let v : P → L × L := fun p => (p.1.1, p.2.1)
  have hinj : Function.Injective v := by
    intro p q hh
    simp only [v, Prod.mk.injEq] at hh
    exact Prod.ext (Subtype.ext hh.1) (Subtype.ext hh.2)
  let B1 : Finset P := {p | ¬ Good h (op p.1 p.2)}
  let B2 : Finset P := {p | 11 * m ≤ 12 * er h p.1.1 p.2.1}
  have hB1 : #B1 ≤ m * β := by
    rw [hm, ← card_univ, hβ, ← card_product]
    refine card_le_card_of_injOn (fun p : P => (p.1.1, op p.1.1 p.2.1)) ?_ ?_
    · intro p hp
      have := (mem_filter.1 hp).2
      simpa [Bad] using this
    · intro p _ q _ hh
      simp only [Prod.mk.injEq] at hh
      apply hinj
      have h2 := hh.2
      rw [hh.1] at h2
      exact Prod.ext hh.1 ((f h q.1.1).injective h2)
  have hB2 : 11 * m * #B2 ≤ 12 * T op := by
    have h1 : #B2 * (11 * m) ≤ ∑ p ∈ B2, 12 * er h p.1.1 p.2.1 := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun p hp => (mem_filter.1 hp).2
    have h2 : ∑ p ∈ B2, er h p.1.1 p.2.1 ≤ T op := by
      rw [← sum_er h, ← Fintype.sum_prod_type' (f := fun x y => er h x y)]
      rw [← sum_image (s := B2) (f := fun p : L × L => er h p.1 p.2) (g := v) hinj.injOn]
      exact sum_le_sum_of_subset (subset_univ _)
    rw [← mul_sum] at h1
    nlinarith
  have hc : Nat.card {p : P // ¬ ∃ hg : Good h (op p.1 p.2), φ ⟨_, hg⟩ = φ p.1 * φ p.2}
      ≤ #B1 + #B2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (card_le_card ?_).trans (card_union_le B1 B2)
    intro p hp
    have hp' := (mem_filter.1 hp).2
    rw [mem_union]
    by_contra hcon
    rw [not_or] at hcon
    have g1 : Good h (op p.1 p.2) := by
      by_contra hx; exact hcon.1 (mem_filter.2 ⟨mem_univ _, hx⟩)
    have g2 : 12 * er h p.1.1 p.2.1 < 11 * m := by
      by_contra hx; exact hcon.2 (mem_filter.2 ⟨mem_univ _, not_lt.1 hx⟩)
    refine hp' ⟨g1, ?_⟩
    rw [hφm]
    apply rel_of_lt
    change 12 * D (f h (op p.1 p.2) * f h e) (f h p.1.1 * f h p.2.1) < 11 * m
    rw [f_e, mul_one, D_comm]; exact g2
  have h9 : m * (#B1 + #B2) ≤ 98 * T op := by nlinarith
  exact (Nat.mul_le_mul_left _ hc).trans h9
end Few

/-- **Main theorem.** -/
theorem near_power_of_two {L : Type*} [Fintype L] [DecidableEq L] {op : L → L → L} {e : L}
    (h : IsSteinerLoop op e) :
    ∃ n : ℕ, (Fintype.card L : ℤ) ^ 2 * |(Fintype.card L : ℤ) - 2 ^ n| ≤ 192 * T op := by
  by_cases hb : 6 * #(Bad h) ≤ Fintype.card L
  · obtain ⟨Q, _, _, φ, n, hn, -, -, h1, h2, ⟨k, h3, h4⟩, -, -⟩ := few_bad h hb
    refine ⟨n, ?_⟩
    have hn' : ((2 : ℤ) ^ n) = Fintype.card Q := by rw [hn]; push_cast; rfl
    rw [hn']
    zify at h1 h2 h3 h4
    have h0 : (0 : ℤ) ≤ (Fintype.card L : ℤ) ^ 2 := sq_nonneg _
    have hT := Int.natCast_nonneg (T op)
    rcases le_total (Fintype.card L : ℤ) (Fintype.card Q) with hle | hle
    · rw [abs_of_nonpos (by linarith)]
      have := mul_le_mul_of_nonneg_left (show -((Fintype.card L : ℤ) - Fintype.card Q) ≤ k by
        linarith) h0
      linarith
    · rw [abs_of_nonneg (by linarith)]
      have := mul_le_mul_of_nonneg_left (show (Fintype.card L : ℤ) - Fintype.card Q ≤ #(Bad h) by
        linarith) h0
      linarith
  · obtain ⟨n, hn⟩ := near_pow (Fintype.card L) (cardpos h)
    refine ⟨n, ?_⟩
    have h1 := bad_count h
    push Not at hb
    zify at h1 hb
    have h0 : (0 : ℤ) ≤ (Fintype.card L : ℤ) ^ 2 := sq_nonneg _
    have h2 := mul_le_mul_of_nonneg_left hn h0
    have h3 := mul_le_mul_of_nonneg_left hb.le h0
    nlinarith

/-- **Partial-core stability.** If at most `m^3/576` triples fail to associate, then a set `U` of all
but `96 T/m^2` elements embeds in an elementary abelian 2-group whose size differs from `m` by at
most `96 T/m^2`, and all but `98 T/m` ordered pairs of `U` have their product respected. -/
theorem partial_core {L : Type u} [Fintype L] [DecidableEq L] {op : L → L → L} {e : L}
    (h : IsSteinerLoop op e) (hT : 576 * T op ≤ Fintype.card L ^ 3) :
    ∃ (U : Set L) (Q : Type u) (_ : Group Q) (_ : Fintype Q) (φ : U → Q) (n : ℕ),
      Fintype.card Q = 2 ^ n ∧ (∀ g : Q, g * g = 1) ∧ Function.Injective φ ∧
      Fintype.card L ^ 2 * Nat.card (Uᶜ : Set L) ≤ 96 * T op ∧
      (Fintype.card L : ℤ) ^ 2 * |(Fintype.card L : ℤ) - Fintype.card Q| ≤ 96 * T op ∧
      Fintype.card L * Nat.card {p : U × U //
        ¬ ∃ hg : op p.1 p.2 ∈ U, φ ⟨_, hg⟩ = φ p.1 * φ p.2} ≤ 98 * T op := by
  classical
  have h1 := bad_count h
  have hm := cardpos h
  have hb : 6 * #(Bad h) ≤ Fintype.card L := by
    have : Fintype.card L ^ 2 * (6 * #(Bad h)) ≤ Fintype.card L ^ 2 * Fintype.card L := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  obtain ⟨Q, hG, hF, φ, n, hn, hsq, hi, -, h2, ⟨k, h3, h4⟩, h5, -⟩ := few_bad h hb
  refine ⟨{x | Good h x}, Q, hG, hF, φ, n, hn, hsq, hi, ?_, ?_, h5⟩
  · have : Nat.card ({x | Good h x}ᶜ : Set L) = #(Bad h) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset]; 
      congr 1
    rw [this]; exact h1
  · zify at h1 h2 h3 h4
    have h0 : (0 : ℤ) ≤ (Fintype.card L : ℤ) ^ 2 := sq_nonneg _
    have hT := Int.natCast_nonneg (T op)
    rcases le_total (Fintype.card L : ℤ) (Fintype.card Q) with hle | hle
    · rw [abs_of_nonpos (by linarith)]
      have := mul_le_mul_of_nonneg_left (show -((Fintype.card L : ℤ) - Fintype.card Q) ≤ k by
        linarith) h0
      linarith
    · rw [abs_of_nonneg (by linarith)]
      have := mul_le_mul_of_nonneg_left (show (Fintype.card L : ℤ) - Fintype.card Q ≤ #(Bad h) by
        linarith) h0
      linarith

end NearProjective
