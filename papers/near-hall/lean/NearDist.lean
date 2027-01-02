import Mathlib

/-!
# Nearly self-distributive Latin squares

If a Latin square of order `n` satisfies `x(yz) = (xy)(xz)` for all but fewer than `n²/30` of the
`n³` triples, then it agrees with an exactly left distributive Latin square except in a few cells.
-/

open Finset Equiv

set_option linter.unusedSectionVars false

namespace NearDist

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The table of `m` is a Latin square. -/
structure Latin (m : Q → Q → Q) : Prop where
  left : ∀ x, Function.Injective (m x)
  right : ∀ y, Function.Injective fun x => m x y

/-- The triples that break the left distributive law. -/
def fails (m : Q → Q → Q) : Finset (Q × Q × Q) :=
  {t | m t.1 (m t.2.1 t.2.2) ≠ m (m t.1 t.2.1) (m t.1 t.2.2)}

/-- The cells in which two tables differ. -/
def differ (m s : Q → Q → Q) : Finset (Q × Q) := {c | m c.1 c.2 ≠ s c.1 c.2}

/-- Number of places where two permutations differ. -/
def ham (f g : Perm Q) : ℕ := #{w | f w ≠ g w}

lemma ham_comm (f g : Perm Q) : ham f g = ham g f := by simp [ham, ne_comm]

lemma ham_tri (f g h : Perm Q) : ham f h ≤ ham f g + ham g h := by
  unfold ham
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro w hw
  simp only [mem_union, mem_filter, mem_univ, true_and] at hw ⊢
  by_contra hc
  push Not at hc
  exact hw (hc.1.trans hc.2)

lemma ham_left (k f g : Perm Q) : ham (k * f) (k * g) = ham f g := by simp [ham]

lemma ham_right (k f g : Perm Q) : ham (f * k) (g * k) = ham f g := by
  unfold ham
  refine card_bij (fun w _ => k w) (fun w hw => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩)
    (by simp) fun w hw => ⟨k.symm w, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
  have := (mem_filter.mp hw).2
  simpa using this

lemma ham_inv (f g : Perm Q) : ham f⁻¹ g⁻¹ = ham f g := by
  rw [← ham_left f, ← ham_right g]; simp [ham_comm]

/-- Conjugating by close permutations. -/
lemma ham_conj (f f' g g' : Perm Q) :
    ham (f * g * f⁻¹) (f' * g' * f'⁻¹) ≤ 2 * ham f f' + ham g g' := by
  have h1 := ham_tri (f * g * f⁻¹) (f' * g * f⁻¹) (f' * g' * f'⁻¹)
  have h2 := ham_tri (f' * g * f⁻¹) (f' * g' * f⁻¹) (f' * g' * f'⁻¹)
  have e1 : ham (f * g * f⁻¹) (f' * g * f⁻¹) = ham f f' := by rw [ham_right, ham_right]
  have e2 : ham (f' * g * f⁻¹) (f' * g' * f⁻¹) = ham g g' := by rw [ham_right, ham_left]
  have e3 : ham (f' * g' * f⁻¹) (f' * g' * f'⁻¹) = ham f f' := by rw [ham_left, ham_inv]
  omega

section
variable {m : Q → Q → Q} (hm : Latin m)
include hm

/-- The row of `x` as a permutation. -/
noncomputable def L (x : Q) : Perm Q :=
  Equiv.ofBijective (m x) (Finite.injective_iff_bijective.mp (hm.left x))

@[simp] lemma L_apply (x y : Q) : L hm x y = m x y := rfl

lemma ham_rows {x y : Q} (h : x ≠ y) : ham (L hm x) (L hm y) = Fintype.card Q := by
  unfold ham
  have : ∀ w ∈ (univ : Finset Q), L hm x w ≠ L hm y w := fun w _ hw => h (hm.right w hw)
  rw [filter_true_of_mem this, card_univ]

/-- Number of failing triples that begin with `x, y`. -/
def fl (_ : Latin m) (x y : Q) : ℕ := #{w | m x (m y w) ≠ m (m x y) (m x w)}

lemma fl_eq (x y : Q) : ham (L hm x * L hm y * (L hm x)⁻¹) (L hm (m x y)) = fl hm x y := by
  rw [← ham_right (L hm x)]; simp [ham, fl]

lemma sum_fl : ∑ c : Q × Q, fl hm c.1 c.2 = #(fails m) := by
  simp only [fl, fails, card_filter, Fintype.sum_prod_type]

lemma sum_inj (φ : Q → Q × Q) (hφ : Function.Injective φ) :
    ∑ a, fl hm (φ a).1 (φ a).2 ≤ #(fails m) := by
  rw [← sum_fl hm, ← sum_image (s := univ) (g := φ) (f := fun c => fl hm c.1 c.2) hφ.injOn]
  exact sum_le_sum_of_subset (subset_univ _)

/-- The conjugate of a row by a row is close to a row. -/
lemma near (x y : Q) : ∃ w, Fintype.card Q * ham (L hm x * L hm y * (L hm x)⁻¹) (L hm w)
    ≤ 5 * #(fails m) := by
  let b : Q → Q := fun a => (L hm a)⁻¹ y
  have hb : ∀ a, m a (b a) = y := fun a => (L hm a).apply_symm_apply y
  have hbi : Function.Injective b := fun a a' h => by
    have h1 := hb a; rw [h, ← hb a'] at h1; exact hm.right _ h1
  have key : ∀ a, ham (L hm x * L hm y * (L hm x)⁻¹) (L hm (m (m x a) (m x (b a)))) ≤
      fl hm a (b a) + (2 * fl hm x a + fl hm x (b a)) + fl hm (m x a) (m x (b a)) := by
    intro a
    have h1 := ham_conj (L hm x) (L hm x) (L hm y) (L hm a * L hm (b a) * (L hm a)⁻¹)
    have h2 := fl_eq hm a (b a)
    rw [hb, ham_comm] at h2
    rw [h2] at h1
    have h0 : ham (L hm x) (L hm x) = 0 := by simp [ham]
    have h3 := ham_conj (L hm x * L hm a * (L hm x)⁻¹) (L hm (m x a))
      (L hm x * L hm (b a) * (L hm x)⁻¹) (L hm (m x (b a)))
    rw [fl_eq, fl_eq] at h3
    have h4 := fl_eq hm (m x a) (m x (b a))
    have e : L hm x * (L hm a * L hm (b a) * (L hm a)⁻¹) * (L hm x)⁻¹ =
      (L hm x * L hm a * (L hm x)⁻¹) * (L hm x * L hm (b a) * (L hm x)⁻¹) *
        (L hm x * L hm a * (L hm x)⁻¹)⁻¹ := by group
    rw [e] at h1
    have t1 := ham_tri (L hm x * L hm y * (L hm x)⁻¹) _ (L hm (m x a) * L hm (m x (b a)) *
      (L hm (m x a))⁻¹) |>.trans (Nat.add_le_add h1 h3)
    have t2 := ham_tri (L hm x * L hm y * (L hm x)⁻¹) (L hm (m x a) * L hm (m x (b a)) *
      (L hm (m x a))⁻¹) (L hm (m (m x a) (m x (b a))))
    omega
  have s1 := sum_inj hm (fun a => (a, b a)) fun a a' h => (Prod.ext_iff.mp h).1
  have s2 := sum_inj hm (fun a => (x, a)) fun a a' h => (Prod.ext_iff.mp h).2
  have s3 := sum_inj hm (fun a => (x, b a)) fun a a' h => hbi (Prod.ext_iff.mp h).2
  have s4 := sum_inj hm (fun a => (m x a, m x (b a))) fun a a' h => hm.left x (Prod.ext_iff.mp h).1
  have hsum := sum_le_sum fun a (_ : a ∈ univ) => key a
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have : Nonempty Q := ⟨x⟩
  obtain ⟨a, -, ha⟩ := exists_min_image univ
    (fun a => ham (L hm x * L hm y * (L hm x)⁻¹) (L hm (m (m x a) (m x (b a))))) univ_nonempty
  refine ⟨m (m x a) (m x (b a)), le_trans ?_ (hsum.trans (by simp only at s1 s2 s3 s4; omega))⟩
  have := card_nsmul_le_sum univ _ _ ha
  simpa using this

/-- The corrected product. -/
noncomputable def star (x y : Q) : Q := (near hm x y).choose

lemma star_spec (x y : Q) : Fintype.card Q *
    ham (L hm x * L hm y * (L hm x)⁻¹) (L hm (star hm x y)) ≤ 5 * #(fails m) :=
  (near hm x y).choose_spec

variable (hN : 30 * #(fails m) < Fintype.card Q ^ 2)
include hN

lemma eq_of_ham {x y : Q} (h : Fintype.card Q * ham (L hm x) (L hm y) ≤ 30 * #(fails m)) :
    x = y := by
  by_contra hne
  rw [ham_rows hm hne] at h
  nlinarith

lemma star_eq {x y w : Q} (h : Fintype.card Q * ham (L hm x * L hm y * (L hm x)⁻¹) (L hm w) ≤
    25 * #(fails m)) : star hm x y = w := by
  apply eq_of_ham hm hN
  have h1 := ham_tri (L hm (star hm x y)) (L hm x * L hm y * (L hm x)⁻¹) (L hm w)
  rw [ham_comm (L hm (star hm x y)) (L hm x * L hm y * (L hm x)⁻¹)] at h1
  have h2 := star_spec hm x y
  have h3 := Nat.mul_le_mul_left (Fintype.card Q) h1
  rw [Nat.mul_add] at h3
  omega

lemma star_distrib (x y z : Q) :
    star hm x (star hm y z) = star hm (star hm x y) (star hm x z) := by
  symm
  apply star_eq hm hN
  have h1 := ham_conj (L hm (star hm x y)) (L hm x * L hm y * (L hm x)⁻¹) (L hm (star hm x z))
    (L hm x * L hm z * (L hm x)⁻¹)
  have h2 := ham_conj (L hm x) (L hm x) (L hm y * L hm z * (L hm y)⁻¹) (L hm (star hm y z))
  have h0 : ham (L hm x) (L hm x) = 0 := by simp [ham]
  have e : L hm x * (L hm y * L hm z * (L hm y)⁻¹) * (L hm x)⁻¹ =
      (L hm x * L hm y * (L hm x)⁻¹) * (L hm x * L hm z * (L hm x)⁻¹) *
        (L hm x * L hm y * (L hm x)⁻¹)⁻¹ := by group
  rw [e] at h2
  have t1 := (ham_tri _ _ _).trans (Nat.add_le_add h1 h2)
  have t2 := (ham_tri _ _ _).trans (Nat.add_le_add_right t1
    (ham (L hm x * L hm (star hm y z) * (L hm x)⁻¹) (L hm (star hm x (star hm y z)))))
  rw [ham_comm (L hm (star hm x y)), ham_comm (L hm (star hm x z)), h0] at t2
  have s1 := star_spec hm x y
  have s2 := star_spec hm x z
  have s3 := star_spec hm y z
  have s4 := star_spec hm x (star hm y z)
  have t3 := Nat.mul_le_mul_left (Fintype.card Q) t2
  simp only [Nat.mul_add, Nat.mul_left_comm (Fintype.card Q) 2] at t3
  omega

lemma star_left (x : Q) : Function.Injective (star hm x) := by
  intro y z h
  apply eq_of_ham hm hN
  have s1 := star_spec hm x y
  have s2 := star_spec hm x z
  have h1 := ham_tri (L hm x * L hm y * (L hm x)⁻¹) (L hm (star hm x y))
    (L hm x * L hm z * (L hm x)⁻¹)
  rw [ham_right, ham_left, h, ham_comm (L hm (star hm x z)), ← h] at h1
  rw [← h] at s2
  have h3 := Nat.mul_le_mul_left (Fintype.card Q) h1
  rw [Nat.mul_add] at h3
  omega

/-- In a changed cell nearly all triples fail. -/
lemma card_differ : 25 * #(differ m (star hm)) ≤ Fintype.card Q ∧
    5 * Fintype.card Q * #(differ m (star hm)) ≤ 6 * #(fails m) := by
  have h1 : ∀ c ∈ differ m (star hm), 5 * Fintype.card Q ≤ 6 * fl hm c.1 c.2 := by
    rintro ⟨x, y⟩ hc
    have hne : m x y ≠ star hm x y := by simpa [differ] using hc
    have h1 := ham_tri (L hm (m x y)) (L hm x * L hm y * (L hm x)⁻¹) (L hm (star hm x y))
    rw [ham_rows hm hne, ham_comm (L hm (m x y)), fl_eq] at h1
    have h2 := star_spec hm x y
    simp only
    by_contra hc
    push Not at hc
    have h3 : Fintype.card Q < 6 * ham (L hm x * L hm y * (L hm x)⁻¹) (L hm (star hm x y)) := by
      omega
    nlinarith
  have h2 := card_nsmul_le_sum _ _ _ h1
  have h3 : ∑ c ∈ differ m (star hm), 6 * fl hm c.1 c.2 ≤ 6 * #(fails m) := by
    rw [← mul_sum, ← sum_fl hm]
    exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
  have h4 : 5 * Fintype.card Q * #(differ m (star hm)) ≤ 6 * #(fails m) := by
    simp only [smul_eq_mul] at h2; linarith
  refine ⟨?_, h4⟩
  have hpos : 0 < Fintype.card Q := by
    rcases Nat.eq_zero_or_pos (Fintype.card Q) with h | h
    · rw [h] at hN; simp at hN
    · exact h
  by_contra hc
  push Not at hc
  nlinarith

/-- For any three elements, a common translate avoids all changed cells. -/
lemma exists_good (x y z : Q) : ∃ h, star hm h x = m h x ∧ star hm h y = m h y ∧
    star hm (star hm h x) (star hm h z) = m (star hm h x) (star hm h z) ∧
    star hm (star hm h y) (star hm h z) = m (star hm h y) (star hm h z) := by
  let S := differ m (star hm)
  have hS := (card_differ hm hN).1
  have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
  have mS : ∀ p q, (p, q) ∉ S → star hm p q = m p q := fun p q h => by
    have : ¬ (m p q ≠ star hm p q) := by simpa [S, differ] using h
    exact (not_not.mp this).symm
  let B : Q → Finset Q := fun a => {h | (h, a) ∈ S}
  let C : Q → Finset Q := fun a => {h | (h, a) ∉ S ∧ (star hm h a, star hm h z) ∈ S}
  have hB : ∀ a, #(B a) ≤ #S := fun a =>
    card_le_card_of_injOn (fun h => (h, a)) (by intro h hh; simpa [B] using hh)
      fun h _ h' _ e => (Prod.ext_iff.mp e).1
  have hC : ∀ a, #(C a) ≤ #S := fun a =>
    card_le_card_of_injOn (fun h => (star hm h a, star hm h z))
      (by intro h hh; have := mem_filter.mp hh; exact this.2.2)
      fun h hh h' hh' e => by
        have e1 := (Prod.ext_iff.mp e).1
        have a1 := (mem_filter.mp hh).2.1
        have a2 := (mem_filter.mp hh').2.1
        simp only at e1
        rw [mS _ _ a1, mS _ _ a2] at e1
        exact hm.right a e1
  have hlt : #((B x ∪ B y) ∪ (C x ∪ C y)) < #(univ : Finset Q) := by
    have h1 := card_union_le (B x ∪ B y) (C x ∪ C y)
    have h2 := card_union_le (B x) (B y)
    have h3 := card_union_le (C x) (C y)
    have := hB x; have := hB y; have := hC x; have := hC y
    rw [card_univ]
    change 25 * #S ≤ _ at hS
    omega
  obtain ⟨h, -, hh⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [B, C, mem_union, mem_filter, mem_univ, true_and, not_or, not_and] at hh
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hh
  exact ⟨h, mS _ _ h1, mS _ _ h2, mS _ _ (h3 h1), mS _ _ (h4 h2)⟩

lemma star_right (z : Q) : Function.Injective fun x => star hm x z := by
  intro x y hxy
  simp only at hxy
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_good hm hN x y z
  have e := congrArg (star hm h) hxy
  rw [star_distrib hm hN h x z, star_distrib hm hN h y z, h3, h4] at e
  have := hm.right _ e
  rw [h1, h2] at this
  exact hm.left h this

end

/-- **Main theorem.**  A Latin square in which fewer than `n²/30` triples break the left
distributive law agrees with a left distributive Latin square outside few cells. -/
theorem repair {m : Q → Q → Q} (hm : Latin m) (hN : 30 * #(fails m) < Fintype.card Q ^ 2) :
    ∃ s : Q → Q → Q, Latin s ∧ (∀ x y z, s x (s y z) = s (s x y) (s x z)) ∧
      5 * Fintype.card Q * #(differ m s) ≤ 6 * #(fails m) :=
  ⟨star hm, ⟨star_left hm hN, star_right hm hN⟩, star_distrib hm hN, (card_differ hm hN).2⟩

/-- A Steiner triple system: `m x y` is the third point of the block through `x ≠ y`,
and `m x x = x`. -/
structure Steiner (m : Q → Q → Q) : Prop where
  idem : ∀ x, m x x = x
  comm : ∀ x y, m x y = m y x
  inv : ∀ x y, m x (m x y) = y

lemma Steiner.latin {m : Q → Q → Q} (h : Steiner m) : Latin m := by
  have hl : ∀ x, Function.Injective (m x) := fun x => (show Function.Involutive (m x) from h.inv x).injective
  exact ⟨hl, fun y a b e => hl y (by simpa only [h.comm y] using e)⟩

/-- A Hall triple system: a Steiner triple system in which every triangle spans a plane of nine
points, which is the same as the distributive law. -/
structure Hall (m : Q → Q → Q) : Prop extends Steiner m where
  distrib : ∀ x y z, m x (m y z) = m (m x y) (m x z)

/-- **Triple systems.**  If fewer than `v²/30` ordered triples break the distributive law, the
system arises from a Hall triple system on the same points by changing few products. -/
theorem steiner_repair {m : Q → Q → Q} (h : Steiner m)
    (hN : 30 * #(fails m) < Fintype.card Q ^ 2) :
    ∃ s : Q → Q → Q, Hall s ∧ 5 * Fintype.card Q * #(differ m s) ≤ 6 * #(fails m) := by
  have hm := h.latin
  have hd := star_distrib hm hN
  have hl := star_left hm hN
  have hid : ∀ x, star hm x x = x := fun x => star_eq hm hN (by simp [ham])
  have hinv : ∀ x y, star hm x (star hm x y) = y := by
    intro x y
    apply star_eq hm hN
    have hx : L hm x * L hm x = 1 := by ext w; simp [h.inv]
    have hx' : (L hm x)⁻¹ = L hm x := inv_eq_of_mul_eq_one_left hx
    have e : ham (L hm x * L hm (star hm x y) * (L hm x)⁻¹) (L hm y) =
        ham (L hm x * L hm y * (L hm x)⁻¹) (L hm (star hm x y)) := by
      rw [ham_comm, ← ham_left (L hm x), ← ham_right (L hm x)⁻¹]
      congr 1
      rw [hx']
      calc _ = (L hm x * L hm x) * L hm (star hm x y) * (L hm x * L hm x) := by group
        _ = _ := by rw [hx]; simp
    rw [e]
    have := star_spec hm x y
    omega
  have hcomm : ∀ x y, star hm x y = star hm y x := by
    intro x y
    -- a translate where both orders are unchanged
    obtain ⟨k, hk⟩ : ∃ k, star hm (star hm k x) (star hm k y) = m (star hm k x) (star hm k y) ∧
        star hm (star hm k y) (star hm k x) = m (star hm k y) (star hm k x) := by
      have hS := (card_differ hm hN).1
      have hpos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨x⟩
      have mS : ∀ p q, (p, q) ∉ differ m (star hm) → star hm p q = m p q := fun p q h => by
        have : ¬ (m p q ≠ star hm p q) := by simpa [differ] using h
        exact (not_not.mp this).symm
      have hr := star_right hm hN
      let C : Q → Q → Finset Q := fun a b => {k | (star hm k a, star hm k b) ∈ differ m (star hm)}
      have hC : ∀ a b, #(C a b) ≤ #(differ m (star hm)) := fun a b =>
        card_le_card_of_injOn (fun k => (star hm k a, star hm k b))
          (by intro k hk; exact (mem_filter.mp hk).2)
          fun k _ k' _ e => hr a (Prod.ext_iff.mp e).1
      have hlt : #(C x y ∪ C y x) < #(univ : Finset Q) := by
        have h1 := card_union_le (C x y) (C y x)
        have := hC x y; have := hC y x
        rw [card_univ]; omega
      obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card hlt
      simp only [C, mem_union, mem_filter, mem_univ, true_and, not_or] at hk
      exact ⟨k, mS _ _ hk.1, mS _ _ hk.2⟩
    apply hl k
    rw [hd k x y, hd k y x, hk.1, hk.2, h.comm]
  exact ⟨star hm, ⟨⟨hid, hcomm, hinv⟩, hd⟩, (card_differ hm hN).2⟩

/-- Conversely, each changed cell spoils at most `5n` triples. -/
theorem fails_le {m s : Q → Q → Q} (hs : Latin s)
    (hd : ∀ x y z, s x (s y z) = s (s x y) (s x z)) :
    #(fails m) ≤ 5 * (Fintype.card Q * #(differ m s)) := by
  let S := differ m s
  have mS : ∀ p q, (p, q) ∉ S → m p q = s p q := fun p q h => by
    have : ¬ (m p q ≠ s p q) := by simpa [S, differ] using h
    exact not_not.mp this
  -- a family of triples that is determined by a changed cell and one more element
  have key : ∀ φ : Q × Q × Q → Q × (Q × Q), Function.Injective φ →
      #({t | (φ t).2 ∈ S} : Finset (Q × Q × Q)) ≤ Fintype.card Q * #S := by
    intro φ hφ
    rw [← card_univ, ← card_product]
    exact card_le_card_of_injOn φ (by intro t ht; simpa using ht) hφ.injOn
  have k1 := key (fun t => (t.1, (t.2.1, t.2.2))) (by rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simpa using h)
  have k2 := key (fun t => (t.2.1, (t.1, s t.2.1 t.2.2))) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl, h⟩ := h
    exact ⟨rfl, rfl, hs.left _ h⟩)
  have k3 := key (fun t => (t.2.2, (t.1, t.2.1))) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
  have k4 := key (fun t => (t.2.1, (t.1, t.2.2))) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp only [Prod.mk.injEq] at h ⊢; tauto)
  have k5 := key (fun t => (t.1, (s t.1 t.2.1, s t.1 t.2.2))) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, h1, h2⟩ := h
    exact ⟨rfl, hs.left _ h1, hs.left _ h2⟩)
  have hsub : fails m ⊆ (({t | (t.2.1, t.2.2) ∈ S} : Finset (Q × Q × Q)) ∪
      ({t | (t.1, s t.2.1 t.2.2) ∈ S} : Finset (Q × Q × Q))) ∪
      ((({t | (t.1, t.2.1) ∈ S} : Finset (Q × Q × Q)) ∪
        ({t | (t.1, t.2.2) ∈ S} : Finset (Q × Q × Q))) ∪
        ({t | (s t.1 t.2.1, s t.1 t.2.2) ∈ S} : Finset (Q × Q × Q))) := by
    rintro ⟨a, b, c⟩ h
    by_contra hc
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at hc
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hc
    apply (mem_filter.mp h).2
    simp only
    rw [mS _ _ h1, mS _ _ h2, mS _ _ h3, mS _ _ h4, mS _ _ h5, hd]
  have c0 := card_le_card hsub
  have c1 := c0.trans (card_union_le _ _)
  have c2 := card_union_le ({t | (t.2.1, t.2.2) ∈ S} : Finset (Q × Q × Q))
    ({t | (t.1, s t.2.1 t.2.2) ∈ S} : Finset (Q × Q × Q))
  have c3 := card_union_le (({t | (t.1, t.2.1) ∈ S} : Finset (Q × Q × Q)) ∪
        ({t | (t.1, t.2.2) ∈ S} : Finset (Q × Q × Q)))
        ({t | (s t.1 t.2.1, s t.1 t.2.2) ∈ S} : Finset (Q × Q × Q))
  have c4 := card_union_le ({t | (t.1, t.2.1) ∈ S} : Finset (Q × Q × Q))
        ({t | (t.1, t.2.2) ∈ S} : Finset (Q × Q × Q))
  change _ ≤ 5 * (Fintype.card Q * #S)
  simp only at k1 k2 k3 k4 k5
  omega

/-- If the points carry no Hall triple system, at least `v²/30` ordered triples fail. -/
theorem many_fail {m : Q → Q → Q} (h : Steiner m) (hH : ¬ ∃ s : Q → Q → Q, Hall s) :
    Fintype.card Q ^ 2 ≤ 30 * #(fails m) := by
  by_contra hc
  obtain ⟨s, hs, -⟩ := steiner_repair h (not_le.mp hc)
  exact hH ⟨s, hs⟩

end NearDist
