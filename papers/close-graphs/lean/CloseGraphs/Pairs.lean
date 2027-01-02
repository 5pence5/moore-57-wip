import CloseGraphs.Tight

/-!
# The extreme case for `c = -1` is the pentagon
-/

namespace CloseGraphs

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {k c e μ : ℤ} {A B : Matrix V V ℤ}

/-- A finite set with a free involution is even. -/
theorem even_card (S : Finset V) (f : V → V) (hS : ∀ x ∈ S, f x ∈ S) (hf : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  have h : ∑ _x ∈ S, (1 : ZMod 2) = 0 :=
    sum_involution (fun x _ => f x) (fun _ _ => by decide) (fun x hx _ => hne x hx)
      (fun x hx => hS x hx) (fun x hx => hf x hx)
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-- Two commuting involutions acting freely give a multiple of four. -/
theorem four_dvd_card (S : Finset V) (f g : V → V) (fS : ∀ x ∈ S, f x ∈ S) (gS : ∀ x ∈ S, g x ∈ S)
    (ff : ∀ x ∈ S, f (f x) = x) (gg : ∀ x ∈ S, g (g x) = x) (fg : ∀ x ∈ S, f (g x) = g (f x))
    (hf : ∀ x ∈ S, f x ≠ x) (hg : ∀ x ∈ S, g x ≠ x) (hfg : ∀ x ∈ S, f x ≠ g x) : 4 ∣ S.card := by
  let o := Fintype.equivFin V
  let N := S.filter fun x => o x < o (g x)
  have hlt : ∀ x ∈ S, ¬ o x < o (g x) → o (g x) < o x := fun x hx h =>
    lt_of_le_of_ne (not_lt.1 h) fun h' => hg x hx (o.injective h')
  have hcard : S.card = 2 * N.card := by
    have h1 : N.card + (S.filter fun x => ¬ o x < o (g x)).card = S.card :=
      card_filter_add_card_filter_not (s := S) (fun x => o x < o (g x))
    have h2 : (S.filter fun x => ¬ o x < o (g x)).card = N.card := by
      refine card_bij' (fun x _ => g x) (fun x _ => g x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_filter] at hx ⊢
        refine ⟨gS x hx.1, ?_⟩
        rw [gg x hx.1]; exact hlt x hx.1 hx.2
      · intro x hx
        rw [mem_filter] at hx ⊢
        refine ⟨gS x hx.1, ?_⟩
        rw [gg x hx.1]; exact not_lt.2 hx.2.le
      · intro x hx; exact gg x (mem_filter.1 hx).1
      · intro x hx; exact gg x (mem_filter.1 hx).1
    omega
  have hN : Even N.card := by
    refine even_card N (fun x => if o (f x) < o (g (f x)) then f x else g (f x)) ?_ ?_ ?_
    · intro x hx
      have hx := (mem_filter.1 hx).1
      split_ifs with h
      · exact mem_filter.2 ⟨fS x hx, h⟩
      · refine mem_filter.2 ⟨gS _ (fS x hx), ?_⟩
        rw [gg _ (fS x hx)]; exact hlt _ (fS x hx) h
    · intro x hx
      have hx' := (mem_filter.1 hx).2
      have hx := (mem_filter.1 hx).1
      split_ifs with h h1 h1
      · exact ff x hx
      · rw [ff x hx] at h1; exact absurd hx' h1
      · rw [fg _ (fS x hx), ff x hx, gg x hx] at h1
        exact absurd hx' (not_lt.2 h1.le)
      · rw [fg _ (fS x hx), ff x hx, gg x hx]
    · intro x hx
      have hx := (mem_filter.1 hx).1
      split_ifs with h
      · exact hf x hx
      · intro h'
        have := congrArg g h'
        rw [gg _ (fS x hx)] at this
        exact hfg x hx this
  obtain ⟨t, ht⟩ := hN
  exact ⟨t, by omega⟩

/-- A sum of signs that is invariant under a free involution is the number of terms, mod 4. -/
theorem sum_signs (S : Finset V) (f : V → V) (F : V → ℤ) (hS : ∀ x ∈ S, f x ∈ S)
    (hf : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) (hF : ∀ x ∈ S, F x = 1 ∨ F x = -1)
    (hinv : ∀ x ∈ S, F (f x) = F x) : ∃ t : ℤ, ∑ x ∈ S, F x = S.card - 4 * t := by
  have h1 : Even (S.filter fun x => F x = -1).card := by
    refine even_card _ f ?_ (fun x hx => hf x (mem_filter.1 hx).1) (fun x hx => hne x (mem_filter.1 hx).1)
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hS x hx.1, by rw [hinv x hx.1]; exact hx.2⟩
  obtain ⟨t, ht⟩ := h1
  refine ⟨t, ?_⟩
  have h2 : ∑ x ∈ S, F x = ∑ x ∈ S, (1 - 2 * (if F x = -1 then 1 else 0 : ℤ)) := by
    refine sum_congr rfl fun x hx => ?_
    rcases hF x hx with h | h <;> rw [h] <;> simp
  rw [h2, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  have h3 : ∑ x ∈ S, (if F x = -1 then 1 else 0 : ℤ) = ((S.filter fun x => F x = -1).card : ℤ) := by
    rw [card_filter]; push_cast; rfl
  rw [h3, ht]; push_cast; ring

/-- If exactly one neighbour of `x` changes, it is unique. -/
theorem exists_unique (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) {x : V} (hx : p A B x = 1) :
    ∃ a, (A x a = 1 ∧ B x a = 0) ∧ ∀ y, A x y = 1 → B x y = 0 → y = a := by
  have h : p A B x = ((univ.filter fun y => A x y = 1 ∧ B x y = 0).card : ℤ) := by
    rw [p, card_filter]; push_cast
    refine sum_congr rfl fun y _ => ?_
    rcases hA.zo x y with h | h <;> rcases hB.zo x y with h' | h' <;> simp [h, h']
  rw [hx] at h
  obtain ⟨a, ha⟩ := card_eq_one.1 (by exact_mod_cast h.symm : _ = 1)
  have hm : ∀ y, (A x y = 1 ∧ B x y = 0) ↔ y = a := fun y => by
    have := Finset.ext_iff.1 ha y
    simpa using this
  exact ⟨a, (hm a).2 rfl, fun y h1 h2 => (hm y).1 ⟨h1, h2⟩⟩

/-- The structure of the changes when every changed row has one lost and one new neighbour. -/
theorem exists_maps (hA : IsSRG k c e μ A) (hB : IsSRG k c e μ B) (ht : tot A B = 2 * e + 2)
    (hval : ∀ x y, A x y ≠ B x y → p A B x = 1) :
    ∃ (S : Finset V) (s r : V → V), (∀ x, x ∈ S ↔ p A B x = 1) ∧ (S.card : ℤ) = 2 * e + 2 ∧
      (∀ x ∈ S, A x (s x) = 1 ∧ B x (s x) = 0) ∧ (∀ x ∈ S, B x (r x) = 1 ∧ A x (r x) = 0) ∧
      (∀ x ∈ S, s x ∈ S) ∧ (∀ x ∈ S, r x ∈ S) ∧ (∀ x ∈ S, s (s x) = x) ∧ (∀ x ∈ S, r (r x) = x) ∧
      (∀ x ∈ S, s x ≠ x) ∧ (∀ x ∈ S, r x ≠ x) ∧ (∀ x ∈ S, s x ≠ r x) ∧
      (∀ x ∈ S, ∀ y, y ≠ s x → y ≠ r x → A x y = B x y) ∧
      (∀ x ∈ S, ∀ y, w A B y x = A y (s x) - A y (r x)) ∧
      (∀ x ∈ S, ∀ y ∈ S, y ≠ s x → y ≠ r x → A y (s x) ≠ A y (r x)) ∧
      (∀ x ∈ S, s (r x) = r (s x)) ∧ ∀ x, x ∉ S → p A B x = 0 := by
  have hp01 : ∀ x, p A B x = 0 ∨ p A B x = 1 := fun x => by
    by_cases hx : 1 ≤ p A B x
    · obtain ⟨y, hy⟩ := exists_change hA hB hx
      exact Or.inr (hval x y hy)
    · left; have := p_nonneg hA hB x; omega
  have htba : tot B A = tot A B := sum_congr rfl fun x _ => p_swap hA hB x
  let S : Finset V := univ.filter fun x => p A B x = 1
  have mS : ∀ {x}, x ∈ S ↔ p A B x = 1 := fun {x} => by simp [S]
  have hS : (S.card : ℤ) = 2 * e + 2 := by
    rw [← ht, tot, card_filter]; push_cast
    refine sum_congr rfl fun x _ => ?_
    rcases hp01 x with h | h <;> simp [h]
  -- the lost neighbour `s x` and the new neighbour `r x`
  have h1 : ∀ x, ∃ a, x ∈ S → (A x a = 1 ∧ B x a = 0) ∧ ∀ y, A x y = 1 → B x y = 0 → y = a := fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨a, ha⟩ := exists_unique hA hB (mS.1 hx); exact ⟨a, fun _ => ha⟩
    · exact ⟨x, fun h => absurd h hx⟩
  have h2 : ∀ x, ∃ a, x ∈ S → (B x a = 1 ∧ A x a = 0) ∧ ∀ y, B x y = 1 → A x y = 0 → y = a := fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨a, ha⟩ := exists_unique hB hA (by rw [p_swap hA hB]; exact mS.1 hx)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨x, fun h => absurd h hx⟩
  choose s hs using h1
  choose r hr using h2
  have sS : ∀ x ∈ S, s x ∈ S := fun x hx => mS.2 <| hval _ x <| by
    rw [hA.symm, hB.symm (s x), (hs x hx).1.1, (hs x hx).1.2]; decide
  have rS : ∀ x ∈ S, r x ∈ S := fun x hx => mS.2 <| hval _ x <| by
    rw [hA.symm, hB.symm (r x), (hr x hx).1.1, (hr x hx).1.2]; decide
  have ss : ∀ x ∈ S, s (s x) = x := fun x hx =>
    ((hs _ (sS x hx)).2 x (by rw [hA.symm]; exact (hs x hx).1.1) (by rw [hB.symm]; exact (hs x hx).1.2)).symm
  have rr : ∀ x ∈ S, r (r x) = x := fun x hx =>
    ((hr _ (rS x hx)).2 x (by rw [hB.symm]; exact (hr x hx).1.1) (by rw [hA.symm]; exact (hr x hx).1.2)).symm
  have sne : ∀ x ∈ S, s x ≠ x := fun x hx h => by
    have := (hs x hx).1.1; rw [h, hA.diag] at this; omega
  have rne : ∀ x ∈ S, r x ≠ x := fun x hx h => by
    have := (hr x hx).1.1; rw [h, hB.diag] at this; omega
  have srne : ∀ x ∈ S, s x ≠ r x := fun x hx h => by
    have h3 := (hs x hx).1.1; rw [h, (hr x hx).1.2] at h3; omega
  have same : ∀ x ∈ S, ∀ y, y ≠ s x → y ≠ r x → A x y = B x y := fun x hx y h3 h4 => by
    rcases hA.zo x y with h | h <;> rcases hB.zo x y with h' | h'
    · rw [h, h']
    · exact absurd ((hr x hx).2 y h' h) h4
    · exact absurd ((hs x hx).2 y h h') h3
    · rw [h, h']
  -- the entry of `A D`
  have wform : ∀ x ∈ S, ∀ y, w A B y x = A y (s x) - A y (r x) := fun x hx y => by
    have : ∀ z, A y z * (A z x - B z x) =
        (if z = s x then A y z else 0) - (if z = r x then A y z else 0) := fun z => by
      rw [hA.symm z x, hB.symm z x]
      by_cases hz : z = s x
      · rw [ite_eq_left hz, ite_eq_right (by rw [hz]; exact srne x hx), hz, (hs x hx).1.1, (hs x hx).1.2]; ring
      · by_cases hz' : z = r x
        · rw [ite_eq_right hz, ite_eq_left hz', hz', (hr x hx).1.1, (hr x hx).1.2]; ring
        · rw [ite_eq_right hz, ite_eq_right hz', same x hx z hz hz']; ring
    rw [w, sum_congr rfl fun z _ => this z, sum_sub_distrib]; simp
  have split : ∀ x ∈ S, ∀ y ∈ S, y ≠ s x → y ≠ r x → A y (s x) ≠ A y (r x) := fun x hx y hy h3 h4 h5 => by
    have h6 := (eq_of_same hA hB ht (mS.1 hx).ge (mS.1 hy).ge (same x hx y h3 h4)).2
    rw [wform x hx, h5, sub_self, mS.1 hx] at h6
    omega
  -- `s` and `r` commute
  have sr : ∀ x ∈ S, s (r x) = r (s x) := fun x hx => by
    have ha := sS x hx
    have hy := rS _ ha
    have y1 : r (s x) ≠ s x := rne _ ha
    have y2 : r (s x) ≠ r x := fun h => by
      have := congrArg r h
      rw [rr _ ha, rr x hx] at this
      exact sne x hx this
    have h3 := split x hx _ hy y1 y2
    have h4 : A (r (s x)) (s x) = 0 := by rw [hA.symm]; exact (hr _ ha).1.2
    have h5 : A (r (s x)) (r x) = 1 := by
      rcases hA.zo (r (s x)) (r x) with h | h
      · exact absurd (h4.trans h.symm) h3
      · exact h
    have h6 : B (r (s x)) (r x) = 0 := by
      have hsame : B x (r (s x)) = A x (r (s x)) := (same x hx _ y1 y2).symm
      have h7 := w_add hA hB x (r (s x))
      have h8 := (eq_of_same hB hA (htba.trans ht) (by rw [p_swap hA hB]; exact (mS.1 hx).ge)
        (by rw [p_swap hA hB]; exact (mS.1 hy).ge) hsame).2
      have h9 : w B A (r (s x)) x = B (r (s x)) (r x) - B (r (s x)) (s x) := by
        have : ∀ z, B (r (s x)) z * (B z x - A z x) =
            (if z = r x then B (r (s x)) z else 0) - (if z = s x then B (r (s x)) z else 0) := fun z => by
          rw [hA.symm z x, hB.symm z x]
          by_cases hz : z = s x
          · rw [ite_eq_left hz, ite_eq_right (by rw [hz]; exact srne x hx), hz, (hs x hx).1.1, (hs x hx).1.2]; ring
          · by_cases hz' : z = r x
            · rw [ite_eq_right hz, ite_eq_left hz', hz', (hr x hx).1.1, (hr x hx).1.2]; ring
            · rw [ite_eq_right hz, ite_eq_right hz', same x hx z hz hz']; ring
        rw [w, sum_congr rfl fun z _ => this z, sum_sub_distrib]; simp
      have h10 : B (r (s x)) (s x) = 1 := by rw [hB.symm]; exact (hr _ ha).1.1
      rw [h9, h10, p_swap hA hB, mS.1 hx] at h8
      rcases hB.zo (r (s x)) (r x) with h | h
      · exact h
      · rw [h] at h8; omega
    exact ((hs _ (rS x hx)).2 _ (by rw [hA.symm]; exact h5) (by rw [hB.symm]; exact h6)).symm
  exact ⟨S, s, r, fun _ => mS, hS, fun x hx => (hs x hx).1, fun x hx => (hr x hx).1, sS, rS, ss, rr, sne,
    rne, srne, same, wform, split, sr, fun x hx => (hp01 x).resolve_right fun h => hx (mS.2 h)⟩

theorem tight_neg_one (hA : IsSRG k (-1) e μ A) (hB : IsSRG k (-1) e μ B) (hne : A ≠ B)
    (ht : tot A B = 2 * e + 2) : e = 1 := by
  have hval : ∀ x y, A x y ≠ B x y → p A B x = 1 := fun x y h => by
    rcases edge hA hB ht h with h | h | h <;> omega
  obtain ⟨S, s, r, mS', hS, -, -, sS, rS, ss, rr, sne, rne, srne, -, wform, split, sr, hp0⟩ :=
    exists_maps hA hB ht hval
  have mS : ∀ {x}, x ∈ S ↔ p A B x = 1 := fun {x} => mS' x
  have h4 := four_dvd_card S s r sS rS ss rr sr sne rne srne
  -- the partner of `a`
  let t : V → V := fun a => r (s a)
  have tS : ∀ a ∈ S, t a ∈ S := fun a ha => rS _ (sS a ha)
  have tt : ∀ a ∈ S, t (t a) = a := fun a ha => by
    simp only [t]; rw [sr _ (sS a ha), ss a ha, rr a ha]
  have tne : ∀ a ∈ S, t a ≠ a := fun a ha h => by
    have := congrArg r h
    simp only [t] at this
    rw [rr _ (sS a ha)] at this
    exact srne a ha this
  have tsplit : ∀ a ∈ S, ∀ y ∈ S, y ≠ a → y ≠ t a → A y a ≠ A y (t a) := fun a ha y hy h5 h6 => by
    have := split (s a) (sS a ha) y hy (by rw [ss a ha]; exact h5) h6
    rwa [ss a ha] at this
  have tout : ∀ a ∈ S, ∀ y, y ∉ S → A y a = A y (t a) := fun a ha y hy => by
    have hx := sS a ha
    have hpy : p A B y = 0 := hp0 y hy
    have h5 := wform (s a) hx y
    rw [ss a ha] at h5
    have h6 := w_add hA hB (s a) y
    have h7 := w_abs hB hA (s a) y
    rw [p_swap hA hB, hpy] at h7
    have h8 : A y (s a) = B y (s a) := by
      by_contra h; have := hval _ _ h; omega
    rw [h8, sub_self, mul_zero] at h6
    change A y a = A y (r (s a))
    omega
  have tinj : ∀ a ∈ S, ∀ b ∈ S, t a = t b → a = b := fun a ha b hb h => by
    rw [← tt a ha, h, tt b hb]
  -- two different pairs cannot be both joined or both unjoined
  have key : ∀ a ∈ S, ∀ b ∈ S, b ≠ a → b ≠ t a → A a (t a) ≠ A b (t b) := by
    intro a ha b hb hba hbt heq
    have hta := tS a ha
    have htb := tS b hb
    have n1 : t b ≠ a := fun h => hbt (by rw [← h, tt b hb])
    have n2 : t b ≠ t a := fun h => hba (tinj b hb a ha h)
    let g : V → ℤ := fun y => A y a - A y (t a)
    let h : V → ℤ := fun y => A y b - A y (t b)
    let E : ℤ := A a b - A a (t b) - A (t a) b + A (t a) (t b)
    have hsum : ∑ y, g y * h y = -E := by
      have e1 : ∀ u v, u ≠ v → ∑ y, A y u * A y v = -A u v + μ := fun u v huv => by
        have := hA.sq u v
        rw [ite_eq_right huv] at this
        rw [← sub_eq_zero] at this ⊢
        rw [← this]
        congr 1
        · exact sum_congr rfl fun y _ => by rw [hA.symm u y]
        · ring
      have : ∑ y, g y * h y = ∑ y, A y a * A y b - ∑ y, A y a * A y (t b) - ∑ y, A y (t a) * A y b +
          ∑ y, A y (t a) * A y (t b) := by
        rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by simp only [g, h]; ring
      rw [this, e1 _ _ hba.symm, e1 _ _ n1.symm, e1 _ _ hbt.symm, e1 _ _ n2.symm]; simp only [E]; ring
    let S' := S \ {a, t a, b, t b}
    have hsub : ({a, t a, b, t b} : Finset V) ⊆ S := by
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> assumption
    have hfour : ∀ F : V → ℤ, ∑ y ∈ ({a, t a, b, t b} : Finset V), F y = F a + F (t a) + F b + F (t b) := by
      intro F
      rw [sum_insert, sum_insert, sum_insert, sum_singleton]
      · ring
      · simpa using (tne b hb).symm
      · simp [hbt.symm, n2.symm]
      · simp [(tne a ha).symm, hba.symm, n1.symm]
    have hcard' : (S'.card : ℤ) = 2 * e - 2 := by
      have h5 := card_sdiff_add_card_eq_card hsub
      have h6 : (({a, t a, b, t b} : Finset V).card : ℤ) = 4 := by
        have := hfour fun _ => 1
        rw [sum_const, nsmul_eq_mul, mul_one] at this; rw [this]; norm_num
      have : (S'.card : ℤ) + 4 = S.card := by rw [← h6]; exact_mod_cast h5
      omega
    have hg0 : ∀ y, y ∉ S → g y * h y = 0 := fun y hy => by
      simp only [g]; rw [tout a ha y hy, sub_self, zero_mul]
    have hsplit : ∑ y, g y * h y = ∑ y ∈ S', g y * h y +
        (g a * h a + g (t a) * h (t a) + g b * h b + g (t b) * h (t b)) := by
      rw [← hfour fun y => g y * h y, sum_sdiff hsub]
      exact (sum_subset (subset_univ S) fun y _ hy => hg0 y hy).symm
    have mem' : ∀ y ∈ S', y ∈ S ∧ y ≠ a ∧ y ≠ t a ∧ y ≠ b ∧ y ≠ t b := fun y hy => by
      simpa [S', and_assoc] using hy
    have flip : ∀ u ∈ S, ∀ y ∈ S, y ≠ u → y ≠ t u →
        A (t y) u - A (t y) (t u) = -(A y u - A y (t u)) ∧
        (A y u - A y (t u) = 1 ∨ A y u - A y (t u) = -1) := fun u hu y hy h5 h6 => by
      have m1 := tsplit u hu y hy h5 h6
      have m2 := tsplit y hy u hu h5.symm fun h => h6 (by rw [h, tt y hy])
      rw [hA.symm u y, hA.symm u (t y)] at m2
      have m3 := tsplit u hu (t y) (tS y hy) (fun h => h6 (by rw [← h, tt y hy]))
        (fun h => h5 (tinj y hy u hu h))
      rcases hA.zo y u with a1 | a1 <;> rcases hA.zo y (t u) with a2 | a2 <;>
        rcases hA.zo (t y) u with a3 | a3 <;> rcases hA.zo (t y) (t u) with a4 | a4 <;>
        rw [a1, a2] at m1 <;> rw [a1, a3] at m2 <;> rw [a3, a4] at m3 <;> rw [a1, a2, a3, a4] <;>
        simp at m1 m2 m3 ⊢
    obtain ⟨q, hq⟩ := sum_signs S' t (fun y => g y * h y)
      (fun y hy => by
        obtain ⟨m0, m1, m2, m3, m4⟩ := mem' y hy
        simp only [S', mem_sdiff, mem_insert, mem_singleton, not_or]
        exact ⟨tS y m0, fun h => m2 (by rw [← h, tt y m0]), fun h => m1 (tinj y m0 a ha h),
          fun h => m4 (by rw [← h, tt y m0]), fun h => m3 (tinj y m0 b hb h)⟩)
      (fun y hy => tt y (mem' y hy).1) (fun y hy => tne y (mem' y hy).1)
      (fun y hy => by
        obtain ⟨m0, m1, m2, m3, m4⟩ := mem' y hy
        rcases (flip a ha y m0 m1 m2).2 with h5 | h5 <;> rcases (flip b hb y m0 m3 m4).2 with h6 | h6 <;>
          simp only [g, h, h5, h6] <;> decide)
      (fun y hy => by
        obtain ⟨m0, m1, m2, m3, m4⟩ := mem' y hy
        simp only [g, h]
        rw [(flip a ha y m0 m1 m2).1, (flip b hb y m0 m3 m4).1]; ring)
    have hE : E = 2 ∨ E = -2 := by
      obtain ⟨f1, f2⟩ := flip b hb a ha hba.symm n1.symm
      have : E = (A a b - A a (t b)) - (A (t a) b - A (t a) (t b)) := by simp only [E]; ring
      rw [this, f1]; omega
    have hends : g a * h a + g (t a) * h (t a) + g b * h b + g (t b) * h (t b) =
        -(A a (t a) + A b (t b)) * E := by
      simp only [g, h, E, hA.diag]
      rw [hA.symm (t a) a, hA.symm (t b) b, hA.symm b a, hA.symm b (t a), hA.symm (t b) a,
        hA.symm (t b) (t a)]
      ring
    rw [hq, hsum, hends, hcard', ← heq] at hsplit
    obtain ⟨z, hz⟩ := h4
    have hz' : (S.card : ℤ) = 4 * z := by exact_mod_cast hz
    rcases hA.zo a (t a) with h5 | h5 <;> rw [h5] at hsplit <;> rcases hE with h6 | h6 <;>
      rw [h6] at hsplit <;> omega
  -- at most two pairs
  obtain ⟨x, y, hxy⟩ := exists_p_pos hA hB hne
  have ha : x ∈ S := mS.2 (hval x y hxy)
  have hpos : 0 < S.card := card_pos.2 ⟨x, ha⟩
  have hle : S.card ≤ 4 := by
    by_contra hgt
    have pick : ∀ T : Finset V, T.card ≤ 4 → ∃ y ∈ S, y ∉ T := fun T hT => by
      by_contra hno; push Not at hno
      have := card_le_card (fun y hy => hno y hy : S ⊆ T); omega
    obtain ⟨b, hb, hb'⟩ := pick {x, t x} (card_le_two.trans (by norm_num))
    obtain ⟨d, hd, hd'⟩ := pick {x, t x, b, t b} card_le_four
    simp only [mem_insert, mem_singleton, not_or] at hb' hd'
    have k1 := key x ha b hb hb'.1 hb'.2
    have k2 := key x ha d hd hd'.1 hd'.2.1
    have k3 := key b hb d hd hd'.2.2.1 hd'.2.2.2
    rcases hA.zo x (t x) with h5 | h5 <;> rcases hA.zo b (t b) with h6 | h6 <;>
      rcases hA.zo d (t d) with h7 | h7 <;> simp [h5, h6, h7] at k1 k2 k3
  obtain ⟨z, hz⟩ := h4
  omega

end CloseGraphs
