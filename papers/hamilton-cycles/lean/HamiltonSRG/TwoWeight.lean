import Mathlib

/-! # Weights on the pairs of a set of positions on a circle -/

namespace HamSRG
open Finset

/-- The distance of `x` and `y` on a circle of length `k`. -/
def cd (k x y : ℕ) : ℕ := min (x - y + (y - x)) (k - (x - y + (y - x)))

/-- The sum of `f` of the distance over all ordered pairs in `B`. -/
def S {R : Type*} [AddCommMonoid R] (k : ℕ) (f : ℕ → R) (B : Finset ℕ) : R :=
  ∑ x ∈ B, ∑ y ∈ B, if x = y then 0 else f (cd k x y)

/-- The span of `B`. -/
def sp (B : Finset ℕ) (ne : B.Nonempty) : ℕ := B.max' ne - B.min' ne

theorem cd_comm (k x y : ℕ) : cd k x y = cd k y x := by unfold cd; rw [add_comm]

section
variable {R : Type*} [CommRing R] {k : ℕ} {f : ℕ → R}

theorem S_insert {m : ℕ} {B : Finset ℕ} (h : m ∉ B) :
    S k f (insert m B) = S k f B + 2 * ∑ y ∈ B, f (cd k m y) := by
  unfold S
  rw [sum_insert h, sum_insert h]
  simp only [ite_true, zero_add]
  have e : ∀ x ∈ B, (∑ y ∈ insert m B, if x = y then (0 : R) else f (cd k x y)) =
      f (cd k m x) + ∑ y ∈ B, if x = y then 0 else f (cd k x y) := by
    intro x hx
    have : x ≠ m := fun e => h (e ▸ hx)
    rw [sum_insert h, ite_eq_right this, cd_comm]
  rw [sum_congr rfl e, sum_add_distrib]
  have e' : (∑ y ∈ B, if m = y then (0 : R) else f (cd k m y)) = ∑ y ∈ B, f (cd k m y) :=
    sum_congr rfl fun y hy => ite_eq_right fun (e : m = y) => h (e ▸ hy)
  rw [e']; ring

/-- Leaving out one element at a time. -/
theorem S_erase (B : Finset ℕ) : ∑ x ∈ B, S k f (B.erase x) = ((#B : R) - 2) * S k f B := by
  have e : ∀ x ∈ B, S k f (B.erase x) =
      S k f B - 2 * ∑ y ∈ B, if x = y then 0 else f (cd k x y) := by
    intro x hx
    have h := S_insert (k := k) (f := f) (notMem_erase x B)
    rw [insert_erase hx] at h
    have : (∑ y ∈ B, if x = y then (0 : R) else f (cd k x y)) =
        ∑ y ∈ B.erase x, f (cd k x y) := by
      rw [← insert_erase hx, sum_insert (notMem_erase x B), erase_insert (notMem_erase x B)]
      simp only [ite_true, zero_add]
      exact sum_congr rfl fun y hy => ite_eq_right (ne_of_mem_erase hy).symm
    rw [this, h]; ring
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  change _ - 2 * S k f B = _
  ring

@[simp] theorem S_empty : S k f ∅ = 0 := by simp [S]
end

theorem peel {n : ℕ} {B : Finset ℕ} (h : #B = n + 1) :
    ∃ m B', m ∉ B' ∧ B = insert m B' ∧ (∀ x ∈ B', x < m) ∧ #B' = n := by
  have ne : B.Nonempty := card_pos.1 (by omega)
  refine ⟨B.max' ne, B.erase (B.max' ne), notMem_erase _ _, (insert_erase (max'_mem _ _)).symm,
    fun x hx => lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase hx)) (ne_of_mem_erase hx), ?_⟩
  rw [card_erase_of_mem (max'_mem _ _), h, Nat.add_sub_cancel]

/-! ### Bounds from consecutive pairs -/

/-- If `f ≤ β · distance + γ` and `f ≤ M`, use the first for consecutive pairs, the second for all
others. -/
theorem chain {k : ℕ} {f : ℕ → ℝ} {β γ M : ℝ}
    (h1 : ∀ x y, y < x → x < k → f (cd k x y) ≤ β * ((x : ℝ) - y) + γ)
    (h2 : ∀ x y, y < x → x < k → f (cd k x y) ≤ M) :
    ∀ n B, #B = n + 1 → ∀ ne : B.Nonempty, (∀ x ∈ B, x < k) →
      S k f B ≤ 2 * (β * ((B.max' ne : ℝ) - B.min' ne) + γ * n + M * (n * (n - 1) / 2)) := by
  intro n
  induction n with
  | zero =>
    intro B hB ne _
    obtain ⟨a, rfl⟩ := card_eq_one.1 hB
    simp [S]
  | succ n ih =>
    intro B hB ne lt
    obtain ⟨m, B', hm, rfl, hl, hc⟩ := peel hB
    have ne' : B'.Nonempty := card_pos.1 (by omega)
    have I := ih B' hc ne' fun x hx => lt x (mem_insert_of_mem hx)
    have mk := lt m (mem_insert_self _ _)
    set t := B'.max' ne'
    have ht : t ∈ B' := max'_mem _ _
    have e1 : (insert m B').max' ne = m := by
      refine le_antisymm (max'_le _ _ _ fun x hx => ?_) (le_max' _ _ (mem_insert_self _ _))
      rcases mem_insert.1 hx with rfl | hx
      · exact le_rfl
      · exact (hl x hx).le
    have e2 : (insert m B').min' ne = B'.min' ne' := by
      refine le_antisymm (min'_le _ _ (mem_insert_of_mem (min'_mem _ _))) (le_min' _ _ _ fun x hx => ?_)
      rcases mem_insert.1 hx with rfl | hx
      · exact (hl _ (min'_mem _ _)).le
      · exact min'_le _ _ hx
    have sum : ∑ y ∈ B', f (cd k m y) ≤ β * ((m : ℝ) - t) + γ + M * n := by
      rw [← insert_erase ht, sum_insert (notMem_erase _ _)]
      have a := h1 m t (hl t ht) mk
      have b := sum_le_sum fun y (hy : y ∈ B'.erase t) => h2 m y (hl y (mem_of_mem_erase hy)) mk
      rw [sum_const, card_erase_of_mem ht, hc, Nat.add_sub_cancel, nsmul_eq_mul] at b
      linarith
    rw [S_insert hm, e1, e2]
    push_cast
    nlinarith

theorem cd_real {k x y : ℕ} (h : y < x) : (cd k x y : ℝ) ≤ (x : ℝ) - y := by
  have : cd k x y + y ≤ x := by unfold cd; omega
  have : (cd k x y : ℝ) + y ≤ x := by exact_mod_cast this
  linarith

theorem sp_cast (B : Finset ℕ) (ne : B.Nonempty) : (sp B ne : ℝ) = (B.max' ne : ℝ) - B.min' ne := by
  unfold sp; rw [Nat.cast_sub (min'_le _ _ (max'_mem _ _))]

theorem gap_sq (n : ℕ) : 0 ≤ ((n : ℝ) - 1) * (n - 2) := by
  rcases n with _ | _ | n
  · norm_num
  · norm_num
  · push_cast
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith

/-- **(d)** The weights `2 min(t, 1/3) - 7/9` on pairs and `8/9` on elements. -/
theorem weight_third {k : ℕ} (hk : 2 ≤ k) (B : Finset ℕ) (ne : B.Nonempty) (lt : ∀ x ∈ B, x < k) :
    S k (fun g => 2 * min ((g : ℝ) / k) (1 / 3) - 2 / 3 - 1 / 9) B + 2 * (8 / 9) * #B ≤
      2 * (1 + 2 * (sp B ne : ℝ) / k) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨n, hn⟩ : ∃ n, #B = n + 1 := ⟨#B - 1, by have := card_pos.2 ne; omega⟩
  have c := chain (k := k) (f := fun g => 2 * min ((g : ℝ) / k) (1 / 3) - 2 / 3 - 1 / 9)
    (β := 2 / k) (γ := -7 / 9) (M := -1 / 9) (fun x y h _ => by
      have a : (cd k x y : ℝ) / k ≤ ((x : ℝ) - y) / k := by gcongr; exact cd_real h
      have b := min_le_left ((cd k x y : ℝ) / k) (1 / 3)
      have : 2 / (k : ℝ) * ((x : ℝ) - y) = 2 * (((x : ℝ) - y) / k) := by ring
      linarith) (fun x y _ _ => by
      have b := min_le_right ((cd k x y : ℝ) / k) (1 / 3)
      linarith) n B hn ne lt
  have e : 2 * (sp B ne : ℝ) / k = 2 / k * ((B.max' ne : ℝ) - B.min' ne) := by rw [sp_cast]; ring
  rw [e, hn]; push_cast
  nlinarith [gap_sq n]

/-- **(d)** with `ε = 2/k` of room. -/
theorem weight_third' {k : ℕ} (hk : 2 ≤ k) (B : Finset ℕ) (ne : B.Nonempty) (lt : ∀ x ∈ B, x < k) :
    S k (fun g => 2 * min ((g : ℝ) / k) (1 / 3) - 2 / 3 - 1 / 9 - 2 / k / 3) B +
      2 * (8 / 9 + 2 * (2 / k) / 3) * #B ≤ 2 * (1 + 2 / k * ((sp B ne : ℝ) + 1)) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨n, hn⟩ : ∃ n, #B = n + 1 := ⟨#B - 1, by have := card_pos.2 ne; omega⟩
  have c := chain (k := k) (f := fun g => 2 * min ((g : ℝ) / k) (1 / 3) - 2 / 3 - 1 / 9 - 2 / k / 3)
    (β := 2 / k) (γ := -7 / 9 - 2 / k / 3) (M := -1 / 9 - 2 / k / 3) (fun x y h _ => by
      have a : (cd k x y : ℝ) / k ≤ ((x : ℝ) - y) / k := by gcongr; exact cd_real h
      have b := min_le_left ((cd k x y : ℝ) / k) (1 / 3)
      have : 2 / (k : ℝ) * ((x : ℝ) - y) = 2 * (((x : ℝ) - y) / k) := by ring
      linarith) (fun x y _ _ => by
      have b := min_le_right ((cd k x y : ℝ) / k) (1 / 3)
      linarith) n B hn ne lt
  rw [sp_cast, hn]; push_cast
  have ε0 : 0 < 2 / (k : ℝ) := by positivity
  have g := gap_sq n
  have g' := mul_nonneg ε0.le g
  generalize 2 / (k : ℝ) = ε at *
  nlinarith

/-- **(b)** The weights `min (g - 9) 0` at 26 positions. -/
theorem weight_nine (B : Finset ℕ) (ne : B.Nonempty) (lt : ∀ x ∈ B, x < 26) :
    S 26 (fun g => min ((g : ℤ) - 9) 0) B + 2 * 9 * #B ≤ 2 * (9 + (sp B ne : ℤ)) := by
  obtain ⟨n, hn⟩ : ∃ n, #B = n + 1 := ⟨#B - 1, by have := card_pos.2 ne; omega⟩
  have c := chain (k := 26) (f := fun g => ((min ((g : ℤ) - 9) 0 : ℤ) : ℝ)) (β := 1) (γ := -9)
    (M := 0) (fun x y h _ => by
      have a := cd_real (k := 26) h
      have b : ((min ((cd 26 x y : ℤ) - 9) 0 : ℤ) : ℝ) ≤ (((cd 26 x y : ℤ) - 9 : ℤ) : ℝ) :=
        Int.cast_le.2 (min_le_left _ _)
      push_cast at b
      push_cast; linarith) (fun x y _ _ => by
      exact_mod_cast min_le_right _ _) n B hn ne lt
  have e : S 26 (fun g => ((min ((g : ℤ) - 9) 0 : ℤ) : ℝ)) B =
      ((S 26 (fun g => min ((g : ℤ) - 9) 0) B : ℤ) : ℝ) := by
    unfold S; push_cast; rfl
  rw [e, ← sp_cast] at c
  have c : S 26 (fun g => min ((g : ℤ) - 9) 0) B ≤ 2 * ((sp B ne : ℤ) - 9 * n) := by
    have : ((S 26 (fun g => min ((g : ℤ) - 9) 0) B : ℤ) : ℝ) ≤
      ((2 * ((sp B ne : ℤ) - 9 * n) : ℤ) : ℝ) := by push_cast at c ⊢; linarith
    exact_mod_cast this
  rw [hn]; push_cast; linarith

/-! ### Sets with at most five elements, then averaging -/

section
variable {k : ℕ} {f : ℕ → ℤ}

/-- From sets of five to larger sets. -/
theorem average {c p w : ℤ} (five : ∀ B : Finset ℕ, #B = 5 → (∀ x ∈ B, x < k ∧ p ≤ x ∧ (x : ℤ) ≤ p + w) →
    S k f B ≤ 20 * c) : ∀ n B, #B = n + 5 → (∀ x ∈ B, x < k ∧ p ≤ x ∧ (x : ℤ) ≤ p + w) →
    S k f B ≤ ((n : ℤ) + 5) * (n + 4) * c := by
  intro n
  induction n with
  | zero => intro B hB h; have := five B hB h; push_cast; linarith
  | succ n ih =>
    intro B hB h
    have e := S_erase (k := k) (f := f) B
    have : ∑ x ∈ B, S k f (B.erase x) ≤ ∑ x ∈ B, ((n : ℤ) + 5) * (n + 4) * c :=
      sum_le_sum fun x hx => ih _ (by rw [card_erase_of_mem hx, hB]; omega) fun y hy =>
        h y (mem_of_mem_erase hy)
    rw [e, sum_const, hB, nsmul_eq_mul] at this
    push_cast at this ⊢
    have n4 : (0 : ℤ) < n + 4 := by positivity
    refine le_of_mul_le_mul_left ?_ n4
    nlinarith

variable {B : Finset ℕ}

theorem two_form (h : #B = 2) : ∃ a b, a < b ∧ B = {b, a} ∧ S k f B = 2 * f (cd k b a) := by
  obtain ⟨b, B, hb, rfl, lb, h⟩ := peel h
  obtain ⟨a, rfl⟩ := card_eq_one.1 h
  refine ⟨a, b, lb a (by simp), rfl, ?_⟩
  rw [S_insert hb]; simp [S]

theorem three_form (h : #B = 3) : ∃ a b c, a < b ∧ b < c ∧ B = {c, b, a} ∧
    S k f B = 2 * (f (cd k b a) + f (cd k c a) + f (cd k c b)) := by
  obtain ⟨c, B, hc, rfl, lc, h⟩ := peel h
  obtain ⟨a, b, ab, rfl, e⟩ := two_form (k := k) (f := f) h
  refine ⟨a, b, c, ab, lc b (by simp), rfl, ?_⟩
  rw [S_insert hc, e, sum_insert (by simp [ab.ne']), sum_singleton]; ring

theorem four_form (h : #B = 4) : ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ B = {d, c, b, a} ∧
    S k f B = 2 * (f (cd k b a) + f (cd k c a) + f (cd k c b) + f (cd k d a) + f (cd k d b) +
      f (cd k d c)) := by
  obtain ⟨d, B, hd, rfl, ld, h⟩ := peel h
  obtain ⟨a, b, c, ab, bc, rfl, e⟩ := three_form (k := k) (f := f) h
  refine ⟨a, b, c, d, ab, bc, ld c (by simp), rfl, ?_⟩
  rw [S_insert hd, e, sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]; ring

theorem five_form (h : #B = 5) : ∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧ B = {e, d, c, b, a} ∧
    S k f B = 2 * (f (cd k b a) + f (cd k c a) + f (cd k c b) + f (cd k d a) + f (cd k d b) +
      f (cd k d c) + f (cd k e a) + f (cd k e b) + f (cd k e c) + f (cd k e d)) := by
  obtain ⟨e, B, he, rfl, le, h⟩ := peel h
  obtain ⟨a, b, c, d, ab, bc, cd', rfl, e'⟩ := four_form (k := k) (f := f) h
  refine ⟨a, b, c, d, e, ab, bc, cd', le d (by simp), rfl, ?_⟩
  rw [S_insert he, e', sum_insert (by simp; omega), sum_insert (by simp; omega),
    sum_insert (by simp; omega), sum_singleton]; ring

end

theorem sp_ge {B : Finset ℕ} (ne : B.Nonempty) {a b : ℕ} (ha : a ∈ B) (hb : b ∈ B) :
    (b : ℤ) - a ≤ sp B ne := by
  unfold sp
  have := le_max' _ _ hb
  have := min'_le _ _ ha
  omega

/-- The weights for 352 vertices. -/
def W26 (g : ℕ) : ℤ := min (min (36 * g - 344) (31 * g - 334)) (5 * g - 100)

/-- The weights for 56 vertices. -/
def W10 (g : ℕ) : ℤ := min (4 * g - 19) (g - 7)

theorem W26_le {x y : ℕ} (h : y < x) (hx : x < 26) :
    W26 (cd 26 x y) ≤ 36 * ((x : ℤ) - y) - 344 ∧ W26 (cd 26 x y) ≤ 31 * ((x : ℤ) - y) - 334 ∧
    W26 (cd 26 x y) ≤ 5 * ((x : ℤ) - y) - 100 ∧ W26 (cd 26 x y) ≤ 5 * (26 - ((x : ℤ) - y)) - 100 ∧
    W26 (cd 26 x y) ≤ 31 * (26 - ((x : ℤ) - y)) - 334 := by
  have h1 : (cd 26 x y : ℤ) ≤ (x : ℤ) - y := by unfold cd; omega
  have h2 : (cd 26 x y : ℤ) ≤ 26 - ((x : ℤ) - y) := by unfold cd; omega
  unfold W26
  generalize (cd 26 x y : ℤ) = g at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem W10_le {x y : ℕ} (h : y < x) (hx : x < 10) :
    W10 (cd 10 x y) ≤ 4 * ((x : ℤ) - y) - 19 ∧ W10 (cd 10 x y) ≤ ((x : ℤ) - y) - 7 ∧
    W10 (cd 10 x y) ≤ 4 * (10 - ((x : ℤ) - y)) - 19 ∧
    W10 (cd 10 x y) ≤ (10 - ((x : ℤ) - y)) - 7 := by
  have h1 : (cd 10 x y : ℤ) ≤ (x : ℤ) - y := by unfold cd; omega
  have h2 : (cd 10 x y : ℤ) ≤ 10 - ((x : ℤ) - y) := by unfold cd; omega
  unfold W10
  generalize (cd 10 x y : ℤ) = g at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **(a)** The inequality for 352 vertices. -/
theorem weight_352 (B : Finset ℕ) (ne : B.Nonempty) (lt : ∀ x ∈ B, x < 26) :
    S 26 W26 B + 2 * 424 * #B ≤ 2 * (468 + 36 * ((sp B ne : ℤ) + 1)) := by
  have five : ∀ B : Finset ℕ, #B = 5 → ∀ w : ℤ, (∀ x ∈ B, ∀ y ∈ B, (x : ℤ) - y ≤ w) →
      (∀ x ∈ B, x < 26) → S 26 W26 B ≤ 2 * (36 * w - 1742) := by
    intro B hB w hw lt
    obtain ⟨a, b, c, d, e, ab, bc, cd', de, rfl, q⟩ := five_form (k := 26) (f := W26) hB
    have he := lt e (by simp)
    have sw := hw e (by simp) a (by simp)
    have h1 := W26_le ab (by omega)
    have h2 := W26_le (ab.trans bc) (by omega)
    have h3 := W26_le bc (by omega)
    have h4 := W26_le ((ab.trans bc).trans cd') (by omega)
    have h5 := W26_le (bc.trans cd') (by omega)
    have h6 := W26_le cd' (by omega)
    have h7 := W26_le (((ab.trans bc).trans cd').trans de) he
    have h8 := W26_le ((bc.trans cd').trans de) he
    have h9 := W26_le (cd'.trans de) he
    have h10 := W26_le de he
    rw [q]
    linarith [h1.2.1, h2.2.1, h3.2.1, h9.2.1, h6.2.1, h10.2.1, h5.2.2.1, h4.2.2.2.1, h8.2.2.2.1,
      h7.2.2.2.1, h7.2.2.2.2]
  have c0 := card_pos.2 ne
  rcases (by omega : #B = 1 ∨ #B = 2 ∨ #B = 3 ∨ #B = 4 ∨ 5 ≤ #B) with h | h | h | h | h
  · obtain ⟨a, rfl⟩ := card_eq_one.1 h
    have := sp_ge ne (mem_singleton_self a) (mem_singleton_self a)
    rw [h]; simp only [S, sum_singleton, ite_true]; push_cast; linarith
  · obtain ⟨a, b, ab, rfl, q⟩ := two_form (k := 26) (f := W26) h
    have s := sp_ge ne (a := a) (b := b) (by simp) (by simp)
    have h1 := W26_le ab (lt b (by simp))
    rw [q, h]; push_cast; linarith
  · obtain ⟨a, b, c, ab, bc, rfl, q⟩ := three_form (k := 26) (f := W26) h
    have s := sp_ge ne (a := a) (b := c) (by simp) (by simp)
    have hc := lt c (by simp)
    have h1 := W26_le ab (by omega)
    have h2 := W26_le (ab.trans bc) hc
    have h3 := W26_le bc hc
    rw [q, h]; push_cast; linarith [h1.2.1, h3.2.1, h2.2.2.1]
  · obtain ⟨a, b, c, d, ab, bc, cd', rfl, q⟩ := four_form (k := 26) (f := W26) h
    have s := sp_ge ne (a := a) (b := d) (by simp) (by simp)
    have hd := lt d (by simp)
    have h1 := W26_le ab (by omega)
    have h2 := W26_le (ab.trans bc) (by omega)
    have h3 := W26_le bc (by omega)
    have h4 := W26_le ((ab.trans bc).trans cd') hd
    have h5 := W26_le (bc.trans cd') hd
    have h6 := W26_le cd' hd
    rw [q, h]; push_cast; linarith [h1.1, h3.2.1, h6.1, h2.2.2.1, h5.2.2.1, h4.2.2.2.1]
  · obtain ⟨n, hn⟩ : ∃ n, #B = n + 5 := ⟨#B - 5, by omega⟩
    have mx := lt _ (max'_mem _ ne)
    have s25 : (sp B ne : ℤ) ≤ 25 := by unfold sp; omega
    have mn : ((B.max' ne : ℕ) : ℤ) = B.min' ne + sp B ne := by
      unfold sp; have := min'_le _ _ (max'_mem _ ne); omega
    -- ten times the weights, to stay in whole numbers
    have A := average (k := 26) (f := fun g => 10 * W26 g) (c := 36 * (sp B ne : ℤ) - 1742)
      (p := (B.min' ne : ℤ)) (w := sp B ne) (fun C hC h => by
        have e : S 26 (fun g => 10 * W26 g) C = 10 * S 26 W26 C := by
          unfold S; rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
          split_ifs <;> simp
        have := five C hC (sp B ne) (fun x hx y hy => by
          have := h x hx; have := h y hy; omega) fun x hx => (h x hx).1
        rw [e]; linarith) n B hn (fun x hx => ⟨lt x hx, by exact_mod_cast min'_le _ _ hx, by
          rw [← mn]; exact_mod_cast le_max' _ _ hx⟩)
    have e : S 26 (fun g => 10 * W26 g) B = 10 * S 26 W26 B := by
      unfold S; rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [e] at A
    rw [hn]; push_cast
    have n0 : (0 : ℤ) ≤ n := by positivity
    generalize (sp B ne : ℤ) = s at *
    generalize (n : ℤ) = m at *
    have a1 : 0 ≤ (25 - s) * ((m + 5) * (m + 4) - 20) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith [sq_nonneg (20 * m - 11)]

/-- **(c)** The inequality for 56 vertices. -/
theorem weight_56 (B : Finset ℕ) (ne : B.Nonempty) (lt : ∀ x ∈ B, x < 10) :
    S 10 W10 B + 2 * 25 * #B ≤ 2 * (25 + 5 * ((sp B ne : ℤ) + 1)) := by
  have five : ∀ B : Finset ℕ, #B = 5 → (∀ x ∈ B, x < 10) → S 10 W10 B ≤ -140 := by
    intro B hB lt
    obtain ⟨a, b, c, d, e, ab, bc, cd', de, rfl, q⟩ := five_form (k := 10) (f := W10) hB
    have he := lt e (by simp)
    have h1 := W10_le ab (by omega)
    have h2 := W10_le (ab.trans bc) (by omega)
    have h3 := W10_le bc (by omega)
    have h4 := W10_le ((ab.trans bc).trans cd') (by omega)
    have h5 := W10_le (bc.trans cd') (by omega)
    have h6 := W10_le cd' (by omega)
    have h7 := W10_le (((ab.trans bc).trans cd').trans de) he
    have h8 := W10_le ((bc.trans cd').trans de) he
    have h9 := W10_le (cd'.trans de) he
    have h10 := W10_le de he
    rw [q]
    linarith [h1.1, h3.1, h6.1, h10.1, h7.2.2.1, h2.2.1, h5.2.1, h9.2.1, h4.2.2.2, h8.2.2.2]
  have c0 := card_pos.2 ne
  rcases (by omega : #B = 1 ∨ #B = 2 ∨ #B = 3 ∨ #B = 4 ∨ 5 ≤ #B) with h | h | h | h | h
  · obtain ⟨a, rfl⟩ := card_eq_one.1 h
    have := sp_ge ne (mem_singleton_self a) (mem_singleton_self a)
    rw [h]; simp only [S, sum_singleton, ite_true]; push_cast; linarith
  · obtain ⟨a, b, ab, rfl, q⟩ := two_form (k := 10) (f := W10) h
    have s := sp_ge ne (a := a) (b := b) (by simp) (by simp)
    have h1 := W10_le ab (lt b (by simp))
    have : (a : ℤ) + 1 ≤ b := by exact_mod_cast ab
    rw [q, h]; push_cast; linarith [h1.1]
  · obtain ⟨a, b, c, ab, bc, rfl, q⟩ := three_form (k := 10) (f := W10) h
    have s := sp_ge ne (a := a) (b := c) (by simp) (by simp)
    have hc := lt c (by simp)
    have h1 := W10_le ab (by omega)
    have h2 := W10_le (ab.trans bc) hc
    have h3 := W10_le bc hc
    rw [q, h]; push_cast; linarith [h1.1, h3.1, h2.2.1]
  · obtain ⟨a, b, c, d, ab, bc, cd', rfl, q⟩ := four_form (k := 10) (f := W10) h
    have s := sp_ge ne (a := a) (b := d) (by simp) (by simp)
    have hd := lt d (by simp)
    have h1 := W10_le ab (by omega)
    have h2 := W10_le (ab.trans bc) (by omega)
    have h3 := W10_le bc (by omega)
    have h4 := W10_le ((ab.trans bc).trans cd') hd
    have h5 := W10_le (bc.trans cd') hd
    have h6 := W10_le cd' hd
    have : (a : ℤ) + 1 ≤ b := by exact_mod_cast ab
    have : (c : ℤ) + 1 ≤ d := by exact_mod_cast cd'
    rw [q, h]; push_cast; linarith [h1.1, h3.1, h6.1, h2.2.1, h5.2.1, h4.2.2.2]
  · obtain ⟨n, hn⟩ : ∃ n, #B = n + 5 := ⟨#B - 5, by omega⟩
    have A := average (k := 10) (f := W10) (c := -7) (p := 0) (w := 10)
      (fun C hC h => by have := five C hC fun x hx => (h x hx).1; linarith) n B hn
      (fun x hx => ⟨lt x hx, by positivity, by have := lt x hx; omega⟩)
    have sn : (n : ℤ) + 4 ≤ sp B ne := by
      have : #B ≤ sp B ne + 1 := by
        calc #B ≤ #(Icc (B.min' ne) (B.max' ne)) :=
              card_le_card fun x hx => mem_Icc.2 ⟨min'_le _ _ hx, le_max' _ _ hx⟩
          _ = _ := by
              rw [Nat.card_Icc]; unfold sp
              have := min'_le _ _ (max'_mem _ ne); omega
      omega
    rw [hn]; push_cast
    rcases n with _ | n
    · by_cases s4 : (sp B ne : ℤ) ≤ 4
      · obtain ⟨a, b, c, d, e, ab, bc, cd', de, rfl, q⟩ := five_form (k := 10) (f := W10) hn
        have he := lt e (by simp)
        have s := sp_ge ne (a := a) (b := e) (by simp) (by simp)
        have h1 := W10_le ab (by omega)
        have h2 := W10_le (ab.trans bc) (by omega)
        have h3 := W10_le bc (by omega)
        have h4 := W10_le ((ab.trans bc).trans cd') (by omega)
        have h5 := W10_le (bc.trans cd') (by omega)
        have h6 := W10_le cd' (by omega)
        have h7 := W10_le (((ab.trans bc).trans cd').trans de) he
        have h8 := W10_le ((bc.trans cd').trans de) he
        have h9 := W10_le (cd'.trans de) he
        have h10 := W10_le de he
        have : (a : ℤ) + 1 ≤ b := by exact_mod_cast ab
        have : (d : ℤ) + 1 ≤ e := by exact_mod_cast de
        rw [q]
        linarith [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1]
      · have : (5 : ℤ) ≤ sp B ne := by omega
        push_cast at A ⊢
        linarith
    · push_cast at *
      have n0 : (0 : ℤ) ≤ n := by positivity
      nlinarith

end HamSRG
