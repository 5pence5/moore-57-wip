import Digraph.Main

/-! # The engine, when the robber has few places that matter

The engine of `Main.lean` pays for the logarithm of the number of all positions. Here it pays only for `|Y|`, where `Y` lists some
positions such that, at the times when a group arrives, the robber is at one of them or can be treated, once he has shown his next
move, as if he had been at one of them. -/

open Finset

namespace Chase

variable {V : ℕ → Type} [∀ m, Fintype (V m)] {E : ∀ m, V (m + 1) → V m → Prop} {Rb : ∀ m, V (m + 1) → V m → Prop} {I : Type}

variable (E Rb) in
/-- As `WinE`, but the robber may only use the moves `R`. -/
def WinR : ∀ m, (I → V m) → V m → Prop
  | 0, c, x => ∃ i, c i = x
  | m + 1, c, x => ∀ y, Rb m x y → ∃ c' : I → V m, (∀ i, E m (c i) (c' i)) ∧ WinR m c' y

variable (E Rb) in
/-- The robber at `x` is at a listed place, or each of his moves is the only move from some listed place. -/
def Cov {Y : Type} (e : ∀ m, Y → V m) : ∀ m, V m → Prop
  | 0, x => ∃ z, e 0 z = x
  | m + 1, x => (∃ z, e (m + 1) z = x) ∨ ∀ y, Rb m x y → ∃ z, Rb m (e (m + 1) z) y ∧ ∀ y', E m (e (m + 1) z) y' → y' = y

lemma Cov.down {Y : Type} {e : ∀ m, Y → V m} (hRE : ∀ m x y, Rb m x y → E m x y) : ∀ {m : ℕ} {x : V m}, Cov E Rb e m x → ∀ (A : Finset I) (C : V 0 → ℝ) (c : I → V m) (g : I → V 0 → ℝ),
    (∀ i ∈ A, g i ∈ H E m x (c i)) →
    (∀ z, (∀ i ∈ A, g i ∈ H E m (e m z) (c i)) → Phi E m (e m z) A g C ≤ Phi E m x A g C → WinR E Rb m c (e m z)) → WinR E Rb m c x
  | 0, x, ⟨z, hz⟩, A, C, c, g, hg, h => by subst hz; exact h z hg le_rfl
  | m + 1, x, Or.inl ⟨z, hz⟩, A, C, c, g, hg, h => by subst hz; exact h z hg le_rfl
  | m + 1, x, Or.inr hx, A, C, c, g, hg, h => by
    intro y hy
    obtain ⟨z, hz, hz'⟩ := hx y hy
    refine h z (fun i hi => ⟨(hg i hi).1, fun y' hy' => ?_⟩) ?_ y hz
    · obtain rfl := hz' y' hy'
      exact (hg i hi).2 y' (hRE _ _ _ hy)
    · classical
      refine sum_le_sum fun j _ => ?_
      by_cases hj : Last E (m + 1) (e (m + 1) z) j
      · obtain ⟨y', hy', hl⟩ := hj
        obtain rfl := hz' y' hy'
        rw [if_pos ⟨y', hy', hl⟩, if_pos ⟨y', hRE _ _ _ hy, hl⟩]
      · rw [if_neg hj]
        split_ifs
        · exact mul_nonneg (Real.exp_pos _).le (prod_nonneg fun k hk => by
            have := H_box (hg k hk) j; linarith)
        · exact le_rfl

open Classical in
/-- The active cops win if every last position has been given enough. -/
lemma pursueR (hRE : ∀ m x y, Rb m x y → E m x y) (hout : ∀ m, ∀ b : V (m + 1), ∃ z, E m b z) (A : Finset I) (C : V 0 → ℝ) :
    ∀ (m : ℕ) (x : V m) (c : I → V m) (g : I → V 0 → ℝ), (∀ i ∈ A, g i ∈ H E m x (c i)) →
      (∀ j, Phi E m x A g C < Real.exp (C j)) → WinR E Rb m c x := by
  intro m
  induction m with
  | zero =>
    intro x c g hg h
    by_contra hno
    have hno : ∀ i, c i ≠ x := fun i hi => hno ⟨i, hi⟩
    have := h x
    have e : Phi E 0 x A g C = Real.exp (C x) := by
      rw [Phi, sum_eq_single x]
      · rw [if_pos (show Last E 0 x x from rfl), prod_eq_one, mul_one]
        intro i hi
        rw [(hg i hi).2 (hno i).symm, sub_zero]
      · intro j _ hj
        exact if_neg fun h : x = j => hj h.symm
      · simp
    linarith
  | succ m ih =>
    intro x c g hg h y hy
    obtain ⟨c', g', h1, h2, h3⟩ := response (hRE _ _ _ hy) A (hout m) c g C hg
    choose z hz using hout m
    refine ⟨fun i => if i ∈ A then c' i else z (c i), fun i => ?_, ih y _ g' ?_ fun j => h3.trans_lt (h j)⟩
    · dsimp only
      split_ifs with hi
      · exact h1 i hi
      · exact hz _
    · intro i hi
      simpa [hi] using h2 i hi

open Classical in
/-- While the active cops reply, all others walk to chosen places. -/
lemma phaseR (hRE : ∀ m x y, Rb m x y → E m x y) (hout : ∀ m, ∀ b : V (m + 1), ∃ z, E m b z) (A : Finset I) (C : V 0 → ℝ) (m : ℕ)
    (τ : I → V m) : ∀ (e : ℕ) (x : V (m + e)) (c : I → V (m + e)) (g : I → V 0 → ℝ),
      (∀ i ∈ A, g i ∈ H E (m + e) x (c i)) → (∀ i ∉ A, Walk E m e (c i) (τ i)) →
      (∀ x' c' g', (∀ i ∈ A, g' i ∈ H E m x' (c' i)) → (∀ i ∉ A, c' i = τ i) →
        Phi E m x' A g' C ≤ Phi E (m + e) x A g C → WinR E Rb m c' x') → WinR E Rb (m + e) c x := by
  intro e
  induction e with
  | zero => exact fun x c g hg hw h => h x c g hg hw le_rfl
  | succ e ih =>
    intro x c g hg hw h y hy
    obtain ⟨c', g', h1, h2, h3⟩ := response (hRE _ _ _ hy) A (hout (m + e)) c g C hg
    have hz : ∀ i, ∃ z, i ∉ A → E (m + e) (c i) z ∧ Walk E m e z (τ i) := fun i => by
      by_cases hi : i ∈ A
      · exact ⟨c' i, fun h => absurd hi h⟩
      · obtain ⟨z, hz⟩ := hw i hi; exact ⟨z, fun _ => hz⟩
    choose z hz using hz
    refine ⟨fun i => if i ∈ A then c' i else z i, fun i => ?_, ih y _ g' ?_ ?_ ?_⟩
    · dsimp only
      split_ifs with hi
      · exact h1 i hi
      · exact (hz i hi).1
    · intro i hi; simpa [hi] using h2 i hi
    · intro i hi; simpa [hi] using (hz i hi).2
    · exact fun x' c'' g'' a b d => h x' c'' g'' a b (d.trans h3)


/-- One destination that works for all positions of the robber. -/
lemma stepY [Nonempty (V 0)] {Y : Type} [Fintype Y] [Nonempty Y] {m : ℕ} (e : Y → V m)  (hlast : ∀ (x : Y) j, Last E m (e x) j)
    {u : V 0 → ℝ} (hu : ∀ j, 0 < u j) (hu1 : ∑ j, u j ^ 2 ≤ 1) (W : Y → V 0 → ℝ)
    (hW : ∀ x j, 0 < W x j) : ∃ (b : Y) (p g : Y → V 0 → ℝ), (∀ x j, 0 < p x j) ∧
      (∀ x, ∑ j, p x j ^ 2 = 1) ∧ (∀ x, g x ∈ H E m (e x) (e b)) ∧
      ∑ x, ∑ j, W x j * Real.exp ((8 * (u j - p x j) + (u j - g x j)) / (4 * u j)) ≤
        ∑ x, ∑ j, W x j := by
  choose p a ha hp hp1 hpa using fun x => exists_split (W x) u (hW x) hu
  have hbest : ∀ x b : Y, ∃ g ∈ H E m (e x) (e b), ∀ f ∈ H E m (e x) (e b),
      dot (fun j => p x j * Real.exp ((u j - g j) / (4 * u j))) f ≤
        dot (fun j => p x j * Real.exp ((u j - g j) / (4 * u j))) g := by
    intro x b
    obtain ⟨g, hg, hmin⟩ := (H_compact (E := E) m (e x) (e b)).exists_isMinOn
      (f := fun g : V 0 → ℝ => ∑ j, p x j * (4 * u j) * Real.exp (1 / 4 - 1 / (4 * u j) * g j))
      ⟨0, H_zero m (e x) (e b)⟩ (by fun_prop)
    refine ⟨g, hg, fun f hf => ?_⟩
    have := first_order (H_convex m (e x) (e b)) (fun j => p x j * (4 * u j)) (fun _ => 1 / 4)
      (fun j => 1 / (4 * u j)) hg hf fun f hf => hmin hf
    have ee : ∀ j, p x j * (4 * u j) * (1 / (4 * u j)) * Real.exp (1 / 4 - 1 / (4 * u j) * g j) =
        p x j * Real.exp ((u j - g j) / (4 * u j)) := fun j => by
      have := (hu j).ne'
      have h : 1 / 4 - 1 / (4 * u j) * g j = (u j - g j) / (4 * u j) := by field_simp
      rw [h]; field_simp
    simp only [ee] at this
    exact this
  choose g hg hopt using hbest
  set w : Y → Y → V 0 → ℝ := fun x b j => p x j * Real.exp ((u j - g x b j) / (4 * u j)) with hw
  have hwpos : ∀ x b j, 0 < w x b j := fun x b j => mul_pos (hp x j) (Real.exp_pos _)
  set D : Y → Y → ℝ := fun x b => ∑ j, W x j -
    ∑ j, W x j * Real.exp ((8 * (u j - p x j) + (u j - g x b j)) / (4 * u j)) with hD
  -- one row
  have row : ∀ x b, a x * (dot (w x b) (g x b) - ∑ j, u j * w x b j +
      ∑ j, 2 * u j * (√(u j) - √(w x b j)) ^ 2) ≤ D x b := by
    intro x b
    have h1 : ∑ j, a x * (4 * (p x j ^ 2 - u j ^ 2) + w x b j * (g x b j - u j) +
        2 * u j * (√(u j) - √(w x b j)) ^ 2) ≤ D x b := by
      simp only [hD]; rw [← sum_sub_distrib]
      exact sum_le_sum fun j _ => entry (hu j) (hp x j) (ha x) (hpa x j) rfl
    refine le_trans ?_ h1
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (ha x).le
    have h2 : ∑ j, (4 * (p x j ^ 2 - u j ^ 2) + w x b j * (g x b j - u j) +
        2 * u j * (√(u j) - √(w x b j)) ^ 2) = 4 * (∑ j, p x j ^ 2 - ∑ j, u j ^ 2) +
        (dot (w x b) (g x b) - ∑ j, u j * w x b j) + ∑ j, 2 * u j * (√(u j) - √(w x b j)) ^ 2 := by
      rw [dot, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [h2, hp1 x]; linarith
  -- both orders together
  have both : ∀ x b, 0 ≤ a b * D x b + a x * D b x := by
    intro x b
    set s := w x b
    set t := w b x
    have hs : ∀ j, 0 < s j := hwpos x b
    have ht : ∀ j, 0 < t j := hwpos b x
    have h1 := product (e x) (e b) (hlast b) (hlast x) hs ht (hopt x b) (hopt b x)
    set M := dot s (g x b)
    set M' := dot t (g b x)
    have hM : 0 ≤ M := sum_nonneg fun j _ => mul_nonneg (hs j).le (H_box (hg x b) j).1
    have hM' : 0 ≤ M' := sum_nonneg fun j _ => mul_nonneg (ht j).le (H_box (hg b x) j).1
    set q : ℝ := ∑ j, u j * (√(s j) * √(t j)) with hq
    have hq0 : 0 ≤ q := sum_nonneg fun j _ => mul_nonneg (hu j).le (by positivity)
    have h2 : q ^ 2 ≤ dot s t := by
      calc q ^ 2 ≤ (∑ j, u j ^ 2) * ∑ j, (√(s j) * √(t j)) ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ 1 * ∑ j, (√(s j) * √(t j)) ^ 2 :=
            mul_le_mul_of_nonneg_right hu1 (sum_nonneg fun j _ => sq_nonneg _)
        _ = dot s t := by
            rw [one_mul, dot]
            refine sum_congr rfl fun j _ => ?_
            rw [mul_pow, Real.sq_sqrt (hs j).le, Real.sq_sqrt (ht j).le]
    have h3 : 2 * q ≤ M + M' := by
      nlinarith [sq_nonneg (M - M'), abs_nonneg (M + M')]
    have h4 : 0 ≤ (M - ∑ j, u j * s j + ∑ j, 2 * u j * (√(u j) - √(s j)) ^ 2) +
        (M' - ∑ j, u j * t j + ∑ j, 2 * u j * (√(u j) - √(t j)) ^ 2) := by
      have h5 : 0 ≤ ∑ j, u j * (√(s j) + √(t j) - 2 * √(u j)) ^ 2 :=
        sum_nonneg fun j _ => mul_nonneg (hu j).le (sq_nonneg _)
      have h6 : ∑ j, u j * (√(s j) + √(t j) - 2 * √(u j)) ^ 2 = 2 * q - ∑ j, u j * s j - ∑ j, u j * t j +
          ∑ j, 2 * u j * (√(u j) - √(s j)) ^ 2 + ∑ j, 2 * u j * (√(u j) - √(t j)) ^ 2 := by
        rw [hq, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        have a1 := Real.sq_sqrt (hs j).le
        have a2 := Real.sq_sqrt (ht j).le
        linear_combination (-(u j)) * a1 - u j * a2
      linarith
    have r1 := mul_le_mul_of_nonneg_left (row x b) (ha b).le
    have r2 := mul_le_mul_of_nonneg_left (row b x) (ha x).le
    have r3 := mul_nonneg (mul_nonneg (ha x).le (ha b).le) h4
    linarith
  obtain ⟨b, hb⟩ : ∃ b, 0 ≤ ∑ x, D x b := by
    by_contra hno
    push Not at hno
    have h1 : ∑ b, a b * ∑ x, D x b < 0 := by
      have : ∑ b : Y, a b * ∑ x, D x b < ∑ _b : Y, (0 : ℝ) :=
        sum_lt_sum_of_nonempty univ_nonempty fun b _ => mul_neg_of_pos_of_neg (ha b) (hno b)
      simpa using this
    have h2 : 0 ≤ ∑ b, ∑ x, (a b * D x b + a x * D b x) :=
      sum_nonneg fun b _ => sum_nonneg fun x _ => both x b
    have h3 : ∑ b, ∑ x, (a b * D x b + a x * D b x) = 2 * ∑ b, a b * ∑ x, D x b := by
      simp only [sum_add_distrib, ← mul_sum]
      rw [sum_comm (f := fun b x => a x * D b x)]
      simp only [← mul_sum]
      ring
    linarith
  refine ⟨b, p, fun x => g x b, hp, hp1, fun x => hg x b, ?_⟩
  simp only [hD, sum_sub_distrib] at hb
  linarith

/-- Destinations for `k` cops. -/
lemma batchY [Nonempty (V 0)] {Y : Type} [Fintype Y] [Nonempty Y] {m : ℕ} (e : Y → V m)  (hlast : ∀ (x : Y) j, Last E m (e x) j)
    {u : V 0 → ℝ} (hu : ∀ j, 0 < u j) (hu1 : ∑ j, u j ^ 2 ≤ 1) {L : ℝ}
    (hL : (Fintype.card Y : ℝ) * Fintype.card (V 0) ≤ Real.exp (2 * L)) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ → Y) (g : ℕ → Y → V 0 → ℝ) (v : Y → V 0 → ℝ),
      (∀ i < k, ∀ x, g i x ∈ H E m (e x) (e (b i))) ∧ (∀ x j, 0 < v x j) ∧ (∀ x, ∑ j, v x j ^ 2 ≤ 1) ∧
      ∀ x j, (9 * k - 8 * L) * u j ≤ ∑ i ∈ range k, g i x j + 8 * k * v x j := by
  have key : ∀ k : ℕ, ∃ (b : ℕ → Y) (p g : ℕ → Y → V 0 → ℝ),
      (∀ i < k, ∀ x, g i x ∈ H E m (e x) (e (b i))) ∧ (∀ i < k, ∀ x j, 0 < p i x j) ∧
      (∀ i < k, ∀ x, ∑ j, p i x j ^ 2 = 1) ∧
      ∑ x, ∑ j, Real.exp (∑ i ∈ range k, (8 * (u j - p i x j) + (u j - g i x j)) / (4 * u j)) ≤
        Real.exp (2 * L) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨b⟩ := ‹Nonempty Y›
      refine ⟨fun _ => b, fun _ _ _ => 0, fun _ _ _ => 0, by simp, by simp, by simp, ?_⟩
      simpa using hL
    | succ k ih =>
      obtain ⟨b, p, g, h1, h2, h3, h4⟩ := ih
      obtain ⟨b', p', g', h5, h6, h7, h8⟩ := stepY e hlast hu hu1 _ fun x j => Real.exp_pos
        (∑ i ∈ range k, (8 * (u j - p i x j) + (u j - g i x j)) / (4 * u j))
      refine ⟨Function.update b k b', Function.update p k p', Function.update g k g', ?_, ?_, ?_, ?_⟩
      · intro i hi x
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [Function.update_of_ne h.ne, Function.update_of_ne h.ne]; exact h1 i h x
        · simpa using h7 x
      · intro i hi x
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [Function.update_of_ne h.ne]; exact h2 i h x
        · simpa using h5 x
      · intro i hi x
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · rw [Function.update_of_ne h.ne]; exact h3 i h x
        · simpa using h6 x
      · refine le_trans (le_of_eq ?_) (h8.trans h4)
        refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
        rw [sum_range_succ, Real.exp_add, Function.update_self, Function.update_self]
        congr 2
        refine sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (mem_range.1 hi).ne, Function.update_of_ne (mem_range.1 hi).ne]
  obtain ⟨b, p, g, h1, h2, h3, h4⟩ := key k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨b, g, fun x j => (∑ i ∈ range k, p i x j) / k, h1, fun x j => ?_, fun x => ?_, fun x j => ?_⟩
  · exact div_pos (sum_pos (fun i hi => h2 i (mem_range.1 hi) x j) (by simpa using hk.ne')) hk'
  · have h5 : ∑ j, (∑ i ∈ range k, p i x j) ^ 2 ≤ k * k := by
      calc ∑ j, (∑ i ∈ range k, p i x j) ^ 2 ≤ ∑ j, (k : ℝ) * ∑ i ∈ range k, p i x j ^ 2 := by
            refine sum_le_sum fun j _ => ?_
            simpa using sq_sum_le_card_mul_sum_sq (s := range k) (f := fun i => p i x j)
        _ = k * ∑ i ∈ range k, ∑ j, p i x j ^ 2 := by rw [← mul_sum, sum_comm]
        _ = k * k := by rw [sum_congr rfl fun i hi => h3 i (mem_range.1 hi) x]; simp
    simp only [div_pow]
    rw [← sum_div, div_le_one (by positivity)]
    linarith [sq (k : ℝ)]
  · have h5 : Real.exp (∑ i ∈ range k, (8 * (u j - p i x j) + (u j - g i x j)) / (4 * u j)) ≤
        Real.exp (2 * L) :=
      ((single_le_sum (f := fun j => Real.exp (∑ i ∈ range k, (8 * (u j - p i x j) + (u j - g i x j)) /
        (4 * u j))) (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans
        (single_le_sum (f := fun x => ∑ j, Real.exp (∑ i ∈ range k, (8 * (u j - p i x j) +
          (u j - g i x j)) / (4 * u j))) (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
          (mem_univ x))).trans h4
    rw [Real.exp_le_exp, ← sum_div, div_le_iff₀ (by linarith [hu j])] at h5
    have h6 : ∑ i ∈ range k, (8 * (u j - p i x j) + (u j - g i x j)) =
        9 * k * u j - 8 * ∑ i ∈ range k, p i x j - ∑ i ∈ range k, g i x j := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      ring
    rw [h6] at h5
    have h7 : 8 * (k : ℝ) * ((∑ i ∈ range k, p i x j) / k) = 8 * ∑ i ∈ range k, p i x j := by
      field_simp
    rw [h7]; linarith

open Classical in
/-- All groups, one after the other. -/
lemma groupsR [∀ m, Nonempty (V m)] {Y : Type} [Fintype Y] [Nonempty Y] (e : ∀ m, Y → V m) (hRE : ∀ m x y, Rb m x y → E m x y)
    (d : ℕ) (hcov : ∀ h x, Cov E Rb e (T d h) x) (hout : ∀ m, ∀ b : V (m + 1), ∃ z, E m b z)
    (hlast : ∀ h (x : V (T d h)) j, Last E _ x j)
    (hwalk : ∀ h (a : V (T d h + d)) b, Walk E (T d h) d a b) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : (Fintype.card Y : ℝ) * Fintype.card (V 0) ≤ Real.exp (2 * L)) :
    ∀ (h : ℕ) (R : ℝ), 0 < R → ∃ K : ℕ, (K : ℝ) ≤ R + h * (16 * L + 4) ∧
      ∀ (I : Type) (_ : Fintype I) (A : Finset I) (x : V (T d h)) (c : I → V (T d h))
        (g : I → V 0 → ℝ) (C u : V 0 → ℝ), K ≤ #Aᶜ → (∀ j, 0 < u j) → ∑ j, u j ^ 2 ≤ 1 →
        (∀ i ∈ A, g i ∈ H E _ x (c i)) → Phi E _ x A g C ≤ Fintype.card (V 0) →
        (∀ j, Real.log (Fintype.card (V 0)) < C j + R * u j - R * (16 / 17) ^ h) →
        WinR E Rb _ c x := by
  have hn : (0 : ℝ) < Fintype.card (V 0) := by exact_mod_cast Fintype.card_pos
  intro h
  induction h with
  | zero =>
    intro R hR
    refine ⟨0, by simpa using hR.le, ?_⟩
    intro I _ A x c g C u _ hu hu1 hg hPhi hC
    refine pursueR hRE hout A C _ x c g hg fun j => hPhi.trans_lt ?_
    rw [← Real.log_lt_iff_lt_exp hn]
    have h1 : u j ≤ 1 := by
      have : u j ^ 2 ≤ 1 := (single_le_sum (f := fun j => u j ^ 2) (fun i _ => sq_nonneg _)
        (mem_univ j)).trans hu1
      nlinarith [hu j]
    have := hC j
    nlinarith
  | succ h ih =>
    intro R hR
    obtain ⟨k, S, α, β, hk, hS, hα, hβ, hαβ, hSR, hkS, hreq⟩ := sizes hR hL0
    obtain ⟨K, hK, hwin⟩ := ih S hS
    refine ⟨k + K, by push_cast; nlinarith, ?_⟩
    intro I _ A x c g C u hcard hu hu1 hg hPhi hC
    obtain ⟨b, G, v, hG, hv, hv1, hGv⟩ := batchY (m := T d h) (e _) (fun _ => hlast h _) hu hu1 hL k hk
    obtain ⟨B, hBA, hBk⟩ := exists_subset_card_eq (show k ≤ #Aᶜ by omega)
    let eB := B.equivFinOfCardEq hBk
    set idx : I → ℕ := fun i => if hi : i ∈ B then (eB ⟨i, hi⟩ : ℕ) else 0 with hidx
    have hsum : ∀ f : ℕ → ℝ, ∑ i ∈ B, f (idx i) = ∑ i ∈ range k, f i := by
      intro f
      rw [← sum_coe_sort, ← Fin.sum_univ_eq_sum_range]
      refine Fintype.sum_equiv eB _ _ fun i => ?_
      simp [hidx]
    have hidxlt : ∀ i ∈ B, idx i < k := fun i hi => by simp [hidx, hi]
    have hdisj : Disjoint A B := disjoint_left.2 fun i hA hB => (mem_compl.1 (hBA hB)) hA
    refine phaseR hRE hout A C (T d h) (fun i => e _ (b (idx i))) d x c g hg (fun i _ => hwalk h _ _) ?_
    intro x₀ c' g' hg₀ hc' hPhi₀
    refine (hcov h x₀).down hRE A C c' g' hg₀ fun x' hg' hPhi₁ => ?_
    have hPhi' := hPhi₁.trans hPhi₀
    have hAn : ∀ i ∈ B, i ∉ A := fun i hB hA => disjoint_left.1 hdisj hA hB
    set g'' : I → V 0 → ℝ := fun i => if i ∈ B then G (idx i) x' else g' i with hg''
    have hG01 : ∀ i ∈ B, ∀ j, 0 ≤ G (idx i) x' j ∧ G (idx i) x' j ≤ 1 := fun i hi j =>
      H_box (hG _ (hidxlt i hi) x') j
    have hreq' := fun j => hreq (u j) (∑ i ∈ range k, G i x' j) (v x' j)
      (hu j).le (hv x' j).le (by rw [← hsum fun i => G i x' j]; exact sum_nonneg fun i hi => (hG01 i hi j).1)
      (hGv x' j)
    refine hwin I ‹_› (A ∪ B) (e _ x') c' g'' (fun j => C j + ∑ i ∈ range k, G i x' j)
      (fun j => α * u j + β * v x' j) ?_ ?_ ?_ ?_ ?_ ?_
    · have h1 := card_union_of_disjoint hdisj
      rw [card_compl] at hcard ⊢
      omega
    · intro j
      rcases hα.eq_or_lt with h0 | h0
      · have : β = 1 := by linarith
        rw [← h0, this]; simpa using hv x' j
      · have := mul_pos h0 (hu j); have := mul_nonneg hβ (hv x' j).le; linarith
    · calc ∑ j, (α * u j + β * v x' j) ^ 2 ≤ ∑ j, (α * u j ^ 2 + β * v x' j ^ 2) := by
            refine sum_le_sum fun j _ => ?_
            have : β = 1 - α := by linarith
            subst this
            nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (u j - v x' j))]
        _ = α * ∑ j, u j ^ 2 + β * ∑ j, v x' j ^ 2 := by rw [sum_add_distrib, mul_sum, mul_sum]
        _ ≤ 1 := by nlinarith [hv1 x']
    · intro i hi
      by_cases hiB : i ∈ B
      · have : g'' i = G (idx i) x' := by simp [hg'', hiB]
        rw [this, hc' i (hAn i hiB)]
        exact hG _ (hidxlt i hiB) x'
      · have : g'' i = g' i := by simp [hg'', hiB]
        rw [this]
        exact hg' i ((mem_union.1 hi).resolve_right hiB)
    · refine le_trans (sum_le_sum fun j _ => ?_) (hPhi'.trans hPhi)
      split_ifs
      · rw [prod_union hdisj, Real.exp_add, ← hsum fun i => G i x' j, Real.exp_sum]
        have e1 : ∏ i ∈ A, (1 - g'' i j) = ∏ i ∈ A, (1 - g' i j) := prod_congr rfl fun i hi => by
          have : i ∉ B := fun hB => hAn i hB hi
          simp [hg'', this]
        have e2 : ∏ i ∈ B, (1 - g'' i j) = ∏ i ∈ B, (1 - G (idx i) x' j) := prod_congr rfl fun i hi => by
          simp [hg'', hi]
        rw [e1, e2]
        have h1 : (∏ i ∈ B, Real.exp (G (idx i) x' j)) * ∏ i ∈ B, (1 - G (idx i) x' j) ≤ 1 := by
          rw [← prod_mul_distrib]
          refine prod_le_one₀ (fun i hi => mul_nonneg (Real.exp_pos _).le ?_) fun i hi => ?_
          · linarith [(hG01 i hi j).2]
          · have h2 := Real.add_one_le_exp (-(G (idx i) x' j))
            calc Real.exp (G (idx i) x' j) * (1 - G (idx i) x' j) ≤
                Real.exp (G (idx i) x' j) * Real.exp (-(G (idx i) x' j)) :=
                  mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add]; simp
        have h0 : 0 ≤ ∏ i ∈ A, (1 - g' i j) := prod_nonneg fun i hi => by
          linarith [(H_box (hg' i hi) j).2]
        calc _ = (Real.exp (C j) * ∏ i ∈ A, (1 - g' i j)) *
              ((∏ i ∈ B, Real.exp (G (idx i) x' j)) * ∏ i ∈ B, (1 - G (idx i) x' j)) := by ring
          _ ≤ (Real.exp (C j) * ∏ i ∈ A, (1 - g' i j)) * 1 :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (Real.exp_pos _).le h0)
          _ = _ := mul_one _
      · exact le_rfl
    · intro j
      have h1 := hC j
      have h2 := hreq' j
      have h3 : S * (16 / 17) ^ h ≤ R * (16 / 17) ^ (h + 1) := by
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_right hSR (show (0 : ℝ) ≤ (16 / 17) ^ h by positivity)
        linarith
      linarith

/-- **The general bound.** All players use the moves `E`, the robber moves first in each round, and
`T d h` rounds are played, with `h = ⌊34 ln N⌋ + 1`. -/
theorem winR_of_card [∀ m, Nonempty (V m)] {Y : Type} [Fintype Y] [Nonempty Y] (e : ∀ m, Y → V m) (hRE : ∀ m x y, Rb m x y → E m x y) (d : ℕ) (hout : ∀ m, ∀ b : V (m + 1), ∃ z, E m b z)
    (hcov : ∀ h x, Cov E Rb e (T d h) x) (hlast : ∀ h (x : V (T d h)) j, Last E _ x j)
    (hwalk : ∀ h (a : V (T d h + d)) b, Walk E (T d h) d a b) (N : ℕ)
    (hN : Fintype.card Y ≤ N) (hN0 : Fintype.card (V 0) ≤ N) {I : Type} [Fintype I]
    (hI : √(Fintype.card (V 0)) * Real.log (Fintype.card (V 0)) + 544 * (1 + Real.log N) ^ 2 ≤
      Fintype.card I) (c : I → V (T d (⌊34 * Real.log N⌋₊ + 1))) (x) : WinR E Rb _ c x := by
  classical
  generalize hh : ⌊34 * Real.log N⌋₊ + 1 = h at c x ⊢
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = Fintype.card (V 0) := ⟨_, rfl⟩
  rw [← hn] at hI
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast Fintype.card_pos (α := V 0)
  have hnN : n ≤ N := by rw [hn]; exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := hn1.trans hnN
  set L := Real.log N with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg hN1
  have hexpL : Real.exp L = N := Real.exp_log (by linarith)
  have hexp2 : Real.exp (2 * L) = (N : ℝ) * N := by rw [two_mul, Real.exp_add, hexpL]
  have hs : 0 < √n := Real.sqrt_pos.2 (by linarith)
  have hss : √n * √n = n := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ √n := Real.one_le_sqrt.2 hn1
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hh1 : 34 * L < h := by rw [← hh]; push_cast; exact Nat.lt_floor_add_one _
  have hh2 : (h : ℝ) ≤ 34 * L + 1 := by
    rw [← hh]; push_cast; have := Nat.floor_le (show 0 ≤ 34 * L by positivity); linarith
  have hR : 0 < √n * Real.log n + 1 := by positivity
  obtain ⟨K, hK, hwin⟩ := groupsR (E := E) (Rb := Rb) e hRE d hcov hout hlast hwalk hL0 (by
    rw [hexp2]; exact mul_le_mul (by exact_mod_cast hN) (hn ▸ hnN) (by positivity) (by linarith)) h _ hR
  refine hwin I ‹_› ∅ x c (fun _ _ => 0) (fun _ => 0) (fun _ => 1 / √n) ?_ (fun _ => by positivity)
    ?_ (by simp) ?_ fun j => ?_
  · rw [compl_empty, card_univ]
    have : (K : ℝ) ≤ Fintype.card I := by
      refine le_trans ?_ hI
      have : (h : ℝ) * (16 * L + 4) ≤ (34 * L + 1) * (16 * L + 4) :=
        mul_le_mul_of_nonneg_right hh2 (by linarith)
      nlinarith [sq_nonneg L]
    exact_mod_cast this
  · simp only [div_pow, one_pow, sum_const, card_univ, nsmul_eq_mul, Real.sq_sqrt (show 0 ≤ n by linarith)]
    rw [← hn, mul_one_div_cancel (by linarith)]
  · rw [Phi]
    calc _ ≤ ∑ _j : V 0, (1 : ℝ) := sum_le_sum fun j _ => by split_ifs <;> simp
      _ = _ := by simp
  · have h1 : (√n * Real.log n + 1) * (1 / √n) = Real.log n + 1 / √n := by field_simp
    have h2 : (16 / 17 : ℝ) ^ h ≤ Real.exp (-(h / 17)) := by
      have : (16 / 17 : ℝ) ≤ Real.exp (-(1 / 17)) := by
        have := Real.add_one_le_exp (-(1 / 17 : ℝ)); linarith
      calc (16 / 17 : ℝ) ^ h ≤ Real.exp (-(1 / 17)) ^ h := pow_le_pow_left₀ (by norm_num) this _
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (-((h : ℝ) / 17)) < Real.exp (-(2 * L)) := Real.exp_lt_exp.2 (by linarith)
    have h4 : √n * (√n * Real.log n + 1) ≤ Real.exp (2 * L) := by
      rw [hexp2]
      have a : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos (by linarith)
      have b : √n ≤ n := by nlinarith
      have c : n * n ≤ (N : ℝ) * N := mul_self_le_mul_self (by linarith) hnN
      nlinarith
    have h5 : (√n * Real.log n + 1) * (16 / 17) ^ h < 1 / √n := by
      rw [lt_div_iff₀ hs]
      calc (√n * Real.log n + 1) * (16 / 17) ^ h * √n = √n * (√n * Real.log n + 1) * (16 / 17) ^ h := by ring
        _ < Real.exp (2 * L) * Real.exp (-(2 * L)) :=
            mul_lt_mul' h4 (h2.trans_lt h3) (by positivity) (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add]; simp
    rw [h1, ← hn]
    linarith



end Chase
