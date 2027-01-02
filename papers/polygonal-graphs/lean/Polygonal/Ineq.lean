import Mathlib

/-! # Walks by reflections: the key inequality -/
namespace Polygonal
variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module R V]

/-- New edge vectors after moving along edge vector `i`. -/
def step (q : R) (e : ι → V) (i : ι) : ι → V := fun j => if j = i then - e i else e j + q • e i

/-- Edge vectors after `n` moves along the word `w`. -/
def fr (q : R) (e : ι → V) (w : ℕ → ι) : ℕ → ι → V
  | 0 => e
  | n + 1 => step q (fr q e w n) (w n)

/-- Total displacement after `n` moves. -/
def dp (q : R) (e : ι → V) (w : ℕ → ι) : ℕ → V
  | 0 => 0
  | n + 1 => dp q e w n + fr q e w n (w n)

/-- Chebyshev numbers `sin (n θ) / sin θ` when `q = 2 cos θ`. -/
def U (q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n + 2 => q * U q (n + 1) - U q n

def W (q : R) (n : ℕ) : R := U q (n + 1) + U q n

lemma W_rec (q : R) (n : ℕ) : W q (n + 2) = q * W q (n + 1) - W q n := by
  simp only [W, U]; ring
@[simp] lemma W_zero (q : R) : W q 0 = 1 := by simp [W, U]
@[simp] lemma W_one (q : R) : W q 1 = q + 1 := by simp [W, U]

section real
variable {q : ℝ} {g : ι → ℝ} {w : ℕ → ι} {h : ℕ}

/-- deficit -/
def df (q : ℝ) (g : ι → ℝ) (w : ℕ → ι) (n : ℕ) (j : ι) : ℝ := q * dp q g w n - fr q g w n j

lemma df_succ_ne {n : ℕ} {j : ι} (hj : j ≠ w n) : df q g w (n + 1) j = df q g w n j := by
  simp only [df, dp, fr, step, ite_eq_right hj, smul_eq_mul]; ring

lemma df_succ_self (n : ℕ) :
    df q g w (n + 1) (w n) = (1 + q) * dp q g w (n + 1) - dp q g w n := by
  simp only [df, dp, fr, step, ite_true]; ring

lemma dp_succ' (n : ℕ) : dp q g w (n + 1) = (1 + q) * dp q g w n - df q g w n (w n) := by
  simp only [df, dp]; ring

/-- The invariant. -/
lemma inv (hW : ∀ s, s + 2 ≤ h → 1 ≤ W q s) (ha : g (w 0) = 1)
    (hg : ∀ j, j ≠ w 0 → -1 ≤ g j) (hw : ∀ n, w n ≠ w (n + 1)) :
    ∀ n, n + 2 ≤ h →
      (∀ j, j ≠ w n → df q g w (n + 1) j ≤ dp q g w (n + 1) + dp q g w n) ∧
      (∀ j, j ≠ w n → (∀ k, n = k + 1 → j ≠ w k) → ∀ s, n + s + 3 ≤ h →
        df q g w (n + 1) j ≤ W q (s + 1) * dp q g w (n + 1) - W q s * dp q g w n) := by
  intro n
  induction n with
  | zero =>
    intro hn
    have h1 : dp q g w 1 = 1 := by simp [dp, fr, ha]
    have h0 : dp q g w 0 = 0 := rfl
    have hd : ∀ j, j ≠ w 0 → df q g w 1 j ≤ 1 := by
      intro j hj
      rw [df_succ_ne hj]; simp only [df, dp, fr]; linarith [hg j hj]
    refine ⟨fun j hj => by rw [h1, h0]; linarith [hd j hj], fun j hj _ s hs => ?_⟩
    rw [h1, h0]
    have := hW (s + 1) (by omega)
    linarith [hd j hj]
  | succ n ih =>
    intro hn
    obtain ⟨A, B⟩ := ih (by omega)
    set T := dp q g w (n + 1) with hT
    set T' := dp q g w n with hT'
    set T1 := dp q g w (n + 1 + 1) with hT1
    have hk : w (n + 1) ≠ w n := (hw n).symm
    have e1 : T1 = (1 + q) * T - df q g w (n + 1) (w (n + 1)) := dp_succ' _
    have a1 := A _ hk
    have key : ∀ j, j ≠ w (n + 1) → j ≠ w n → df q g w (n + 1) j ≤ T1 + T ∧
        ∀ s, n + 1 + s + 3 ≤ h → df q g w (n + 1) j ≤ W q (s + 1) * T1 - W q s * T := by
      intro j hj hi
      by_cases hp : ∀ k, n = k + 1 → j ≠ w k
      · refine ⟨?_, fun s hs => ?_⟩
        · have := B j hi hp 0 (by omega)
          simp only [zero_add, W_one, W_zero] at this
          linarith
        · have b := B j hi hp (s + 1) (by omega)
          have w1 := hW (s + 1) (by omega)
          rw [show s + 1 + 1 = s + 2 from rfl, W_rec] at b
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ W q (s + 1))
            (by linarith : 0 ≤ T1 - (q * T - T'))]
      · push Not at hp
        obtain ⟨k, rfl, rfl⟩ := hp
        have hst : ∀ k', k + 1 = k' + 1 → w (k + 1 + 1) ≠ w k' := by
          intro k' hk'
          obtain rfl : k = k' := by omega
          exact hj.symm
        have aj := A _ hi
        refine ⟨?_, fun s hs => ?_⟩
        · have := B _ hk hst 0 (by omega)
          simp only [zero_add, W_one, W_zero] at this
          linarith
        · have b := B _ hk hst (s + 1) (by omega)
          have w1 := hW (s + 1) (by omega)
          rw [show s + 1 + 1 = s + 2 from rfl, W_rec] at b
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ W q (s + 1) - 1)
            (by linarith : 0 ≤ T1 - (q * T - T'))]
    refine ⟨fun j hj => ?_, fun j hj hp s hs => ?_⟩
    · rw [df_succ_ne hj]
      by_cases hi : j = w n
      · subst hi
        rw [df_succ_self]; linarith
      · exact (key j hj hi).1
    · rw [df_succ_ne hj]
      exact (key j hj (hp n rfl)).2 s hs

lemma rec_ineq (hW : ∀ s, s + 2 ≤ h → 1 ≤ W q s) (ha : g (w 0) = 1)
    (hg : ∀ j, j ≠ w 0 → -1 ≤ g j) (hw : ∀ n, w n ≠ w (n + 1)) {n : ℕ} (hn : n + 2 ≤ h) :
    q * dp q g w (n + 1) - dp q g w n ≤ dp q g w (n + 2) := by
  have := (inv hW ha hg hw n hn).1 _ (hw n).symm
  rw [dp_succ' (n + 1)]; linarith

lemma back (hU : ∀ s, s + 1 ≤ h → 0 ≤ U q s) (hW : ∀ s, s + 2 ≤ h → 1 ≤ W q s) (ha : g (w 0) = 1)
    (hg : ∀ j, j ≠ w 0 → -1 ≤ g j) (hw : ∀ n, w n ≠ w (n + 1)) (s : ℕ) :
    ∀ n, n + s + 1 ≤ h →
      U q (s + 1) * dp q g w (n + 1) - U q s * dp q g w n ≤ dp q g w (n + s + 1) := by
  induction s with
  | zero => intro n _; simp [U]
  | succ s ih =>
    intro n hn
    have h1 := ih (n + 1) (by omega)
    have h2 := rec_ineq hW ha hg hw (n := n) (by omega)
    have h3 := hU (s + 1) (by omega)
    rw [show n + (s + 1) + 1 = n + 1 + s + 1 by ring]
    have : U q (s + 1 + 1) = q * U q (s + 1) - U q s := rfl
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left h2 h3]

/-- **Key inequality.** -/
theorem dp_ge (hU : ∀ s, s + 1 ≤ h → 0 ≤ U q s) (hW : ∀ s, s + 2 ≤ h → 1 ≤ W q s)
    (ha : g (w 0) = 1) (hg : ∀ j, j ≠ w 0 → -1 ≤ g j) (hw : ∀ n, w n ≠ w (n + 1))
    {n : ℕ} (hn : n ≤ h) : U q n ≤ dp q g w n := by
  cases n with
  | zero => simp [U, dp]
  | succ n =>
    have := back hU hW ha hg hw n 0 (by omega)
    simpa [dp, fr, ha] using this

/-- the alternating word -/
def alt (a b : ι) (n : ℕ) : ι := if Even n then a else b

/-- **Equality case.** -/
theorem dp_eq (hU : ∀ s, 1 ≤ s → s + 1 ≤ h → 0 < U q s) (hW : ∀ s, s + 2 ≤ h → 1 ≤ W q s)
    {b : ι} (ha : g (w 0) = 1) (hb : g b = -1) (hg : ∀ j, j ≠ w 0 → j ≠ b → g j = 0)
    (hw : ∀ n, w n ≠ w (n + 1))
    {n : ℕ} (hn : n ≤ h) (he : dp q g w n ≤ U q n) : ∀ k < n, w k = alt (w 0) b k := by
  have hU' : ∀ s, s + 1 ≤ h → 0 ≤ U q s := by
    intro s hs
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · simp [U]
    · exact (hU s h0 hs).le
  have hg' : ∀ j, j ≠ w 0 → -1 ≤ g j := by
    intro j hj
    by_cases h : j = b
    · rw [h, hb]
    · rw [hg j hj h]; norm_num
  -- along the alternating part the other deficits vanish
  have D : ∀ k, (∀ i < k, w i = alt (w 0) b i) → ∀ j, j ≠ w 0 → j ≠ b → df q g w k j = 0 := by
    intro k
    induction k with
    | zero => intro _ j h1 h2; simp [df, dp, fr, hg j h1 h2]
    | succ k ih =>
      intro hk j h1 h2
      rw [df_succ_ne, ih (fun i hi => hk i (by omega)) j h1 h2]
      rw [hk k (by omega)]; unfold alt; split_ifs <;> assumption
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    cases k with
    | zero => simp [alt]
    | succ k =>
      have prev := ih k (by omega) (by omega)
      by_contra hne
      have hz : df q g w (k + 1) (w (k + 1)) = 0 := by
        apply D (k + 1) (fun i hi => ih i hi (by omega))
        · intro h
          have h2 := hw k
          rw [prev, h] at h2; rw [h] at hne
          unfold alt at h2 hne
          rcases Nat.even_or_odd k with e | e
          · simp [e] at h2
          · simp [e.add_one] at hne
        · intro h
          have h2 := hw k
          rw [prev, h] at h2; rw [h] at hne
          unfold alt at h2 hne
          rcases Nat.even_or_odd k with e | e
          · rw [ite_eq_right] at hne; exact hne rfl
            simpa [Nat.not_even_iff_odd] using e.add_one
          · rw [ite_eq_right (Nat.not_even_iff_odd.2 e)] at h2; exact h2 rfl
      have e1 := dp_succ' (q := q) (g := g) (w := w) (k + 1)
      rw [hz] at e1
      have t1 := dp_ge hU' hW ha hg' hw (n := k + 1) (by omega)
      have t0 := dp_ge hU' hW ha hg' hw (n := k) (by omega)
      have u1 := hU (k + 1) (by omega) (by omega)
      have u0 := hU' k (by omega)
      obtain ⟨s, rfl⟩ : ∃ s, n = k + 1 + s + 1 := ⟨n - k - 2, by omega⟩
      have bk := back hU' hW ha hg' hw s (k + 1) (by omega)
      have us := hU (s + 1) (by omega) (by omega)
      have bk0 := back hU' hW ha hg' hw k 0 (by omega)
      -- compare with the bound one step earlier
      have b2 : U q (s + 2) * dp q g w (k + 1) - U q (s + 1) * dp q g w k
          < dp q g w (k + 1 + s + 1) := by
        have : U q (s + 2) = q * U q (s + 1) - U q s := rfl
        rw [this]
        have e1' : dp q g w (k + 1 + 1) = (1 + q) * dp q g w (k + 1) := by linarith
        rw [e1'] at bk
        nlinarith [mul_pos us (by linarith : 0 < dp q g w (k + 1) + dp q g w k)]
      -- and the same expression is at least `U n`
      have b3 : ∀ k s, k + s + 2 ≤ h → U q (k + s + 2) ≤
          U q (s + 2) * dp q g w (k + 1) - U q (s + 1) * dp q g w k := by
        intro k
        induction k with
        | zero => intro s _; simp [dp, fr, ha]
        | succ k ik =>
          intro s hs
          have := ik (s + 1) (by omega)
          have r := rec_ineq hW ha hg' hw (n := k) (by omega)
          have u := hU' (s + 2) (by omega)
          have e : U q (s + 1 + 2) = q * U q (s + 2) - U q (s + 1) := rfl
          rw [e] at this
          rw [show k + 1 + s + 2 = k + (s + 1) + 2 by ring]
          have r' := mul_le_mul_of_nonneg_left r u
          rw [show s + 1 + 1 = s + 2 from rfl] at this
          nlinarith
      have := b3 k s (by omega)
      rw [show k + 1 + s + 1 = k + s + 2 by ring] at *
      linarith
end real
end Polygonal
