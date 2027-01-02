import Trans.Closed

/-!
# The choice of the scales and the ladder (Lemmas 1.2, 4.2 and 4.3 of the paper)
-/

open Finset
open scoped Classical

namespace Cops

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- **Lemma 1.2.** A ball of radius `s` has at most `3 n s / Q` vertices. -/
theorem volume (hG : G.Connected) {β : ℕ → ℕ} (hβ : Balls G β) {u v : V} {s : ℕ} (hs : 0 < s) :
    β s * G.dist u v ≤ 3 * s * Fintype.card V := by
  set Q := G.dist u v with hQ
  have hne := hG.nonempty
  have hex : ∀ j, ∃ x, j ≤ Q → G.dist u x = j ∧ G.dist x v = Q - j := by
    intro j
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    refine ⟨p.getVert j, fun hj => ?_⟩
    have h1 := SimpleGraph.dist_le (p.take j)
    have h2 := SimpleGraph.dist_le (p.drop j)
    have h3 := hG.dist_triangle (u := u) (v := p.getVert j) (w := v)
    rw [SimpleGraph.Walk.take_length] at h1
    rw [SimpleGraph.Walk.drop_length] at h2
    omega
  choose x hx using hex
  set d := 2 * s + 1 with hd
  have hfar : ∀ i j, i < j → j * d ≤ Q → 2 * s < G.dist (x (i * d)) (x (j * d)) := by
    intro i j hij hj
    have h1 : (i + 1) * d ≤ j * d := Nat.mul_le_mul_right _ hij
    rw [add_mul, one_mul] at h1
    have h2 := (hx (i * d) (by omega)).1
    have h3 := (hx (j * d) hj).1
    have h4 := hG.dist_triangle (u := u) (v := x (i * d)) (w := x (j * d))
    omega
  have hcard : (Q / d + 1) * β s ≤ Fintype.card V := by
    have h1 : ∀ i ∈ range (Q / d + 1), i * d ≤ Q := fun i hi => by
      rw [mem_range] at hi
      exact (Nat.mul_le_mul_right d (by omega : i ≤ Q / d)).trans (Nat.div_mul_le_self _ _)
    calc _ = ∑ i ∈ range (Q / d + 1), #(univ.filter fun y => G.dist (x (i * d)) y ≤ s) := by
          rw [sum_congr rfl fun i _ => hβ _ s, sum_const, card_range, smul_eq_mul]
      _ = #((range (Q / d + 1)).biUnion fun i => univ.filter fun y => G.dist (x (i * d)) y ≤ s) := by
          rw [card_biUnion]
          intro i hi j hj hij
          rw [Function.onFun, disjoint_left]
          intro z hz hz'
          simp only [mem_filter, mem_univ, true_and] at hz hz'
          have h4 := hG.dist_triangle (u := x (i * d)) (v := z) (w := x (j * d))
          rw [SimpleGraph.dist_comm (u := z)] at h4
          rcases lt_or_gt_of_ne hij with h | h
          · have := hfar i j h (h1 j hj); omega
          · have := hfar j i h (h1 i hi)
            rw [SimpleGraph.dist_comm] at this; omega
      _ ≤ _ := card_le_univ _
  have h5 : Q ≤ (Q / d + 1) * (3 * s) := by
    have := Nat.lt_div_mul_add (a := Q) (b := d) (by omega)
    rw [← Nat.succ_mul] at this
    exact this.le.trans (Nat.mul_le_mul_left _ (by omega))
  calc β s * Q ≤ β s * ((Q / d + 1) * (3 * s)) := Nat.mul_le_mul_left _ h5
    _ = 3 * s * ((Q / d + 1) * β s) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

/-- **Lemma 4.2.** Near every size there is a radius `16 s` at which the balls grow slowly. -/
theorem exists_scale [Nonempty V] {β : ℕ → ℕ} (hβ : Balls G β) {lam J : ℕ} (hl : 0 < lam) (hJ : 0 < J)
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ s : ℕ, 0 < s ∧ A ≤ 16 * s ∧ 16 * (s : ℝ) ≤ 32 * A * (80 * lam) ^ J ∧
      Real.log (β (5 * (lam * (16 * s)))) ≤ Real.log (β s) + Real.log (Fintype.card V) / J := by
  set a := ⌈A⌉₊ with ha
  have ha1 : A ≤ a := Nat.le_ceil _
  have ha2 : (a : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith)
  have ha0 : 0 < a := Nat.ceil_pos.2 (by linarith)
  set P := 80 * lam with hP
  have hP1 : 1 ≤ P := by omega
  by_contra hcon
  push Not at hcon
  have hlog : ∀ s, 0 ≤ Real.log (β s) := fun s => Real.log_nonneg (by exact_mod_cast hβ.pos s)
  have h1 : ∀ j ∈ range J, Real.log (Fintype.card V) / J <
      Real.log (β (a * P ^ (j + 1))) - Real.log (β (a * P ^ j)) := by
    intro j hj
    rw [mem_range] at hj
    have h2 : 1 ≤ P ^ j := Nat.one_le_pow _ _ hP1
    have h3 : a ≤ a * P ^ j := Nat.le_mul_of_pos_right _ h2
    have h4 := hcon (a * P ^ j) (by positivity) (by
      have : (a : ℝ) ≤ ((a * P ^ j : ℕ) : ℝ) := by exact_mod_cast h3
      linarith) (by
      have h5 : ((P ^ j : ℕ) : ℝ) ≤ (80 * lam) ^ J := by
        have : P ^ j ≤ P ^ J := Nat.pow_le_pow_right hP1 hj.le
        calc _ ≤ ((P ^ J : ℕ) : ℝ) := by exact_mod_cast this
          _ = _ := by rw [hP]; push_cast; ring
      rw [Nat.cast_mul]
      calc _ = (16 * (a : ℝ)) * ((P ^ j : ℕ) : ℝ) := by ring
        _ ≤ (32 * A) * (80 * lam) ^ J := by
          refine mul_le_mul (by linarith) h5 (by positivity) (by linarith))
    rw [show 5 * (lam * (16 * (a * P ^ j))) = a * P ^ (j + 1) by rw [hP]; ring] at h4
    linarith
  have h2 := sum_lt_sum_of_nonempty ⟨0, mem_range.2 hJ⟩ h1
  rw [sum_range_sub (fun j => Real.log (β (a * P ^ j))), sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast hJ.ne')] at h2
  have h3 : Real.log (β (a * P ^ J)) ≤ Real.log (Fintype.card V) :=
    Real.log_le_log (by exact_mod_cast hβ.pos _) (by exact_mod_cast hβ.le_card _)
  have := hlog (a * P ^ 0)
  linarith

/-- The scales at which the balls do not grow much from one scale to the next. -/
def Gd (β : ℕ → ℕ) (lam : ℕ) (s : ℕ → ℕ) (x : ℝ) (i : ℕ) : Prop :=
  Real.log (β (5 * (lam * (16 * s (i + 1))))) ≤ Real.log (β (s i)) + x

/-- **Lemma 4.3, the ladder.** -/
theorem ladder (hG : G.Connected) {β : ℕ → ℕ} (hβ : Balls G β) {lam m : ℕ} {s : ℕ → ℕ} {θ η ℓ : ℝ}
    (hℓ : ℓ = Real.log (Fintype.card V)) (hl : 15 ≤ lam) (hlη : 40 / (lam : ℝ) ≤ η) (hθ : 0 < θ) (hη : 0 ≤ η)
    (hs : ∀ i ≤ m, 0 < s i)
    (h1 : ∀ i ≤ m, Real.log (β (5 * (lam * (16 * s i)))) ≤ Real.log (β (s i)) + η * ℓ)
    (h2 : ∀ i < m, lam * s i ≤ s (i + 1))
    (h3 : ∀ i < m, Real.log (s (i + 1)) ≤ Real.log (s i) + 3 * θ ^ 2 * ℓ) :
    ∀ i ≤ m, ∃ u : ℝ, Good G (lam * (16 * s i)) (16 * s i)
        (Cl G lam (fun i => 16 * s i) (Gd β lam s (θ * ℓ)) i (lam * (16 * s i))) (Real.exp (-u)) ∧
      u ≤ (Real.log (β (16 * s i)) - Real.log (s i) + Real.log (s 0)) / 2 + 3 * (i + 1) * (η * ℓ) +
        i * (Real.log 15 / 2) + 3 / 2 * θ * (Real.log (β (5 * (lam * (16 * s i)))) + i * (η * ℓ)) := by
  have hne := hG.nonempty
  have hV1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; exact Real.log_nonneg hV1
  have hηℓ : 0 ≤ η * ℓ := mul_nonneg hη hℓ0
  have hlog : ∀ s, 0 ≤ Real.log (β s) := fun s => Real.log_nonneg (by exact_mod_cast hβ.pos s)
  have hmono : ∀ {a b}, a ≤ b → Real.log (β a) ≤ Real.log (β b) := fun h =>
    Real.log_le_log (by exact_mod_cast hβ.pos _) (by exact_mod_cast hβ.mono h)
  have hlam : 40 / (lam : ℝ) * Real.log (Fintype.card V) ≤ η * ℓ := by
    rw [← hℓ]; exact mul_le_mul_of_nonneg_right hlη hℓ0
  intro i
  induction i with
  | zero =>
    intro hi
    refine ⟨_, first_closed hG hβ hl (by have := hs 0 hi; omega) fun R hR => hR.1, ?_⟩
    have a1 := h1 0 hi
    have a2 : Real.log (β (lam * (16 * s 0))) ≤ Real.log (β (5 * (lam * (16 * s 0)))) := hmono (by omega)
    have a3 : Real.log (β (s 0)) ≤ Real.log (β (16 * s 0)) := hmono (by omega)
    have a4 : 0 ≤ 3 / 2 * θ * Real.log (β (5 * (lam * (16 * s 0)))) :=
      mul_nonneg (by positivity) (hlog _)
    push_cast
    linarith
  | succ i ih =>
    intro hi
    obtain ⟨u, hu1, hu2⟩ := ih (by omega)
    have hi' : i < m := by omega
    have hsi := hs i (by omega)
    have hsi' := hs (i + 1) hi
    have hsr : (0 : ℝ) < s i := by exact_mod_cast hsi
    have hsr' : (0 : ℝ) < s (i + 1) := by exact_mod_cast hsi'
    have hlr : (15 : ℝ) ≤ lam := by exact_mod_cast hl
    have hra : (lam : ℝ) * s i ≤ s (i + 1) := by exact_mod_cast h2 i hi'
    have hra2 : 15 * (s i : ℝ) ≤ s (i + 1) := (mul_le_mul_of_nonneg_right hlr hsr.le).trans hra
    have hle : s i ≤ s (i + 1) := (Nat.le_mul_of_pos_left _ (by omega)).trans (h2 i hi')
    have hmul : lam * (16 * s i) ≤ 16 * s (i + 1) := by
      have := h2 i hi'
      calc _ = 16 * (lam * s i) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
    have hstep : ∀ (w : ℕ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
        (ρ = 1 ∨ 3 * ((w : ℝ) + 2 * lam * (16 * s i : ℕ)) ≤ ρ * (lam * (16 * s (i + 1) : ℕ))) →
        (∀ R, Cl G lam (fun i => 16 * s i) (Gd β lam s (θ * ℓ)) (i + 1) (lam * (16 * s (i + 1))) R →
          ∀ j ≤ lam * (16 * s (i + 1)), j ≤ G.dist (R 0) (R j) + w) → _ := fun w ρ a b c d =>
      step_closed (C := Cl G lam (fun i => 16 * s i) (Gd β lam s (θ * ℓ)) (i + 1) (lam * (16 * s (i + 1))))
        hG hβ hl (by omega) hmul (fun R hR => hR.1)
        (fun R hR t ht => hR.shift (by omega) ht) d a b c hu1
    have b1 := h1 i (by omega)
    have b2 := h1 (i + 1) hi
    have b3 : Real.log (β (2 * (lam * (16 * s (i + 1))))) ≤ Real.log (β (5 * (lam * (16 * s (i + 1))))) :=
      hmono (by omega)
    have b4 : Real.log (β (s (i + 1))) ≤ Real.log (β (16 * s (i + 1))) := hmono (by omega)
    have b5 : Real.log (β (s i)) ≤ Real.log (β (16 * s i / 2)) := hmono (by omega)
    have b6 : Real.log (β (16 * s i)) ≤ Real.log (β (5 * (lam * (16 * s i)))) :=
      hmono (by have := Nat.mul_le_mul_right (16 * s i) hl; omega)
    have b7 : Real.log (β (5 * (lam * (16 * s i)))) ≤ Real.log (β (5 * (lam * (16 * s (i + 1))))) :=
      hmono (by have := Nat.mul_le_mul_left lam (by omega : 16 * s i ≤ 16 * s (i + 1)); omega)
    have b8 : 0 ≤ 3 / 2 * θ * (Real.log (β (5 * (lam * (16 * s (i + 1))))) -
      Real.log (β (5 * (lam * (16 * s i)))) + η * ℓ) := mul_nonneg (by positivity) (by linarith)
    have b9 : (0 : ℝ) ≤ Real.log 15 := Real.log_nonneg (by norm_num)
    by_cases hg : Gd β lam s (θ * ℓ) i
    · have := hstep (3 * (lam * (16 * s i))) (15 * s i / s (i + 1)) (by positivity)
        (by rw [div_le_one hsr']; exact hra2) (.inr (le_of_eq (by push_cast; field_simp; ring)))
        fun R hR j hj => by
          have := hR.2 i (by omega) hg 0 j hj (by omega)
          rwa [zero_add] at this
      refine ⟨_, this, ?_⟩
      rw [Real.log_div (by positivity) hsr'.ne', Real.log_mul (by norm_num) hsr.ne']
      push_cast
      linarith
    · have := hstep (lam * (16 * s (i + 1))) 1 one_pos le_rfl (.inl rfl) fun R hR j hj => by omega
      refine ⟨_, this, ?_⟩
      rw [Real.log_one]
      have c1 := h3 i hi'
      unfold Gd at hg
      push Not at hg
      have c2 : 3 / 2 * θ * (θ * ℓ) ≤ 3 / 2 * θ * (Real.log (β (5 * (lam * (16 * s (i + 1))))) -
        Real.log (β (5 * (lam * (16 * s i)))) + η * ℓ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have c3 : 3 / 2 * θ * (θ * ℓ) = 3 * θ ^ 2 * ℓ / 2 := by ring
      push_cast
      linarith

end Cops
