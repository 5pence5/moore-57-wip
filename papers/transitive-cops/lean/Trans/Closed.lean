import Trans.Stretch

/-!
# The general step and the first step with ball sizes (Lemmas 2.2 and 2.3 of the paper)

All balls of one radius `s` have the same number `β s` of vertices. Here `lam` is a constant, and every step
may lose a factor `n^(40/lam)`.
-/

open Finset
open scoped Classical

namespace Cops

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- All balls of radius `s` have `β s` vertices. -/
def Balls (G : SimpleGraph V) (β : ℕ → ℕ) : Prop :=
  ∀ x s, #(univ.filter fun y => G.dist x y ≤ s) = β s

namespace Balls

variable {β : ℕ → ℕ} (hβ : Balls G β)
include hβ

lemma mono [Nonempty V] {s t : ℕ} (h : s ≤ t) : β s ≤ β t := by
  obtain ⟨x⟩ := ‹Nonempty V›
  rw [← hβ x, ← hβ x]
  exact card_le_card fun y hy => by simp only [mem_filter, mem_univ, true_and] at hy ⊢; omega

lemma pos [Nonempty V] (s : ℕ) : 0 < β s := by
  obtain ⟨x⟩ := ‹Nonempty V›
  rw [← hβ x, card_pos]
  exact ⟨x, by simp⟩

lemma le_card [Nonempty V] (s : ℕ) : β s ≤ Fintype.card V := by
  obtain ⟨x⟩ := ‹Nonempty V›
  rw [← hβ x]; exact card_le_univ _

/-- The number of vertices at distance between `s` and `t` does not depend on the centre. -/
lemma annulus (x y : V) (s t : ℕ) : #(univ.filter fun z => s ≤ G.dist x z ∧ G.dist x z ≤ t) =
    #(univ.filter fun z => s ≤ G.dist y z ∧ G.dist y z ≤ t) := by
  have h : ∀ x, #(univ.filter fun z => s ≤ G.dist x z ∧ G.dist x z ≤ t) =
      if s = 0 then β t else β t - β (min t (s - 1)) := by
    intro x
    split_ifs with h0
    · subst h0; rw [← hβ x]; simp
    · rw [← hβ x, ← hβ x, ← card_sdiff_of_subset]
      · congr 1; ext z; simp only [mem_filter, mem_univ, true_and, mem_sdiff]; omega
      · intro z; simp only [mem_filter, mem_univ, true_and]; omega
  rw [h, h]

end Balls

/-- A net: every vertex is moved by at most `r`, and a set of vertices has few images. -/
theorem exists_net (hG : G.Connected) {β : ℕ → ℕ} (hβ : Balls G β) (r e : ℕ) (he : 2 * e ≤ r) :
    ∃ φ : V → V, (∀ x, G.dist x (φ x) ≤ r) ∧ ∀ U S : Finset V,
      (∀ u ∈ U, ∀ y, G.dist u y ≤ r + e → y ∈ S) → #(U.image φ) * β e ≤ #S := by
  set F : Finset (Finset V) := univ.filter fun N => ∀ x ∈ N, ∀ y ∈ N, x ≠ y → r < G.dist x y with hF
  obtain ⟨N, hN, hmax⟩ := F.exists_max_image card ⟨∅, by simp [hF]⟩
  have hN' : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → r < G.dist x y := by simpa [hF] using hN
  have hc : ∀ x, ∃ y ∈ N, G.dist x y ≤ r := by
    intro x
    by_contra h
    push Not at h
    have hx : x ∉ N := fun hx => by have := h x hx; simp at this
    have := hmax (insert x N) (by
      simp only [hF, mem_filter, mem_univ, true_and, mem_insert]
      rintro a (rfl | ha) b (rfl | hb) hab
      · exact absurd rfl hab
      · exact h b hb
      · rw [SimpleGraph.dist_comm]; exact h a ha
      · exact hN' a ha b hb hab)
    rw [card_insert_of_notMem hx] at this
    omega
  choose φ h1 h2 using hc
  refine ⟨φ, h2, fun U S hS => ?_⟩
  rw [← smul_eq_mul, ← sum_const, sum_congr rfl fun y (_ : y ∈ U.image φ) => (hβ y e).symm,
    ← card_biUnion]
  · refine card_le_card fun z hz => ?_
    simp only [mem_biUnion, mem_image, mem_filter, mem_univ, true_and] at hz
    obtain ⟨_, ⟨u, hu, rfl⟩, hz⟩ := hz
    refine hS u hu z ?_
    have := hG.dist_triangle (u := u) (v := φ u) (w := z)
    have := h2 u
    omega
  · intro x hx y hy hxy
    rw [Function.onFun, disjoint_left]
    intro z hz hz'
    simp only [mem_filter, mem_univ, true_and] at hz hz'
    obtain ⟨u, _, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    obtain ⟨u', _, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    have a := hN' _ (h1 u) _ (h1 u') hxy
    have b := hG.dist_triangle (u := φ u) (v := z) (w := φ u')
    rw [SimpleGraph.dist_comm (u := z)] at b
    omega

omit [Fintype V] in
lemma Good.mono {W r : ℕ} {C : (ℕ → V) → Prop} {p p' : ℝ} (h : Good G W r C p) (hp : p' ≤ p) :
    Good G W r C p' := fun x Ω _ X h1 h2 => by
  obtain ⟨P, a, b⟩ := h x Ω X h1 h2
  exact ⟨P, a, (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)).trans b⟩

lemma card_prog (M c h x l : ℕ) (hh : 0 < h) :
    #((range (M + 1)).filter fun j => x ≤ c + j * h ∧ c + j * h ≤ x + l) ≤ l / h + 1 := by
  set S := (range (M + 1)).filter fun j => x ≤ c + j * h ∧ c + j * h ≤ x + l with hS
  rcases S.eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp
  have h1 := S.min'_mem h0
  set j₀ := S.min' h0
  have : S ⊆ Icc j₀ (j₀ + l / h) := fun j hj => by
    have h2 := S.min'_le j hj
    change j₀ ≤ j at h2
    rw [hS, mem_filter] at h1 hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
    have : d ≤ l / h := (Nat.le_div_iff_mul_le hh).2 (by
      have : (j₀ + d) * h = j₀ * h + d * h := by ring
      omega)
    rw [mem_Icc]; omega
  refine (card_le_card this).trans ?_
  rw [Nat.card_Icc]; generalize l / h = q; omega

/-- The number of pairs of an index `j` and a vertex about `c + j h` away. -/
lemma sum_annulus {β : ℕ → ℕ} (hβ : Balls G β) (x : V) (M c h w ρ W : ℕ) (hh : 0 < h)
    (hW : c + M * h + ρ ≤ W) :
    ∑ j ∈ range (M + 1), #(univ.filter fun z => c + j * h - (w + ρ) ≤ G.dist x z ∧ G.dist x z ≤ c + j * h + ρ)
      ≤ min (M + 1) ((w + 2 * ρ) / h + 1) * β W := by
  simp_rw [card_filter]
  rw [sum_comm, ← hβ x W, card_filter, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← card_filter]
  split_ifs with hz
  · rw [mul_one, le_min_iff]
    refine ⟨(card_filter_le _ _).trans (by simp), ?_⟩
    refine (card_le_card ?_).trans (card_prog M (c + ρ) h (G.dist x z) (w + 2 * ρ) hh)
    intro j hj
    simp only [mem_filter] at hj ⊢
    exact ⟨hj.1, by omega, by omega⟩
  · rw [mul_zero, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro j hj h'
    have : j * h ≤ M * h := Nat.mul_le_mul_right _ (by rw [mem_range] at hj; omega)
    omega

/-- **The first step**, with ball sizes. -/
theorem first_closed (hG : G.Connected) {β : ℕ → ℕ} (hβ : Balls G β) {C : (ℕ → V) → Prop} {lam r : ℕ}
    (hl : 15 ≤ lam) (hr : 0 < r) (hC : ∀ R, C R → IsWalk G R) :
    Good G (lam * r) r C (Real.exp (-(Real.log (β (lam * r)) / 2 +
      40 / lam * Real.log (Fintype.card V)))) := by
  have hne := hG.nonempty
  set ℓ := Real.log (Fintype.card V) with hℓ
  have hV1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hV1
  have hW : 15 * r ≤ lam * r := Nat.mul_le_mul_right _ hl
  set W := lam * r with hWd
  obtain ⟨M, hM⟩ : ∃ M, M = (W - r) / 2 := ⟨_, rfl⟩
  have h3 : W ≤ 3 * M := by omega
  have key := first_step (C := C) (r := r) (W := W) (v := W - M) (M := M) (m := β W) hG
    hC (by omega) (by omega) (by omega) fun u =>
      ⟨univ.filter fun y => G.dist u y ≤ W, by rw [hβ], fun R hR h0 t ht => by
        have := dist_walk hG (hC R hR) 0 t
        rw [h0, zero_add] at this
        simp only [mem_filter, mem_univ, true_and]; omega⟩
  refine key.mono (Real.exp_le_exp.2 (neg_le_neg ?_))
  have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hlr : (0 : ℝ) < lam := by exact_mod_cast (by omega : 0 < lam)
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h3' : (lam : ℝ) * r ≤ 3 * M := by exact_mod_cast h3
  have hb : Real.log (β W) ≤ ℓ := Real.log_le_log (by exact_mod_cast hβ.pos W) (by exact_mod_cast hβ.le_card W)
  rw [div_le_iff₀ (by push_cast; positivity)]
  push_cast
  have e1 : r / (M : ℝ) ≤ 3 / lam := by
    rw [div_le_div_iff₀ hMr hlr]; linarith
  have e2 : (r : ℝ) ≤ 3 / lam * M := by rwa [div_le_iff₀ hMr] at e1
  have e3 : (1 + r) * ℓ ≤ 2 * (3 / lam * M) * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓ0
  have e4 : 0 ≤ 1 / (lam : ℝ) * M * ℓ := by positivity
  have e5 : (Real.log (β W) / 2 + 40 / lam * ℓ) * (2 * M) =
    M * Real.log (β W) + 80 * (1 / (lam : ℝ) * M * ℓ) := by ring
  have e6 : 2 * (3 / (lam : ℝ) * M) * ℓ = 6 * (1 / (lam : ℝ) * M * ℓ) := by ring
  rw [e5]; rw [e6] at e3
  linarith

lemma step_arith {lam M D J X ℓ : ℝ} (hlr : 15 ≤ lam) (hM0 : 0 ≤ M) (hℓ0 : 0 ≤ ℓ) (hJ0 : 0 < J)
    (hJ1' : J ≤ 2 * M + 1) (hJ2 : 2 * M * (1 - 1 / lam) ≤ J) (hMl : lam ≤ 3 * M)
    (hDM : (D + 3) * lam ≤ 24 * M) (hX2 : X ≤ 2 * ℓ) :
    ((M + 1) * X + (D + 3) * ℓ) / J ≤ X / 2 + 40 / lam * ℓ := by
  rw [div_le_iff₀ hJ0]
  have h1l : 1 / lam ≤ 1 / 15 := one_div_le_one_div_of_le (by norm_num) hlr
  have hli : lam * (1 / lam) = 1 := by field_simp
  have hy0 : 0 ≤ 1 / lam := by positivity
  rw [show 40 / lam = 40 * (1 / lam) by ring]
  generalize 1 / lam = y at *
  have hM3 : 1 ≤ 3 * (M * y) := by
    have := mul_le_mul_of_nonneg_right hMl hy0; linarith
  have hD3 : D + 3 ≤ 24 * (M * y) := by
    have := mul_le_mul_of_nonneg_right hDM hy0
    rw [mul_assoc, hli] at this; linarith
  have hMy : M * y ≤ M / 15 := by
    have := mul_le_mul_of_nonneg_left h1l hM0; linarith
  have hJM : M ≤ J := by linarith
  have g1 : (D + 3) * ℓ ≤ 24 * (M * y) * ℓ := mul_le_mul_of_nonneg_right hD3 hℓ0
  have g0 := mul_le_mul_of_nonneg_right hJM (mul_nonneg hy0 hℓ0)
  have g4 : 0 ≤ J * (y * ℓ) := by positivity
  have g3 : (M + 1 - J / 2) * X ≤ 16 * (J * (y * ℓ)) := by
    have k1 : 0 ≤ M + 1 - J / 2 := by linarith
    have k2 : M + 1 - J / 2 ≤ 4 * (M * y) := by linarith
    calc _ ≤ (M + 1 - J / 2) * (2 * ℓ) := mul_le_mul_of_nonneg_left hX2 k1
      _ ≤ 4 * (M * y) * (2 * ℓ) := mul_le_mul_of_nonneg_right k2 (by linarith)
      _ = 8 * (M * (y * ℓ)) := by ring
      _ ≤ _ := by linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- **The general step**, with ball sizes. The walks of `C` are straight up to `w`, and `ρ` is the gain. -/
theorem step_closed (hG : G.Connected) {β : ℕ → ℕ} (hβ : Balls G β) {C C' : (ℕ → V) → Prop}
    {lam r r' w : ℕ} {ρ U : ℝ} (hl : 15 ≤ lam) (hr' : 0 < r') (hr : lam * r' ≤ r)
    (hC : ∀ R, C R → IsWalk G R) (hC' : ∀ R, C R → ∀ s, s + lam * r' ≤ lam * r → C' fun t => R (s + t))
    (hw : ∀ R, C R → ∀ j ≤ lam * r, j ≤ G.dist (R 0) (R j) + w) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρ : ρ = 1 ∨ 3 * ((w : ℝ) + 2 * lam * r') ≤ ρ * (lam * r))
    (hgood : Good G (lam * r') r' C' (Real.exp (-U))) :
    Good G (lam * r) r C (Real.exp (-(U + (Real.log ρ + Real.log (β (2 * (lam * r))) +
      Real.log (β (5 * (lam * r'))) - 2 * Real.log (β (r' / 2))) / 2 +
      40 / lam * Real.log (Fintype.card V)))) := by
  by_cases hemp : ∃ R, C R
  swap
  · push Not at hemp
    intro x Ω _ X hX _
    exact ⟨⟨fun _ _ => x, fun _ _ _ _ => rfl, fun _ _ => .inl rfl⟩, fun _ => rfl, by
      have : IsEmpty Ω := ⟨fun ω => hemp _ (hX ω)⟩
      simp⟩
  obtain ⟨R₀, hR₀⟩ := hemp
  have hne := hG.nonempty
  set ℓ := Real.log (Fintype.card V) with hℓ
  have hV1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hV1
  have hW1 : 15 * r ≤ lam * r := Nat.mul_le_mul_right _ hl
  have hW2 : 15 * r' ≤ lam * r' := Nat.mul_le_mul_right _ hl
  set a := lam * r' with ha
  set W := lam * r with hW
  set h := a - 2 * r' with hh
  have hh0 : 0 < h := by omega
  obtain ⟨M, hM⟩ : ∃ M, M = (W - a - r - r') / (2 * h) := ⟨_, rfl⟩
  have hM1 : 2 * (M * h) ≤ W - a - r - r' := by
    have := Nat.div_mul_le_self (W - a - r - r') (2 * h)
    rw [← hM] at this; calc _ = M * (2 * h) := by ring
      _ ≤ _ := this
  have hM2 : W - a - r - r' < 2 * (M * h) + 2 * h := by
    have := Nat.lt_div_mul_add (a := W - a - r - r') (b := 2 * h) (by omega)
    rw [← hM] at this; calc _ < _ := this
      _ = _ := by ring
  have h3 : W ≤ 3 * (M * h) := by omega
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0] at h3; omega
    · exact h0
  obtain ⟨D, hD⟩ : ∃ D, D = (r + r') / h + 1 := ⟨_, rfl⟩
  have hD1 : r + r' ≤ D * h := by
    have := Nat.lt_div_mul_add (a := r + r') hh0
    rw [hD, add_mul, one_mul]; omega
  have hD2 : D * h ≤ r + r' + h := by
    have := Nat.div_mul_le_self (r + r') h
    rw [hD, add_mul, one_mul]; omega
  set e := r' / 2 with he
  have he2 : 2 * e ≤ r' := by omega
  obtain ⟨φ, hφ1, hφ2⟩ := exists_net hG hβ r' e he2
  set v := W - a - M * h with hv
  set c := v + a with hc
  set b := β e with hb
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hβ.pos e
  set S : ℕ → V → Finset V := fun j u =>
    univ.filter fun z => c + j * h - (w + (r' + e)) ≤ G.dist u z ∧ G.dist u z ≤ c + j * h + (r' + e) with hS
  have hne' := hne
  obtain ⟨o⟩ := hne'
  have hSo : ∀ j u, #(S j u) = #(S j o) := fun j u => hβ.annulus _ _ _ _
  set m' : ℝ := β (5 * a) / b with hm'
  set m : ℕ → ℝ := fun j => #(S j o) / b with hm
  have hclose : ∀ R, C R → ∀ j ≤ M, G.dist (R 0) (R (c + j * h)) ≤ c + j * h ∧
      c + j * h ≤ G.dist (R 0) (R (c + j * h)) + w := by
    intro R hR j hj
    have hj' : j * h ≤ M * h := Nat.mul_le_mul_right _ hj
    have := dist_walk hG (hC R hR) 0 (c + j * h)
    rw [zero_add] at this
    exact ⟨this, hw R hR _ (by omega)⟩
  have key := general_step (C := C) (C' := C') (a := a) (r' := r') (r := r) (W := W) (v := v) (M := M)
    (D := D) (B := a) (h := h) (p' := Real.exp (-U)) (m' := m') (m := m) hG φ (Real.exp_pos _).le hgood
    hC hC' hφ1 (by omega) hh0 (by omega) (by omega) (by omega) (by omega) hD1
    (by rw [hm', le_div_iff₀ hb0, one_mul]; exact_mod_cast hβ.mono (by omega)) (fun j hj u => by
      refine ⟨(univ.filter fun z => c + j * h ≤ G.dist u z + w ∧ G.dist u z ≤ c + j * h).image φ, ?_, ?_⟩
      · rw [hm]; dsimp only
        rw [le_div_iff₀ hb0, ← hSo j u]
        exact_mod_cast hφ2 _ (S j u) fun z hz y hy => by
          simp only [hS, mem_filter, mem_univ, true_and] at hz ⊢
          have b1 := hG.dist_triangle (u := u) (v := z) (w := y)
          have b2 := hG.dist_triangle (u := u) (v := y) (w := z)
          rw [SimpleGraph.dist_comm (u := y)] at b2
          omega
      · rintro R hR rfl
        refine mem_image_of_mem _ ?_
        simp only [mem_filter, mem_univ, true_and]
        have := hclose R hR j hj
        exact ⟨this.2, this.1⟩) (fun u => by
      refine ⟨(univ.filter fun z => G.dist u z ≤ a + 3 * a).image φ, ?_, ?_⟩
      · rw [hm', le_div_iff₀ hb0, ← hβ u]
        exact_mod_cast hφ2 _ _ fun z hz y hy => by
          simp only [mem_filter, mem_univ, true_and] at hz ⊢
          have b1 := hG.dist_triangle (u := u) (v := z) (w := y)
          omega
      · rintro R hR s t hst ht _ rfl
        refine mem_image_of_mem _ ?_
        simp only [mem_filter, mem_univ, true_and]
        have := dist_walk hG (hC R hR) s (t - s)
        rw [show s + (t - s) = t by omega] at this
        omega)
  refine key.mono ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hS1 : ∀ j ∈ range (M + 1), (0 : ℝ) < #(S j o) := by
    intro j hj
    rw [← hSo j (R₀ 0)]
    have := hclose R₀ hR₀ j (by rw [mem_range] at hj; omega)
    exact_mod_cast card_pos.2 ⟨R₀ (c + j * h), by
      simp only [hS, mem_filter, mem_univ, true_and]; omega⟩
  have hsum := sum_annulus hβ o M c h w (r' + e) (2 * W) hh0 (by omega)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh0
  have hlr : (15 : ℝ) ≤ lam := by exact_mod_cast hl
  have hrr : (1 : ℝ) ≤ r' := by exact_mod_cast hr'
  have h3' : (lam : ℝ) * r ≤ 3 * (M * h) := by exact_mod_cast h3
  have hβ2 : (0 : ℝ) < β (2 * W) := by exact_mod_cast hβ.pos _
  have hβ5 : (0 : ℝ) < β (5 * a) := by exact_mod_cast hβ.pos _
  -- the average number of places
  have havg : ((M : ℝ) + 1)⁻¹ * ∑ j ∈ range (M + 1), (#(S j o) : ℝ) ≤ ρ * β (2 * W) := by
    rw [inv_mul_le_iff₀ (by linarith)]
    have h1 : (∑ j ∈ range (M + 1), (#(S j o) : ℝ)) ≤
        (min (M + 1) ((w + 2 * (r' + e)) / h + 1) : ℕ) * β (2 * W) := by exact_mod_cast hsum
    refine h1.trans ?_
    rw [← mul_assoc ((M : ℝ) + 1) ρ]
    refine mul_le_mul_of_nonneg_right ?_ hβ2.le
    rcases hρ with h1 | h1
    · rw [h1, mul_one]; exact_mod_cast min_le_left _ _
    · refine (Nat.cast_le.2 (min_le_right _ _)).trans ?_
      have h2 : (((w + 2 * (r' + e)) / h : ℕ) : ℝ) ≤ ((w + 2 * (r' + e) : ℕ) : ℝ) / h := Nat.cast_div_le
      have h4 : ((w + 2 * (r' + e) + h : ℕ) : ℝ) ≤ w + 2 * lam * r' := by
        have : w + 2 * (r' + e) + h ≤ w + 2 * a := by omega
        calc _ ≤ ((w + 2 * a : ℕ) : ℝ) := by exact_mod_cast this
          _ = _ := by rw [ha]; push_cast; ring
      push_cast at h2 h4 ⊢
      have h5 : ((w : ℝ) + 2 * (r' + e)) / h + 1 ≤ M * ρ := by
        rw [← mul_le_mul_iff_left₀ hhr, add_mul, div_mul_cancel₀ _ hhr.ne', one_mul]
        have : ρ * (lam * r) ≤ ρ * (3 * (M * h)) := mul_le_mul_of_nonneg_left h3' hρ0.le
        nlinarith
      nlinarith
  have hlogS : ∑ j ∈ range (M + 1), Real.log (m j) ≤
      (M + 1) * (Real.log ρ + Real.log (β (2 * W)) - Real.log b) := by
    have h1 := jensen_log (range (M + 1)) (fun j => (#(S j o) : ℝ)) hS1 ⟨0, by simp⟩
    rw [card_range] at h1
    push_cast at h1
    have h2 : Real.log (((M : ℝ) + 1)⁻¹ * ∑ j ∈ range (M + 1), (#(S j o) : ℝ)) ≤
        Real.log (ρ * β (2 * W)) := Real.log_le_log
      (mul_pos (by positivity) (sum_pos hS1 ⟨0, by simp⟩)) havg
    rw [Real.log_mul hρ0.ne' hβ2.ne'] at h2
    have h4 := h1.trans h2
    rw [inv_mul_le_iff₀ (by linarith)] at h4
    rw [sum_congr rfl fun j hj => Real.log_div (hS1 j hj).ne' hb0.ne', sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul]
    push_cast
    linarith
  have hlm' : Real.log m' = Real.log (β (5 * a)) - Real.log b := Real.log_div hβ5.ne' hb0.ne'
  set X := Real.log ρ + Real.log (β (2 * W)) + Real.log (β (5 * a)) - 2 * Real.log b with hX
  have hX2 : X ≤ 2 * ℓ := by
    have h1 : Real.log (β (2 * W)) ≤ ℓ := Real.log_le_log hβ2 (by exact_mod_cast hβ.le_card _)
    have h2 : Real.log (β (5 * a)) ≤ ℓ := Real.log_le_log hβ5 (by exact_mod_cast hβ.le_card _)
    have h4 : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hβ.pos e)
    have h5 : Real.log ρ ≤ 0 := Real.log_nonpos hρ0.le hρ1
    linarith
  have hnum : (∑ j ∈ range (M + 1), (Real.log (m j) + Real.log m')) + (D + 3) * ℓ ≤
      (M + 1) * X + (D + 3) * ℓ := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, hlm']
    push_cast
    linarith
  -- the number of guesses
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = M + M * h / a + 1 := ⟨_, rfl⟩
  have hJ1 : J ≤ 2 * M + 1 := by
    have : M * h / a ≤ M := Nat.div_le_of_le_mul (by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ (by omega))
    omega
  have hJ1' : (J : ℝ) ≤ 2 * M + 1 := by exact_mod_cast hJ1
  have har : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hJ2 : 2 * (M : ℝ) * (1 - 1 / lam) ≤ J := by
    have h1 : M * h < (M * h / a + 1) * a := by
      have := Nat.lt_div_mul_add (a := M * h) (b := a) (by omega)
      rw [add_mul, one_mul]; exact this
    have h2 : (M : ℝ) * h ≤ (J - M) * a := by
      have : ((M * h : ℕ) : ℝ) ≤ (((M * h / a + 1) * a : ℕ) : ℝ) := by exact_mod_cast h1.le
      have h5 : ((M * h / a + 1 : ℕ) : ℝ) = J - M := by rw [hJ]; push_cast; ring
      rw [Nat.cast_mul, Nat.cast_mul, h5] at this; exact this
    have h4 : (h : ℝ) = a * (1 - 2 / lam) := by
      have h6 : (h : ℝ) = a - 2 * r' := by rw [hh, Nat.cast_sub (by omega)]; push_cast; ring
      rw [h6, ha]; push_cast; field_simp
    rw [h4] at h2
    have h5 : (M : ℝ) * (1 - 2 / lam) ≤ J - M := by
      refine le_of_mul_le_mul_right ?_ har
      linarith
    have h6 : (2 : ℝ) / lam = 2 * (1 / lam) := by ring
    rw [h6] at h5
    linarith
  have hMl : (lam : ℝ) ≤ 3 * M := by
    have h1 : (lam : ℝ) * (lam * r') ≤ lam * r := by exact_mod_cast Nat.mul_le_mul_left lam hr
    have h2 : (M : ℝ) * h ≤ M * (lam * r') := mul_le_mul_of_nonneg_left
      (by exact_mod_cast (by omega : h ≤ a)) (by linarith)
    refine le_of_mul_le_mul_right (?_ : lam * ((lam : ℝ) * r') ≤ 3 * M * (lam * r')) (by positivity)
    linarith
  have hDM : ((D : ℝ) + 3) * lam ≤ 24 * M := by
    have h1 : (D : ℝ) * h ≤ r + r' + h := by exact_mod_cast hD2
    have h2 : (r' : ℝ) ≤ h := by exact_mod_cast (by omega : r' ≤ h)
    refine le_of_mul_le_mul_right ?_ hhr
    have h5 : (lam : ℝ) * (D * h) ≤ lam * (r + r' + h) := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h6 : (lam : ℝ) * h ≤ 3 * M * h := mul_le_mul_of_nonneg_right hMl hhr.le
    have h7 : (lam : ℝ) * r' ≤ lam * h := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h8 : (0 : ℝ) ≤ M * h := by positivity
    nlinarith
  have hJ0 : (0 : ℝ) < J := by rw [hJ]; push_cast; positivity
  rw [← hJ]
  have hfin := step_arith hlr (by linarith) hℓ0 hJ0 hJ1' hJ2 hMl hDM hX2
  have := (div_le_div_of_nonneg_right hnum hJ0.le).trans hfin
  linarith

end Cops
