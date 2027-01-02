import HamJoin.Cover
import HamJoin.HamPath
import HamExp.Helpers

/-!
# Nearly regular bipartite pairs with an eigenvalue gap

`Nr Γ β a δ η X Y`: every vertex of one side has about `a` neighbours on the other side, both sides have about
`a / β` vertices, and the gap is `δ`. Such a pair expands, and after removing a small set with few
neighbours at every vertex it has a Hamilton path between two given ends on different sides.
-/

open Finset Classical

namespace VT

open HamExp HamJoin

variable {V : Type} [Fintype V]

structure Nr (Γ : SimpleGraph V) (β a δ η : ℝ) (X Y : Finset V) : Prop where
  bil : ∀ f g : V → ℝ, |∑ x ∈ X, ∑ y ∈ Y, f x * (ad Γ x y - β) * g y| ≤
    (1 - δ) * a * (√(∑ x ∈ X, f x ^ 2) * √(∑ y ∈ Y, g y ^ 2))
  dX : ∀ x ∈ X, |(dg Γ x Y : ℝ) - a| ≤ η * a
  dY : ∀ y ∈ Y, |(dg Γ y X : ℝ) - a| ≤ η * a
  cX : |β * #X - a| ≤ η * a
  cY : |β * #Y - a| ≤ η * a

variable {Γ : SimpleGraph V} {β a δ η ε : ℝ} {X Y : Finset V}

lemma Nr.symm (h : Nr Γ β a δ η X Y) : Nr Γ β a δ η Y X where
  bil f g := by
    have := h.bil g f
    rw [sum_comm] at this
    rw [mul_comm √(∑ x ∈ Y, f x ^ 2)]
    convert this using 2
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [ad_symm]; ring
  dX := h.dY
  dY := h.dX
  cX := h.cY
  cY := h.cX

/-- **Hamilton path in what is left.** -/
theorem Nr.path (h : Nr Γ β a δ η X Y) (hXY : Disjoint X Y) (hβ : 0 < β) (ha : 0 < a) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1) (hη : η ≤ δ / 2 ^ 14) (hε : ε ≤ δ / 2 ^ 14) (h1 : 2 ^ 14 ≤ δ * a) {A : Finset V}
    (hA : ∀ v, v ∈ X ∨ v ∈ Y → (dg Γ v A : ℝ) ≤ ε * a) (hAX : β * #(X ∩ A) ≤ ε * a)
    {p D : ℕ} (hp : 8 * (Fintype.card V + 1) ^ 2 < 4 ^ p) (hD : 2 / δ ≤ D)
    (hbig : 4 * 10 ^ 34 * (p:ℝ) ^ 8 * (D:ℝ) ^ 12 ≤ a) {x0 y0 : V} (hx0 : x0 ∈ X \ A)
    (hy0 : y0 ∈ Y \ A) (hc : #(X \ A) = #(Y \ A)) :
    ∃ l, IsP Γ x0 y0 l ∧ ∀ v, v ∈ l ↔ v ∈ X \ A ∨ v ∈ Y \ A := by
  obtain ⟨m, hm⟩ : ∃ m, #(X \ A) = m + 1 := ⟨#(X \ A) - 1, by
    have := card_pos.2 ⟨_, hx0⟩; omega⟩
  have e14 : δ / 2 ^ 14 * a = δ * a / 16384 := by ring
  have hηa : η * a ≤ δ * a / 16384 := by rw [← e14]; gcongr
  have hεa : ε * a ≤ δ * a / 16384 := by rw [← e14]; gcongr
  have hδa : δ * a ≤ a := by nlinarith
  have h1' : 16384 ≤ δ * a := by norm_num at h1; exact h1
  have cX := abs_le.1 h.cX
  have cY := abs_le.1 h.cY
  have hβ2 : β ≤ 2 := by
    have k1 := (abs_le.1 (h.dX x0 (mem_sdiff.1 hx0).1)).1
    have k2 : (dg Γ x0 Y : ℝ) ≤ #Y := Nat.cast_le.2 (card_filter_le _ _)
    have k3 : a / 2 < #Y := by linarith
    nlinarith
  have cc : (#X : ℝ) = #(X \ A) + #(X ∩ A) := by
    have := card_sdiff_add_card_inter X A; exact_mod_cast this.symm
  have bm : β * #X = β * m + β + β * #(X ∩ A) := by rw [cc, hm]; push_cast; ring
  have b0 : 0 ≤ β * #(X ∩ A) := by positivity
  have u1 : β * m ≤ a + δ * a / 16384 := by linarith
  have u2 : a - δ * a / 8192 - 2 ≤ β * m := by linarith
  have degs : ∀ P Q : Finset V, (∀ x ∈ P, |(dg Γ x Q : ℝ) - a| ≤ η * a) → (∀ x ∈ P, (dg Γ x A : ℝ) ≤ ε * a) →
      ∀ x ∈ P \ A, β * m * (1 - δ / 2 / 1024) + 1 ≤ dg Γ x (Q \ A) ∧
        dg Γ x (Q \ A) ≤ β * m * (1 + δ / 2 / 1024) := by
    intro P Q h2 h3 x hx
    have hx := (mem_sdiff.1 hx).1
    have k1 := abs_le.1 (h2 x hx)
    have k2 : (dg Γ x (Q \ A) : ℝ) ≤ dg Γ x Q := by exact_mod_cast dg_mono Γ sdiff_subset
    have k3 : (dg Γ x Q : ℝ) ≤ dg Γ x (Q \ A) + dg Γ x A := by
      have := (dg_mono Γ (x := x) (show Q ⊆ Q \ A ∪ A by
        intro v hv; simp only [mem_union, mem_sdiff]; tauto)).trans (dg_union_le Γ x _ _)
      exact_mod_cast this
    have k4 := h3 x hx
    constructor
    · have : β * m * (1 - δ / 2 / 1024) ≤ (a + δ * a / 16384) * (1 - δ / 2 / 1024) :=
        mul_le_mul_of_nonneg_right u1 (by linarith)
      nlinarith [mul_nonneg hδ0.le (mul_nonneg hδ0.le ha.le)]
    · have : (a - δ * a / 8192 - 2) * (1 + δ / 2 / 1024) ≤ β * m * (1 + δ / 2 / 1024) :=
        mul_le_mul_of_nonneg_right u2 (by linarith)
      have : δ * (δ * a) ≤ 1 * (δ * a) := mul_le_mul_of_nonneg_right hδ (by linarith)
      nlinarith
  obtain ⟨l, l1, l2, l3, l4, l5⟩ := ham_path (G := Γ) (X := X \ A) (Y := Y \ A) (β := β) (γ := δ / 2) hm
    (hc ▸ hm) (hXY.mono sdiff_subset sdiff_subset) hβ (by linarith) (by linarith) (fun f g => by
      have k := h.bil (fun x => if x ∈ A then 0 else f x) (fun x => if x ∈ A then 0 else g x)
      have z : ∀ (S : Finset V) (F F' : V → ℝ), (∀ x, x ∈ A → F x = 0) → (∀ x, x ∉ A → F x = F' x) →
          ∑ x ∈ S, F x = ∑ x ∈ S \ A, F' x := by
        intro S F F' a1 a2
        rw [← sum_subset (sdiff_subset : S \ A ⊆ S) fun x hx hx' => a1 x (by
          by_contra hh; exact hx' (mem_sdiff.2 ⟨hx, hh⟩))]
        exact sum_congr rfl fun x hx => a2 x (mem_sdiff.1 hx).2
      rw [z X (fun x => (if x ∈ A then 0 else f x) ^ 2) (fun x => f x ^ 2)
          (fun x hx => by simp [hx]) (fun x hx => by simp [hx]),
        z Y (fun x => (if x ∈ A then 0 else g x) ^ 2) (fun x => g x ^ 2)
          (fun x hx => by simp [hx]) (fun x hx => by simp [hx]),
        z X (fun x => ∑ y ∈ Y, (if x ∈ A then 0 else f x) * (ad Γ x y - β) *
            (if y ∈ A then 0 else g y)) (fun x => ∑ y ∈ Y \ A, f x * (ad Γ x y - β) * g y)
          (fun x hx => by simp [hx])
          (fun x hx => z _ _ _ (fun y hy => by simp [hy]) (fun y hy => by simp [hx, hy]))] at k
      refine k.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have : (1 - δ / 2) * (a - δ * a / 8192 - 2) ≤ (1 - δ / 2) * (β * m) :=
        mul_le_mul_of_nonneg_left u2 (by linarith)
      have : 0 ≤ δ * (δ * a) := by positivity
      nlinarith)
    (degs X Y h.dX fun x hx => hA x (Or.inl hx)) (degs Y X h.dY fun x hx => hA x (Or.inr hx)) hp
    (by rw [one_div_div]; exact hD) (by linarith) hx0 hy0
  exact ⟨l, ⟨l1, l2, l3, l4⟩, l5⟩

lemma outside {x y σ τ : ℝ} (σ0 : 0 ≤ σ) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1) (x0 : 0 < x) (hXr : x ≤ 1.001 * y)
    (hYr : y ≤ 1.001 * x) (c4 : 4 * (σ * x + τ * y) ≤ 3 * (x + y)) :
    (σ * x + τ * y) / 5 ≤ σ * x * (1 - τ) + τ * y * (1 - σ) := by
  have q1 : τ * y * σ ≤ 1.001 * (σ * x * τ) := by
    nlinarith [mul_le_mul_of_nonneg_left hYr (mul_nonneg σ0 τ0)]
  have h6 : τ * x ≤ 1.001 * (τ * y) := by nlinarith [mul_le_mul_of_nonneg_left hXr τ0]
  have q3 : σ + τ ≤ 1.502 := by
    have h7 : τ * y ≤ y := by nlinarith
    have h8 : (σ + τ) * x ≤ 1.502 * x := by nlinarith
    exact le_of_mul_le_mul_right h8 x0
  have q4 : σ * x * τ ≤ x * ((σ + τ) * (σ + τ)) / 4 := by
    nlinarith [mul_nonneg x0.le (sq_nonneg (σ - τ))]
  have q5 : x * ((σ + τ) * (σ + τ)) ≤ x * ((σ + τ) * 1.502) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q3 (by linarith)) x0.le
  have q7 : 0 ≤ τ * y := by nlinarith
  have q8 : 0 ≤ σ * x := by positivity
  nlinarith

lemma boundary {s t σ τ h a δ E D1 D2 DX : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ t) (σ1 : σ ≤ 1) (τ1 : τ ≤ 1)
    (h0 : 0 ≤ h * a) (h1 : h * a ≤ δ * a / 16384) (hda : 0 ≤ δ * a)
    (main : E - τ * D1 - σ * D2 + σ * τ * DX ≤ (1 - δ) * a * ((s * (1 - τ) + t * (1 - σ)) / 2))
    (w1 : τ * D1 ≤ τ * (s * (a + h * a))) (w2 : σ * D2 ≤ σ * (t * (a + h * a)))
    (w3 : τ * s * (a - h * a) ≤ σ * τ * DX) (w4 : σ * t * (a - h * a) ≤ σ * τ * DX)
    (g1 : s * (a - h * a) ≤ D1) (g2 : t * (a - h * a) ≤ D2)
    (T1 : (s + t) / 5 ≤ s * (1 - τ) + t * (1 - σ)) : δ * a / 8 * (s + t) ≤ D1 + D2 - 2 * E := by
  have z1 : τ * s * (h * a) ≤ s * (h * a) := by
    have : τ * s ≤ 1 * s := mul_le_mul_of_nonneg_right τ1 s0
    nlinarith
  have z2 : σ * t * (h * a) ≤ t * (h * a) := by
    have : σ * t ≤ 1 * t := mul_le_mul_of_nonneg_right σ1 t0
    nlinarith
  have z3 : (s + t) * (h * a) ≤ (s + t) * (δ * a / 16384) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have z4 : δ * a * ((s + t) / 5) ≤ δ * a * (s * (1 - τ) + t * (1 - σ)) := mul_le_mul_of_nonneg_left T1 hda
  nlinarith

/-- **Expansion.** -/
theorem Nr.expand (h : Nr Γ β a δ η X Y) (hXY : Disjoint X Y) (hβ : 0 < β) (ha : 0 < a) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1) (hη0 : 0 ≤ η) (hη : η ≤ δ / 2 ^ 14) (iX : ∀ x ∈ X, ∀ y ∈ X, ¬ Γ.Adj x y)
    (iY : ∀ x ∈ Y, ∀ y ∈ Y, ¬ Γ.Adj x y) {S : Finset V} (hS : S ⊆ X ∪ Y)
    (hS4 : 4 * #S ≤ 3 * #(X ∪ Y)) : δ * a / 8 * #S ≤ ∑ x ∈ S, (dg Γ x ((X ∪ Y) \ S) : ℝ) := by
  set S1 := S ∩ X with hS1
  set S2 := S ∩ Y with hS2
  have dS : Disjoint S1 S2 := hXY.mono inter_subset_right inter_subset_right
  have uS : S = S1 ∪ S2 := by rw [hS1, hS2, ← inter_union_distrib_left]; exact (inter_eq_left.2 hS).symm
  have e14 : δ / 2 ^ 14 * a = δ * a / 16384 := by ring
  have hηa : η * a ≤ δ * a / 16384 := by rw [← e14]; gcongr
  have hδa : δ * a ≤ a := by nlinarith
  have cX := abs_le.1 h.cX
  have cY := abs_le.1 h.cY
  have hda : 0 < δ * a := by positivity
  have mX : 0 < β * #X := by linarith
  have mY : 0 < β * #Y := by linarith
  have x0 : (0:ℝ) < #X := pos_of_mul_pos_right mX hβ.le
  have y0 : (0:ℝ) < #Y := pos_of_mul_pos_right mY hβ.le
  set s : ℝ := (#S1 : ℝ) with hs
  set t : ℝ := (#S2 : ℝ) with ht
  set σ := s / #X with hσ
  set τ := t / #Y with hτ
  have s0 : 0 ≤ s := Nat.cast_nonneg _
  have t0 : 0 ≤ t := Nat.cast_nonneg _
  have σ0 : 0 ≤ σ := div_nonneg s0 x0.le
  have τ0 : 0 ≤ τ := div_nonneg t0 y0.le
  have σ1 : σ ≤ 1 := (div_le_one x0).2 (Nat.cast_le.2 (card_le_card inter_subset_right))
  have τ1 : τ ≤ 1 := (div_le_one y0).2 (Nat.cast_le.2 (card_le_card inter_subset_right))
  have sσ : s = σ * #X := by rw [hσ]; field_simp
  have tτ : t = τ * #Y := by rw [hτ]; field_simp
  -- edges between `S1` and `S2`
  set E : ℝ := ∑ x ∈ S1, (dg Γ x S2 : ℝ) with hE
  have sym : ∀ A B : Finset V, ∑ x ∈ A, (dg Γ x B : ℝ) = ∑ x ∈ B, (dg Γ x A : ℝ) := by
    intro A B; exact_mod_cast sum_dg_comm Γ A B
  let f : V → ℝ := fun x => (if x ∈ S then 1 else 0) - σ
  let g : V → ℝ := fun x => (if x ∈ S then 1 else 0) - τ
  have ind : ∀ (A : Finset V) (k : V → ℝ), ∑ x ∈ A, (if x ∈ S then 1 else 0) * k x = ∑ x ∈ S ∩ A, k x := by
    intro A k
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_comm]
  have sumf : ∑ x ∈ X, f x = 0 := by
    have := ind X fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at this
    simp only [f]; rw [sum_sub_distrib, this, sum_const, nsmul_eq_mul, ← hS1, ← hs, sσ]; ring
  have sumg : ∑ x ∈ Y, g x = 0 := by
    have := ind Y fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at this
    simp only [g]; rw [sum_sub_distrib, this, sum_const, nsmul_eq_mul, ← hS2, ← ht, tτ]; ring
  have sqf : ∑ x ∈ X, f x ^ 2 = #X * (σ * (1 - σ)) := by
    have e : ∀ x, f x ^ 2 = (if x ∈ S then 1 else 0) * (1 - 2 * σ) + σ ^ 2 := by
      intro x; simp only [f]; split_ifs <;> ring
    simp only [e]
    rw [sum_add_distrib, ind X fun _ => 1 - 2 * σ, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hS1,
      ← hs, sσ]; ring
  have sqg : ∑ x ∈ Y, g x ^ 2 = #Y * (τ * (1 - τ)) := by
    have e : ∀ x, g x ^ 2 = (if x ∈ S then 1 else 0) * (1 - 2 * τ) + τ ^ 2 := by
      intro x; simp only [g]; split_ifs <;> ring
    simp only [e]
    rw [sum_add_distrib, ind Y fun _ => 1 - 2 * τ, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← hS2,
      ← ht, tτ]; ring
  have bl : ∑ x ∈ X, ∑ y ∈ Y, f x * (ad Γ x y - β) * g y =
      E - τ * ∑ x ∈ S1, (dg Γ x Y : ℝ) - σ * ∑ y ∈ S2, (dg Γ y X : ℝ) + σ * τ * ∑ x ∈ X, (dg Γ x Y : ℝ) := by
    have e1 : ∀ x, ∑ y ∈ Y, f x * (ad Γ x y - β) * g y = f x * (dg Γ x S2 - τ * dg Γ x Y) := by
      intro x
      have : ∑ y ∈ Y, f x * (ad Γ x y - β) * g y =
          f x * (∑ y ∈ Y, (if y ∈ S then 1 else 0) * ad Γ x y - τ * ∑ y ∈ Y, ad Γ x y - β * ∑ y ∈ Y, g y) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        simp only [g]; split_ifs <;> ring
      rw [this, sumg, ind Y, sum_ad, sum_ad]; simp [hS2]
    simp only [e1]
    have e2 : ∑ x ∈ X, f x * ((dg Γ x S2 : ℝ) - τ * dg Γ x Y) =
        ∑ x ∈ X, (if x ∈ S then 1 else 0) * ((dg Γ x S2 : ℝ) - τ * dg Γ x Y) -
        σ * (∑ x ∈ X, (dg Γ x S2 : ℝ) - τ * ∑ x ∈ X, (dg Γ x Y : ℝ)) := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [f]; split_ifs <;> ring
    rw [e2, ind X, sum_sub_distrib, ← mul_sum, sym X S2, ← hS1]; ring
  have d1 : ∀ (A B : Finset V), (∀ x ∈ A, |(dg Γ x B : ℝ) - a| ≤ η * a) →
      (#A : ℝ) * (a - η * a) ≤ ∑ x ∈ A, (dg Γ x B : ℝ) ∧ ∑ x ∈ A, (dg Γ x B : ℝ) ≤ #A * (a + η * a) := by
    intro A B hh
    constructor
    · rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun x hx => by have := abs_le.1 (hh x hx); linarith
    · rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun x hx => by have := abs_le.1 (hh x hx); linarith
  have g1 := d1 S1 Y fun x hx => h.dX x (mem_inter.1 hx).2
  have g2 := d1 S2 X fun x hx => h.dY x (mem_inter.1 hx).2
  have g3 := d1 X Y h.dX
  have g4 := d1 Y X h.dY
  rw [← hs] at g1
  rw [← ht] at g2
  have g5 := sym X Y
  have main := (le_abs_self _).trans (h.bil f g)
  rw [bl, sqf, sqg, ← Real.sqrt_mul (mul_nonneg x0.le (mul_nonneg σ0 (sub_nonneg.2 σ1)))] at main
  -- the square root
  have rt : √(#X * (σ * (1 - σ)) * (#Y * (τ * (1 - τ)))) ≤ (s * (1 - τ) + t * (1 - σ)) / 2 := by
    rw [Real.sqrt_le_left (div_nonneg (add_nonneg (mul_nonneg s0 (sub_nonneg.2 τ1)) (mul_nonneg t0 (sub_nonneg.2 σ1))) (by norm_num))]
    have : #X * (σ * (1 - σ)) * (#Y * (τ * (1 - τ))) = (s * (1 - τ)) * (t * (1 - σ)) := by rw [sσ, tτ]; ring
    rw [this]; nlinarith [sq_nonneg (s * (1 - τ) - t * (1 - σ))]
  have main2 : E - τ * ∑ x ∈ S1, (dg Γ x Y : ℝ) - σ * ∑ y ∈ S2, (dg Γ y X : ℝ) +
      σ * τ * ∑ x ∈ X, (dg Γ x Y : ℝ) ≤ (1 - δ) * a * ((s * (1 - τ) + t * (1 - σ)) / 2) :=
    main.trans (mul_le_mul_of_nonneg_left rt (mul_nonneg (by linarith) ha.le))
  -- the boundary
  have bd : ∑ x ∈ S, (dg Γ x ((X ∪ Y) \ S) : ℝ) =
      ∑ x ∈ S1, (dg Γ x Y : ℝ) + ∑ y ∈ S2, (dg Γ y X : ℝ) - 2 * E := by
    have part : ∀ (A B : Finset V) (x : V), x ∈ A → (∀ y ∈ A, ¬ Γ.Adj x y) →
        (dg Γ x ((A ∪ B) \ S) : ℝ) = dg Γ x B - dg Γ x (S ∩ B) := by
      intro A B x _ h2
      have : dg Γ x ((A ∪ B) \ S) + dg Γ x (S ∩ B) = dg Γ x B := by
        unfold dg
        rw [← card_union_of_disjoint]
        · congr 1; ext y
          simp only [mem_union, mem_filter, mem_sdiff, mem_inter]
          constructor
          · rintro (⟨⟨h3 | h3, _⟩, h5⟩ | ⟨⟨_, h4⟩, h5⟩)
            · exact absurd h5 (h2 y h3)
            · exact ⟨h3, h5⟩
            · exact ⟨h4, h5⟩
          · rintro ⟨h3, h5⟩; by_cases h4 : y ∈ S
            · exact Or.inr ⟨⟨h4, h3⟩, h5⟩
            · exact Or.inl ⟨⟨Or.inr h3, h4⟩, h5⟩
        · rw [Finset.disjoint_left]; intro y h3 h4
          simp only [mem_filter, mem_sdiff, mem_inter] at h3 h4; exact h3.1.2 h4.1.1
      rw [← this]; push_cast; ring
    have i1 : ∀ x ∈ S1, (dg Γ x ((X ∪ Y) \ S) : ℝ) = dg Γ x Y - dg Γ x S2 := fun x hx =>
      part X Y x (mem_inter.1 hx).2 (iX x (mem_inter.1 hx).2)
    have i2 : ∀ x ∈ S2, (dg Γ x ((X ∪ Y) \ S) : ℝ) = dg Γ x X - dg Γ x S1 := fun x hx => by
      rw [union_comm]; exact part Y X x (mem_inter.1 hx).2 (iY x (mem_inter.1 hx).2)
    nth_rewrite 1 [uS]
    rw [sum_union dS, sum_congr rfl i1, sum_congr rfl i2, sum_sub_distrib, sum_sub_distrib, sym S2 S1]; ring
  rw [bd]
  have cS : (#S : ℝ) = s + t := by rw [hs, ht]; nth_rewrite 1 [uS]; rw [card_union_of_disjoint dS]; push_cast; rfl
  rw [cS]
  have c4 : 4 * (s + t) ≤ 3 * (#X + #Y) := by
    rw [← cS]; rw [card_union_of_disjoint hXY] at hS4; exact_mod_cast hS4
  -- the part `T` of the two sides outside
  have T1 : (s + t) / 5 ≤ s * (1 - τ) + t * (1 - σ) := by
    have hXr : (#X : ℝ) ≤ 1.001 * #Y := by
      refine le_of_mul_le_mul_left ?_ hβ; linarith
    have hYr : (#Y : ℝ) ≤ 1.001 * #X := by
      refine le_of_mul_le_mul_left ?_ hβ; linarith
    rw [sσ, tτ] at c4 ⊢
    exact outside σ0 τ0 τ1 x0 hXr hYr c4
  have w1 : τ * ∑ x ∈ S1, (dg Γ x Y : ℝ) ≤ τ * (s * (a + η * a)) := mul_le_mul_of_nonneg_left g1.2 τ0
  have w2 : σ * ∑ x ∈ S2, (dg Γ x X : ℝ) ≤ σ * (t * (a + η * a)) := mul_le_mul_of_nonneg_left g2.2 σ0
  have w3 : σ * τ * (#X * (a - η * a)) ≤ σ * τ * ∑ x ∈ X, (dg Γ x Y : ℝ) :=
    mul_le_mul_of_nonneg_left g3.1 (mul_nonneg σ0 τ0)
  have w4 : σ * τ * (#Y * (a - η * a)) ≤ σ * τ * ∑ x ∈ X, (dg Γ x Y : ℝ) := by
    rw [g5]; exact mul_le_mul_of_nonneg_left g4.1 (mul_nonneg σ0 τ0)
  have e5 : σ * τ * (#X * (a - η * a)) = τ * s * (a - η * a) := by rw [sσ]; ring
  have e6 : σ * τ * (#Y * (a - η * a)) = σ * t * (a - η * a) := by rw [tτ]; ring
  rw [e5] at w3
  rw [e6] at w4
  exact boundary s0 t0 σ1 τ1 (mul_nonneg hη0 ha.le) hηa hda.le main2 w1 w2 w3 w4 g1.1 g2.1 T1

end VT
