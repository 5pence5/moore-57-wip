import DiameterTwo.Jia
/-! Almost every degree: one polarity graph is enough, with loss exponent `21 / 20`. -/
open Finset Real
open scoped Classical
namespace Copies

/-- There is a graph with degrees at most `D`, in which any two vertices are linked or have a common
neighbour, on at least `D ^ 2 - D ^ e` vertices. -/
def Good (e : ℝ) (D : ℕ) : Prop := ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
  (∀ v, G.degree v ≤ D) ∧ DiamTwo G ∧ (D : ℝ) ^ 2 - (D : ℝ) ^ e ≤ Fintype.card V

/-- **Theorem 1.2, almost every degree, from Jia's theorem.** For every `ε > 0` and all large `X`, all but at most
`2 X / (log X) ^ 2` of the degrees `D ≤ X` have a graph of diameter two and maximum degree at most `D`
on at least `D ^ 2 - D ^ (21 / 20 + ε)` vertices. -/
theorem almost_every_degree (J : JiaTheorem) (ε : ℝ) (e0 : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (((Icc 1 X).filter fun D => ¬ Good (21 / 20 + ε) D).card : ℝ)
      ≤ 2 * (X / (log X) ^ 2) := by
  set δ := min ε (1 / 2) with hδ
  have d0 : 0 < δ := lt_min e0 (by norm_num)
  have d1 : δ ≤ 1 / 2 := min_le_right _ _
  have d2 : δ ≤ ε := min_le_left _ _
  set β := 1 / 20 + δ / 4 with hβ
  obtain ⟨X₀, hX⟩ := almostAll_of_jia J β (by linarith)
  -- for `D ≥ X ^ (1 - δ / 8)` the interval length `X ^ β` is at most a small power of `D`
  have t0 := (tendsto_rpow_atTop (show 0 < δ / 8 by linarith)).eventually_ge_atTop 10
  have t1 := (isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 by norm_num)
  have t2 : ∀ᶠ x : ℝ in Filter.atTop, 2 * (log x) ^ 2 ≤ x ^ (δ / 8) := by
    have h := (isLittleO_log_rpow_atTop (show 0 < δ / 16 by linarith)).bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx h1
    rw [norm_of_nonneg (log_nonneg h1), norm_of_nonneg (by positivity)] at hx
    have l := log_nonneg h1
    have : x ^ (δ / 8) = (x ^ (δ / 16)) ^ 2 := by
      rw [← rpow_natCast, ← rpow_mul (by linarith)]; congr 1; push_cast; ring
    rw [this]; nlinarith [rpow_nonneg (by linarith : (0 : ℝ) ≤ x) (δ / 16)]
  have t3 := tendsto_log_atTop.eventually_ge_atTop 2
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (t0.and (t2.and t3))
  refine ⟨X₀ + ⌈T⌉₊ + 10, fun X hX' => ?_⟩
  obtain ⟨p1, p2, p3⟩ := hT X ((Nat.le_ceil T).trans (by exact_mod_cast (by omega : ⌈T⌉₊ ≤ X)))
  have x10 : (10 : ℝ) ≤ X := by exact_mod_cast (by omega : 10 ≤ X)
  have x0 : (0 : ℝ) < X := by linarith
  set h := ⌈(X : ℝ) ^ β⌉₊ with hh
  have h1 : (X : ℝ) ^ β ≤ h := Nat.le_ceil _
  have h2 : (h : ℝ) ≤ 2 * (X : ℝ) ^ β := by
    have := Nat.ceil_lt_add_one (rpow_nonneg x0.le β)
    have := one_le_rpow (by linarith : (1 : ℝ) ≤ X) (by linarith : 0 ≤ β)
    linarith
  set Y := ⌊(X : ℝ) ^ (1 - δ / 8)⌋₊ with hY
  have Yle : (Y : ℝ) ≤ X / (2 * (log X) ^ 2) := by
    refine (Nat.floor_le (rpow_nonneg x0.le _)).trans ?_
    have l : 0 < 2 * (log X) ^ 2 := by positivity
    rw [le_div_iff₀ l]
    calc _ ≤ (X : ℝ) ^ (1 - δ / 8) * (X : ℝ) ^ (δ / 8) := by gcongr
      _ = X := by rw [← rpow_add x0]; norm_num
  -- a large degree that is not good gives an exceptional number `D - 1 - h`
  have big : ∀ D, Y < D → D ≤ X → ¬ Good (21 / 20 + ε) D → h + 2 ≤ D ∧ Exceptional β (D - 1 - h) := by
    intro D hD DX hg
    have D1 : (X : ℝ) ^ (1 - δ / 8) ≤ D := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ (1 - δ / 8))
      have h4 : (Y : ℝ) + 1 ≤ D := by exact_mod_cast hD
      linarith
    have D0 : (1 : ℝ) ≤ D := (one_le_rpow (by linarith) (by linarith)).trans D1
    have up : (X : ℝ) ^ β * 10 ≤ (D : ℝ) ^ (1 / 20 + ε) := by
      calc (X : ℝ) ^ β * 10 ≤ (X : ℝ) ^ β * (X : ℝ) ^ (δ / 8) := by gcongr
        _ = (X : ℝ) ^ (β + δ / 8) := (rpow_add x0 _ _).symm
        _ ≤ (X : ℝ) ^ ((1 - δ / 8) * (1 / 20 + δ)) :=
            rpow_le_rpow_of_exponent_le (by linarith) (by rw [hβ]; nlinarith)
        _ = ((X : ℝ) ^ (1 - δ / 8)) ^ (1 / 20 + δ) := rpow_mul x0.le _ _
        _ ≤ (D : ℝ) ^ (1 / 20 + δ) := rpow_le_rpow (by positivity) D1 (by linarith)
        _ ≤ _ := rpow_le_rpow_of_exponent_le D0 (by linarith)
    have up' : (X : ℝ) ^ β * 10 ≤ D := by
      calc (X : ℝ) ^ β * 10 ≤ (X : ℝ) ^ β * (X : ℝ) ^ (δ / 8) := by gcongr
        _ = (X : ℝ) ^ (β + δ / 8) := (rpow_add x0 _ _).symm
        _ ≤ (X : ℝ) ^ (1 - δ / 8) := rpow_le_rpow_of_exponent_le (by linarith) (by rw [hβ]; linarith)
        _ ≤ D := D1
    have w1 := one_le_rpow (by linarith : (1 : ℝ) ≤ X) (by linarith : 0 ≤ β)
    have hD2 : h + 2 ≤ D := by
      have : (h : ℝ) + 2 ≤ D := by linarith
      exact_mod_cast this
    refine ⟨hD2, fun ⟨p, hp, a, b⟩ => hg ?_⟩
    have c : ((D - 1 - h : ℕ) : ℝ) = D - 1 - h := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    have b' : (p : ℝ) ≤ D - 1 := by
      have : ((D - 1 - h : ℕ) : ℝ) ^ β ≤ (X : ℝ) ^ β := by
        apply rpow_le_rpow (Nat.cast_nonneg _) _ (by linarith)
        exact_mod_cast (by omega : D - 1 - h ≤ X)
      rw [c] at b this; linarith
    have pD : p + 1 ≤ D := by
      have : (p : ℝ) + 1 ≤ D := by linarith
      exact_mod_cast this
    have a' : (D : ℝ) - 1 - h ≤ p := by
      have : ((D - 1 - h : ℕ) : ℝ) ≤ p := by exact_mod_cast a.le
      rwa [c] at this
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨Pt (ZMod p), inferInstance, brown (ZMod p), fun v => ?_, diamTwo_brown _, ?_⟩
    · have := degree_brown (ZMod p) v
      rw [ZMod.card] at this
      convert this.trans pD
    rw [card_pt, ZMod.card]; push_cast
    have e : (D : ℝ) ^ (21 / 20 + ε) = D * (D : ℝ) ^ (1 / 20 + ε) := by
      rw [← rpow_one_add' (by linarith) (by linarith)]; congr 1; ring
    rw [e]
    have q : (D : ℝ) - 1 - 2 * (X : ℝ) ^ β ≤ p := by linarith
    nlinarith
  have sub : (Icc 1 X).filter (fun D => ¬ Good (21 / 20 + ε) D) ⊆ Icc 1 Y ∪
      ((Icc 1 X).filter (Exceptional β)).image (· + 1 + h) := by
    intro D hD
    rw [mem_filter, mem_Icc] at hD
    rw [mem_union, mem_Icc, mem_image]
    by_cases s : D ≤ Y
    · exact Or.inl ⟨hD.1.1, s⟩
    · obtain ⟨a, b⟩ := big D (by omega) hD.1.2 hD.2
      exact Or.inr ⟨D - 1 - h, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, b⟩, by omega⟩
  have c := (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add_right card_image_le _))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at c
  have c' : (((Icc 1 X).filter fun D => ¬ Good (21 / 20 + ε) D).card : ℝ) ≤
      Y + ((Icc 1 X).filter (Exceptional β)).card := by exact_mod_cast c
  have e : (X : ℝ) / (2 * (log X) ^ 2) ≤ X / (log X) ^ 2 := by
    apply div_le_div_of_nonneg_left x0.le (by positivity); nlinarith [sq_nonneg (log X)]
  linarith [hX X (by omega)]

end Copies
