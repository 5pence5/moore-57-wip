import HamExp.Sizes
import HamExp.Factor

/-! From two halves of a graph to a Hamilton cycle, and the numbers in the final statements. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- edges between the two halves, and all edges at `Z` -/
def cross (G : SimpleGraph V) (X Y Z : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ((x ∈ X ∧ y ∈ Y) ∨ (x ∈ Y ∧ y ∈ X) ∨ x ∈ Z ∨ y ∈ Z)
  symm := ⟨fun x y h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun x h => h.1.ne rfl⟩

theorem ham_halves {X Y Z : Finset V} {β γ : ℝ} {m p D : ℕ} {x0 y0 : V}
    (hX : X.card = m + 1) (hY : Y.card = m + 1) (hXY : Disjoint X Y) (hV : ∀ v, v ∈ X ∨ v ∈ Y ∨ v ∈ Z)
    (hZ : ∀ z ∈ Z, z ∉ X ∧ z ∉ Y) (hβ : 0 < β) (hγ0 : 0 < γ) (hγ : γ ≤ 1)
    (hbil : ∀ f g : V → ℝ, |∑ x ∈ X, ∑ y ∈ Y, f x * (ad G x y - β) * g y|
      ≤ (1 - γ) * (β * m) * (√(∑ x ∈ X, f x ^ 2) * √(∑ y ∈ Y, g y ^ 2)))
    (dX : ∀ x ∈ X, β * m * (1 - γ / 1024) + 1 ≤ dg G x Y ∧ dg G x Y ≤ β * m * (1 + γ / 1024))
    (dY : ∀ y ∈ Y, β * m * (1 - γ / 1024) + 1 ≤ dg G y X ∧ dg G y X ≤ β * m * (1 + γ / 1024))
    (hp : 8 * (Fintype.card V) ^ 2 < 4 ^ p) (hD : 1 / γ ≤ D)
    (hbig : 2 * 10 ^ 34 * (p:ℝ) ^ 8 * (D:ℝ) ^ 12 ≤ β * m) (hx0 : x0 ∈ X) (hy0 : y0 ∈ Y)
    (hsp : (G.Adj x0 y0 ∧ Z = ∅) ∨ ∃ z, Z = {z} ∧ G.Adj x0 z ∧ G.Adj z y0) : G.IsHamiltonian := by
  classical
  have nXY : ∀ v, v ∈ X → v ∈ Y → False := fun v h h' => Finset.disjoint_left.1 hXY h h'
  have a1 : ∀ x ∈ X, ∀ y ∈ Y, ((cross G X Y Z).Adj x y ↔ G.Adj x y) := fun x hx y hy =>
    ⟨fun h => h.1, fun h => ⟨h, Or.inl ⟨hx, hy⟩⟩⟩
  have a2 : ∀ y ∈ Y, ∀ x ∈ X, ((cross G X Y Z).Adj y x ↔ G.Adj y x) := fun y hy x hx =>
    ⟨fun h => h.1, fun h => ⟨h, Or.inr (Or.inl ⟨hy, hx⟩)⟩⟩
  have degs : ∀ (X Y : Finset V) (y0 : V) (H : SimpleGraph V) [DecidableRel H.Adj], y0 ∈ Y →
      (∀ x ∈ X, ∀ y ∈ Y, (H.Adj x y ↔ G.Adj x y)) →
      (∀ x ∈ X, β * m * (1 - γ / 1024) + 1 ≤ dg G x Y ∧ dg G x Y ≤ β * m * (1 + γ / 1024)) →
      ∀ x ∈ X, |(dg H x (Y.erase y0) : ℝ) - β * m| ≤ γ / 1024 * (β * m) := by
    intro X Y y0 H _ hy0 hH hd x hx
    have e1 : dg H x (Y.erase y0) = dg G x (Y.erase y0) := by
      unfold dg; congr 1; ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, (hH x hx y h1.2).1 h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, (hH x hx y h1.2).2 h2⟩
    have e2 : dg G x (Y.erase y0) ≤ dg G x Y := dg_mono G (erase_subset _ _)
    have e3 : dg G x Y ≤ dg G x (Y.erase y0) + 1 := by
      have h1 := dg_union_le G x (Y.erase y0) {y0}
      have h2 : Y.erase y0 ∪ {y0} = Y := by
        ext v; simp only [mem_union, mem_erase, mem_singleton]
        by_cases h : v = y0
        · simp [h, hy0]
        · simp [h]
      have h3 : dg G x {y0} ≤ 1 := (card_le_card (filter_subset _ _)).trans (by simp)
      rw [h2] at h1; omega
    have e2' : (dg G x (Y.erase y0) : ℝ) ≤ dg G x Y := by exact_mod_cast e2
    have e3' : (dg G x Y : ℝ) ≤ dg G x (Y.erase y0) + 1 := by exact_mod_cast e3
    obtain ⟨h1, h2⟩ := hd x hx
    rw [e1, abs_le]; constructor <;> linarith
  have hle : cross G X Y Z ≤ G := fun x y h => h.1
  refine SimpleGraph.IsHamiltonian.mono hle ?_
  refine ham_core (G := cross G X Y Z) (X := X.erase x0) (Y := Y.erase y0) (β := β) (δ := γ) (m := m) (p := p) (D := D)
    (x0 := x0) (y0 := y0) (Z := Z) (by rw [card_erase_of_mem hx0, hX]; rfl) (by rw [card_erase_of_mem hy0, hY]; rfl)
    (notMem_erase _ _) (notMem_erase _ _) ?_ ?_ ?_ hβ hγ0 hγ ?_ ?_ ?_ hp hD hbig ?_ ?_ ?_
  · rw [insert_erase hx0, insert_erase hy0]; exact hXY
  · rw [insert_erase hx0]
    rintro x hx y hy ⟨_, h | h | h | h⟩
    · exact nXY _ hy h.2
    · exact nXY _ hx h.1
    · exact (hZ _ h).1 hx
    · exact (hZ _ h).1 hy
  · rw [insert_erase hy0]
    rintro x hx y hy ⟨_, h | h | h | h⟩
    · exact nXY _ h.1 hx
    · exact nXY _ h.2 hy
    · exact (hZ _ h).2 hx
    · exact (hZ _ h).2 hy
  · intro f g
    have h := hbil (fun x => if x = x0 then 0 else f x) (fun y => if y = y0 then 0 else g y)
    have s1 : ∑ x ∈ X, (if x = x0 then 0 else f x) ^ 2 = ∑ x ∈ X.erase x0, f x ^ 2 := by
      rw [← insert_erase hx0, sum_insert (notMem_erase _ _), erase_insert (notMem_erase _ _)]
      simp only [ite_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      exact sum_congr rfl fun x hx => by simp [ne_of_mem_erase hx]
    have s2 : ∑ x ∈ Y, (if x = y0 then 0 else g x) ^ 2 = ∑ x ∈ Y.erase y0, g x ^ 2 := by
      rw [← insert_erase hy0, sum_insert (notMem_erase _ _), erase_insert (notMem_erase _ _)]
      simp only [ite_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      exact sum_congr rfl fun x hx => by simp [ne_of_mem_erase hx]
    have s3 : ∑ x ∈ X, ∑ y ∈ Y, (if x = x0 then 0 else f x) * (ad G x y - β) * (if y = y0 then 0 else g y) =
        ∑ x ∈ X.erase x0, ∑ y ∈ Y.erase y0, f x * (ad (cross G X Y Z) x y - β) * g y := by
      have i1 : ∀ x ∈ X, x ∉ X.erase x0 → ∑ y ∈ Y, (if x = x0 then 0 else f x) * (ad G x y - β) * (if y = y0 then 0 else g y) = 0 := by
        intro x hx hx'
        have : x = x0 := by by_contra hne; exact hx' (mem_erase.2 ⟨hne, hx⟩)
        simp [this]
      rw [← sum_subset (erase_subset x0 X) i1]
      refine sum_congr rfl fun x hx => ?_
      have i2 : ∀ y ∈ Y, y ∉ Y.erase y0 → (if x = x0 then 0 else f x) * (ad G x y - β) * (if y = y0 then 0 else g y) = 0 := by
        intro y hy hy'
        have : y = y0 := by by_contra hne; exact hy' (mem_erase.2 ⟨hne, hy⟩)
        simp [this]
      rw [← sum_subset (erase_subset y0 Y) i2]
      refine sum_congr rfl fun y hy => ?_
      have : ad (cross G X Y Z) x y = ad G x y := by
        unfold ad; simp only [a1 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)]
      rw [this]; simp [ne_of_mem_erase hx, ne_of_mem_erase hy]
    rw [s1, s2, s3] at h; exact h
  · rw [insert_erase hx0]; exact degs X Y y0 _ hy0 a1 dX
  · rw [insert_erase hy0]; exact degs Y X x0 _ hx0 a2 dY
  · rw [insert_erase hx0, insert_erase hy0]; exact hV
  · rw [insert_erase hx0, insert_erase hy0]; exact hZ
  · rcases hsp with ⟨h, hz⟩ | ⟨z, hz, h1, h2⟩
    · exact Or.inl ⟨⟨h, Or.inl ⟨hx0, hy0⟩⟩, hz⟩
    · exact Or.inr ⟨z, hz, ⟨h1, by simp [hz]⟩, ⟨h2, by simp [hz]⟩⟩

/-- the numbers -/
lemma nums {n d : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ0 : 0 < δ) (hδ : δ < 1)
    (h : 10 ^ 47 * (1 / δ) ^ 12 * (Real.log n) ^ 8 ≤ d) :
    ∃ p D : ℕ, 1 ≤ p ∧ 8 * n ^ 2 < 4 ^ p ∧ 1 / (δ / 2) ≤ D ∧
      2 * 10 ^ 34 * (p:ℝ) ^ 8 * (D:ℝ) ^ 12 ≤ d / 4 ∧ 10 ^ 30 * (p:ℝ) ^ 2 ≤ δ ^ 4 * d := by
  have hδi : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl2 := Real.log_two_gt_d9
  have hL : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hp : ((Nat.log 2 n + 3 : ℕ) : ℝ) ≤ 6 * Real.log n := by
    have h1 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by exact_mod_cast Real.natLog_le_logb n 2
    rw [Real.logb, le_div_iff₀ (by linarith)] at h1
    push_cast
    have h2 : (0:ℝ) ≤ Nat.log 2 n := by positivity
    nlinarith
  have hDl : 1 / (δ / 2) ≤ (⌈2 / δ⌉₊ : ℝ) := by
    have : 1 / (δ / 2) = 2 / δ := by field_simp
    rw [this]; exact Nat.le_ceil _
  have hDu : (⌈2 / δ⌉₊ : ℝ) ≤ 3 * (1 / δ) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / δ)).le
    have h2 : 2 / δ = 2 * (1 / δ) := by ring
    rw [h2] at this ⊢; linarith
  have hp1 : (1:ℝ) ≤ ((Nat.log 2 n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 n + 3)
  have hDl' : 1 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := by
    have : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp
    rw [this] at hDl; linarith
  refine ⟨Nat.log 2 n + 3, ⌈2 / δ⌉₊, by omega, ?_, hDl, ?_, ?_⟩
  · have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n ^ 2 < (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
    have h3 : (2 ^ (Nat.log 2 n + 1)) ^ 2 = 4 ^ (Nat.log 2 n + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4 : (4:ℕ) ^ (Nat.log 2 n + 3) = 16 * 4 ^ (Nat.log 2 n + 1) := by
      rw [show Nat.log 2 n + 3 = 2 + (Nat.log 2 n + 1) by omega, pow_add]; norm_num
    omega
  all_goals
    set p : ℝ := ((Nat.log 2 n + 3 : ℕ) : ℝ)
    set D : ℝ := (⌈2 / δ⌉₊ : ℝ)
    set L := Real.log n
    have hL0 : 0 ≤ L := by linarith
    have key : 2 * 10 ^ 34 * p ^ 8 * D ^ 12 ≤ d / 4 := by
      calc 2 * 10 ^ 34 * p ^ 8 * D ^ 12 ≤ 2 * 10 ^ 34 * (6 * L) ^ 8 * (3 * (1 / δ)) ^ 12 := by gcongr
        _ = 2 * 10 ^ 34 * 6 ^ 8 * 3 ^ 12 * ((1 / δ) ^ 12 * L ^ 8) := by ring
        _ ≤ 10 ^ 47 / 4 * ((1 / δ) ^ 12 * L ^ 8) := by gcongr; norm_num
        _ = 10 ^ 47 * (1 / δ) ^ 12 * L ^ 8 / 4 := by ring
        _ ≤ d / 4 := by linarith
  · exact key
  · have h1 : p ^ 2 * (1 / δ) ^ 4 ≤ p ^ 8 * D ^ 12 := by
      have t1 : p ^ 2 ≤ p ^ 8 := pow_le_pow_right₀ hp1 (by norm_num)
      have t2 : (1 / δ) ^ 4 ≤ D ^ 4 := by gcongr
      have t3 : D ^ 4 ≤ D ^ 12 := pow_le_pow_right₀ (hδi.trans hDl') (by norm_num)
      exact mul_le_mul t1 (t2.trans t3) (by positivity) (by positivity)
    have h2 : 10 ^ 30 * (p ^ 2 * (1 / δ) ^ 4) ≤ d := by
      have : 0 ≤ p ^ 8 * D ^ 12 := by positivity
      linarith
    calc 10 ^ 30 * p ^ 2 = δ ^ 4 * (10 ^ 30 * (p ^ 2 * (1 / δ) ^ 4)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- taking off the means -/
lemma mean_off (a : V → V → ℝ) (X Y : Finset V) {d N : ℝ} (hN : 0 < N) (hX : (X.card : ℝ) = N) (hY : (Y.card : ℝ) = N)
    (r1 : ∀ x ∈ X, ∑ y ∈ Y, a x y = d) (r2 : ∀ y ∈ Y, ∑ x ∈ X, a x y = d) (f g : V → ℝ) :
    ∑ x ∈ X, ∑ y ∈ Y, (f x - (∑ x ∈ X, f x) / N) * a x y * (g y - (∑ y ∈ Y, g y) / N) =
      ∑ x ∈ X, ∑ y ∈ Y, f x * (a x y - d / N) * g y := by
  set s := ∑ x ∈ X, f x with hs
  set t := ∑ y ∈ Y, g y with ht
  have e1 : ∑ x ∈ X, ∑ y ∈ Y, f x * a x y = s * d := by
    rw [hs, sum_mul]; exact sum_congr rfl fun x hx => by rw [← mul_sum, r1 x hx]
  have e2 : ∑ x ∈ X, ∑ y ∈ Y, a x y * g y = t * d := by
    rw [sum_comm, ht, sum_mul]; exact sum_congr rfl fun y hy => by rw [← sum_mul, r2 y hy]; ring
  have e3 : ∑ x ∈ X, ∑ y ∈ Y, a x y = N * d := by
    rw [sum_congr rfl r1, sum_const, nsmul_eq_mul, hX]
  have e4 : ∑ x ∈ X, ∑ y ∈ Y, f x * g y = s * t := by rw [hs, ht, sum_mul_sum]
  have l : ∑ x ∈ X, ∑ y ∈ Y, (f x - s / N) * a x y * (g y - t / N) =
      ∑ x ∈ X, ∑ y ∈ Y, f x * a x y * g y - t / N * ∑ x ∈ X, ∑ y ∈ Y, f x * a x y
        - s / N * ∑ x ∈ X, ∑ y ∈ Y, a x y * g y + s / N * (t / N) * ∑ x ∈ X, ∑ y ∈ Y, a x y := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have r : ∑ x ∈ X, ∑ y ∈ Y, f x * (a x y - d / N) * g y =
      ∑ x ∈ X, ∑ y ∈ Y, f x * a x y * g y - d / N * ∑ x ∈ X, ∑ y ∈ Y, f x * g y := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [l, r, e1, e2, e3, e4]; field_simp; ring

lemma mean_sq (X : Finset V) {N : ℝ} (hN : 0 < N) (hX : (X.card : ℝ) = N) (f : V → ℝ) :
    ∑ x ∈ X, (f x - (∑ x ∈ X, f x) / N) ^ 2 ≤ ∑ x ∈ X, f x ^ 2 := by
  set s := ∑ x ∈ X, f x with hs
  have : ∑ x ∈ X, (f x - s / N) ^ 2 = ∑ x ∈ X, f x ^ 2 - 2 * (s / N) * s + N * (s / N) ^ 2 := by
    rw [← hX]
    have : (X.card : ℝ) * (s / X.card) ^ 2 = ∑ x ∈ X, (s / X.card) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    rw [this]; conv_rhs => rw [hs]
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [this]
  have : N * (s / N) ^ 2 = s ^ 2 / N := by field_simp
  have h2 : 2 * (s / N) * s = 2 * (s ^ 2 / N) := by ring
  have h3 : 0 ≤ s ^ 2 / N := by positivity
  rw [this, h2]; linarith

lemma mean_zero (X : Finset V) {N : ℝ} (hN : 0 < N) (hX : (X.card : ℝ) = N) (f : V → ℝ) :
    ∑ x ∈ X, (f x - (∑ x ∈ X, f x) / N) = 0 := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hX]; field_simp; ring

lemma ad_comm (x y : V) : ad G x y = ad G y x := by unfold ad; simp only [G.adj_comm]

end HamExp
