import DiameterTwo.Blocks
import DiameterTwo.Jia
/-! Large graphs of every fixed diameter, for every large degree. -/
open Module Finset Real
open scoped Classical
namespace Flags

/-- `x` and `y` are joined by a walk of exactly `n` steps of `R`. -/
def Wk {V : Type} (R : V → V → Prop) (x : V) : ℕ → V → Prop
  | 0, y => y = x
  | n + 1, y => ∃ z, Wk R x n z ∧ R z y

/-- A block: for each prime `q` a symmetric relation with degrees at most `(q + 1) ^ j`, in which any
two elements, equal or not, are joined by a walk of exactly `D` steps, on many elements. -/
def Block (j D : ℕ) : Prop := ∀ q : ℕ, q.Prime → ∃ (V : Type) (_ : Fintype V) (R : V → V → Prop),
  (∀ x y, R x y → R y x) ∧ (∀ x, Nat.card {y // R x y} ≤ (q + 1) ^ j) ∧ (∀ x y, Wk R x D y) ∧
  q ^ (j * (D + 1)) ≤ Fintype.card V * (q + 1) ^ j

theorem sum_rev (t : ℕ) : ∑ i : Fin t, (t - 1 - i.1) = ∑ i ∈ range t, i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => t - 1 - i), sum_range_reflect (fun i => i)]

theorem sum_range_even (i : ℕ) : ∑ k ∈ range (2 * i + 1), k = i * (2 * i + 1) := by
  have := sum_range_id_mul_two (2 * i + 1)
  rw [Nat.add_sub_cancel] at this
  nlinarith

theorem sum_range_odd (i : ℕ) : 2 * ∑ k ∈ range (2 * i + 2), k = (2 * i + 1) * (2 * i + 1 + 1) := by
  have := sum_range_id_mul_two (2 * i + 2)
  rw [show 2 * i + 2 - 1 = 2 * i + 1 by omega] at this
  nlinarith

/-- Odd `D`: pairs of an even part and an odd part. -/
theorem block_odd (i : ℕ) : Block (2 * i + 1) (2 * i + 1) := by
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  let U := Fin (2 * i + 2) → ZMod q
  have dU : finrank (ZMod q) U = 2 * i + 2 := by simp [U]
  have cK : Fintype.card (ZMod q) = q := ZMod.card q
  let R : (Part (ZMod q) U 0 × Part (ZMod q) U 1) → (Part (ZMod q) U 0 × Part (ZMod q) U 1) → Prop :=
    fun x y => Compat x.1.1 y.2.1 ∧ Compat x.2.1 y.1.1
  have i2 : ∀ F : ℕ → Submodule (ZMod q) U, IsPart (1 + 1) F ↔ IsPart 0 F := fun F =>
    ⟨fun h => ⟨h.rank, h.step, h.rest⟩, fun h => ⟨h.rank, h.step, h.rest⟩⟩
  have par : ∀ (a b : ℕ) (F : ℕ → Submodule (ZMod q) U), a % 2 = b % 2 → IsPart a F → IsPart b F :=
    fun a b F e h => ⟨fun j hj => h.rank j (hj.trans e.symm), fun j hj => h.step j (hj.trans e.symm),
      fun j hj => h.rest j (by rwa [e])⟩
  refine ⟨_, inferInstance, R, fun x y h => ⟨h.2.symm, h.1.symm⟩, ?_, ?_, ?_⟩
  · intro x
    have c1 := card_compat x.1.2
    have c2 := card_compat x.2.2
    rw [cK, dU, zero_add, (card_S' i).1] at c1
    have e2 : S (1 + 1) (2 * i + 2) = S 0 (2 * i + 2) := rfl
    rw [cK, dU, e2, (card_S' i).2] at c2
    let f : {y // R x y} → {O : Part (ZMod q) U (0 + 1) // Compat x.1.1 O.1} ×
        {O : Part (ZMod q) U (1 + 1) // Compat x.2.1 O.1} := fun y =>
      (⟨y.1.2, y.2.1⟩, ⟨⟨y.1.1.1, (i2 _).2 y.1.1.2⟩, y.2.2⟩)
    have inj : Function.Injective f := by
      intro y y' h
      have h1 := congrArg (fun z => z.1.1.1) h
      have h2 := congrArg (fun z => z.2.1.1) h
      exact Subtype.ext (Prod.ext (Subtype.ext h2) (Subtype.ext h1))
    refine (Nat.card_le_card_of_injective f inj).trans ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact (Nat.mul_le_mul c1 c2).trans (by rw [← pow_add]; exact le_of_eq (by congr 1; omega))
  · intro x y
    have w1 := chain (ε := 0) (n := 2 * i + 1) (by rw [dU]) x.1.2 (par 1 _ _ (by omega) y.2.2)
    have w2 := chain (ε := 1) (n := 2 * i + 1) (by rw [dU]) x.2.2 (par 0 _ _ (by omega) y.1.2)
    have key : ∀ n (F G : ℕ → Submodule (ZMod q) U), Chain 0 x.1.1 n F → Chain 1 x.2.1 n G →
        (∀ (h1 : IsPart 0 F) (h2 : IsPart 1 G), n % 2 = 0 → Wk R x n (⟨F, h1⟩, ⟨G, h2⟩)) ∧
        (∀ (h1 : IsPart 0 G) (h2 : IsPart 1 F), n % 2 = 1 → Wk R x n (⟨G, h1⟩, ⟨F, h2⟩)) := by
      intro n
      induction n with
      | zero => rintro F G rfl rfl; exact ⟨fun _ _ _ => rfl, fun _ _ h => by omega⟩
      | succ n ih =>
        rintro F G ⟨F', c1, p1, k1, -⟩ ⟨G', c2, p2, k2, -⟩
        obtain ⟨a, b⟩ := ih F' G' c1 c2
        refine ⟨fun h1 h2 hn => ?_, fun h1 h2 hn => ?_⟩
        · exact ⟨_, b (par _ _ _ (by omega) p2) (par _ _ _ (by omega) p1) (by omega), k2, k1⟩
        · exact ⟨_, a (par _ _ _ (by omega) p1) (par _ _ _ (by omega) p2) (by omega), k1, k2⟩
    exact (key _ _ _ w1 w2).2 y.1.2 y.2.2 (by omega)
  · have c1 := card_part (K := ZMod q) (U := U) 0
    have c2 := card_part (K := ZMod q) (U := U) 1
    rw [cK, dU, sum_rev, zero_add, (card_S' i).1] at c1
    have e2 : S (1 + 1) (2 * i + 2) = S 0 (2 * i + 2) := rfl
    rw [cK, dU, sum_rev, e2, (card_S' i).2] at c2
    have := Nat.mul_le_mul c1 c2
    rw [← pow_add, ← two_mul, sum_range_odd] at this
    refine this.trans (le_of_eq ?_)
    rw [Fintype.card_prod, show 2 * i + 1 = (i + 1) + i by omega, pow_add]; ring

/-- Even `D`: even parts, with the orthogonal complement. -/
theorem block_even (i : ℕ) : Block i (2 * i) := by
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  let U := Fin (2 * i + 1) → ZMod q
  have dU : finrank (ZMod q) U = 2 * i + 1 := by simp [U]
  have cK : Fintype.card (ZMod q) = q := ZMod.card q
  let B : LinearMap.BilinForm (ZMod q) U := Matrix.toBilin' 1
  have B0 : B.Nondegenerate := Matrix.nondegenerate_toBilin'_iff.2 (by
    rw [Matrix.nondegenerate_iff_det_ne_zero]; simp)
  have Bs : B.IsRefl := by
    intro x y h
    have e : ∀ x y, B x y = x ⬝ᵥ y := fun x y => by
      rw [show B x y = x ⬝ᵥ (1 : Matrix _ _ (ZMod q)).mulVec y from Matrix.toBilin'_apply' _ _ _, Matrix.one_mulVec]
    rw [e] at h ⊢
    rwa [dotProduct_comm]
  have par : ∀ (a b : ℕ) (F : ℕ → Submodule (ZMod q) U), a % 2 = b % 2 → IsPart a F → IsPart b F :=
    fun a b F e h => ⟨fun j hj => h.rank j (hj.trans e.symm), fun j hj => h.step j (hj.trans e.symm),
      fun j hj => h.rest j (by rwa [e])⟩
  let pr : ℕ → (ℕ → Submodule (ZMod q) U) → ℕ → Submodule (ZMod q) U := fun ε F j =>
    if j % 2 = ε % 2 ∧ j ≤ 2 * i + 1 then B.orthogonal (F (2 * i + 1 - j)) else ⊥
  have pr_part : ∀ ε F, IsPart (ε + 1) F → IsPart ε (pr ε F) := by
    intro ε F hF
    refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun j h => ?_⟩
    · rw [dU] at h2
      have e : pr ε F j = B.orthogonal (F (2 * i + 1 - j)) := ite_eq_left ⟨h1, h2⟩
      rw [e, LinearMap.BilinForm.finrank_orthogonal B0, hF.rank _ (by omega) (by omega), dU]; omega
    · rw [dU] at h2
      have e : pr ε F j = B.orthogonal (F (2 * i + 1 - j)) := ite_eq_left ⟨h1, by omega⟩
      have e' : pr ε F (j + 2) = B.orthogonal (F (2 * i + 1 - (j + 2))) := ite_eq_left ⟨by omega, h2⟩
      rw [e, e']
      exact LinearMap.BilinForm.orthogonal_le (hF.mono _ _ (by omega) (by omega) (by omega) (by omega))
    · rw [dU] at h; exact ite_eq_right h
  have pr_pr : ∀ ε F, IsPart (ε + 1) F → pr (ε + 1) (pr ε F) = F := by
    intro ε F hF
    funext j
    by_cases h : j % 2 = (ε + 1) % 2 ∧ j ≤ 2 * i + 1
    · have e : pr (ε + 1) (pr ε F) j = B.orthogonal (pr ε F (2 * i + 1 - j)) := ite_eq_left h
      have e' : pr ε F (2 * i + 1 - j) = B.orthogonal (F (2 * i + 1 - (2 * i + 1 - j))) :=
        ite_eq_left ⟨by omega, by omega⟩
      rw [e, e', LinearMap.BilinForm.orthogonal_orthogonal B0 Bs]; congr 1; omega
    · rw [hF.rest j (by rwa [dU])]; exact ite_eq_right h
  have pr_co : ∀ ε E F, IsPart ε E → IsPart (ε + 1) F → Compat E F → Compat (pr (ε + 1) E) (pr ε F) := by
    intro ε E F hE hF h j hj
    rw [dU] at hj
    have c := h (2 * i + 1 - (j + 1)) (by omega)
    rw [show 2 * i + 1 - (j + 1) + 1 = 2 * i + 1 - j by omega] at c
    by_cases p : j % 2 = ε % 2
    · have e1 : pr (ε + 1) E j = ⊥ := ite_eq_right (by omega)
      have e2 : pr ε F j = B.orthogonal (F (2 * i + 1 - j)) := ite_eq_left ⟨p, by omega⟩
      have e3 : pr (ε + 1) E (j + 1) = B.orthogonal (E (2 * i + 1 - (j + 1))) := ite_eq_left ⟨by omega, hj⟩
      rw [e1, e2, e3]; exact ⟨bot_le, LinearMap.BilinForm.orthogonal_le c.1⟩
    · have e1 : pr ε F j = ⊥ := ite_eq_right (by omega)
      have e2 : pr (ε + 1) E j = B.orthogonal (E (2 * i + 1 - j)) := ite_eq_left ⟨by omega, by omega⟩
      have e3 : pr ε F (j + 1) = B.orthogonal (F (2 * i + 1 - (j + 1))) := ite_eq_left ⟨by omega, hj⟩
      rw [e1, e2, e3]; exact ⟨LinearMap.BilinForm.orthogonal_le c.2, bot_le⟩
  have q2 : ∀ F, IsPart 0 F → pr 0 (pr 1 F) = F := fun F h => pr_pr 1 F (par _ _ _ (by omega) h)
  let R : Part (ZMod q) U 0 → Part (ZMod q) U 0 → Prop := fun x y => Compat x.1 (pr 1 y.1)
  have p1 : ∀ F, IsPart 0 F → IsPart 1 (pr 1 F) := fun F h => pr_part 1 F (par _ _ _ (by omega) h)
  refine ⟨_, inferInstance, R, fun x y h => ?_, ?_, ?_, ?_⟩
  · have := pr_co 0 x.1 (pr 1 y.1) x.2 (p1 _ y.2) h
    rw [q2 _ y.2] at this
    exact this.symm
  · intro x
    have c1 := card_compat x.2
    rw [cK, dU, zero_add, (card_S i).1] at c1
    let f : {y // R x y} → {O : Part (ZMod q) U (0 + 1) // Compat x.1 O.1} := fun y =>
      ⟨⟨pr 1 y.1.1, p1 _ y.1.2⟩, y.2⟩
    have inj : Function.Injective f := by
      intro y y' h
      have h1 : pr 1 y.1.1 = pr 1 y'.1.1 := congrArg (fun z => z.1.1) h
      have h2 := congrArg (pr 0) h1
      rw [q2 _ y.1.2, q2 _ y'.1.2] at h2
      exact Subtype.ext (Subtype.ext h2)
    refine (Nat.card_le_card_of_injective f inj).trans ?_
    rwa [Nat.card_eq_fintype_card]
  · intro x y
    have w := chain (ε := 0) (n := 2 * i) (by rw [dU]) x.2 (par 0 _ _ (by omega) y.2)
    have key : ∀ n (F : ℕ → Submodule (ZMod q) U), Chain 0 x.1 n F →
        (∀ h1 : IsPart 0 F, n % 2 = 0 → Wk R x n ⟨F, h1⟩) ∧
        (∀ h1 : IsPart 1 F, n % 2 = 1 → Wk R x n ⟨pr 0 F, pr_part 0 F h1⟩) := by
      intro n
      induction n with
      | zero => rintro F rfl; exact ⟨fun _ _ => rfl, fun _ h => by omega⟩
      | succ n ih =>
        rintro F ⟨G, c, pG, k, -⟩
        obtain ⟨a, b⟩ := ih G c
        refine ⟨fun h1 hn => ?_, fun h1 hn => ?_⟩
        · have pG' : IsPart 1 G := par _ _ _ (by omega) pG
          refine ⟨_, b pG' (by omega), ?_⟩
          have := pr_co 0 F G h1 pG' k.symm
          exact this.symm
        · have pG' : IsPart 0 G := par _ _ _ (by omega) pG
          refine ⟨_, a pG' (by omega), ?_⟩
          show Compat G (pr 1 (pr 0 F))
          rw [pr_pr 0 F h1]; exact k
    exact (key _ _ w).1 y.2 (by omega)
  · have c1 := card_part (K := ZMod q) (U := U) 0
    rw [cK, dU, sum_rev, sum_range_even, zero_add, (card_S i).1] at c1
    exact c1

theorem wk_prod {V W : Type} (R : V → V → Prop) (T : W → W → Prop) (x : V × W) (n : ℕ) (y : V) (z : W)
    (h1 : Wk R x.1 n y) (h2 : Wk T x.2 n z) :
    Wk (fun a b : V × W => R a.1 b.1 ∧ T a.2 b.2) x n (y, z) := by
  induction n generalizing y z with
  | zero => exact Prod.ext h1 h2
  | succ n ih =>
    obtain ⟨y', a, b⟩ := h1
    obtain ⟨z', c, d⟩ := h2
    exact ⟨_, ih _ _ a c, b, d⟩

theorem walk_of_wk {V : Type} (R : V → V → Prop) (x : V) (n : ℕ) (y : V) (h : Wk R x n y) :
    ∃ p : (SimpleGraph.fromRel R).Walk x y, p.length ≤ n := by
  induction n generalizing y with
  | zero => obtain rfl : y = x := h; exact ⟨.nil, le_rfl⟩
  | succ n ih =>
    obtain ⟨z, a, b⟩ := h
    obtain ⟨p, hp⟩ := ih z a
    by_cases e : z = y
    · subst e; exact ⟨p, hp.trans (Nat.le_succ n)⟩
    · refine ⟨p.concat ((SimpleGraph.fromRel_adj _ _ _).2 ⟨e, Or.inl b⟩), ?_⟩
      rw [SimpleGraph.Walk.length_concat]; omega

theorem block_order (j D q N : ℕ) (hq : 1 ≤ q) (h : q ^ (j * (D + 1)) ≤ N * (q + 1) ^ j) :
    ((q : ℝ) + 1) ^ (j * D) * (1 - (j * (D + 1) : ℕ) * (1 / ((q : ℝ) + 1))) ≤ N := by
  have q0 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have h' : (q : ℝ) ^ (j * (D + 1)) ≤ N * ((q : ℝ) + 1) ^ j := by exact_mod_cast h
  have b := one_add_mul_le_pow (a := -(1 / ((q : ℝ) + 1))) (by
    have : 1 / ((q : ℝ) + 1) ≤ 1 := by rw [div_le_one q0]; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    linarith) (j * (D + 1))
  have e : 1 + -(1 / ((q : ℝ) + 1)) = q / (q + 1) := by field_simp; ring
  rw [e, div_pow] at b
  have p : (0 : ℝ) < ((q : ℝ) + 1) ^ j := by positivity
  refine le_of_mul_le_mul_right (le_trans ?_ h') p
  rw [le_div_iff₀ (by positivity)] at b
  calc _ = (1 + ((j * (D + 1) : ℕ) : ℝ) * -(1 / ((q : ℝ) + 1))) * ((q : ℝ) + 1) ^ (j * (D + 1)) := by
        rw [Nat.mul_succ, pow_add]; ring
    _ ≤ _ := b

set_option maxHeartbeats 1000000 in
/-- A block gives a symmetric relation for every large degree bound `Δ`, in which any two elements are
joined by a walk of exactly `D` steps, on at least `Δ ^ D (1 - C Δ ^ (-(1 - κ) / j))` elements, where
`κ = 1 / (2 - β)`. -/
theorem rate_rel (j D : ℕ) (hj : 1 ≤ j) (B : Block j D) (β : ℝ) (h0 : 0 < β) (h1 : β < 1)
    (H : Copies.AlmostAllPrimeGap β) : ∃ (C : ℝ) (Δ₀ : ℕ), ∀ Δ ≥ Δ₀, ∃ (V : Type) (_ : Fintype V)
      (Q : V → V → Prop), (∀ a b, Q a b → Q b a) ∧ (∀ v, Nat.card {w // Q v w} ≤ Δ) ∧
      (∀ u v, Wk Q u D v) ∧ (Δ : ℝ) ^ D * (1 - C * (Δ : ℝ) ^ (-((1 - 1 / (2 - β)) / j))) ≤ Fintype.card V := by
  obtain ⟨D₀, h⟩ := Copies.semiprime_below β h0 h1 H
  set κ := 1 / (2 - β) with hκ
  have k1 : 1 / 2 ≤ κ := by rw [hκ]; apply one_div_le_one_div_of_le <;> linarith
  have k2 : κ < 1 := by rw [hκ, div_lt_one] <;> linarith
  have j0 : (0 : ℝ) < j := by exact_mod_cast hj
  set n := j * (D + 1) with hn
  set M : ℝ := 200 * (j * D + n + 1) with hM
  have M1 : 200 ≤ M := by
    have : (0 : ℝ) ≤ (j : ℝ) * D := by positivity
    have : (0 : ℝ) ≤ (n : ℝ) := by positivity
    rw [hM]; nlinarith
  have t1 := (tendsto_rpow_neg_atTop (show 0 < (1 - κ) / j by apply div_pos <;> linarith)).eventually_le_const
    (show (0 : ℝ) < 1 / M by positivity)
  have t2 := (tendsto_rpow_atTop (show 0 < 1 / (j : ℝ) by positivity)).eventually_ge_atTop ((D₀ : ℝ) + 2)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (t1.and t2)
  refine ⟨M, ⌈T⌉₊ + 1, fun Δ hΔ => ?_⟩
  obtain ⟨small, large⟩ := hT Δ ((Nat.le_ceil T).trans (by exact_mod_cast (by omega : ⌈T⌉₊ ≤ Δ)))
  have Δ0 : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  set y := (Δ : ℝ) ^ (1 / (j : ℝ)) with hy
  set e := (Δ : ℝ) ^ (-((1 - κ) / j)) with he
  have y0 : 0 < y := rpow_pos_of_pos Δ0 _
  have e0 : 0 < e := rpow_pos_of_pos Δ0 _
  have y2 : 2 ≤ y := by have : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg _; linarith
  have yj : y ^ j = Δ := by
    rw [hy, ← rpow_natCast, ← rpow_mul Δ0.le, one_div, inv_mul_cancel₀ j0.ne', rpow_one]
  have ye : y ^ κ = y * e := by
    rw [hy, he, ← rpow_mul Δ0.le, ← rpow_add Δ0]; congr 1; field_simp; ring
  have ye1 : 1 ≤ y * e := ye ▸ one_le_rpow (by linarith) (by linarith)
  have small' : M * e ≤ 1 := by rw [le_div_iff₀ (by linarith)] at small; linarith
  have e200 : 200 * e ≤ 1 := (mul_le_mul_of_nonneg_right M1 e0.le).trans small'
  set x := ⌊y⌋₊ with hx
  have x1 : (x : ℝ) ≤ y := Nat.floor_le y0.le
  have x2 : y - 1 ≤ x := by have := Nat.lt_floor_add_one y; linarith
  obtain ⟨q, r, hq, hr, b1, b2, b3, b4⟩ := h x (by
    have : (D₀ : ℝ) ≤ x := by linarith
    exact_mod_cast this)
  have xk : (x : ℝ) ^ κ ≤ y * e := ye ▸ rpow_le_rpow (Nat.cast_nonneg _) x1 (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  set A : ℝ := (q + 1) * (r + 1) with hA
  have A1 : y * (1 - 64 * e) ≤ A := by nlinarith
  have A2 : y / 2 ≤ A := by nlinarith
  have inv : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + 1) * (b + 1) = A → b ≤ 8 * (y * e) → 1 / (a + 1) ≤ 18 * e := by
    intro a b ha hb hab hb'
    rw [div_le_iff₀ (by linarith)]
    have : y / 2 ≤ 9 * (y * e) * (a + 1) := by
      calc _ ≤ A := A2
        _ = (b + 1) * (a + 1) := by rw [← hab]; ring
        _ ≤ _ := by gcongr; linarith
    have : y * 1 ≤ y * (18 * e * (a + 1)) := by nlinarith
    exact le_of_mul_le_mul_left this y0
  have iq := inv q r q0 r0 rfl (by nlinarith)
  have ir := inv r q r0 q0 (by rw [hA]; ring) (by nlinarith)
  obtain ⟨V, fV, R, sR, dR, wR, oR⟩ := B q hq
  obtain ⟨W, fW, T', sT, dT, wT, oT⟩ := B r hr
  let Q : V × W → V × W → Prop := fun a b => R a.1 b.1 ∧ T' a.2 b.2
  have sQ : ∀ a b, Q a b → Q b a := fun a b h => ⟨sR _ _ h.1, sT _ _ h.2⟩
  refine ⟨V × W, inferInstance, Q, sQ, fun v => ?_, fun u v =>
    wk_prod R T' u D v.1 v.2 (wR _ _) (wT _ _), ?_⟩
  · let f : {w // Q v w} → {a // R v.1 a} × {b // T' v.2 b} := fun w =>
      (⟨w.1.1, w.2.1⟩, ⟨w.1.2, w.2.2⟩)
    have inj : Function.Injective f := fun a b h => Subtype.ext (Prod.ext
      (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2.1) h))
    refine (Nat.card_le_card_of_injective f inj).trans ?_
    rw [Nat.card_prod]
    refine (Nat.mul_le_mul (dR _) (dT _)).trans ?_
    rw [← mul_pow]
    have : (((q + 1) * (r + 1)) ^ j : ℕ) ≤ x ^ j := Nat.pow_le_pow_left b1 j
    refine this.trans ?_
    have : (x : ℝ) ^ j ≤ Δ := yj ▸ pow_le_pow_left₀ (Nat.cast_nonneg _) x1 j
    exact_mod_cast this
  · have o1 := block_order j D q _ hq.one_le oR
    have o2 := block_order j D r _ hr.one_le oT
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have m0 : (0 : ℝ) ≤ (j : ℝ) * D := by positivity
    have s1 : n * (18 * e) ≤ 1 := by rw [hM] at small'; nlinarith
    have s1' : 0 ≤ 1 - n * (18 * e) := by linarith
    have o1' : ((q : ℝ) + 1) ^ (j * D) * (1 - n * (18 * e)) ≤ Fintype.card V := le_trans (by gcongr) o1
    have o2' : ((r : ℝ) + 1) ^ (j * D) * (1 - n * (18 * e)) ≤ Fintype.card W := le_trans (by gcongr) o2
    have b := one_add_mul_le_pow (a := -(64 * e)) (by linarith) (j * D)
    rw [Fintype.card_prod]; push_cast
    have a1 : (Δ : ℝ) ^ D * (1 - (j * D) * (64 * e)) ≤ A ^ (j * D) := by
      calc _ ≤ (Δ : ℝ) ^ D * (1 + -(64 * e)) ^ (j * D) := by
            gcongr; push_cast at b; linarith
        _ = (y * (1 - 64 * e)) ^ (j * D) := by rw [mul_pow, pow_mul y, yj]; ring_nf
        _ ≤ _ := pow_le_pow_left₀ (by apply mul_nonneg <;> linarith) A1 _
    calc (Δ : ℝ) ^ D * (1 - M * e)
        ≤ (Δ : ℝ) ^ D * ((1 - (j * D) * (64 * e)) * (1 - n * (18 * e)) ^ 2) := by
          gcongr
          set u := (j * D : ℝ) * e with hu
          set v := (n : ℝ) * e with hv
          have u0 : 0 ≤ u := by positivity
          have v0 : 0 ≤ v := by positivity
          have g1 : M * e = 200 * u + 200 * v + 200 * e := by rw [hM, hu, hv]; ring
          have g2 : (j * D : ℝ) * (64 * e) = 64 * u := by rw [hu]; ring
          have g3 : (n : ℝ) * (18 * e) = 18 * v := by rw [hv]; ring
          rw [g1, g2, g3]
          rw [g1] at small'
          have : 1 - 36 * v ≤ (1 - 18 * v) ^ 2 := by nlinarith
          have : (1 - 64 * u) * (1 - 36 * v) ≤ (1 - 64 * u) * (1 - 18 * v) ^ 2 := by
            apply mul_le_mul_of_nonneg_left this; linarith
          nlinarith [mul_nonneg u0 v0]
      _ = ((Δ : ℝ) ^ D * (1 - (j * D) * (64 * e))) * (1 - n * (18 * e)) ^ 2 := by ring
      _ ≤ A ^ (j * D) * (1 - n * (18 * e)) ^ 2 := by gcongr
      _ = (((q : ℝ) + 1) ^ (j * D) * (1 - n * (18 * e))) * (((r : ℝ) + 1) ^ (j * D) * (1 - n * (18 * e))) := by
          rw [hA, mul_pow]; ring
      _ ≤ _ := by
          apply mul_le_mul o1' o2' _ (Nat.cast_nonneg _)
          positivity

/-- `j = D / 2` for even `D` and `j = D` for odd `D`. -/
def expo (D : ℕ) : ℕ := if Even D then D / 2 else D

theorem rel_of_jia (J : Copies.JiaTheorem) (D : ℕ) (hD : 2 ≤ D) (ε : ℝ) (e0 : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∃ (V : Type) (_ : Fintype V) (Q : V → V → Prop),
      (∀ a b, Q a b → Q b a) ∧ (∀ v, Nat.card {w // Q v w} ≤ Δ) ∧ (∀ u v, Wk Q u D v) ∧
      (Δ : ℝ) ^ D * (1 - (Δ : ℝ) ^ (-(19 / (39 * (expo D : ℝ))) + ε)) ≤ Fintype.card V := by
  set j := expo D with hj
  have B : Block j D ∧ 1 ≤ j := by
    by_cases h : Even D
    · obtain ⟨i, hi⟩ := h
      have : j = i := by rw [hj, expo, ite_eq_left ⟨i, hi⟩]; omega
      rw [this, show D = 2 * i by omega]; exact ⟨block_even i, by omega⟩
    · obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.1 h
      have : j = 2 * i + 1 := by rw [hj, expo, ite_eq_right h]; omega
      rw [this, hi]; exact ⟨block_odd i, by omega⟩
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast B.2
  set δ := min ε (1 / 2) with hδ
  have d0 : 0 < δ := lt_min e0 (by norm_num)
  have d1 : δ ≤ 1 / 2 := min_le_right _ _
  have d2 : δ ≤ ε := min_le_left _ _
  obtain ⟨C, D₀, h⟩ := rate_rel j D B.2 B.1 (1 / 20 + δ / 4) (by linarith) (by linarith)
    (Copies.almostAll_of_jia J _ (by linarith))
  have ex : -((1 - 1 / (2 - (1 / 20 + δ / 4))) / j) + δ / 2 ≤ -(19 / (39 * (j : ℝ))) + ε := by
    have a : 1 / (2 - (1 / 20 + δ / 4)) ≤ 20 / 39 + δ / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have b : (19 / 39 - δ / 2) / j ≤ (1 - 1 / (2 - (1 / 20 + δ / 4))) / j :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have c : (19 / 39 - δ / 2) / (j : ℝ) = 19 / (39 * j) - δ / 2 / j := by field_simp
    have d : δ / 2 / (j : ℝ) ≤ δ / 2 := div_le_self (by linarith) j1
    linarith
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (show 0 < δ / 2 by linarith)).eventually_ge_atTop C)
  refine ⟨D₀ + ⌈T⌉₊ + 1, fun Δ hΔ => ?_⟩
  obtain ⟨V, f, G, g0, g1, g2, g3⟩ := h Δ (by omega)
  refine ⟨V, f, G, g0, g1, g2, le_trans ?_ g3⟩
  have x1 : (1 : ℝ) ≤ Δ := by exact_mod_cast (by omega : 1 ≤ Δ)
  have c := hT Δ ((Nat.le_ceil T).trans (by exact_mod_cast (by omega : ⌈T⌉₊ ≤ Δ)))
  gcongr
  calc _ ≤ (Δ : ℝ) ^ (δ / 2) * (Δ : ℝ) ^ (-((1 - 1 / (2 - (1 / 20 + δ / 4))) / j)) := by gcongr
    _ = (Δ : ℝ) ^ (-((1 - 1 / (2 - (1 / 20 + δ / 4))) / j) + δ / 2) := by
      rw [← rpow_add (by linarith), add_comm]
    _ ≤ _ := rpow_le_rpow_of_exponent_le x1 ex

/-- **Theorem 1.2, every fixed diameter, from Jia's theorem.** For every `ε > 0` and all large `Δ` there
is a graph of diameter at most `D` and maximum degree at most `Δ` on at least
`Δ ^ D (1 - Δ ^ (-19 / (39 j) + ε))` vertices, with `j = D / 2` for even `D` and `j = D` for odd `D`. -/
theorem every_diameter (J : Copies.JiaTheorem) (D : ℕ) (hD : 2 ≤ D) (ε : ℝ) (e0 : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (∀ v, Nat.card (G.neighborSet v) ≤ Δ) ∧ (∀ u v, ∃ p : G.Walk u v, p.length ≤ D) ∧
      (Δ : ℝ) ^ D * (1 - (Δ : ℝ) ^ (-(19 / (39 * (expo D : ℝ))) + ε)) ≤ Fintype.card V := by
  obtain ⟨Δ₀, h⟩ := rel_of_jia J D hD ε e0
  refine ⟨Δ₀, fun Δ hΔ => ?_⟩
  obtain ⟨V, f, Q, sQ, dQ, wQ, oQ⟩ := h Δ hΔ
  refine ⟨V, f, SimpleGraph.fromRel Q, fun v => ?_, fun u v => walk_of_wk Q u D v (wQ u v), oQ⟩
  refine le_trans ?_ (dQ v)
  exact Nat.card_le_card_of_injective (fun w : (SimpleGraph.fromRel Q).neighborSet v =>
    (⟨w.1, ((SimpleGraph.fromRel_adj _ _ _).1 w.2).2.elim id (sQ _ _)⟩ : {w // Q v w}))
    (fun a b h => Subtype.ext (congrArg (fun z : {w // Q v w} => z.1) h))

/-- The bipartite double of a symmetric relation. -/
def double {V : Type} (Q : V → V → Prop) (sQ : ∀ a b, Q a b → Q b a) : SimpleGraph (V × Bool) where
  Adj a b := Q a.1 b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h => ⟨sQ _ _ h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

theorem walk_double {V : Type} (Q : V → V → Prop) (sQ : ∀ a b, Q a b → Q b a) (x : V) (a : Bool)
    (n : ℕ) (y : V) (h : Wk Q x n y) :
    ∃ p : (double Q sQ).Walk (x, a) (y, if n % 2 = 0 then a else !a), p.length = n := by
  induction n generalizing y with
  | zero => obtain rfl : y = x := h; exact ⟨.nil, rfl⟩
  | succ n ih =>
    obtain ⟨z, h1, h2⟩ := h
    obtain ⟨p, hp⟩ := ih z h1
    have ad : (double Q sQ).Adj (z, if n % 2 = 0 then a else !a) (y, if (n + 1) % 2 = 0 then a else !a) := by
      refine ⟨h2, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one n with e | e
      · have : (n + 1) % 2 = 1 := by omega
        simp [e, this]
      · have : (n + 1) % 2 = 0 := by omega
        simp [e, this]
    exact ⟨p.concat ad, (SimpleGraph.Walk.length_concat _ _).trans (by rw [hp])⟩

/-- **Theorem 1.3 for every diameter `D + 1 ≥ 3`, from Jia's theorem.** For every `ε > 0` and all large
`Δ` there is a bipartite graph of diameter at most `D + 1` and maximum degree at most `Δ` on at least
`2 Δ ^ D (1 - Δ ^ (-19 / (39 j) + ε))` vertices, with `j` as before for `D`. -/
theorem every_bipartite (J : Copies.JiaTheorem) (D : ℕ) (hD : 2 ≤ D) (ε : ℝ) (e0 : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ Δ ≥ Δ₀, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.Colorable 2 ∧
      (∀ v, Nat.card (G.neighborSet v) ≤ Δ) ∧ (∀ u v, ∃ p : G.Walk u v, p.length ≤ D + 1) ∧
      2 * (Δ : ℝ) ^ D * (1 - (Δ : ℝ) ^ (-(19 / (39 * (expo D : ℝ))) + ε)) ≤ Fintype.card V := by
  obtain ⟨Δ₀, h⟩ := rel_of_jia J D hD ε e0
  refine ⟨Δ₀, fun Δ hΔ => ?_⟩
  obtain ⟨V, f, Q, sQ, dQ, wQ, oQ⟩ := h Δ hΔ
  refine ⟨V × Bool, inferInstance, double Q sQ, ?_, fun v => ?_, ?_, ?_⟩
  · have c : (double Q sQ).Coloring Bool := SimpleGraph.Coloring.mk (fun v => v.2) (fun h => h.2)
    simpa using c.colorable
  · refine le_trans ?_ (dQ v.1)
    refine Nat.card_le_card_of_injective (fun w : (double Q sQ).neighborSet v =>
      (⟨w.1.1, w.2.1⟩ : {w // Q v.1 w})) (fun a b h => Subtype.ext (Prod.ext (congrArg (fun z : {w // Q v.1 w} => z.1) h) ?_))
    have h1 := a.2.2; have h2 := b.2.2
    revert h1 h2; cases v.2 <;> cases a.1.2 <;> cases b.1.2 <;> simp
  · rintro ⟨x, a⟩ ⟨y, b⟩
    obtain ⟨p, hp⟩ := walk_double Q sQ x a D y (wQ x y)
    have w' : Wk Q x (D + 1) y := by
      obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
      obtain ⟨z, -, hz⟩ := wQ y y
      exact ⟨z, wQ x z, hz⟩
    obtain ⟨p', hp'⟩ := walk_double Q sQ x a (D + 1) y w'
    by_cases e : b = if D % 2 = 0 then a else !a
    · subst e; exact ⟨p, by omega⟩
    · have : b = if (D + 1) % 2 = 0 then a else !a := by
        rcases Nat.mod_two_eq_zero_or_one D with d | d
        · have d' : (D + 1) % 2 = 1 := by omega
          simp only [d, d'] at e ⊢; cases a <;> cases b <;> simp_all
        · have d' : (D + 1) % 2 = 0 := by omega
          simp only [d, d'] at e ⊢; cases a <;> cases b <;> simp_all
      subst this; exact ⟨p', by omega⟩
  · rw [Fintype.card_prod, Fintype.card_bool]; push_cast; linarith

/-- **Proposition 2.2, first part.** A symmetric relation with degrees at most `a` in which any two
elements, equal or not, are joined by exactly two steps has at most `a ^ 2 - a + 1` elements. -/
theorem full_two_le {V : Type} [Fintype V] (Q : V → V → Prop) (sQ : ∀ x y, Q x y → Q y x) (a : ℕ)
    (dQ : ∀ v, Nat.card {w // Q v w} ≤ a) (wQ : ∀ x y, Wk Q x 2 y) :
    Fintype.card V + a ≤ a ^ 2 + 1 := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · rw [Fintype.card_eq_zero]; nlinarith [Nat.le_mul_self a]
  let N : V → Finset V := fun x => univ.filter (Q x)
  have cN : ∀ x, (N x).card ≤ a := fun x => by
    have := dQ x; rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  have cover : (univ : Finset V) ⊆ insert v ((N v).biUnion fun z => (N z).erase v) := by
    intro w _
    by_cases e : w = v
    · exact e ▸ mem_insert_self _ _
    obtain ⟨z, ⟨y, hy, h1⟩, h2⟩ := wQ v w
    obtain rfl : y = v := hy
    exact mem_insert_of_mem (mem_biUnion.2 ⟨z, by simp [N, h1], by simp [N, h2, e]⟩)
  have c := (card_le_card cover).trans (card_insert_le _ _)
  have c2 : ((N v).biUnion fun z => (N z).erase v).card ≤ a * (a - 1) := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (a - 1) fun z hz => ?_).trans ?_)
    · rw [card_erase_of_mem (by simp only [N, mem_filter, mem_univ, true_and] at hz ⊢; exact sQ _ _ hz)]
      exact Nat.sub_le_sub_right (cN z) 1
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (cN v)
  have a1 : 1 ≤ a := by
    obtain ⟨z, -, hz⟩ := wQ v v
    exact (card_pos.2 ⟨z, by simp [N, sQ _ _ hz]⟩).trans_le (cN v)
  rw [card_univ] at c
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.add_sub_cancel] at c2
  nlinarith

/-- **Proposition 2.2, second part.** So a product of `s ≥ 1` such relations with degree bounds
`a i ≥ 2` and `A = ∏ a i` has at most `A ^ 2 - A ^ (2 - 1 / s) / 2` elements. -/
theorem product_limit {ι : Type} [Fintype ι] [Nonempty ι] (a n : ι → ℕ) (ha : ∀ i, 2 ≤ a i)
    (hn : ∀ i, n i + a i ≤ a i ^ 2 + 1) :
    ((∏ i, n i : ℕ) : ℝ) ≤ ((∏ i, a i : ℕ) : ℝ) ^ 2
      - ((∏ i, a i : ℕ) : ℝ) ^ (2 - 1 / (Fintype.card ι : ℝ)) / 2 := by
  set s := Fintype.card ι with hs
  have s0 : (0 : ℝ) < s := by exact_mod_cast Fintype.card_pos
  obtain ⟨k, -, hk⟩ := exists_min_image univ a univ_nonempty
  have A0 : 0 < ∏ i, a i := prod_pos fun i _ => by have := ha i; omega
  set A : ℝ := ((∏ i, a i : ℕ) : ℝ) with hA
  have A0' : 0 < A := by rw [hA]; exact_mod_cast A0
  have ak : (0 : ℝ) < a k := by exact_mod_cast (by have := ha k; omega : 0 < a k)
  have root : (a k : ℝ) ≤ A ^ (1 / (s : ℝ)) := by
    have h1 : a k ^ s ≤ ∏ i, a i := by
      rw [hs, ← card_univ, ← prod_const]; exact prod_le_prod fun i hi => hk i hi
    have h2 : (a k : ℝ) ^ s ≤ A := by rw [hA]; exact_mod_cast h1
    calc (a k : ℝ) = ((a k : ℝ) ^ s) ^ (1 / (s : ℝ)) := by
          rw [← rpow_natCast, ← rpow_mul ak.le, mul_one_div_cancel s0.ne', rpow_one]
      _ ≤ _ := rpow_le_rpow (by positivity) h2 (by positivity)
  have b : ∀ i, (n i : ℝ) ≤ (a i : ℝ) ^ 2 * (if i = k then 1 - 1 / (2 * (a k : ℝ)) else 1) := by
    intro i
    have h1 : (n i : ℝ) + a i ≤ (a i : ℝ) ^ 2 + 1 := by exact_mod_cast hn i
    have h2 : (2 : ℝ) ≤ a i := by exact_mod_cast ha i
    split_ifs with e
    · subst e
      have : (a i : ℝ) ^ 2 * (1 - 1 / (2 * (a i : ℝ))) = (a i : ℝ) ^ 2 - a i / 2 := by field_simp
      rw [this]; linarith
    · linarith
  have P : ((∏ i, n i : ℕ) : ℝ) ≤ A ^ 2 * (1 - 1 / (2 * (a k : ℝ))) := by
    push_cast
    refine (prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => b i).trans (le_of_eq ?_)
    rw [prod_mul_distrib, prod_pow, prod_ite_eq' univ k, hA]; simp
  have e : A ^ (2 - 1 / (s : ℝ)) = A ^ 2 / A ^ (1 / (s : ℝ)) := by
    rw [rpow_sub A0']; norm_num
  have r0 : 0 < A ^ (1 / (s : ℝ)) := rpow_pos_of_pos A0' _
  rw [e]
  have : A ^ 2 / A ^ (1 / (s : ℝ)) ≤ A ^ 2 / a k := div_le_div_of_nonneg_left (by positivity) ak root
  have e2 : A ^ 2 * (1 - 1 / (2 * (a k : ℝ))) = A ^ 2 - A ^ 2 / a k / 2 := by field_simp
  linarith

end Flags
