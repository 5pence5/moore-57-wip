import VT.Thin
import HamJoin.Gap

/-!
# The eigenvalue gap of a weighted bipartite graph

`f` is a weight on the edges of a graph `F` between `P` and `Q`, and `x v` is the sum of `f` at `v`. If `F`
expands, the normalised matrix of `f` without its constant part has norm at most `1 - λ`.
-/

open Finset Classical

namespace VT

open UniformPaths HamJoin

lemma level_gap {W : Type*} [Fintype W] [Nonempty W] {G : SimpleGraph W} [DecidableRel G.Adj] {d : ℕ} {γ : ℝ}
    (hk : ∀ x, G.degree x ≤ d) (hγ : 0 ≤ γ) (hE : Expands G d γ) (f : W → ℝ) :
    ∃ c, γ ^ 2 * (d * ∑ x, (f x - c) ^ 2) ≤ edgeSum G fun x y => (f x + -1 * f y) ^ 2 := by
  obtain ⟨c, h1, h2⟩ := exists_level (G := G) hk f
  let g : W → ℝ := fun x => max (f x - c) 0
  let g' : W → ℝ := fun x => max (c - f x) 0
  have a1 := pos_part hk hγ hE (f := g) (by
    convert h1 using 4 with x; simp [g, max_eq_right_iff])
  have a2 := pos_part hk hγ hE (f := g') (by
    convert h2 using 4 with x; simp [g', max_eq_right_iff])
  have sq : ∀ x, g x ^ 2 + g' x ^ 2 = (f x - c) ^ 2 := by
    intro x; simp only [g, g']
    rcases le_total (f x) c with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have e2 : edgeSum G (fun x y => (g x + -1 * g y) ^ 2) + edgeSum G (fun x y => (g' x + -1 * g' y) ^ 2) ≤
      edgeSum G (fun x y => (f x + -1 * f y) ^ 2) := by
    rw [← edgeSum_add]
    refine edgeSum_mono fun x y _ => ?_
    simp only [g, g']
    rcases le_total (f x) c with h | h <;> rcases le_total (f y) c with h' | h'
    · rw [max_eq_right (by linarith), max_eq_right (by linarith : f y - c ≤ 0), max_eq_left (by linarith), max_eq_left (by linarith : 0 ≤ c - f y)]
      nlinarith
    · rw [max_eq_right (by linarith), max_eq_left (by linarith : 0 ≤ f y - c), max_eq_left (by linarith), max_eq_right (by linarith : c - f y ≤ 0)]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
    · rw [max_eq_left (by linarith), max_eq_right (by linarith : f y - c ≤ 0), max_eq_right (by linarith), max_eq_left (by linarith : 0 ≤ c - f y)]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
    · rw [max_eq_left (by linarith), max_eq_left (by linarith : 0 ≤ f y - c), max_eq_right (by linarith), max_eq_right (by linarith : c - f y ≤ 0)]
      nlinarith
  refine ⟨c, ?_⟩
  simp only [← sq, sum_add_distrib, mul_add]
  linarith

variable {V : Type*} [Fintype V]

/-- Expansion for weighted sums of squares. -/
theorem dirichlet {F : SimpleGraph V} {U : Finset V} (ne : U.Nonempty) (hU : ∀ x y, F.Adj x y → x ∈ U) {k : ℕ}
    (hk0 : 0 < k) (hk : ∀ x, #{y | F.Adj x y} ≤ k) {e0 : ℝ} (he0 : 0 ≤ e0)
    (exp : ∀ B ⊆ U, 2 * #B ≤ #U → e0 * #B ≤ #{e : V × V | F.Adj e.1 e.2 ∧ e.1 ∈ B ∧ e.2 ∉ B})
    {x : V → ℝ} {x1 : ℝ} (x0 : ∀ v ∈ U, 0 ≤ x v) (hx1 : ∀ v ∈ U, x v ≤ x1) (φ : V → ℝ) (h0 : ∑ v ∈ U, x v * φ v = 0) :
    e0 ^ 2 / (4 * k) * ∑ v ∈ U, x v * φ v ^ 2 ≤ x1 * ∑ a, ∑ b, if F.Adj a b then (φ a - φ b) ^ 2 else 0 := by
  let W := {v // v ∈ U}
  have : Nonempty W := ne.to_subtype
  let G' : SimpleGraph W := F.comap Subtype.val
  have kr : (0:ℝ) < k := by exact_mod_cast hk0
  have sumW : ∀ h : V → ℝ, ∑ w : W, h w.1 = ∑ v ∈ U, h v := fun h => (sum_subtype U (fun _ => Iff.rfl) h).symm
  have es : ∀ h : V → V → ℝ, edgeSum G' (fun a b => h a.1 b.1) = ∑ a, ∑ b, if F.Adj a b then h a b else 0 := by
    intro h
    unfold edgeSum
    rw [← sum_subset (subset_univ U) fun a _ ha => sum_eq_zero fun b _ => if_neg fun hab => ha (hU a b hab),
      ← sumW]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_subset (subset_univ U) fun b _ hb => if_neg fun hab => hb (hU b a.1 hab.symm), ← sumW]
    exact sum_congr rfl fun b _ => by simp only [G', SimpleGraph.comap_adj]
  have cW : Fintype.card W = #U := by simp [W]
  have bdc : ∀ B : Finset V, (∑ a, ∑ b, if F.Adj a b then (if a ∈ B ∧ b ∉ B then (1:ℝ) else 0) else 0) =
      #{e : V × V | F.Adj e.1 e.2 ∧ e.1 ∈ B ∧ e.2 ∉ B} := by
    intro B
    rw [card_filter, Fintype.sum_prod_type]; push_cast
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [← ite_and]
  have hE : Expands G' k (e0 / (2 * k)) := by
    intro S hS
    let B : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have mB : ∀ w : W, w.1 ∈ B ↔ w ∈ S := by
      intro w; simp only [B, mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, h1, h2⟩ => Subtype.ext h2 ▸ h1, fun h => ⟨w, h, rfl⟩⟩
    have BU : B ⊆ U := fun v hv => by obtain ⟨a, _, rfl⟩ := mem_map.1 hv; exact a.2
    have cB : #B = #S := card_map _
    have e1 : edgeSum G' (fun a b => if a ∈ S ∧ b ∉ S then (1:ℝ) else 0) =
        #{e : V × V | F.Adj e.1 e.2 ∧ e.1 ∈ B ∧ e.2 ∉ B} := by
      rw [← bdc, ← es]; simp only [mB]
    have e2 : e0 / (2 * k) * k * #S = e0 * (#S / 2) := by field_simp
    suffices hh : e0 / (2 * k) * k * #S ≤ (#{e : V × V | F.Adj e.1 e.2 ∧ e.1 ∈ B ∧ e.2 ∉ B} : ℝ) by
      rw [← e1] at hh; convert hh
    rw [e2, ← cB]
    rw [cW, ← cB] at hS
    by_cases h : 2 * #B ≤ #U
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ he0) (exp B BU h)
      have : (0:ℝ) ≤ #B := Nat.cast_nonneg _
      linarith
    · have c1 : #(U \ B) = #U - #B := card_sdiff_of_subset BU
      have c2 := card_le_card BU
      refine le_trans (mul_le_mul_of_nonneg_left ?_ he0) ((exp (U \ B) sdiff_subset (by omega)).trans ?_)
      · have : #B ≤ 2 * #(U \ B) := by omega
        have : (#B : ℝ) ≤ 2 * #(U \ B) := by exact_mod_cast this
        linarith
      · refine Nat.cast_le.2 (card_le_card_of_injOn Prod.swap (fun e he => ?_) Prod.swap_injective.injOn)
        obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 he
        have h4 := mem_sdiff.1 h2
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1.symm, ?_, h4.2⟩)
        by_contra h5; exact h3 (mem_sdiff.2 ⟨hU _ _ h1.symm, h5⟩)
  have hk' : ∀ w, G'.degree w ≤ k := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine le_trans (card_le_card_of_injOn Subtype.val (fun b hb => ?_) Subtype.val_injective.injOn) (hk w.1)
    have := (SimpleGraph.mem_neighborFinset _ _ _).1 (mem_coe.1 hb)
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this⟩)
  obtain ⟨c, hc⟩ := level_gap hk' (by positivity) hE fun w => φ w.1
  rw [es fun a b => (φ a + -1 * φ b) ^ 2, sumW fun v => (φ v - c) ^ 2] at hc
  have x10 : 0 ≤ x1 := by obtain ⟨v, hv⟩ := ne; exact (x0 v hv).trans (hx1 v hv)
  have h1 : ∑ v ∈ U, x v * φ v ^ 2 ≤ x1 * ∑ v ∈ U, (φ v - c) ^ 2 := by
    calc _ ≤ ∑ v ∈ U, x v * φ v ^ 2 + (∑ v ∈ U, x v) * c ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg (sum_nonneg x0) (sq_nonneg _))
      _ = ∑ v ∈ U, x v * (φ v - c) ^ 2 := by
          have : ∑ v ∈ U, x v * (φ v - c) ^ 2 =
              ∑ v ∈ U, x v * φ v ^ 2 + (∑ v ∈ U, x v) * c ^ 2 - 2 * c * ∑ v ∈ U, x v * φ v := by
            rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
            exact sum_congr rfl fun v _ => by ring
          rw [this, h0]; ring
      _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (hx1 v hv) (sq_nonneg _)
  have h2 : e0 ^ 2 / (4 * k) = (e0 / (2 * k)) ^ 2 * k := by field_simp; ring
  have h3 : ∀ a b, φ a + -1 * φ b = φ a - φ b := fun a b => by ring
  simp only [h3] at hc
  calc _ ≤ e0 ^ 2 / (4 * k) * (x1 * ∑ v ∈ U, (φ v - c) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = x1 * ((e0 / (2 * k)) ^ 2 * (k * ∑ v ∈ U, (φ v - c) ^ 2)) := by rw [h2]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc x10

variable {F : SimpleGraph V} {P Q : Finset V}

/-- **The gap.** -/
theorem gap (hPQ : Disjoint P Q) (ne : (P ∪ Q).Nonempty)
    (hF : ∀ x y, F.Adj x y → (x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P)) {k : ℕ} (hk0 : 0 < k) (hk : ∀ x, #{y | F.Adj x y} ≤ k)
    {e0 : ℝ} (he0 : 0 ≤ e0)
    (exp : ∀ B ⊆ P ∪ Q, 2 * #B ≤ #(P ∪ Q) → e0 * #B ≤ #{e : V × V | F.Adj e.1 e.2 ∧ e.1 ∈ B ∧ e.2 ∉ B})
    {f : V → V → ℝ} (fs : ∀ a b, f a b = f b a) (fz : ∀ a b, ¬ F.Adj a b → f a b = 0) {f0 : ℝ} (hf0 : 0 < f0)
    (hf : ∀ a b, F.Adj a b → f0 ≤ f a b) {x : V → ℝ} (hx : ∀ a, x a = ∑ b, f a b) {x1 : ℝ} (hx10 : 0 < x1)
    (hx1 : ∀ v, x v ≤ x1) {m : ℝ} (hm : 0 < m) (mP : ∑ v ∈ P, x v = m) (mQ : ∑ v ∈ Q, x v = m)
    {ν : ℝ} (hν : ν = 1 - e0 ^ 2 * f0 / (8 * k * x1)) (hν0 : 0 ≤ ν) :
    Nm (fun u v => f u v / (x u * x v) - 1 / m) P Q x x ν := by
  have kr : (0:ℝ) < k := by exact_mod_cast hk0
  have fn : ∀ a b, 0 ≤ f a b := fun a b => by
    by_cases h : F.Adj a b
    · exact hf0.le.trans (hf a b h)
    · rw [fz a b h]
  have xn : ∀ a, 0 ≤ x a := fun a => by rw [hx]; exact sum_nonneg fun b _ => fn a b
  have xz : ∀ a b, x a = 0 → f a b = 0 := by
    intro a b h; rw [hx] at h
    exact (sum_eq_zero_iff_of_nonneg fun b _ => fn a b).1 h b (mem_univ b)
  have rowP : ∀ a ∈ P, ∑ b ∈ Q, f a b = x a := by
    intro a ha; rw [hx]
    refine sum_subset (subset_univ _) fun b _ hb => fz a b fun h => ?_
    rcases hF a b h with h | h
    · exact hb h.2
    · exact Finset.disjoint_left.1 hPQ ha h.1
  have rowQ : ∀ b ∈ Q, ∑ a ∈ P, f a b = x b := by
    intro a ha; rw [hx]; simp only [fs _ a]
    refine sum_subset (subset_univ _) fun b _ hb => fz a b fun h => ?_
    rcases hF a b h with h | h
    · exact Finset.disjoint_left.1 hPQ h.1 ha
    · exact hb h.2
  -- weights with mean zero, one sign
  have core1 : ∀ h g : V → ℝ, ∑ v ∈ P, x v * h v = 0 → ∑ v ∈ Q, x v * g v = 0 →
      2 * ∑ a ∈ P, ∑ b ∈ Q, f a b * h a * g b ≤ ν * (∑ v ∈ P, x v * h v ^ 2 + ∑ v ∈ Q, x v * g v ^ 2) := by
    intro h g h1 h2
    let φ : V → ℝ := fun v => if v ∈ P then h v else if v ∈ Q then g v else 0
    have φP : ∀ v ∈ P, φ v = h v := fun v hv => by simp [φ, hv]
    have φQ : ∀ v ∈ Q, φ v = g v := fun v hv => by
      have : v ∉ P := fun h => Finset.disjoint_left.1 hPQ h hv
      simp [φ, hv, this]
    have sPQ : ∀ q : ℝ → ℝ, ∑ v ∈ P ∪ Q, x v * q (φ v) = ∑ v ∈ P, x v * q (h v) + ∑ v ∈ Q, x v * q (g v) := by
      intro q
      rw [sum_union hPQ]
      congr 1
      · exact sum_congr rfl fun v hv => by rw [φP v hv]
      · exact sum_congr rfl fun v hv => by rw [φQ v hv]
    have hd := dirichlet ne (fun a b hab => (hF a b hab).elim (fun k => mem_union_left _ k.1)
      fun k => mem_union_right _ k.1) hk0 hk he0 exp (x1 := x1) (fun v _ => xn v) (fun v _ => hx1 v) φ
      ((sPQ id).trans (by simp only [id]; rw [h1, h2, add_zero]))
    have e1 := sPQ fun t => t ^ 2
    set T := ∑ v ∈ P, x v * h v ^ 2 + ∑ v ∈ Q, x v * g v ^ 2
    rw [e1] at hd
    set D := ∑ a, ∑ b, if F.Adj a b then (φ a - φ b) ^ 2 else 0
    have e2 : f0 * D ≤ ∑ a, ∑ b, f a b * (φ a - φ b) ^ 2 := by
      simp only [D, mul_sum]
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split_ifs with hab
      · exact mul_le_mul_of_nonneg_right (hf a b hab) (sq_nonneg _)
      · rw [mul_zero]; exact mul_nonneg (fn a b) (sq_nonneg _)
    have xall : ∑ v, x v * φ v ^ 2 = T := by
      rw [← e1]; refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
      simp only [mem_union, not_or] at hv
      simp [φ, hv.1, hv.2]
    have cross : ∑ a, ∑ b, f a b * φ a * φ b = 2 * ∑ a ∈ P, ∑ b ∈ Q, f a b * h a * g b := by
      have t1 : ∑ a, ∑ b, f a b * φ a * φ b =
          ∑ a ∈ P, ∑ b ∈ Q, f a b * h a * g b + ∑ a ∈ Q, ∑ b ∈ P, f a b * g a * h b := by
        rw [← sum_subset (subset_univ (P ∪ Q)) fun v _ hv => ?_, sum_union hPQ]
        · congr 1
          · refine sum_congr rfl fun a ha => ?_
            rw [← sum_subset (subset_univ Q) fun b _ hb => ?_]
            · exact sum_congr rfl fun b hb => by rw [φP a ha, φQ b hb]
            · rw [fz a b fun h => ?_]; · ring
              rcases hF a b h with h | h
              · exact hb h.2
              · exact Finset.disjoint_left.1 hPQ ha h.1
          · refine sum_congr rfl fun a ha => ?_
            rw [← sum_subset (subset_univ P) fun b _ hb => ?_]
            · exact sum_congr rfl fun b hb => by rw [φQ a ha, φP b hb]
            · rw [fz a b fun h => ?_]; · ring
              rcases hF a b h with h | h
              · exact Finset.disjoint_left.1 hPQ h.1 ha
              · exact hb h.2
        · simp only [mem_union, not_or] at hv
          exact sum_eq_zero fun b _ => by simp [φ, hv.1, hv.2]
      have t2 : ∑ a ∈ Q, ∑ b ∈ P, f a b * g a * h b = ∑ a ∈ P, ∑ b ∈ Q, f a b * h a * g b := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [fs]; ring
      rw [t1, t2]; ring
    have e3 : ∑ a, ∑ b, f a b * (φ a - φ b) ^ 2 = 2 * T - 2 * (2 * ∑ a ∈ P, ∑ b ∈ Q, f a b * h a * g b) := by
      have t1 : ∑ a, ∑ b, f a b * φ a ^ 2 = T := by
        rw [← xall]; exact sum_congr rfl fun a _ => by rw [← sum_mul, hx]
      have t2 : ∑ a, ∑ b, f a b * φ b ^ 2 = T := by
        rw [sum_comm, ← xall]
        exact sum_congr rfl fun a _ => by rw [← sum_mul, hx]; simp only [fs _ a]
      have t3 : ∑ a, ∑ b, f a b * (φ a - φ b) ^ 2 = ∑ a, ∑ b, f a b * φ a ^ 2 + ∑ a, ∑ b, f a b * φ b ^ 2 -
          2 * ∑ a, ∑ b, f a b * φ a * φ b := by
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      rw [t3, t1, t2, cross]; ring
    rw [e3] at e2
    have e4 : e0 ^ 2 * f0 / (4 * k * x1) * T ≤ f0 * D := by
      have := mul_le_mul_of_nonneg_left hd (div_pos hf0 hx10).le
      calc _ = f0 / x1 * (e0 ^ 2 / (4 * k) * T) := by field_simp
        _ ≤ _ := this
        _ = _ := by field_simp
    have e5 : e0 ^ 2 * f0 / (4 * k * x1) = 2 * (1 - ν) := by rw [hν]; field_simp; ring
    rw [e5] at e4
    linarith
  have core : ∀ h g : V → ℝ, ∑ v ∈ P, x v * h v = 0 → ∑ v ∈ Q, x v * g v = 0 →
      |∑ a ∈ P, ∑ b ∈ Q, f a b * h a * g b| ≤ ν * (√(∑ v ∈ P, x v * h v ^ 2) * √(∑ v ∈ Q, x v * g v ^ 2)) := by
    intro h g h1 h2
    refine scale (sum_nonneg fun v _ => mul_nonneg (xn v) (sq_nonneg _))
      (sum_nonneg fun v _ => mul_nonneg (xn v) (sq_nonneg _)) ?_ fun t ht => ?_
    · rintro (h3 | h3)
      · refine sum_eq_zero fun a ha => sum_eq_zero fun b _ => ?_
        rcases mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (xn v) (sq_nonneg _)).1 h3 a ha) with h4 | h4
        · rw [xz a b h4]; ring
        · rw [pow_eq_zero_iff two_ne_zero |>.1 h4]; ring
      · refine sum_eq_zero fun a _ => sum_eq_zero fun b hb => ?_
        rcases mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun v _ => mul_nonneg (xn v) (sq_nonneg _)).1 h3 b hb) with h4 | h4
        · rw [fs, xz b a h4]; ring
        · rw [pow_eq_zero_iff two_ne_zero |>.1 h4]; ring
    · have st := Real.sqrt_pos.2 ht
      have one : ∀ s : ℝ, s * s = t → s ≠ 0 →
          2 * ∑ a ∈ P, ∑ b ∈ Q, f a b * h a * g b ≤
            ν * (t * ∑ v ∈ P, x v * h v ^ 2 + (∑ v ∈ Q, x v * g v ^ 2) / t) := by
        intro s hs s0
        have := core1 (fun v => s * h v) (fun v => g v / s)
          (by rw [show ∑ v ∈ P, x v * (s * h v) = s * ∑ v ∈ P, x v * h v by
                rw [mul_sum]; exact sum_congr rfl fun v _ => by ring]
              rw [h1, mul_zero])
          (by rw [show ∑ v ∈ Q, x v * (g v / s) = (∑ v ∈ Q, x v * g v) / s by
                rw [sum_div]; exact sum_congr rfl fun v _ => by ring]
              rw [h2, zero_div])
        have e1 : ∑ a ∈ P, ∑ b ∈ Q, f a b * (s * h a) * (g b / s) = ∑ a ∈ P, ∑ b ∈ Q, f a b * h a * g b :=
          sum_congr rfl fun a _ => sum_congr rfl fun b _ => by field_simp
        have e2 : ∑ v ∈ P, x v * (s * h v) ^ 2 = t * ∑ v ∈ P, x v * h v ^ 2 := by
          rw [mul_sum, ← hs]; exact sum_congr rfl fun v _ => by ring
        have e3 : ∑ v ∈ Q, x v * (g v / s) ^ 2 = (∑ v ∈ Q, x v * g v ^ 2) / t := by
          rw [sum_div, ← hs]; exact sum_congr rfl fun v _ => by field_simp
        rw [e1, e2, e3] at this
        exact this
      have a1 := one √t (Real.mul_self_sqrt ht.le) st.ne'
      have a2 : -(2 * ∑ a ∈ P, ∑ b ∈ Q, f a b * h a * g b) ≤
            ν * (t * ∑ v ∈ P, x v * h v ^ 2 + (∑ v ∈ Q, x v * g v ^ 2) / t) := by
        have := core1 (fun v => -(√t * h v)) (fun v => g v / √t)
          (by rw [show ∑ v ∈ P, x v * -(√t * h v) = -√t * ∑ v ∈ P, x v * h v by
                rw [mul_sum]; exact sum_congr rfl fun v _ => by ring]
              rw [h1, mul_zero])
          (by rw [show ∑ v ∈ Q, x v * (g v / √t) = (∑ v ∈ Q, x v * g v) / √t by
                rw [sum_div]; exact sum_congr rfl fun v _ => by ring]
              rw [h2, zero_div])
        have e1 : ∑ a ∈ P, ∑ b ∈ Q, f a b * -(√t * h a) * (g b / √t) = -∑ a ∈ P, ∑ b ∈ Q, f a b * h a * g b := by
          rw [← sum_neg_distrib]
          refine sum_congr rfl fun a _ => ?_
          rw [← sum_neg_distrib]; exact sum_congr rfl fun b _ => by field_simp
        have e2 : ∑ v ∈ P, x v * (-(√t * h v)) ^ 2 = t * ∑ v ∈ P, x v * h v ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun v _ => ?_
          rw [neg_sq, mul_pow, Real.sq_sqrt ht.le]; ring
        have e3 : ∑ v ∈ Q, x v * (g v / √t) ^ 2 = (∑ v ∈ Q, x v * g v ^ 2) / t := by
          rw [sum_div]; refine sum_congr rfl fun v _ => ?_
          rw [div_pow, Real.sq_sqrt ht.le]; ring
        rw [e1, e2, e3] at this
        linarith
      rw [show 2 * |∑ a ∈ P, ∑ b ∈ Q, f a b * h a * g b| = |2 * ∑ a ∈ P, ∑ b ∈ Q, f a b * h a * g b| by
        rw [abs_mul, abs_two]]
      exact abs_le.2 ⟨by linarith, a1⟩
  -- centring
  have cen : ∀ (A : Finset V), ∑ v ∈ A, x v = m → ∀ g : V → ℝ,
      ∑ v ∈ A, x v * (g v - (∑ v ∈ A, x v * g v) / m) = 0 ∧
      ∑ v ∈ A, x v * (g v - (∑ v ∈ A, x v * g v) / m) ^ 2 ≤ ∑ v ∈ A, x v * g v ^ 2 := by
    intro A hA g
    set s := ∑ v ∈ A, x v * g v with hs
    have e1 : ∑ v ∈ A, x v * (g v - s / m) = s - s / m * ∑ v ∈ A, x v := by
      rw [hs, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring
    have e2 : ∑ v ∈ A, x v * (g v - s / m) ^ 2 =
        ∑ v ∈ A, x v * g v ^ 2 - 2 * (s / m) * ∑ v ∈ A, x v * g v + (s / m) ^ 2 * ∑ v ∈ A, x v := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
    constructor
    · rw [e1, hA]; field_simp; ring
    · rw [e2, hA, ← hs]
      have : 2 * (s / m) * s - (s / m) ^ 2 * m = s ^ 2 / m := by field_simp; ring
      have : 0 ≤ s ^ 2 / m := by positivity
      linarith
  intro g
  let h : V → ℝ := fun u => ∑ v ∈ Q, x v * (f u v / (x u * x v) - 1 / m) * g v
  let a := (∑ v ∈ P, x v * h v) / m
  let b := (∑ v ∈ Q, x v * g v) / m
  have am : a * m = ∑ v ∈ P, x v * h v := div_mul_cancel₀ _ hm.ne'
  have bm : b * m = ∑ v ∈ Q, x v * g v := div_mul_cancel₀ _ hm.ne'
  have key : ∑ u ∈ P, x u * h u ^ 2 = ∑ u ∈ P, ∑ v ∈ Q, f u v * (h u - a) * (g v - b) := by
    have xh : ∀ u ∈ P, x u * h u = ∑ v ∈ Q, f u v * g v - x u * b := by
      intro u _
      have : x u * b = ∑ v ∈ Q, x u * (1 / m * (x v * g v)) := by
        rw [← mul_sum, ← mul_sum]; simp only [b]; ring
      simp only [h]; rw [this, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rcases (xn u).eq_or_lt with h1 | h1
      · rw [xz u v h1.symm, ← h1]; ring
      rcases (xn v).eq_or_lt with h2 | h2
      · rw [fs, xz v u h2.symm, ← h2]; ring
      field_simp
    have t1 : ∑ u ∈ P, ∑ v ∈ Q, f u v * (h u - a) * (g v - b) =
        ∑ u ∈ P, h u * (∑ v ∈ Q, f u v * g v - x u * b) - a * ∑ v ∈ Q, x v * g v + a * b * ∑ u ∈ P, x u := by
      have s1 : a * ∑ v ∈ Q, x v * g v = ∑ u ∈ P, ∑ v ∈ Q, a * (f u v * g v) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun v hv => ?_
        rw [← mul_sum, ← sum_mul, rowQ v hv]
      rw [s1, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun u hu => ?_
      obtain ⟨z, hz⟩ : ∃ z, z = h u := ⟨_, rfl⟩
      rw [← hz, ← rowP u hu, sum_mul, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
    rw [t1, mP, mul_assoc, bm, sub_add_cancel]
    exact sum_congr rfl fun u hu => by rw [← xh u hu]; ring
  have c1 := cen P mP h
  have c2 := cen Q mQ g
  have k1 := core (fun v => h v - a) (fun v => g v - b) c1.1 c2.1
  rw [← key] at k1
  change ∑ u ∈ P, x u * h u ^ 2 ≤ _
  set X := ∑ u ∈ P, x u * h u ^ 2
  set Y := ∑ v ∈ Q, x v * g v ^ 2
  have X0 : 0 ≤ X := sum_nonneg fun u _ => mul_nonneg (xn u) (sq_nonneg _)
  have Y0 : 0 ≤ Y := sum_nonneg fun u _ => mul_nonneg (xn u) (sq_nonneg _)
  have k2 : X ≤ ν * (√X * √Y) := (le_abs_self _).trans (k1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (Real.sqrt_le_sqrt c1.2) (Real.sqrt_le_sqrt c2.2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hν0))
  rcases X0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have h2 : √X ≤ ν * √Y := by
    refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 h0)
    rw [Real.mul_self_sqrt X0]; linarith
  calc X = √X ^ 2 := (Real.sq_sqrt X0).symm
    _ ≤ (ν * √Y) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt Y0]

end VT
