import Covers.HalfG
import Covers.Four

/-! # Diameter three: telling vertices apart by distance

A primitive distance-regular graph of diameter three has a resolving set of size at most a constant
times `v ^ (1/2 - 1/100) log v`. -/

open Finset Matrix Lines Covers

namespace Half

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma array_of {p : ℕ → ℕ → ℕ} (hc : G.Connected)
    (hp : ∀ x y i, (univ.filter (fun z => G.Adj x z ∧ G.dist z y = i)).card = p (G.dist x y) i)
    (hD : ∀ x y, G.dist x y ≤ 3) : HasArray G (p 0 1) (p 1 2) (p 2 3) (p 2 1) (p 3 2) := by
  refine ⟨hc, hD, fun x => ?_, fun x y h => h ▸ hp x y 2, fun x y h => h ▸ hp x y 3,
    fun x y h => h ▸ hp x y 1, fun x y h => h ▸ hp x y 2⟩
  have := hp x x 1
  rw [SimpleGraph.dist_self] at this
  rw [← this]; congr 1; ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h, SimpleGraph.dist_eq_one_iff_adj.mpr h.symm⟩, fun h => h.1⟩

/-- with these two numbers the graph is antipodal, so it is not primitive -/
lemma not_antipodal {k b₁ b₂ c₂ c₃ : ℕ} (h : HasArray G k b₁ b₂ c₂ c₃) (hp : IsPrimitive G)
    {x₀ y₀ : V} (h3 : G.dist x₀ y₀ = 3) : ¬ (c₃ = k ∧ b₂ = 1) := by
  rintro ⟨rfl, rfl⟩
  obtain ⟨a1, -⟩ := basics h h3 rfl rfl
  have c0 : (c₂:ℝ) ≠ 0 := by positivity
  -- no vertex is at distance two from one end and three from the other
  have none : ∀ x y z, G.dist x y = 3 → G.dist y z = 3 → G.dist x z ≠ 2 := by
    intro x y z hxy hyz hxz
    have f2 := congrArg (fun M => (M * D G 3) x y) (adj_sq h)
    have f3 := congrArg (fun M => M x y) (adj_D2 h)
    have f4 := congrArg (fun M => M x y) (adj_D3 h)
    have g1 : D G 1 x y = 0 := by simp only [D, of_apply, hxy]; norm_num
    have g2 : D G 2 x y = 0 := by simp [D, hxy]
    have g3 : D G 3 x y = 1 := by simp [D, hxy]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, g2, g3] at f3 f4
    rw [adj_eq_D, g1, ← adj_eq_D] at f3
    simp only [Matrix.add_mul, Matrix.mul_assoc, smul_mul, one_mul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, g3] at f2
    rw [adj_D3 h] at f2
    simp only [mul_add, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, g2, g3] at f2
    rw [f3, f4] at f2
    have f5 : (c₂:ℝ) * (D G 2 * D G 3) x y = 0 := by push_cast at f2; linarith
    have f6 := (mul_eq_zero.mp f5).resolve_left c0
    rw [Matrix.mul_apply, sum_eq_zero_iff_of_nonneg] at f6
    · have := f6 z (mem_univ z)
      have hzy : G.dist z y = 3 := by rw [SimpleGraph.dist_comm]; exact hyz
      simp [D, hxz, hzy] at this
    · intro w _
      refine mul_nonneg ?_ ?_ <;> simp only [D, of_apply] <;> split_ifs <;> norm_num
  have trans : ∀ x y z, G.dist x y = 3 → G.dist y z = 3 → G.dist x z = 0 ∨ G.dist x z = 3 := by
    intro x y z hxy hyz
    have h1 := none x y z hxy hyz
    have h2 := h.diam x z
    have h4 : G.dist x z ≠ 1 := by
      intro hxz
      have sp := split_four h x y
      rw [h.hc₃ x y hxy] at sp
      have : (univ.filter fun w => G.Adj x w ∧ G.dist w y = 3).card = 0 := by omega
      rw [card_eq_zero, filter_eq_empty_iff] at this
      exact this (mem_univ z) ⟨SimpleGraph.dist_eq_one_iff_adj.mp hxz, by rw [SimpleGraph.dist_comm]; exact hyz⟩
    omega
  have hne : x₀ ≠ y₀ := by rintro rfl; simp at h3
  have con := hp x₀ y₀ hne
  rw [h3] at con
  have all : ∀ z, G.dist x₀ z = 0 ∨ G.dist x₀ z = 3 := by
    intro z
    obtain ⟨w⟩ := con.preconnected z x₀
    have gen : ∀ {u v : V}, (DG G 3).Walk u v → G.dist v u = 0 ∨ G.dist v u = 3 := by
      intro u v w
      induction w with
      | nil => left; simp
      | @cons u m v e w ih =>
        have hum : G.dist m u = 3 := by
          have : G.dist u m = 3 := e.2
          rw [SimpleGraph.dist_comm]; exact this
        rcases ih with h0 | h0
        · obtain rfl := h.conn.dist_eq_zero_iff.mp h0
          right; exact hum
        · exact trans v m u h0 hum
    exact gen w
  obtain ⟨z, hz, hz2⟩ := step_toward h h3
  have := all z
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hz] at this
  omega

lemma big_pow : (2:ℝ) ^ 271 ≤ 7 ^ 100 := by
  calc (2:ℝ) ^ 271 ≤ 2 ^ (14 * 20) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ = (2 ^ 14) ^ 20 := pow_mul _ _ _
    _ ≤ (7 ^ 5) ^ 20 := by gcongr; norm_num
    _ = 7 ^ 100 := by rw [← pow_mul]

/-- **Diameter three.**  A primitive distance-regular graph with `v` vertices and diameter three has a
resolving set with fewer than `42 v ^ 0.49 log v + 1` vertices. -/
theorem metric_dimension_three (hd : IsDistanceRegular G) (hp : IsPrimitive G)
    (hD : ∀ x y, G.dist x y ≤ 3) (hD' : ∃ x y, G.dist x y = 3) :
    ∃ S : Finset V, Resolves G S ∧ (S.card : ℝ) <
      42 * (Fintype.card V : ℝ) ^ ((49 : ℝ) / 100) * Real.log (Fintype.card V) + 1 := by
  obtain ⟨u, w, huw⟩ := hD'
  obtain ⟨i, h1, h2, h3⟩ := exists_largest hd hD huw (m := 2) (by omega)
  have hlog : 0 ≤ Real.log (Fintype.card V) := Real.log_natCast_nonneg _
  obtain ⟨y, hy, -⟩ := exists_between hd.1 (x := u) (y := w) (m := 2) (by omega)
  have q2 := sph_pos hy
  have q3 := sph_pos huw
  have hsum := sph_add_le (G := G) (x := u) (i := 3) (j := 2) (by omega)
  have hv1 : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have key : (sph G i u).card < Fintype.card V ∧
      (Fintype.card V : ℝ) / (Fintype.card V - (sph G i u).card) ≤ 7 * (Fintype.card V : ℝ) ^ ((49 : ℝ) / 100) := by
    rcases (by omega : i = 2 ∨ i = 3) with rfl | rfl
    · have hlt : (sph G 2 u).card < Fintype.card V := by omega
      refine ⟨hlt, ?_⟩
      obtain ⟨hc, p, hpp⟩ := hd
      have H := array_of hc hpp hD
      have B := beats_root H huw (not_antipodal H hp huw)
      change (Fintype.card V) ^ 51 ≤ 2 ^ 271 * (Fintype.card V - (sph G 2 u).card) ^ 100 at B
      obtain ⟨L, hL⟩ : ∃ L, L = Fintype.card V - (sph G 2 u).card := ⟨_, rfl⟩
      have hLr : (Fintype.card V : ℝ) - (sph G 2 u).card = L := by rw [hL, Nat.cast_sub hlt.le]
      rw [← hL] at B
      rw [hLr]
      have hL0 : 0 < L := by omega
      have hL0' : (0:ℝ) < L := by exact_mod_cast hL0
      have B' : (Fintype.card V : ℝ) ^ 51 ≤ 2 ^ 271 * (L:ℝ) ^ 100 := by exact_mod_cast B
      generalize (Fintype.card V : ℝ) = v at *
      have hv0 : 0 < v := by linarith
      refine le_of_pow_le_pow_left₀ (n := 100) (by norm_num) (by positivity) ?_
      rw [div_pow, mul_pow, ← Real.rpow_natCast (v ^ _), ← Real.rpow_mul hv0.le, div_le_iff₀ (by positivity)]
      have e : v ^ ((49:ℝ) / 100 * (100:ℕ)) = v ^ 49 := by
        rw [← Real.rpow_natCast]; congr 1; norm_num
      rw [e]
      calc v ^ 100 = v ^ 49 * v ^ 51 := by rw [← pow_add]
        _ ≤ v ^ 49 * (2 ^ 271 * L ^ 100) := by gcongr
        _ = 2 ^ 271 * (v ^ 49 * L ^ 100) := by ring
        _ ≤ 7 ^ 100 * (v ^ 49 * L ^ 100) := by gcongr; exact big_pow
        _ = _ := by ring
    · have hlt : (sph G 3 u).card < Fintype.card V := by omega
      refine ⟨hlt, ?_⟩
      have a1 := k_root hd 2 huw
      have hR : (0:ℝ) < Fintype.card V - (sph G 3 u).card := by
        have : ((sph G 3 u).card : ℝ) < Fintype.card V := by exact_mod_cast hlt
        linarith
      have a2 : ((sph G 2 u).card : ℝ) ≤ Fintype.card V - (sph G 3 u).card := by
        have : ((sph G 3 u).card : ℝ) + (sph G 2 u).card ≤ Fintype.card V := by exact_mod_cast hsum
        linarith
      have a3 := root_bound (M := (sph G 3 u).card) (R := Fintype.card V - (sph G 3 u).card) (C := 1)
        (i := 2) (m := 3) (by norm_num) (by norm_num) (by exact_mod_cast q3) hR (by norm_num) (by
          rw [one_mul]
          calc ((sph G 3 u).card : ℝ) ^ 2 ≤ ((sph G 2 u).card : ℝ) ^ 3 := by exact_mod_cast a1
            _ ≤ _ := by gcongr)
      have a4 : ((sph G 3 u).card : ℝ) ^ ((1:ℝ) / (3:ℕ)) ≤ (Fintype.card V : ℝ) ^ ((49:ℝ) / 100) := by
        calc _ ≤ (Fintype.card V : ℝ) ^ ((1:ℝ) / (3:ℕ)) := by gcongr
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
      have a5 : (1:ℝ) ≤ (Fintype.card V : ℝ) ^ ((49:ℝ) / 100) := Real.one_le_rpow hv1 (by norm_num)
      have a6 : (Fintype.card V : ℝ) / (Fintype.card V - (sph G 3 u).card) =
          1 + (sph G 3 u).card / (Fintype.card V - (sph G 3 u).card) := by field_simp; ring
      rw [a6]; linarith
  obtain ⟨S, s1, s2⟩ := babai hd hp (d := 3) (by norm_num) hD h3 key.1
  refine ⟨S, s1, s2.trans_le ?_⟩
  have := mul_le_mul_of_nonneg_right key.2 hlog
  push_cast
  linarith

end Half
