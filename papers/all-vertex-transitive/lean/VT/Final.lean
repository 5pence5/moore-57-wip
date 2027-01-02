import VT.Param
import VT.Numbers2

/-! # Every connected vertex-transitive graph of large polylogarithmic degree has a Hamilton cycle -/

open Finset
open scoped Classical

set_option exponentiation.threshold 600
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace VT

open UniformPaths

/-- The theorem with `q` in place of the logarithm. -/
theorem core {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (trans : ∀ x y, ∃ σ ∈ Sym' G G, σ x = y) {d q : ℕ} (hreg : ∀ x, #{y | G.Adj x y} = d)
    (h3 : 3 ≤ Fintype.card V) (hq : 1 ≤ q) (hn : Fintype.card V ≤ 2 ^ q)
    (hd : 2 ^ 474 * (q:ℝ) ^ 33 ≤ d) : G.IsHamiltonian := by
  have : Nonempty V := hG.nonempty
  have hy : (1:ℝ) ≤ q := by exact_mod_cast hq
  have y0 : (0:ℝ) < q := by linarith
  have dr : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd
  have d0 : 0 < d := by exact_mod_cast dr
  have hlog : Real.log (Fintype.card V) ≤ q := by
    have h1 : (Fintype.card V : ℝ) ≤ 2 ^ q := by exact_mod_cast hn
    have h2 : (0:ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    have h4 := Real.log_le_log h2 h1
    rw [Real.log_pow] at h4
    nlinarith [Real.log_two_lt_d9]
  obtain ⟨H, P, M, k, hT⟩ := exists_template trans d0 hreg hy hlog
  have hkd : k ≤ d := by
    obtain ⟨v⟩ := ‹Nonempty V›
    rw [← hT.reg v, ← hreg v]
    exact card_le_card fun y hy => by simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hT.le hy
  have hdk : (d:ℝ) / 16 ≤ k ∧ (d:ℝ) / 16 ≤ #P + #M := by
    obtain ⟨x, hx⟩ := hT.ne
    have key : ∀ S : Finset V, (#{y ∈ S | H.Adj x y} : ℝ) ≤ k ∧ (#{y ∈ S | H.Adj x y} : ℝ) ≤ #S := by
      intro S
      refine ⟨?_, by exact_mod_cast card_filter_le _ _⟩
      rw [← hT.reg x]
      exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ S))
    have p0 : (0:ℝ) ≤ #P := Nat.cast_nonneg _
    have m0 : (0:ℝ) ≤ #M := Nat.cast_nonneg _
    rcases mem_union.1 hx with h | h
    · have := hT.degP x h; exact ⟨this.trans (key M).1, by linarith [(key M).2]⟩
    · have := hT.degM x h; exact ⟨this.trans (key P).1, by linarith [(key P).2]⟩
  have hk : 2 ^ 470 * (q:ℝ) ^ 33 ≤ k := by
    refine le_trans ?_ hdk.1
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans (le_of_eq ?_) hd
    rw [mul_right_comm]; congr 1; norm_num
  have kr : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have k0 : 0 < k := by exact_mod_cast kr
  have hA : (1:ℝ) ≤ 4 * q := by linarith
  obtain ⟨N, g, hN, hg, hc⟩ := pick hT trans hA (num_pick hq hn) (by
    refine le_trans ?_ hdk.2
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans ?_ hd
    have h1 : (q:ℝ) ≤ q ^ 33 := le_self_pow₀ hy (by norm_num)
    calc _ = 2 ^ 12 * (q:ℝ) := by ring
      _ ≤ _ := mul_le_mul (by norm_num) h1 y0.le (by positivity))
  obtain ⟨f, x, m, hS⟩ := setup hT d0 hkd hy hA hg hc
  have trans' : ∀ x y, ∃ σ ∈ Sym' G H, σ x = y := by
    intro x y
    obtain ⟨σ, h1, h2⟩ := trans x y
    exact ⟨σ, ⟨h1.1, hT.inv σ h1⟩, h2⟩
  have n1 : 1 ≤ Fintype.card V := by omega
  have hpr : ((2 * q + 4 : ℕ) : ℝ) ≤ 6 * q := by push_cast; linarith
  have B := fun a b ha hb => big hy hk (a := a) (b := b) ha hb
  -- the rounded numbers
  have t1 : (1:ℝ) ≤ k / (2 ^ 135 * (q:ℝ) ^ 9) := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact B 135 9 (by norm_num) (by norm_num)
  have t2 : (4:ℝ) ≤ k / 2 ^ 23 := by
    rw [le_div_iff₀ (by positivity)]; have := B 25 0 (by norm_num) (by norm_num); linarith
  have t3 : (1:ℝ) ≤ k / (2 ^ 25 * (q:ℝ)) := by
    rw [le_div_iff₀ (by positivity), one_mul]; simpa using B 25 1 (by norm_num) (by norm_num)
  have K1 := floor_half t1
  have K2 := Nat.floor_le (zero_le_one.trans t1)
  have κ1 := floor_half (t := (k:ℝ) / 2 ^ 22) (by linarith)
  have κ2 := Nat.floor_le (a := (k:ℝ) / 2 ^ 22) (by positivity)
  have r1 := floor_half t3
  have r2 := Nat.floor_le (zero_le_one.trans t3)
  set K0 := ⌊(k:ℝ) / (2 ^ 135 * (q:ℝ) ^ 9)⌋₊
  set κ := ⌊(k:ℝ) / 2 ^ 22⌋₊
  set r := ⌊(k:ℝ) / (2 ^ 25 * (q:ℝ))⌋₊
  have κ1' : (k:ℝ) / 2 ^ 23 ≤ κ := by linarith
  have K1' : (k:ℝ) / (2 ^ 136 * (q:ℝ) ^ 9) ≤ K0 := by
    refine le_trans (le_of_eq ?_) K1; field_simp <;> norm_num
  have r1' : (k:ℝ) / (2 ^ 26 * (q:ℝ)) ≤ r := by
    refine le_trans (le_of_eq ?_) r1; field_simp <;> norm_num
  have r2' : (r:ℝ) ≤ k / 2 ^ 25 := r2.trans (by gcongr; linarith)
  have r0 : 0 < r := by
    have : (0:ℝ) < r := lt_of_lt_of_le (by positivity) r1'
    exact_mod_cast this
  have κ0 : 0 < κ := by
    have : (0:ℝ) < κ := by linarith
    exact_mod_cast this
  have e1 : (1:ℝ) / (2 ^ 24 * (q:ℝ) ^ 2) ≤ 1 / 2 ^ 24 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [one_le_pow₀ (n := 2) hy]
  refine sys_ham hG hT.le trans' hS h3 (by rw [Fintype.card_fin]; exact hN) k0 (J := q + 1) (α := k / (2 ^ 24 * q))
    (ρ := 1 / (2 ^ 42 * (q:ℝ) ^ 3)) (δ := 1 / (2 ^ 24 * (q:ℝ) ^ 2)) (by positivity) (by positivity) (by positivity)
    ?x11 (by positivity) ?h1 (by positivity) ?ρ1 (by positivity) ?δ1 ?ν (p := 2 * q + 4) (R := 400 * q) (by omega)
    ?a1 (ε' := 1 / (2 ^ 200 * (q:ℝ) ^ 13)) (ε1 := 1 / (2 ^ 200 * (q:ℝ) ^ 12)) (κ := κ) (c' := 6144 * q) ?κ2 κ0 ?κ3 ?cc
    (num_a2 hq hn hk κ1') (by positivity) ?er ?er1 ?er2 ?n1 ?n2 ?a3 (num_q1 hy hk) (num_q2 hq)
    (n' := 2 ^ 30 * q ^ 3) (K0 := K0) (num_q3 hq hn) ?q4 ?q5 (D := 2 ^ 25 * q ^ 2) (num_q6 hn) ?q7 ?q8
    (r := r) (h := r) (l := 12 * q) (q := q) ?r r0 le_rfl ?hh r0 hn (β := 1 / (2 ^ 160 * (q:ℝ) ^ 11)) (by positivity)
    ?b1 (by omega) ?b2 ?b3 (num_b4 hq hn) ?b5 ?b6
  case x11 => rw [div_lt_one (by positivity)]; linarith
  case h1 =>
    have e : (k:ℝ) / (2 ^ 24 * q) * (1 / (4 * q * k)) = (1 / 2 ^ 26) * (1 / (q:ℝ) ^ 2) := by field_simp <;> norm_num
    have e' : (1 / (1536 * (4 * (q:ℝ)))) ^ 2 = (1 / 6144 ^ 2) * (1 / (q:ℝ) ^ 2) := by field_simp <;> norm_num
    rw [e, e']; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  case ρ1 =>
    rw [div_le_one (by positivity)]; nlinarith [one_le_pow₀ (n := 3) hy]
  case δ1 => exact e1.trans (by norm_num)
  case ν => field_simp <;> ring
  case a1 => simpa only [Fintype.card_fin] using num_a1 hq hn n1 hN
  case κ2 =>
    have : (2:ℝ) * κ ≤ k := by linarith
    exact_mod_cast this
  case κ3 => refine κ2.trans (le_of_eq ?_); field_simp <;> norm_num
  case cc => push_cast; rw [one_div_one_div]; linarith
  case er => simpa only [Fintype.card_fin] using num_er1 hq hn hN
  case er1 =>
    rw [div_le_one (by positivity)]
    have := one_le_pow₀ (n := 12) hy
    calc (1:ℝ) ≤ 2 ^ 200 * 1 := by norm_num
      _ ≤ _ := by gcongr
  case er2 => simpa only [Fintype.card_fin] using num_er2 hq hn hN
  case n1 => simpa only [Nat.cast_mul, Nat.cast_ofNat] using num_n1 hy hk (Nat.cast_nonneg (2 * q + 4)) hpr
  case n2 => exact num_n2 hy hk (Nat.cast_nonneg (2 * q + 4)) hpr
  case a3 => exact num_a3 hn
  case q4 => exact lt_of_le_of_lt hn (Nat.pow_lt_pow_right (by norm_num) (by omega))
  case q5 => simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using num_q5 hy (Nat.cast_nonneg K0) K2
  case q7 => push_cast; refine le_of_eq ?_; field_simp <;> norm_num
  case q8 => 
    have := num_q8 hy hk (Nat.cast_nonneg (2 * q + 4)) hpr
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using this
  case r => refine r2.trans (le_of_eq ?_); field_simp <;> norm_num
  case hh =>
    have : (r:ℝ) + 2 ≤ κ := by linarith
    exact_mod_cast this
  case b1 => simpa only [Nat.cast_mul, Nat.cast_ofNat] using num_b1 hy hk r1' le_rfl
  case b2 => simpa only [Nat.cast_mul, Nat.cast_ofNat] using num_b2 hy hk r1'
  case b3 => simpa only [Nat.cast_mul, Nat.cast_ofNat] using num_b3 hy
  case b5 => simpa only [Fintype.card_fin] using num_b5 hq hn n1 hN
  case b6 => simpa only [Nat.cast_mul, Nat.cast_ofNat] using num_b6 hy hk K1'

end VT

/-- **There is a constant `C` such that every connected vertex-transitive graph on `n` vertices, of degree at least
`C (log n) ^ 33`, has a Hamilton cycle.** -/
theorem vertex_transitive_hamiltonian :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      G.Connected → (∀ x y, ∃ φ : G ≃g G, φ x = y) → G.IsRegularOfDegree d →
      C * Real.log (Fintype.card V) ^ 33 ≤ d → G.IsHamiltonian := by
  refine ⟨2 ^ 474 * 4 ^ 33, by positivity, ?_⟩
  intro V _ _ G _ d hG trans hreg hd
  have : Nonempty V := hG.nonempty
  have hr : ∀ x, #{y | G.Adj x y} = d := by
    intro x
    rw [← hreg x, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext y; simp
  rcases Nat.lt_or_ge (Fintype.card V) 2 with h1 | h2
  · intro h; exact absurd (by have := Fintype.card_pos (α := V); omega) h
  set n := Fintype.card V with hn
  have n2 : (2:ℝ) ≤ n := by exact_mod_cast h2
  have hq : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) h2
  have hnq : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog one_lt_two n
  have hlq : (Nat.clog 2 n : ℝ) ≤ 4 * Real.log n := by
    have h4 : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self 2 h2
    have h5 : ((2:ℝ) ^ (Nat.clog 2 n - 1)) ≤ n := by exact_mod_cast h4.le
    have h6 := Real.log_le_log (by positivity) h5
    have h7 := Real.log_le_log (by norm_num) n2
    rw [Real.log_pow, Nat.cast_sub hq] at h6
    push_cast at h6
    have h8 : (1:ℝ) ≤ Nat.clog 2 n := by exact_mod_cast hq
    nlinarith [Real.log_two_gt_d9]
  have hd' : 2 ^ 474 * (Nat.clog 2 n : ℝ) ^ 33 ≤ d := by
    refine le_trans ?_ hd
    rw [mul_assoc, ← mul_pow]; gcongr
  have h3 : 3 ≤ n := by
    by_contra h
    have h4 : d < n := by
      obtain ⟨v⟩ := ‹Nonempty V›
      rw [← hreg v]; exact G.degree_lt_card_verts v
    have h5 : (d:ℝ) ≤ 2 := by exact_mod_cast (by omega : d ≤ 2)
    have h6 : (1:ℝ) ≤ (Nat.clog 2 n : ℝ) ^ 33 := one_le_pow₀ (by exact_mod_cast hq)
    have h7 : (2:ℝ) ^ 474 * 1 ≤ 2 ^ 474 * (Nat.clog 2 n : ℝ) ^ 33 := by gcongr
    have h8 : (2:ℝ) < 2 ^ 474 * 1 := by norm_num
    linarith
  have := VT.core hG (fun x y => by
    obtain ⟨φ, h⟩ := trans x y
    exact ⟨φ.toEquiv, ⟨fun a b => φ.map_rel_iff, fun a b => φ.map_rel_iff⟩, h⟩) (by intro x; convert hr x) h3 hq hnq hd'
  convert this

#print axioms vertex_transitive_hamiltonian
