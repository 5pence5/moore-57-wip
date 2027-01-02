import Halving.Step

/-!
# Repairing and balancing

`up G X` is the total excess over 38 red neighbours; `up G Xᶜ` is the same for blue.
-/

open Finset

namespace Halving

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def up (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℕ := ∑ w, (p G X w - 38)

lemma p_mono {X Y : Finset V} (h : X ⊆ Y) (w : V) : p G X w ≤ p G Y w :=
  card_le_card (inter_subset_inter_left h)

lemma Q_mono {X Y : Finset V} (h : X ⊆ Y) : Q G Y ≤ Q G X :=
  sum_le_sum fun w _ => q_anti (p_mono h w)

lemma up_mono {X Y : Finset V} (h : X ⊆ Y) : up G X ≤ up G Y :=
  sum_le_sum fun w _ => Nat.sub_le_sub_right (p_mono h w) _

lemma up_pos {X : Finset V} (h : up G X ≠ 0) : ∃ w, 39 ≤ p G X w := by
  by_contra! h'
  exact h (sum_eq_zero fun w _ => by have := h' w; omega)

section
variable (hG : G.IsSRGWith 3250 57 0 1)
include hG

lemma p_compl (X : Finset V) (w : V) : p G Xᶜ w = 57 - p G X w := by
  have h : #(G.neighborFinset w) = 57 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hG.regular w
  unfold p
  have := card_inter_add_card_sdiff (G.neighborFinset w) X
  rw [← sdiff_eq_inter_compl]; omega

lemma p_le (X : Finset V) (w : V) : p G X w ≤ 57 := by
  have h : #(G.neighborFinset w) = 57 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hG.regular w
  exact h ▸ card_le_card inter_subset_left

lemma up_compl_erase {X : Finset V} {u : V} (hu : u ∈ X) (h : ∀ y, G.Adj u y → 20 ≤ p G X y) :
    up G (X.erase u)ᶜ = up G Xᶜ := by
  refine sum_congr rfl fun y _ => ?_
  rw [p_compl hG, p_compl hG, p_erase hu]
  split_ifs with a
  · have := h y a; omega
  · rfl

theorem stage_one (m : ℕ) : ∀ X : Finset V, up G X ≤ m → (Q G X : ℚ) * (43/39)^m < 43000000 →
    ∃ Y ⊆ X, up G Y = 0 ∧ up G Yᶜ = up G Xᶜ ∧ (Q G Y : ℚ) ≤ Q G X * (43/39)^m ∧ #X ≤ #Y + m := by
  induction m with
  | zero => intro X h _; exact ⟨X, Subset.rfl, by omega, rfl, by simp, le_rfl⟩
  | succ m ih =>
    intro X h hQ
    have r1 : (1:ℚ) ≤ (43/39)^m := one_le_pow₀ (by norm_num)
    by_cases h0 : up G X = 0
    · refine ⟨X, Subset.rfl, h0, rfl, ?_, by omega⟩
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    obtain ⟨w, hw⟩ := up_pos h0
    have hQ0 : (Q G X : ℚ) < 39 * 1000000 := by
      rw [pow_succ] at hQ
      have : (Q G X : ℚ) ≤ Q G X * (43/39)^m := le_mul_of_one_le_right (by positivity) r1
      nlinarith
    obtain ⟨u, hu, huw, h20, hr⟩ := repair hG hw (by exact_mod_cast hQ0)
    have hr' : (Q G (X.erase u) : ℚ) ≤ Q G X * (43/39) := by
      have : (39 * Q G (X.erase u) : ℚ) ≤ 43 * Q G X := by exact_mod_cast hr
      linarith
    have hpow : (Q G (X.erase u) : ℚ) * (43/39)^m ≤ Q G X * (43/39)^(m+1) := by
      rw [pow_succ]
      calc _ ≤ (Q G X * (43/39) : ℚ) * (43/39)^m := by gcongr
        _ = _ := by ring
    have hup : up G (X.erase u) < up G X := by
      refine sum_lt_sum (fun y _ => Nat.sub_le_sub_right (p_mono (erase_subset _ _) y) _)
        ⟨w, mem_univ _, ?_⟩
      rw [p_erase hu, ite_eq_left huw]; omega
    obtain ⟨Y, hY, a, b, c, d⟩ := ih (X.erase u) (by omega) (hpow.trans_lt hQ)
    refine ⟨Y, hY.trans (erase_subset _ _), a, b.trans (up_compl_erase hG hu h20),
      c.trans hpow, ?_⟩
    rw [card_erase_of_mem hu] at d; omega

theorem stage_two (t : ℕ) : ∀ X : Finset V, up G X = 0 → up G Xᶜ = 0 → #X = 1625 + t →
    (Q G X : ℚ) * (341/325)^t * 19 < 1625000000 →
    ∃ Y : Finset V, #Y = 1625 ∧ up G Y = 0 ∧ up G Yᶜ = 0 := by
  induction t with
  | zero => intro X a b c _; exact ⟨X, c, a, b⟩
  | succ t ih =>
    intro X a b c hQ
    have r1 : (1:ℚ) ≤ (341/325)^(t+1) := one_le_pow₀ (by norm_num)
    have hQ0 : 19 * (Q G X : ℚ) < 1625 * 1000000 := by
      have : (Q G X : ℚ) ≤ Q G X * (341/325)^(t+1) := le_mul_of_one_le_right (by positivity) r1
      linarith
    obtain ⟨u, hu, h20, hr⟩ := balance (G := G) (X := X) (by omega) (by exact_mod_cast hQ0)
    have hr' : (Q G (X.erase u) : ℚ) ≤ Q G X * (341/325) := by
      have : (325 * Q G (X.erase u) : ℚ) ≤ 341 * Q G X := by exact_mod_cast hr
      linarith
    refine ih (X.erase u) ?_ (by rw [up_compl_erase hG hu h20, b])
      (by rw [card_erase_of_mem hu]; omega) (lt_of_le_of_lt ?_ hQ)
    · have := up_mono (G := G) (erase_subset u X); omega
    · rw [pow_succ]
      calc _ ≤ (Q G X * (341/325) : ℚ) * (341/325)^t * 19 := by gcongr
        _ = _ := by ring

/-- What the starting set must satisfy on one side. -/
def Fine (Q m m' t : ℕ) : Prop :=
  (Q : ℚ) * (43/39)^m < 43000000 ∧ (Q : ℚ) * (43/39)^m * (341/325)^(t+m') * 19 < 1625000000

theorem process {X : Finset V} {t : ℕ} (h1 : #X ≤ 1625 + t) (h2 : #Xᶜ ≤ 1625 + t)
    (f1 : Fine (Q G X) (up G X) (up G Xᶜ) t) (f2 : Fine (Q G Xᶜ) (up G Xᶜ) (up G X) t) :
    ∃ Y : Finset V, #Y = 1625 ∧ up G Y = 0 ∧ up G Yᶜ = 0 := by
  have hV : Fintype.card V = 3250 := hG.card
  obtain ⟨A, hA, a1, a2, a3, a4⟩ := stage_one hG _ X le_rfl f1.1
  obtain ⟨B, hB, b1, b2, b3, b4⟩ := stage_one hG (up G Xᶜ) Aᶜ a2.le (by
    refine lt_of_le_of_lt ?_ f2.1
    have : Q G Aᶜ ≤ Q G Xᶜ := Q_mono (compl_subset_compl.2 hA)
    gcongr)
  rw [compl_compl, a1] at b2
  have hAB : A ⊆ Bᶜ := by rw [← compl_compl A]; exact compl_subset_compl.2 hB
  have c1 := card_compl_add_card A
  have c2 := card_compl_add_card B
  have c3 := card_le_card hA
  have c4 := card_le_card hB
  have c5 := card_compl_add_card X
  have mon : ∀ i j : ℕ, i ≤ j → ((341:ℚ)/325)^i ≤ (341/325)^j :=
    fun i j h => pow_le_pow_right₀ (by norm_num) h
  by_cases h : 1625 ≤ #B
  · refine stage_two hG (#B - 1625) B b1 b2 (by omega) (lt_of_le_of_lt ?_ f2.2)
    have h3 : (Q G B : ℚ) ≤ Q G Xᶜ * (43/39)^(up G Xᶜ) := b3.trans (by
      have : Q G Aᶜ ≤ Q G Xᶜ := Q_mono (compl_subset_compl.2 hA)
      gcongr)
    have h4 := mon (#B - 1625) (t + up G X) (by omega)
    gcongr
  · refine stage_two hG (#Bᶜ - 1625) Bᶜ b2 (by rw [compl_compl, b1]) (by omega)
      (lt_of_le_of_lt ?_ f1.2)
    have h3 : (Q G Bᶜ : ℚ) ≤ Q G X * (43/39)^(up G X) :=
      le_trans (by exact_mod_cast Q_mono hAB) a3
    have h4 := mon (#Bᶜ - 1625) (t + up G Xᶜ) (by omega)
    gcongr

end

/-- The weight of a vertex with `i` red neighbours. -/
def phi (i : ℕ) : ℕ := 19000000 * ((i - 38) + (19 - i)) +
  8 * (q i + q (57 - i) - if 39 ≤ i ∨ i ≤ 18 then 1000000 else 0)

def table (m m' t : ℕ) : Bool :=
  let R := 304000000 - 19000000 * m - 11000000 * m' - 165000 * t^2
  R == 0 || (decide (R * 43^m ≤ 8 * 43000000 * 39^m) &&
    decide (R * 43^m * 341^(t+m') * 19 ≤ 8 * 1625000000 * 39^m * 325^(t+m')))

lemma table_ok : ∀ m < 16, ∀ m' < 28, ∀ t < 45, table m m' t = true := by decide +kernel

lemma fine_of {Q m m' t : ℕ} (h : 19000000 * m + 11000000 * m' + 8 * Q + 165000 * t^2 < 304000000) :
    Fine Q m m' t := by
  have ht : t < 45 := by nlinarith
  have := table_ok m (by omega) m' (by omega) t ht
  unfold table at this
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
  set R := 304000000 - 19000000 * m - 11000000 * m' - 165000 * t^2 with hR
  have hQ : 8 * Q < R := by omega
  rcases this with h0 | ⟨h1, h2⟩
  · omega
  have hQ' : 8 * (Q:ℚ) < R := by exact_mod_cast hQ
  have h1' : (R:ℚ) * 43^m ≤ 8 * 43000000 * 39^m := by exact_mod_cast h1
  have h2' : (R:ℚ) * 43^m * 341^(t+m') * 19 ≤ 8 * 1625000000 * 39^m * 325^(t+m') := by
    exact_mod_cast h2
  constructor
  · have : 8 * (Q:ℚ) * 43^m < 8 * 43000000 * 39^m := lt_of_lt_of_le (by gcongr) h1'
    rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
  · have : 8 * (Q:ℚ) * 43^m * 341^(t+m') * 19 < 8 * 1625000000 * 39^m * 325^(t+m') :=
      lt_of_lt_of_le (by gcongr) h2'
    have e : (Q:ℚ) * (43/39)^m * (341/325)^(t+m') * 19 =
        (Q * 43^m * 341^(t+m') * 19) / (39^m * 325^(t+m')) := by
      rw [div_pow, div_pow]; field_simp
    rw [e, div_lt_iff₀ (by positivity)]
    linarith

lemma phi_ge : ∀ i ≤ 57, 19000000 * (i - 38) + 11000000 * (19 - i) + 8 * q i ≤ phi i := by
  decide +kernel

lemma phi_symm : ∀ i ≤ 57, phi (57 - i) = phi i := by decide +kernel

/-- If the total weight is small, the set can be changed into a good half. -/
theorem good_half (hG : G.IsSRGWith 3250 57 0 1) {X : Finset V} {t : ℕ}
    (h1 : #X ≤ 1625 + t) (h2 : #Xᶜ ≤ 1625 + t)
    (h : ∑ w, phi (p G X w) + 165000 * t^2 < 304000000) :
    ∃ Y : Finset V, #Y = 1625 ∧ ∀ w, 19 ≤ p G Y w ∧ p G Y w ≤ 38 := by
  have key : ∀ Z : Finset V, 19000000 * up G Z + 11000000 * up G Zᶜ + 8 * Q G Z ≤
      ∑ w, phi (p G Z w) := by
    intro Z
    unfold up Q
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    have := phi_ge _ (p_le hG Z w)
    rw [p_compl hG, show 57 - p G Z w - 38 = 19 - p G Z w by omega]; exact this
  have e : ∑ w, phi (p G Xᶜ w) = ∑ w, phi (p G X w) :=
    sum_congr rfl fun w _ => by rw [p_compl hG, phi_symm _ (p_le hG X w)]
  have k1 := key X
  have k2 := key Xᶜ
  rw [e, compl_compl] at k2
  obtain ⟨Y, a, b, c⟩ := process hG h1 h2 (fine_of (by omega)) (fine_of (by omega))
  refine ⟨Y, a, fun w => ?_⟩
  have b' := (sum_eq_zero_iff.1 b) w (mem_univ _)
  have c' := (sum_eq_zero_iff.1 c) w (mem_univ _)
  rw [p_compl hG] at c'
  omega

end Halving
