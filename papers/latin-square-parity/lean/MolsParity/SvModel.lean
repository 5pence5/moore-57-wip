/-
Expansions of the truncated sums and their mean values.
-/
import MolsParity.SvBon
import MolsParity.SvEst

open Finset

namespace MolsParity.Sv

variable {Ω : ∀ p : ℕ, Finset (ZMod p)}

theorem wt_le (R : Finset ℕ) (m : ℕ) :
    ∑ S ∈ R.powerset.filter (fun S => S.card ≤ m), (2 : ℝ) ^ S.card ≤ (2 * R.card + 1) ^ m := by
  rw [sum_filter, sum_powerset_apply_card (fun k => if k ≤ m then (2 : ℝ) ^ k else 0), add_pow]
  simp only [nsmul_eq_mul, one_pow, mul_one, mul_ite, mul_zero]
  rw [← sum_filter]
  calc ∑ k ∈ (range (R.card + 1)).filter (· ≤ m), (R.card.choose k : ℝ) * 2 ^ k
      ≤ ∑ k ∈ range (m + 1), (R.card.choose k : ℝ) * 2 ^ k := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k; simp only [mem_filter, mem_range]; omega
        · intros; positivity
    _ ≤ ∑ k ∈ range (m + 1), (2 * R.card : ℝ) ^ k * (m.choose k) := by
        refine sum_le_sum fun k hk => ?_
        have h1 : (R.card.choose k : ℝ) ≤ (R.card : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow _ _
        have h2 : (1 : ℝ) ≤ m.choose k := by
          exact_mod_cast Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hk)
        rw [mul_pow]
        calc (R.card.choose k : ℝ) * 2 ^ k ≤ (R.card : ℝ) ^ k * 2 ^ k :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 ^ k * (R.card : ℝ) ^ k * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The mean value of the truncated sum. -/
noncomputable def uμ (Ω : ∀ p : ℕ, Finset (ZMod p)) (R : Finset ℕ) (r : ℕ) : ℝ :=
  ∑ S ∈ R.powerset.filter (fun S => S.card ≤ 2 * r), (-1 : ℝ) ^ S.card * dens Ω S

noncomputable def gg (Ω : ∀ p : ℕ, Finset (ZMod p)) (p : ℕ) : ℝ := ((Ω p).card : ℝ) / p

theorem expU (R : Finset ℕ) (r : ℕ) :
    IsExp Ω (U Ω R r) (uμ Ω R r) ((2 * R.card + 1) ^ (2 * r + 1)) R := by
  refine (IsExp.family _ (fun S => (-1 : ℝ) ^ S.card) (fun S hS => mem_powerset.1 (mem_filter.1 hS).1)).mono ?_
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine le_trans ?_ (wt_le R _)
  apply sum_le_sum_of_subset_of_nonneg
  · intro S hS; simp only [mem_filter] at hS ⊢; exact ⟨hS.1, by omega⟩
  · intros; positivity

theorem expN (R : Finset ℕ) (r : ℕ) :
    IsExp Ω (N Ω R r) (esymm R (gg Ω) (2 * r + 1)) ((2 * R.card + 1) ^ (2 * r + 1)) R := by
  have := IsExp.family (Ω := Ω) (R.powersetCard (2 * r + 1)) (fun _ => 1) (Q := R)
    (fun S hS => (mem_powersetCard.1 hS).1)
  simp only [one_mul, abs_one] at this
  refine this.mono ?_
  refine le_trans ?_ (wt_le R _)
  apply sum_le_sum_of_subset_of_nonneg
  · intro S hS; rw [mem_powersetCard] at hS; simp only [mem_filter, mem_powerset]; exact ⟨hS.1, by omega⟩
  · intros; positivity

/-- The complementary classes. -/
def Ωc (Ω : ∀ p : ℕ, Finset (ZMod p)) (p : ℕ) : Finset (ZMod p) := ((range p).image (Nat.cast : ℕ → ZMod p)) \ Ω p

theorem mem_image_range {p : ℕ} (hp : 0 < p) (x : ZMod p) : x ∈ (range p).image (Nat.cast : ℕ → ZMod p) := by
  have : NeZero p := ⟨hp.ne'⟩
  exact mem_image.2 ⟨x.val, mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

theorem card_Ωc {p : ℕ} (hp : 0 < p) : ((Ωc Ω p).card : ℝ) = p - (Ω p).card := by
  have hsub : Ω p ⊆ (range p).image (Nat.cast : ℕ → ZMod p) := fun x _ => mem_image_range hp x
  have hc : ((range p).image (Nat.cast : ℕ → ZMod p)).card = p := by
    rw [card_image_of_injOn, card_range]
    intro a ha b hb e
    simp only [coe_range, Set.mem_Iio] at ha hb
    have : NeZero p := ⟨hp.ne'⟩
    have := congrArg ZMod.val e
    simp only [ZMod.val_natCast] at this
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  unfold Ωc
  have hle := card_le_card hsub
  rw [hc] at hle
  rw [card_sdiff, inter_eq_left.2 hsub, hc, Nat.cast_sub hle]

theorem f_eq (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (n : ℕ) : f Ω R n = ind (Ωc Ω) R n := by
  unfold f ind hit Ωc
  congr 1
  apply propext
  refine forall₂_congr fun p hp => ?_
  rw [mem_sdiff]
  have := mem_image_range (hR p hp).pos (n : ZMod p)
  tauto

/-- The density of survivors. -/
noncomputable def V (Ω : ∀ p : ℕ, Finset (ZMod p)) (R : Finset ℕ) : ℝ := ∏ p ∈ R, (1 - gg Ω p)

theorem dens_Ωc (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) : dens (Ωc Ω) R = V Ω R := by
  unfold dens V gg
  refine prod_congr rfl fun p hp => ?_
  have hp' : (0 : ℝ) < p := by exact_mod_cast (hR p hp).pos
  rw [card_Ωc (hR p hp).pos]; field_simp

/-- The mean of the truncated sum lies between the survivor density and it plus the first omitted layer. -/
theorem model (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) (r : ℕ) :
    V Ω R ≤ uμ Ω R r ∧ uμ Ω R r ≤ V Ω R + esymm R (gg Ω) (2 * r + 1) := by
  set M := ∏ p ∈ R, p
  have hM : (0 : ℝ) < (M : ℕ) := by exact_mod_cast prod_pos fun p hp => (hR p hp).pos
  have hu := (expU (Ω := Ω) R r).avg hR
  have hn := (expN (Ω := Ω) R r).avg hR
  have hf : ∑ n ∈ range M, f Ω R n = (M : ℕ) * V Ω R := by
    rw [sum_congr rfl fun n _ => f_eq R hR n, count_exact hR (subset_refl R), dens_Ωc R hR]
  have b1 : ∑ n ∈ range M, f Ω R n ≤ ∑ n ∈ range M, U Ω R r n :=
    sum_le_sum fun n _ => (bonf R r n).2.1
  have b2 : ∑ n ∈ range M, U Ω R r n ≤ ∑ n ∈ range M, f Ω R n + ∑ n ∈ range M, N Ω R r n := by
    rw [← sum_add_distrib]; exact sum_le_sum fun n _ => (bonf R r n).2.2.1
  rw [hu, hf] at b1
  rw [hu, hf, hn] at b2
  constructor
  · exact le_of_mul_le_mul_left b1 hM
  · rw [← mul_add] at b2; exact le_of_mul_le_mul_left b2 hM

end MolsParity.Sv
