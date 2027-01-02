/-
Residue conditions modulo a set of primes.
-/
import MolsParity.SvCount

open Finset

namespace MolsParity.Sv

variable (Ω : ∀ p : ℕ, Finset (ZMod p))

/-- `n` lies in the chosen classes modulo every prime of `S`. -/
def hit (S : Finset ℕ) (n : ℕ) : Prop := ∀ p ∈ S, (n : ZMod p) ∈ Ω p

instance (S : Finset ℕ) : DecidablePred (hit Ω S) := fun _ => by unfold hit; infer_instance

noncomputable def ind (S : Finset ℕ) (n : ℕ) : ℝ := if hit Ω S n then 1 else 0

noncomputable def dens (S : Finset ℕ) : ℝ := ∏ p ∈ S, ((Ω p).card : ℝ) / p

variable {Ω}

theorem hit_union (S T : Finset ℕ) (n : ℕ) : hit Ω (S ∪ T) n ↔ hit Ω S n ∧ hit Ω T n := by
  unfold hit; simp only [mem_union]; constructor
  · intro h; exact ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩
  · rintro ⟨h1, h2⟩ p (hp | hp); exacts [h1 p hp, h2 p hp]

theorem ind_union (S T : Finset ℕ) (n : ℕ) : ind Ω (S ∪ T) n = ind Ω S n * ind Ω T n := by
  unfold ind
  by_cases h1 : hit Ω S n <;> by_cases h2 : hit Ω T n <;> simp [h1, h2, hit_union]

theorem ind_empty (n : ℕ) : ind Ω ∅ n = 1 := by simp [ind, hit]

theorem ind_nonneg (S : Finset ℕ) (n : ℕ) : 0 ≤ ind Ω S n := by unfold ind; split <;> norm_num

theorem dens_union {S T : Finset ℕ} (h : Disjoint S T) : dens Ω (S ∪ T) = dens Ω S * dens Ω T :=
  prod_union h

theorem hit_mod {S : Finset ℕ} {m : ℕ} (hm : ∀ p ∈ S, p ∣ m) (n : ℕ) : hit Ω S n ↔ hit Ω S (n % m) := by
  unfold hit
  refine forall₂_congr fun p hp => ?_
  have : ((n % m : ℕ) : ZMod p) = n := by
    obtain ⟨c, hc⟩ := hm p hp
    conv_rhs => rw [← Nat.mod_add_div n m]
    push_cast; rw [hc]; push_cast; simp
  rw [this]

theorem hit_add {S : Finset ℕ} {m : ℕ} (hm : ∀ p ∈ S, p ∣ m) (n : ℕ) : hit Ω S (n + m) ↔ hit Ω S n := by
  rw [hit_mod hm, hit_mod hm n, Nat.add_mod_right]

theorem cnt_one_prime {p : ℕ} (hp : 0 < p) (A : Finset (ZMod p)) :
    cnt (fun n => (n : ZMod p) ∈ A) 0 p = A.card := by
  have : NeZero p := ⟨hp.ne'⟩
  unfold cnt
  simp only [zero_add, ← Finset.range_eq_Ico]
  refine card_bij (fun n _ => (n : ZMod p)) (fun n hn => (mem_filter.1 hn).2) ?_ ?_
  · intro a ha b hb e
    simp only [mem_filter, mem_range] at ha hb
    rw [ZMod.natCast_eq_natCast_iff'] at e
    rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at e
  · intro x hx
    exact ⟨x.val, by simp [ZMod.val_lt, hx], ZMod.natCast_zmod_val x⟩

/-- The Chinese remainder theorem: the number of residues modulo `∏ S` that satisfy all conditions. -/
theorem cnt_hit {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    cnt (hit Ω S) 0 (∏ p ∈ S, p) = ∏ p ∈ S, (Ω p).card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [cnt, prod_empty, zero_add]
    rw [filter_true_of_mem (fun n _ p hp => absurd hp (notMem_empty p))]; simp
  | insert a S ha ih =>
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have hpa : a.Prime := hS a (mem_insert_self a S)
    rw [prod_insert ha, prod_insert ha, ← ih hS', ← cnt_one_prime hpa.pos (Ω a)]
    have hcop : a.Coprime (∏ p ∈ S, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes hpa (hS' p hp)).2 fun h => ha (h ▸ hp)
    have e : (hit Ω (insert a S)) = fun n : ℕ => (n : ZMod a) ∈ Ω a ∧ hit Ω S n := by
      ext n; unfold hit; simp only [mem_insert, forall_eq_or_imp]
    rw [show cnt (hit Ω (insert a S)) 0 (a * ∏ p ∈ S, p) =
      cnt (fun n : ℕ => (n : ZMod a) ∈ Ω a ∧ hit Ω S n) 0 (a * ∏ p ∈ S, p) by unfold cnt; congr 1; exact filter_congr fun n _ => by rw [e]]
    refine cnt_crt hpa.pos (prod_pos fun p hp => (hS' p hp).pos) hcop (fun n => ?_) (hit_mod fun p hp => dvd_prod_of_mem _ hp)
    rw [ZMod.natCast_mod]

theorem sum_ind (S : Finset ℕ) (x L : ℕ) : ∑ n ∈ Ico x (x + L), ind Ω S n = cnt (hit Ω S) x L := by
  unfold ind cnt; rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]

theorem dens_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    dens Ω S = (cnt (hit Ω S) 0 (∏ p ∈ S, p) : ℝ) / (∏ p ∈ S, p : ℕ) := by
  rw [cnt_hit hS, dens, prod_div_distrib]; push_cast; rfl

/-- In any interval the count is its mean value up to the number of classes. -/
theorem count_near {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (x L : ℕ) :
    |∑ n ∈ Ico x (x + L), ind Ω S n - L * dens Ω S| ≤ ∏ p ∈ S, ((Ω p).card : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have h := cnt_near (Q := hit Ω S) (hit_add fun p hp => dvd_prod_of_mem _ hp) hm x L
  rw [cnt_hit hS] at h
  rw [sum_ind, dens_eq hS, cnt_hit hS, mul_div_assoc']
  push_cast at h ⊢
  exact h

/-- Over a full period of a larger set the count is exact. -/
theorem count_exact {S R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) (hSR : S ⊆ R) :
    ∑ n ∈ range (∏ p ∈ R, p), ind Ω S n = (∏ p ∈ R, p : ℕ) * dens Ω S := by
  have hS : ∀ p ∈ S, p.Prime := fun p hp => hR p (hSR hp)
  have hd : (∏ p ∈ S, p) ∣ ∏ p ∈ R, p := prod_dvd_prod_of_subset _ _ _ hSR
  obtain ⟨q, hq⟩ := hd
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  rw [range_eq_Ico, ← zero_add (∏ p ∈ R, p), sum_ind, zero_add, hq, mul_comm,
    cnt_mul (hit_add fun p hp => dvd_prod_of_mem _ hp), dens_eq hS]
  push_cast
  have : (0 : ℝ) < ∏ i ∈ S, (i : ℝ) := prod_pos fun p hp => by exact_mod_cast (hS p hp).pos
  field_simp

end MolsParity.Sv
