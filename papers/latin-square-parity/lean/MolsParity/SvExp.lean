/-
Finite expansions in residue conditions, with their mean values and weights.
-/
import MolsParity.SvHit

open Finset

namespace MolsParity.Sv

variable {Ω : ∀ p : ℕ, Finset (ZMod p)}

/-- `F = ∑ aᵢ · ind Sᵢ` with every `Sᵢ ⊆ Q`, mean value `μ` and weight at most `w`. -/
def IsExp (Ω : ∀ p : ℕ, Finset (ZMod p)) (F : ℕ → ℝ) (μ w : ℝ) (Q : Finset ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℝ) (S : ι → Finset ℕ), (∀ i, S i ⊆ Q) ∧
    (∀ n, F n = ∑ i, a i * ind Ω (S i) n) ∧ μ = ∑ i, a i * dens Ω (S i) ∧
    ∑ i, |a i| * 2 ^ (S i).card ≤ w

theorem IsExp.count {F : ℕ → ℝ} {μ w : ℝ} {Q : Finset ℕ} (h : IsExp Ω F μ w Q)
    (hΩ : ∀ p, (Ω p).card ≤ 2) (hQ : ∀ p ∈ Q, p.Prime) (x L : ℕ) :
    |∑ n ∈ Ico x (x + L), F n - L * μ| ≤ w := by
  obtain ⟨ι, _, a, S, hS, hF, hμ, hw⟩ := h
  simp_rw [hF, hμ]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun i _ => ?_) hw)
  rw [← mul_sum, show a i * ∑ n ∈ Ico x (x + L), ind Ω (S i) n - L * (a i * dens Ω (S i)) =
    a i * (∑ n ∈ Ico x (x + L), ind Ω (S i) n - L * dens Ω (S i)) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ((count_near (fun p hp => hQ p (hS i hp)) x L).trans ?_) (abs_nonneg _)
  rw [← prod_const (2 : ℝ)]
  exact Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p _ => by exact_mod_cast hΩ p : ∀ p ∈ S i, ((Ω p).card : ℝ) ≤ 2)

theorem IsExp.avg {F : ℕ → ℝ} {μ w : ℝ} {Q : Finset ℕ} (h : IsExp Ω F μ w Q) (hQ : ∀ p ∈ Q, p.Prime) :
    ∑ n ∈ range (∏ p ∈ Q, p), F n = (∏ p ∈ Q, p : ℕ) * μ := by
  obtain ⟨ι, _, a, S, hS, hF, hμ, hw⟩ := h
  simp_rw [hF, hμ]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, count_exact hQ (hS i)]; ring

theorem IsExp.one : IsExp Ω (fun _ => 1) 1 1 ∅ :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => ∅, fun _ => subset_refl _, fun n => by simp [ind_empty],
    by simp [dens], by simp⟩

theorem IsExp.mul {F G : ℕ → ℝ} {μ ν w v : ℝ} {Q Q' : Finset ℕ} (hF : IsExp Ω F μ w Q) (hG : IsExp Ω G ν v Q')
    (hd : Disjoint Q Q') : IsExp Ω (fun n => F n * G n) (μ * ν) (w * v) (Q ∪ Q') := by
  obtain ⟨ι, _, a, S, hS, hF, hμ, hw⟩ := hF
  obtain ⟨κ, _, b, T, hT, hG, hν, hv⟩ := hG
  refine ⟨ι × κ, inferInstance, fun i => a i.1 * b i.2, fun i => S i.1 ∪ T i.2,
    fun i => union_subset_union (hS _) (hT _), fun n => ?_, ?_, ?_⟩
  · show F n * G n = _
    rw [hF, hG, sum_mul_sum, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [ind_union]; ring
  · rw [hμ, hν, sum_mul_sum, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    rw [dens_union (disjoint_of_subset_left (hS i) (disjoint_of_subset_right (hT k) hd))]; ring
  · have h0 : 0 ≤ ∑ i, |a i| * (2 : ℝ) ^ (S i).card := sum_nonneg fun i _ => by positivity
    have h1 : 0 ≤ ∑ i, |b i| * (2 : ℝ) ^ (T i).card := sum_nonneg fun i _ => by positivity
    refine le_trans ?_ (mul_le_mul hw hv h1 (h0.trans hw))
    rw [sum_mul_sum, ← univ_product_univ, sum_product]
    refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
    rw [abs_mul]
    have : (2 : ℝ) ^ (S i ∪ T k).card ≤ 2 ^ (S i).card * 2 ^ (T k).card := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (card_union_le _ _)
    calc |a i| * |b k| * (2 : ℝ) ^ (S i ∪ T k).card ≤ |a i| * |b k| * (2 ^ (S i).card * 2 ^ (T k).card) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring

theorem IsExp.prod {α : Type*} [DecidableEq α] (s : Finset α) {F : α → ℕ → ℝ} {μ w : α → ℝ}
    {Q : α → Finset ℕ} (h : ∀ j ∈ s, IsExp Ω (F j) (μ j) (w j) (Q j))
    (hd : (s : Set α).PairwiseDisjoint Q) :
    IsExp Ω (fun n => ∏ j ∈ s, F j n) (∏ j ∈ s, μ j) (∏ j ∈ s, w j) (s.biUnion Q) := by
  induction s using Finset.induction_on with
  | empty => simpa using (IsExp.one (Ω := Ω))
  | insert a s ha ih =>
    simp only [prod_insert ha, biUnion_insert]
    refine (h a (mem_insert_self a s)).mul (ih (fun j hj => h j (mem_insert_of_mem hj))
      (hd.subset (by simp))) ?_
    rw [disjoint_biUnion_right]
    intro j hj
    exact hd (by simp) (by simp [hj]) (fun e => ha (e ▸ hj))

/-- A family of sets with coefficients. -/
theorem IsExp.family (𝒮 : Finset (Finset ℕ)) (a : Finset ℕ → ℝ) {Q : Finset ℕ} (h : ∀ S ∈ 𝒮, S ⊆ Q) :
    IsExp Ω (fun n => ∑ S ∈ 𝒮, a S * ind Ω S n) (∑ S ∈ 𝒮, a S * dens Ω S)
      (∑ S ∈ 𝒮, |a S| * 2 ^ S.card) Q :=
  ⟨𝒮, inferInstance, fun S => a S, fun S => S, fun S => h S S.2,
    fun n => (sum_coe_sort 𝒮 (fun S => a S * ind Ω S n)).symm,
    (sum_coe_sort 𝒮 (fun S => a S * dens Ω S)).symm,
    (sum_coe_sort 𝒮 (fun S => |a S| * 2 ^ S.card)).le⟩

theorem IsExp.mono {F : ℕ → ℝ} {μ w w' : ℝ} {Q : Finset ℕ} (h : IsExp Ω F μ w Q) (hw : w ≤ w') :
    IsExp Ω F μ w' Q := by
  obtain ⟨ι, _, a, S, hS, hF, hμ, h'⟩ := h
  exact ⟨ι, inferInstance, a, S, hS, hF, hμ, h'.trans hw⟩

end MolsParity.Sv
