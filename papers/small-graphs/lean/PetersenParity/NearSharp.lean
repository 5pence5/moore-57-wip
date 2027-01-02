import PetersenParity.NearExtremal
import PetersenParity.Polarity
/-! # Three is the best possible: the Petersen graph minus an edge -/
set_option linter.unusedSectionVars false
open Matrix Projectivization
open scoped LinearAlgebra.Projectivization
namespace PetersenParity.Near
theorem minusEdge_deg : ∀ v, (Finset.univ.filter fun w => Polarity.minusEdge.Adj v w).card ≤ 3 := by decide
theorem minusEdge_sum : ∑ v, (Finset.univ.filter fun w => Polarity.minusEdge.Adj v w).card = 28 := by decide
open Finset Classical PetersenParity.Polarity

section
variable (F : Type) [Field F] [Fintype F]

theorem polarity_noFour [Fintype (ℙ F (Fin 3 → F))] : NoFour (graph F) := by
  intro x y a b ne xa ya xb yb
  replace xa := orthogonal_comm.1 xa.2; replace ya := orthogonal_comm.1 ya.2
  replace xb := orthogonal_comm.1 xb.2; replace yb := orthogonal_comm.1 yb.2
  induction x with | h x hx => ?_
  induction y with | h y hy => ?_
  induction a with | h a ha => ?_
  induction b with | h b hb => ?_
  rw [ne_eq, mk_eq_mk_iff_crossProduct_eq_zero] at ne
  rw [orthogonal_mk] at xa ya xb yb
  obtain ⟨p, p0, hp⟩ := prop_cross ne ha xa ya
  obtain ⟨q, q0, hq⟩ := prop_cross ne hb xb yb
  refine (mk_eq_mk_iff' F _ _ ha hb).2 ⟨p⁻¹ * q, ?_⟩
  rw [mul_smul, ← hq, hp, smul_smul, inv_mul_cancel₀ p0, one_smul]

theorem polarity_card [Fintype (ℙ F (Fin 3 → F))] : Fintype.card (ℙ F (Fin 3 → F)) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  have h := Projectivization.card_of_finrank F (Fin 3 → F) (n := 3) (by simp)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  rw [h]; simp [sum_range_succ]; ring

theorem polarity_deg [Fintype (ℙ F (Fin 3 → F))] (x : ℙ F (Fin 3 → F)) : Fintype.card F ≤ deg (graph F) x := by
  have key : Fintype.card F + 1 ≤ (univ.filter fun y => orthogonal x y).card := by
    induction x with | h a ha => ?_
    let f : Module.Dual F (Fin 3 → F) := dotProductBilin F F a
    have hf : f ≠ 0 := fun e => ha (dotProduct_eq_zero a fun w => by have := LinearMap.congr_fun e w; simpa [f] using this)
    have r := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    have r2 : Module.finrank F (LinearMap.ker f) = 2 := by simp at r; omega
    have c := Projectivization.card_of_finrank_two F (LinearMap.ker f) r2
    have : Finite (LinearMap.ker f) := inferInstance
    have : Finite (ℙ F (LinearMap.ker f)) := inferInstance
    have := Fintype.ofFinite (ℙ F (LinearMap.ker f))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at c
    rw [← c, ← card_univ]
    refine card_le_card_of_injOn (Projectivization.map (LinearMap.ker f).subtype (Submodule.injective_subtype _)) ?_ (Projectivization.map_injective _ _).injOn
    intro y _
    induction y with | h y hy => ?_
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    rw [Projectivization.map_mk, orthogonal_mk]
    have := y.2
    rw [LinearMap.mem_ker] at this
    exact this
  have : univ.filter (fun y => orthogonal x y) ⊆ insert x (univ.filter fun y => (graph F).Adj x y) := by
    intro y hy
    rw [mem_insert, mem_filter]
    by_cases e : y = x
    · exact Or.inl e
    · exact Or.inr ⟨mem_univ _, Ne.symm e, (mem_filter.1 hy).2⟩
  have := (card_le_card this).trans (card_insert_le _ _)
  unfold deg; omega
end

/-- The Petersen graph minus an edge has girth five, and any `s` of its points span at most `s + 4` lines. -/
theorem minusEdge_girth : Girth5 minusEdge := by
  constructor <;> decide

theorem d_le {W : Type*} [Fintype W] (H : SimpleGraph W) (S : Finset W) (v : W) : d H S v ≤ deg H v := by
  unfold d deg; exact card_le_card (filter_subset_filter _ (subset_univ S))

theorem minusEdge_four (S : Finset (Fin 10)) : e minusEdge S ≤ S.card + 4 := by
  have g : ∀ v, deg minusEdge v = (@filter _ (fun w => minusEdge.Adj v w) (fun w => inferInstanceAs (Decidable (minusEdge.Adj v w))) univ).card := fun v => by
    unfold deg; congr!
  have h : ∀ v, d minusEdge S v ≤ 3 := fun v => (d_le _ S v).trans ((g v).trans_le (by convert minusEdge_deg v))
  have h1 := two_e (H := minusEdge) S
  have h2 : ∑ v ∈ S, d minusEdge S v ≤ S.card * 3 := by rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun v _ => h v
  by_cases c : S.card ≤ 8
  · omega
  · have h3 : ∑ v ∈ S, d minusEdge S v ≤ ∑ v, deg minusEdge v := (sum_le_sum fun v _ => d_le _ S v).trans (sum_le_sum_of_subset (subset_univ S))
    have h4 : ∑ v, deg minusEdge v = 28 := by simp only [g]; convert minusEdge_sum
    have := card_le_univ S
    simp at this
    have : S.card = 9 ∨ S.card = 10 := by omega
    rcases this with h9 | h10
    · omega
    · omega

/-- `occurs` fails for the Petersen graph minus an edge. -/
theorem sharp {δ : ℝ} (hδ : 0 < δ) (n₀ : ℕ) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), NoFour G ∧ n₀ ≤ Fintype.card V ∧
    (1 / 2 - δ) * (Fintype.card V * √(Fintype.card V)) ≤ G.edgeFinset.card ∧ IsEmpty (minusEdge ↪g G) := by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (n₀ + ⌈1 / (2 * δ)⌉₊)
  have := Fact.mk pp
  have fin : Finite (ℙ (ZMod p) (Fin 3 → ZMod p)) := inferInstance
  have I := Fintype.ofFinite (ℙ (ZMod p) (Fin 3 → ZMod p))
  have c := polarity_card (ZMod p)
  rw [ZMod.card] at c
  refine ⟨_, I, graph (ZMod p), polarity_noFour _, by rw [c]; nlinarith, ?_, no_induced_minusEdge⟩
  have h1 : (Fintype.card (ℙ (ZMod p) (Fin 3 → ZMod p)) : ℝ) * p ≤ 2 * (graph (ZMod p)).edgeFinset.card := by
    rw [← sum_deg]
    have := card_nsmul_le_sum univ (fun x => (deg (graph (ZMod p)) x : ℝ)) p fun x _ => by
      have := polarity_deg (ZMod p) x; rw [ZMod.card] at this; exact_mod_cast this
    rwa [card_univ, nsmul_eq_mul] at this
  have h2 : √(Fintype.card (ℙ (ZMod p) (Fin 3 → ZMod p)) : ℝ) ≤ p + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by rw [c]; push_cast; nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]⟩
  have h3 : 1 ≤ 2 * δ * p := by
    have : 1 / (2 * δ) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_left _ _).trans hp)
    rw [div_le_iff₀ (by positivity)] at this; linarith
  set n : ℝ := ((Fintype.card (ℙ (ZMod p) (Fin 3 → ZMod p)) : ℕ) : ℝ)
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  by_cases q : 1 / 2 - δ ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg q (by positivity)).trans (Nat.cast_nonneg _)
  · push Not at q
    have h4 : (1 / 2 - δ) * √n ≤ p / 2 := (mul_le_mul_of_nonneg_left h2 q.le).trans (by linarith)
    have := mul_le_mul_of_nonneg_left h4 n0
    linarith
end PetersenParity.Near
