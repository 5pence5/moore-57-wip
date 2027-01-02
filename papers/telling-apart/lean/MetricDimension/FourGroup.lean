import MetricDimension.FourStep

/-! The theorem for groups with a large elementary abelian quotient of exponent two. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

section
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem lvl_next {m q0 : ℕ} (H : Rnd G m q0)
    (six : ∀ K : Finset (G × G), K.card ≤ 6 → Win (latinGraph (table G)) m (cl (latinGraph (table G)) K)) (T : Rest)
    (IH : Lvl G m q0 T) : Lvl G m q0 T.next := by
  intro P _ _ _ ρ π hπ cQ c hc Y ⟨d, i, A, sA, hi, hY⟩
  obtain ⟨a, b, A', ab, sA', hA⟩ := sA
  have hπ : Function.Surjective (π : G →+ P × (E4 × T.R)) := hπ
  let π' : G →+ P × (E4 × T.R) := π
  have hA : ∀ x : E4 × T.R, x ∈ A ↔ x.1 = a ∨ (x.1 = b ∧ x.2 ∈ A') := hA
  let δ : E4 := (clas π' d i).2.1
  obtain ⟨S, sS, hS⟩ := T.shift A' sA' (clas π' d i).2.2
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := t_entry d a b ab
  let o : Fin 3 → E4 := fun e => if e = d + 1 then 0 else δ
  have ho : o 0 + o 1 + o 2 = 0 := by
    have : ∀ (δ : E4) (d : Fin 3), (if (0 : Fin 3) = d + 1 then 0 else δ) + (if (1 : Fin 3) = d + 1 then 0 else δ) +
      (if (2 : Fin 3) = d + 1 then 0 else δ) = 0 := by decide
    exact this δ d
  have od : o d = δ := by simp only [o]; rw [if_neg (three_one d).symm]
  have o1 : o (d + 1) = 0 := by simp [o]
  have o2 : o (d + 2) = δ := by
    have : d + 2 ≠ d + 1 := by clear * -; revert d; decide
    simp only [o]; rw [if_neg this]
  have ne : d + 2 ≠ d + 1 := by clear * -; revert d; decide
  refine states H six T IH ρ π' hπ cQ c hc o ho k (by omega) Y (.inr ⟨k.2, fun e => if e = d then {i} else ∅,
    fun e _ => if e = d + 1 then A' else S, fun e => by dsimp only; split_ifs <;> simp, fun e j hj => ?_,
    fun e r => by dsimp only; split_ifs <;> assumption, fun x hx => ?_⟩)
  · dsimp only at hj
    split_ifs at hj with ed
    · rw [mem_singleton.mp hj, ed]
      refine ⟨hi, ?_⟩
      show nm k d (δ + o d) = true
      rw [od, Rot.four.two]; exact k1
    · exact absurd hj (notMem_empty _)
  · rcases hY x hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨d, .inl (by dsimp only; rw [if_pos rfl, h]; exact mem_singleton_self i)⟩
    · refine ⟨d + 1, .inr ⟨h1, ?_⟩⟩
      have h2 : (clas π' (d + 1) (lab (table G) (d + 1) x)).2 ∈ A := h2
      dsimp only
      rw [o1, add_zero, if_pos rfl]
      rcases (hA _).mp h2 with e | ⟨e, r⟩
      · left; rw [e]; exact k2
      · right; rw [e]; exact ⟨k4, r⟩
    · refine ⟨d + 2, .inr ⟨h1, ?_⟩⟩
      have h2 : (clas π' (d + 2) (lab (table G) (d + 2) x)).2 + (clas π' d i).2 ∈ A := h2
      dsimp only
      rw [o2, if_neg ne]
      have h3 := (hA _).mp h2
      have h3 : (clas π' (d + 2) (lab (table G) (d + 2) x)).2.1 + δ = a ∨ ((clas π' (d + 2) (lab (table G) (d + 2) x)).2.1 + δ = b ∧
        (clas π' (d + 2) (lab (table G) (d + 2) x)).2.2 + (clas π' d i).2.2 ∈ A') := h3
      rcases h3 with e | ⟨e, r⟩
      · left; rw [e]; exact k3
      · right; rw [e]; exact ⟨k5, (hS _).mpr r⟩

theorem lvl {m q0 : ℕ} (H : Rnd G m q0)
    (six : ∀ K : Finset (G × G), K.card ≤ 6 → Win (latinGraph (table G)) m (cl (latinGraph (table G)) K)) (n : ℕ) : Lvl G m q0 (levels n) := by
  induction n with
  | zero => exact lvl_nil H six
  | succ n ih => exact lvl_next H six _ ih

theorem win_four {m n : ℕ} (H : Rnd G m (4 ^ (n + 1)))
    (six : ∀ K : Finset (G × G), K.card ≤ 6 → Win (latinGraph (table G)) m (cl (latinGraph (table G)) K))
    (π : G →+ (levels (n + 1)).R) (hπ : Function.Surjective π) : m ∈ probeNumbers (latinGraph (table G)) := by
  let π' : G →+ PUnit.{1} × (E4 × (levels n).R) := (0 : G →+ PUnit.{1}).prod π
  have sπ : Function.Surjective π' := fun ⟨u, y⟩ => by obtain ⟨g, hg⟩ := hπ y; exact ⟨g, Prod.ext rfl hg⟩
  have cQ : Fintype.card (PUnit.{1} × (E4 × (levels n).R)) = 4 ^ (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, card_levels, pow_succ, mul_comm (4 ^ n), Fintype.card_punit, one_mul]; rfl
  exact states H six _ (lvl H six n) Rot.unit π' sπ cQ 0 (by simp) 0 (by simp) 65 (by norm_num) _ (.inl ⟨rfl, fun _ => rfl⟩)

end

/-- **Large quotient of exponent two.** -/
theorem abelian_four {ε : ℝ} (hε : 0 < ε) : ∃ r n0 : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    n0 ≤ Fintype.card G → ∀ π : G →+ (levels r).R, Function.Surjective π →
      ⌊(2 / 3 + ε) * (Fintype.card G : ℝ)⌋₊ ∈ probeNumbers (latinGraph (table G)) := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (1 / ε) (show (1 : ℝ) < 4 by norm_num)
  obtain ⟨n1, h1⟩ := last_abelian hε
  obtain ⟨n2, h2⟩ := round_set (half_pos hε) (4 ^ (r + 1))
  refine ⟨r + 1, max n1 n2, fun G _ _ _ hn π hπ => win_four (fun Q _ _ _ π' sπ cQ B V tr cB => ?_) (win_six fun K cK => ?_) π hπ⟩
  · have := h2 G Q ((le_max_right _ _).trans hn) cQ.le π' sπ B tr.sum tr.inj (by
      rw [cQ]
      have a : (3 * B.card : ℝ) ≤ 2 * (4 ^ (r + 1) : ℕ) + 1 := by exact_mod_cast cB
      have b : (4 : ℝ) ^ r ≤ (4 ^ (r + 1) : ℕ) := by push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have c : 1 ≤ ε * (4 ^ (r + 1) : ℕ) := by
        rw [div_lt_iff₀ hε] at hr; nlinarith
      nlinarith)
    have e1 : 2 * (ε / 2) = ε := by ring
    rw [e1] at this
    refine this.map (fun _ r => r) _ _ (fun d r hr => ?_) fun t ht => ht
    by_contra q
    obtain ⟨t, ht, e⟩ := tr.cov d r q
    exact hr t ht e
  · obtain ⟨P, cP, hP⟩ := h1 G ((le_max_left _ _).trans hn) K cK
    exact ⟨P, Nat.le_floor cP, hP⟩

lemma onto_levels {Q : Type} [AddCommGroup Q] [Fintype Q] (hQ : ∀ x : Q, x + x = 0) {r : ℕ} (h : 4 ^ r ≤ Fintype.card Q) :
    ∃ f : Q →+ (levels r).R, Function.Surjective f := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Module (ZMod 2) Q := AddCommGroup.zmodModule fun x => by rw [two_nsmul]; exact hQ x
  letI : Module (ZMod 2) (levels r).R := AddCommGroup.zmodModule fun x => by rw [two_nsmul]; exact (levels r).rot.two x
  have a := Module.card_eq_pow_finrank (K := ZMod 2) (V := Q)
  have b := Module.card_eq_pow_finrank (K := ZMod 2) (V := (levels r).R)
  rw [card_levels, ZMod.card] at b
  rw [ZMod.card] at a
  have : Module.finrank (ZMod 2) (levels r).R ≤ Module.finrank (ZMod 2) Q := by
    rw [a, b] at h; exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h
  obtain ⟨g, hg⟩ := finrank_le_iff_exists_linearMap.mp this
  obtain ⟨f, hf⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  exact ⟨f.toAddMonoidHom, fun y => ⟨g y, LinearMap.congr_fun hf y⟩⟩

/-- **Groups with a large quotient `(Z/2)^k`.** -/
theorem abelian_two {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Q : Type) [AddCommGroup Q] [Fintype Q], (∀ x : Q, x + x = 0) → N ≤ Fintype.card Q → ∀ π : G →+ Q, Function.Surjective π →
      ⌊(2 / 3 + ε) * (Fintype.card G : ℝ)⌋₊ ∈ probeNumbers (latinGraph (table G)) := by
  obtain ⟨r, n0, h⟩ := abelian_four hε
  refine ⟨max n0 (4 ^ r), fun G _ _ _ Q _ _ hQ hN π hπ => ?_⟩
  obtain ⟨f, hf⟩ := onto_levels hQ ((le_max_right _ _).trans hN)
  exact h G (((le_max_left _ _).trans hN).trans (Fintype.card_le_of_surjective π hπ)) (f.comp π) (hf.comp hπ)

end MetricDimension
