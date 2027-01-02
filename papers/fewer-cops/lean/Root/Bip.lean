import Root.Diam

/-!
# Bipartite graphs of diameter three, when vertices share few neighbours

`C` is a two-colouring. Side `A` is `C = true` and side `B` is `C = false`. The cops with plans start
in `A`; the bound is in terms of the size of `B`.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Root

open Cops Nib

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The number of common neighbours. -/
noncomputable def cn (G : SimpleGraph V) (u v : V) : ℕ :=
  #(univ.filter fun w => G.Adj u w ∧ G.Adj w v)

lemma sum_nb (r : V) : ∑ u ∈ nb G r, #(nb G u) = ∑ q, cn G r q := by
  simp only [nb, cn, card_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  by_cases h : G.Adj r u <;> simp [h]

lemma cn_self (r : V) : cn G r r = #(nb G r) := by
  unfold cn nb; congr 1; ext w; simp [G.adj_comm]

/-- Few vertices of large degree. -/
lemma few_large (L : ℕ) (B : Finset V) (S : Finset V) (hS : ∀ u ∈ S, nb G u ⊆ B)
    (hL : ∀ u v, u ≠ v → cn G u v ≤ L) : ∑ u ∈ S, #(nb G u) ≤ #B + L * #S ^ 2 := by
  have h1 : ∑ u ∈ S, #(nb G u) = ∑ q ∈ B, #(S.filter fun u => G.Adj u q) := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    have h3 : nb G u = B.filter fun q => G.Adj u q := by
      ext q; rw [mem_nb, mem_filter]
      exact ⟨fun h => ⟨hS u hu (mem_nb.2 h), h⟩, fun h => h.2⟩
    rw [h3, card_filter]
  have h2 : ∑ q ∈ B, #(S.filter fun u => G.Adj u q).offDiag ≤ L * #S ^ 2 := by
    have h4 : ∀ q, #(S.filter fun u => G.Adj u q).offDiag
        = ∑ x ∈ S.offDiag, if G.Adj x.1 q ∧ G.Adj q x.2 then 1 else 0 := by
      intro q
      rw [← card_filter]; congr 1; ext x
      simp only [mem_offDiag, mem_filter, G.adj_comm q x.2]; tauto
    rw [sum_congr rfl fun q _ => h4 q, sum_comm]
    calc _ ≤ ∑ x ∈ S.offDiag, L := by
          refine sum_le_sum fun x hx => ?_
          rw [← card_filter]
          exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans
            (hL x.1 x.2 (mem_offDiag.1 hx).2.2)
      _ ≤ _ := by
          rw [sum_const, smul_eq_mul, mul_comm, offDiag_card, sq]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h3 : ∀ m : ℕ, m ≤ 1 + (m * m - m) := by
    intro m; rcases m with _ | _ | m
    · simp
    · simp
    · have : (m + 2) * (m + 2) = (m + 2) + (m + 2) * (m + 1) := by ring
      rw [show m + 1 + 1 = m + 2 from rfl, this, Nat.add_sub_cancel_left]; nlinarith
  rw [h1]
  calc _ ≤ ∑ q ∈ B, (1 + #(S.filter fun u => G.Adj u q).offDiag) := by
        refine sum_le_sum fun q _ => ?_
        rw [offDiag_card]; exact h3 _
    _ = #B + ∑ q ∈ B, #(S.filter fun u => G.Adj u q).offDiag := by
        rw [sum_add_distrib]; simp
    _ ≤ _ := by omega

/-- The random places, and the turn they allow. -/
theorem bip_places {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (L : ℕ) (hL1 : 1 ≤ L) : ∃ κ₀ > (0 : ℝ),
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (C : V → Bool) (s l t : ℝ) (H : Finset V),
      (∀ u v, G.Adj u v → C u ≠ C v) → (∀ u v, u ≠ v → cn G u v ≤ L) →
      1 ≤ s → 1 ≤ l → 1 ≤ t → 2 * l ≤ ε * s → 
      (Fintype.card V : ℝ) ≤ (2 * L + 1) * s ^ 2 →
      (#(univ.filter fun q => C q = false) : ℝ) ≤ s ^ 2 →
      (∀ q, C q = false → (#(nb G q) : ℝ) ≤ 2 * L * s) →
      (∀ u, C u = true → u ∉ H → (#(nb G u) : ℝ) ≤ s * l) →
      (∀ q, C q = false → (∀ u ∈ nb G q, u ∉ H) → s / l ≤ #(nb G q)) →
      (∀ u, C u = true → u ∉ H →
        (1 - ε / 2) * s ≤ #((nb G u).filter fun q => ∀ u ∈ nb G q, u ∉ H)) →
      (2 * L + 1) * s ^ 2 * Real.exp (-(ε ^ 2 / (L * (4 * L * l / s))))
        + (2 * L + 1) * s ^ 2 * Real.exp (2 * (6 * L * l ^ 2) - t) < 1 →
      L * t * (4 * L * l / s) ≤ κ₀ →
      ∃ (K : ℕ) (P : Fin K → V), (K : ℝ) ≤ s + 1 ∧ (∀ i, C (P i) = true) ∧
        ∀ r, C r = false → ∃ f : Fin K → V, (∀ i, Step G (P i) (f i)) ∧
          (#((nb G r).filter fun u => u ∉ H ∧ ∀ i, ¬ G.Adj (f i) u) : ℝ) ≤
            (12 * ε + 4 * (L * t * (4 * L * l / s))) * (2 * L * s) := by
  obtain ⟨κ₀, hκ₀, hturn⟩ := turn hε hε1 L
  refine ⟨κ₀, hκ₀, ?_⟩
  intro V _ G C s l t H hcol hL hs hl ht hεs hV hb hup hM hlow hstar hexp hκ
  have hs0 : 0 < s := by linarith
  have hl0 : 0 < l := by linarith
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  set κ' := L * t * (4 * L * l / s) with hκ'
  have hκ'0 : 0 ≤ κ' := by positivity
  have hma : t * (4 * L * l / s) ≤ κ' := by
    have h0 : 0 ≤ t * (4 * L * l / s) := by positivity
    have h1 : κ' = L * (t * (4 * L * l / s)) := by rw [hκ']; ring
    rw [h1]; nlinarith
  have hmb : L * (4 * L * l / s) ≤ κ' := by
    have h0 : 0 ≤ L * (4 * L * l / s) := by positivity
    have h1 : κ' = t * (L * (4 * L * l / s)) := by rw [hκ']; ring
    rw [h1]; nlinarith
  by_cases hne : ∀ u, C u = true → u ∈ H
  · refine ⟨0, Fin.elim0, by simp; linarith, fun i => i.elim0, fun r hr => ⟨Fin.elim0,
      fun i => i.elim0, ?_⟩⟩
    rw [filter_eq_empty_iff.2]
    · simp; positivity
    · intro u hu h
      refine h.1 (hne u ?_)
      have := hcol _ _ (mem_nb.1 hu)
      rw [hr] at this
      cases h2 : C u
      · exact absurd h2.symm this
      · rfl
  push Not at hne
  obtain ⟨u₀, hu₀, hu₀H⟩ := hne
  -- the good vertices of `B`
  let Bs : Finset V := univ.filter fun q => C q = false ∧ ∀ u ∈ nb G q, u ∉ H
  have hBs : ∀ q, q ∈ Bs ↔ C q = false ∧ ∀ u ∈ nb G q, u ∉ H := fun q => by simp [Bs]
  let Pos := {p : V // C p = true ∧ p ∉ H}
  let N : V → Finset V := fun u => (nb G u).filter fun q => ∀ u ∈ nb G q, u ∉ H
  have hN : ∀ u, C u = true → ∀ q, q ∈ N u ↔ G.Adj u q ∧ q ∈ Bs := by
    intro u hu q
    simp only [N, mem_filter, mem_nb, hBs]
    refine ⟨fun h => ⟨h.1, ?_, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    have := hcol _ _ h.1
    rw [hu] at this
    cases h2 : C q
    · rfl
    · exact absurd h2.symm this
  have hNl : ∀ p : Pos, s / 2 ≤ #(N p) := by
    intro p
    refine le_trans ?_ (hstar p p.2.1 p.2.2)
    nlinarith
  have hdq : ∀ q ∈ Bs, s / l ≤ #(nb G q) := fun q hq => hlow q ((hBs q).1 hq).1 ((hBs q).1 hq).2
  have hsl : 0 < s / l := by positivity
  have hdq0 : ∀ q ∈ Bs, (0 : ℝ) < #(nb G q) := fun q hq => hsl.trans_le (hdq q hq)
  set n : ℝ := ((#Bs : ℕ) : ℝ) with hnd
  have hnl : s / 2 ≤ n := by
    refine (hNl ⟨u₀, hu₀, hu₀H⟩).trans ?_
    exact Nat.cast_le.2 (card_le_card fun q hq => ((hN u₀ hu₀ q).1 hq).2)
  have hn0 : 0 < n := by linarith
  have hnu : n ≤ s ^ 2 := by
    refine le_trans ?_ hb
    exact Nat.cast_le.2 (card_le_card fun q hq => by
      rw [mem_filter]; exact ⟨mem_univ _, ((hBs q).1 hq).1⟩)
  let D : V → ℝ := fun p => ∑ q ∈ N p, (1 : ℝ) / #(nb G q)
  have hDl : ∀ p : Pos, 1 / (4 * L) ≤ D p := by
    intro p
    calc 1 / (4 * (L : ℝ)) = s / 2 * (1 / (2 * L * s)) := by field_simp; norm_num
      _ ≤ #(N p) * (1 / (2 * L * s)) := by gcongr; exact hNl p
      _ = ∑ q ∈ N p, 1 / (2 * L * s) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun q hq => by
          have h := ((hN p p.2.1 q).1 hq).2
          exact one_div_le_one_div_of_le (hdq0 q h) (hup q ((hBs q).1 h).1)
  have hDu : ∀ p : Pos, D p ≤ l ^ 2 := by
    intro p
    calc D p ≤ ∑ q ∈ N p, 1 / (s / l) := sum_le_sum fun q hq =>
          one_div_le_one_div_of_le hsl (hdq q ((hN p p.2.1 q).1 hq).2)
      _ = #(N p) * (1 / (s / l)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ s * l * (1 / (s / l)) := by
          gcongr
          refine le_trans ?_ (hM p p.2.1 p.2.2)
          exact_mod_cast card_le_card (filter_subset _ _)
      _ = _ := by field_simp
  have hD0 : ∀ p : Pos, 0 < D p := fun p => lt_of_lt_of_le (by positivity) (hDl p)
  let π : Pos → ℝ := fun p => D p / n
  let κ : V → V → ℝ := fun p q => if q ∈ N p then (1 / #(nb G q)) / D p else 0
  have hπ0 : ∀ p, 0 ≤ π p := fun p => div_nonneg (hD0 p).le hn0.le
  have hκ0 : ∀ (p : Pos) q, 0 ≤ κ p q := by
    intro p q; simp only [κ]; split_ifs
    · have := hD0 p; positivity
    · rfl
  have hκ1 : ∀ p : Pos, ∑ q, κ p q = 1 := by
    intro p
    simp only [κ]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
    exact div_self (hD0 p).ne'
  have hκu : ∀ (p : Pos) q, κ p q ≤ 4 * L * l / s := by
    intro p q; simp only [κ]; split_ifs with h
    · rw [div_le_iff₀ (hD0 p)]
      calc 1 / (#(nb G q) : ℝ) ≤ 1 / (s / l) :=
            one_div_le_one_div_of_le hsl (hdq q ((hN p p.2.1 q).1 h).2)
        _ = 4 * L * l / s * (1 / (4 * L)) := by field_simp
        _ ≤ _ := by gcongr; exact hDl p
    · positivity
  have hπκ : ∀ (p : Pos) q, π p * κ p q =
      if q ∈ N p then 1 / (n * #(nb G q)) else 0 := by
    intro p q; simp only [π, κ]; split_ifs with h
    · have := (hD0 p).ne'; have := (hdq0 q ((hN p p.2.1 q).1 h).2).ne'; field_simp
    · simp
  -- sums over positions near `q`
  have hpos : ∀ q ∈ Bs, ∀ u, (#(univ.filter fun p : Pos => p.1 ≠ u ∧ q ∈ N p) : ℕ)
      = #((nb G q).erase u) := by
    intro q hq u
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext p
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
      mem_erase, mem_nb]
    constructor
    · rintro ⟨p', ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, ((hN p' p'.2.1 q).1 h2).1.symm⟩
    · rintro ⟨h1, h2⟩
      have h3 : C p = true := by
        have h4 := hcol _ _ h2
        rw [((hBs q).1 hq).1] at h4
        cases h5 : C p
        · exact absurd h5.symm h4
        · rfl
      refine ⟨⟨p, h3, ((hBs q).1 hq).2 p (mem_nb.2 h2)⟩, ⟨h1, ?_⟩, rfl⟩
      exact (hN p h3 q).2 ⟨h2.symm, hq⟩
  have hpos' : ∀ q ∈ Bs, (#(univ.filter fun p : Pos => q ∈ N p) : ℕ) = #(nb G q) := by
    intro q hq
    have h1 := hpos q hq q
    have h2 : (nb G q).erase q = nb G q := erase_eq_of_notMem (by simp [mem_nb])
    rw [h2] at h1; rw [← h1]; congr 1; ext p
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨fun h3 => ?_, h⟩, fun h => h.2⟩
    have h4 := ((hN p p.2.1 q).1 h).1
    rw [h3] at h4; exact G.loopless.irrefl _ h4
  have hnot : ∀ q ∉ Bs, ∀ p : Pos, q ∉ N p := fun q hq p h => hq ((hN p p.2.1 q).1 h).2
  have hπ1 : ∑ p, π p = 1 := by
    have : ∀ p, π p = ∑ q, π p * κ p q := fun p => by rw [← mul_sum, hκ1, mul_one]
    rw [sum_congr rfl fun p _ => this p, sum_comm]
    have h2 : ∀ q, ∑ p, π p * κ p q = if q ∈ Bs then 1 / n else 0 := by
      intro q
      simp only [hπκ]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      split_ifs with h
      · rw [hpos' q h]; have := (hdq0 q h).ne'; field_simp
      · rw [filter_eq_empty_iff.2 fun p _ => hnot q h p]; simp
    rw [sum_congr rfl fun q _ => h2 q, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
      nsmul_eq_mul, ← hnd]
    field_simp
  set K := ⌈n / s⌉₊ with hKd
  have hKs : n / s ≤ K := Nat.le_ceil _
  have hKs1 : (K : ℝ) ≤ n / s + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK0 : 0 < K := Nat.ceil_pos.2 (by positivity)
  have hKfin : (K : ℝ) ≤ s + 1 := by
    have : n / s ≤ s := by rw [div_le_iff₀ hs0]; nlinarith
    linarith
  let X : V → Pos → ℝ := fun u p =>
    if p.1 ≠ u then ∑ q, (if G.Adj q u then κ p q else 0) else 0
  have hXc : ∀ u p, X u p ≤ L * (4 * L * l / s) := by
    intro u p; simp only [X]; split_ifs with h
    · have h2 : ∀ q, (if G.Adj q u then κ p q else 0)
          = if G.Adj p q ∧ G.Adj q u then κ p q else 0 := by
        intro q
        by_cases h3 : G.Adj p q
        · simp [h3]
        · have : q ∉ N p := fun h' => h3 ((hN p p.2.1 q).1 h').1
          simp [h3, κ, this]
      rw [sum_congr rfl fun q _ => h2 q]
      exact sum_ite_le_card (fun q _ => hκu p q) (hL p u h) (by positivity)
    · positivity
  have hX0 : ∀ u p, 0 ≤ X u p := by
    intro u p; simp only [X]; split_ifs
    · exact sum_nonneg fun q _ => by split_ifs <;> [exact hκ0 _ _; rfl]
    · rfl
  have hμ : ∀ u ∈ univ.filter (fun u => C u = true ∧ u ∉ H), 1 - ε ≤ K * ∑ p, π p * X u p := by
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    have h2 : ∑ q ∈ N u, (#(nb G q) - 1) * (1 / (n * #(nb G q))) ≤ ∑ p, π p * X u p := by
      have h3 : ∀ p : Pos, ∑ q ∈ N u, (if p.1 ≠ u ∧ q ∈ N p then 1 / (n * (#(nb G q) : ℝ)) else 0)
          ≤ π p * X u p := by
        intro p
        simp only [X]
        by_cases h : p.1 = u
        · simp [h]
        · rw [ite_eq_left h, mul_sum]
          refine (sum_le_sum fun q hq => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ (N u))
            fun q _ _ => mul_nonneg (hπ0 p) (by split_ifs <;> [exact hκ0 _ _; rfl]))
          have h4 : G.Adj q u := ((hN u hu.1 q).1 hq).1.symm
          rw [ite_eq_left h4, hπκ]; simp [h]
      refine le_trans (le_of_eq ?_) (sum_le_sum fun p _ => h3 p)
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      have h6 := (hN u hu.1 q).1 hq
      have h5 : u ∈ nb G q := mem_nb.2 h6.1.symm
      rw [← sum_filter, sum_const, nsmul_eq_mul, hpos q h6.2 u, card_erase_of_mem h5,
        Nat.cast_sub (card_pos.2 ⟨u, h5⟩)]
      simp
    have h7 : (0 : ℝ) ≤ (1 - ε / 2) / n := div_nonneg (by linarith) hn0.le
    have h6 : (1 - ε / 2) * s * ((1 - ε / 2) / n) ≤ ∑ p, π p * X u p := by
      refine le_trans ?_ h2
      calc _ ≤ #(N u) * ((1 - ε / 2) / n) := by gcongr; exact hstar u hu.1 hu.2
        _ = ∑ q ∈ N u, (1 - ε / 2) / n := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            refine sum_le_sum fun q hq => ?_
            have h6 := ((hN u hu.1 q).1 hq).2
            have h7 := hdq0 q h6
            have h8 : 1 ≤ ε / 2 * #(nb G q) := by
              have h10 : 1 ≤ ε / 2 * (s / l) := by
                rw [← mul_div_assoc, le_div_iff₀ hl0]; linarith
              exact h10.trans (by gcongr; exact hdq q h6)
            rw [div_le_iff₀ hn0]
            have h9 : ((#(nb G q) : ℝ) - 1) * (1 / (n * #(nb G q))) * n
                = (#(nb G q) - 1) / #(nb G q) := by field_simp
            rw [h9, le_div_iff₀ h7]; linarith
    calc 1 - ε ≤ (1 - ε / 2) * (1 - ε / 2) := by nlinarith
      _ = n / s * ((1 - ε / 2) * s * ((1 - ε / 2) / n)) := by field_simp
      _ ≤ K * ((1 - ε / 2) * s * ((1 - ε / 2) / n)) := by
          have : 0 ≤ (1 - ε / 2) * s * ((1 - ε / 2) / n) :=
            mul_nonneg (mul_nonneg (by linarith) hs0.le) h7
          gcongr
      _ ≤ _ := by gcongr
  have hB : ∀ q, K * (∑ p : Pos, π p * if C q = false ∧ G.Adj p q then 1 else 0)
      ≤ 6 * L * l ^ 2 := by
    intro q
    have h2 : ∑ p : Pos, π p * (if C q = false ∧ G.Adj p q then (1 : ℝ) else 0)
        ≤ 2 * L * s * (l ^ 2 / n) := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      by_cases hq : C q = false
      · calc _ ≤ ∑ p ∈ univ.filter (fun p : Pos => C q = false ∧ G.Adj p q), l ^ 2 / n :=
              sum_le_sum fun p _ => by simp only [π]; gcongr; exact hDu p
          _ = #(univ.filter (fun p : Pos => C q = false ∧ G.Adj p q)) * (l ^ 2 / n) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := by
              gcongr
              refine le_trans ?_ (hup q hq)
              rw [← card_map (Function.Embedding.subtype _)]
              exact_mod_cast card_le_card fun p hp => by
                simp only [mem_map, mem_filter, mem_univ, true_and,
                  Function.Embedding.subtype_apply] at hp
                obtain ⟨p', h1, rfl⟩ := hp
                exact mem_nb.2 h1.2.symm
      · simp [hq]; positivity
    have h3 : 0 ≤ 2 * L * s * (l ^ 2 / n) := by positivity
    calc _ ≤ (n / s + 1) * (2 * L * s * (l ^ 2 / n)) := by
          gcongr
      _ = 2 * L * l ^ 2 + 2 * L * l ^ 2 * (s / n) := by field_simp
      _ ≤ 2 * L * l ^ 2 + 2 * L * l ^ 2 * 2 := by
          gcongr; rw [div_le_iff₀ hn0]; linarith
      _ = _ := by ring
  obtain ⟨P, hP1, hP2⟩ := places π hπ0 hπ1 K hK0 (univ.filter fun u => C u = true ∧ u ∉ H) X
    (L * (4 * L * l / s)) ε (6 * L * l ^ 2) t (by positivity) hε (by linarith) hX0 hXc hμ
    (fun q p => C q = false ∧ G.Adj p q) (fun q => by convert hB q) (by
      refine lt_of_le_of_lt ?_ hexp
      gcongr)
  refine ⟨K, fun i => (P i).1, hKfin, fun i => (P i).2.1, fun r hr => ?_⟩
  have hside : ∀ u, G.Adj r u → C u = true := by
    intro u hu
    have := hcol _ _ hu
    rw [hr] at this
    cases h2 : C u
    · exact absurd h2.symm this
    · rfl
  have hκadj : ∀ i q, κ (P i) q ≠ 0 → G.Adj (P i) q ∧ C q = false := by
    intro i q h
    have h2 : q ∈ N (P i) := by by_contra h2; exact h (by simp [κ, h2])
    have h3 := (hN _ (P i).2.1 q).1 h2
    exact ⟨h3.1, ((hBs q).1 h3.2).1⟩
  have hcount : ∀ q, ∑ i, κ (P i) q ≤ t * (4 * L * l / s) := by
    intro q
    calc _ ≤ ∑ i, (if C q = false ∧ G.Adj (P i) q then 4 * L * l / s else 0) := by
          refine sum_le_sum fun i _ => ?_
          split_ifs with h
          · exact hκu _ _
          · by_contra h2
            have h3 : κ (P i) q ≠ 0 := by intro h4; rw [h4] at h2; exact h2 le_rfl
            exact h ⟨(hκadj i q h3).2, (hκadj i q h3).1⟩
      _ = #(univ.filter fun i => C q = false ∧ G.Adj (P i) q) * (4 * L * l / s) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr; convert hP2 q
  set Xr := (nb G r).filter fun u => u ∉ H with hXr
  have hXr' : ∀ u ∈ Xr, G.Adj r u ∧ C u = true ∧ u ∉ H := by
    intro u hu; rw [hXr, mem_filter, mem_nb] at hu; exact ⟨hu.1, hside u hu.1, hu.2⟩
  obtain ⟨f, hf1, hf2⟩ := hturn V G K (fun i => (P i).1) (fun i q => κ (P i) q) Xr (fun q => q ≠ r)
    (3 * ε + κ') κ' hκ (by positivity) hκ'0 (fun i q => hκ0 _ _) (fun i => hκ1 _)
    (fun i q h => (hκadj i q h).1)
    (fun q hq => by
      refine (card_le_card fun u hu => ?_).trans (hL r q (Ne.symm hq))
      rw [mem_filter] at hu
      simp [(hXr' u hu.1).1, hu.2.symm])
    (fun u hu => by
      have h2 : ∀ i, X u (P i) - κ (P i) r ≤
          ∑ q, if (P i).1 ≠ u ∧ q ≠ r ∧ G.Adj q u then κ (P i) q else 0 := by
        intro i
        by_cases h : (P i).1 = u
        · simp only [X, h, ne_eq, not_true_eq_false, ite_false, false_and, sum_const_zero]
          have := hκ0 (P i) r
          rw [h] at this; linarith
        · simp only [X]
          rw [ite_eq_left h, ← sum_erase_add _ _ (mem_univ r), ← sum_erase_add _ _ (mem_univ r)]
          have h3 : ∑ q ∈ univ.erase r, (if (P i).1 ≠ u ∧ q ≠ r ∧ G.Adj q u then κ (P i) q else 0)
              = ∑ q ∈ univ.erase r, if G.Adj q u then κ (P i) q else 0 :=
            sum_congr rfl fun q hq => by simp [h, ne_of_mem_erase hq]
          rw [h3]
          have h4 : (if G.Adj r u then κ (P i) r else 0) ≤ κ (P i) r := by
            split_ifs <;> [rfl; exact hκ0 _ _]
          simp only [ne_eq, not_true_eq_false, false_and, and_false, ite_false]
          linarith
      refine le_trans ?_ ((sum_le_sum fun i _ => h2 i).trans (le_of_eq (by congr!)))
      rw [sum_sub_distrib]
      have h3 : ∑ i, κ (P i) r ≤ κ' := (hcount r).trans hma
      have := hP1 u (by simpa using (hXr' u hu).2)
      linarith)
    (fun i u _ h => by
      have h2 := hXc u (P i)
      simp only [X] at h2
      rw [ite_eq_left h] at h2
      exact h2.trans hmb)
    (fun u _ v _ huv => by
      rw [sum_comm]
      have h2 : ∀ q, ∑ i, (if G.Adj q u ∧ G.Adj q v then κ (P i) q else 0)
          = if G.Adj u q ∧ G.Adj q v then ∑ i, κ (P i) q else 0 := by
        intro q
        by_cases h : G.Adj q u ∧ G.Adj q v
        · rw [ite_eq_left ⟨h.1.symm, h.2⟩]; simp [h]
        · rw [ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2⟩)]; simp [h]
      rw [sum_congr rfl fun q _ => h2 q, hκ', mul_assoc]
      exact sum_ite_le_card (fun q _ => hcount q) (hL u v huv) (by positivity))
  refine ⟨f, hf1, ?_⟩
  have h1 : (nb G r).filter (fun u => u ∉ H ∧ ∀ i, ¬ G.Adj (f i) u)
      = Xr.filter fun u => ∀ i, ¬ G.Adj (f i) u := by rw [hXr, filter_filter]
  rw [h1]
  refine hf2.trans ?_
  have h5 : 6 * ε + 2 * (3 * ε + κ' + κ') = 12 * ε + 4 * κ' := by ring
  rw [h5]
  gcongr
  refine le_trans ?_ (hup r hr)
  exact_mod_cast card_le_card (filter_subset _ _)

end Root
