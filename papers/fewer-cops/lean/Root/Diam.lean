import Root.Place

/-!
# Square root of `n` cops at diameter two, when vertices share few neighbours
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

namespace Root

open Cops Nib

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- The neighbours of `v`. -/
noncomputable def nb (G : SimpleGraph V) (v : V) : Finset V := univ.filter fun u => G.Adj v u

lemma mem_nb {u v : V} : u ∈ nb G v ↔ G.Adj v u := by simp [nb]

lemma copsWin_of_index {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ} (hk : Fintype.card ι ≤ k)
    (c : ι → V) (h : ∀ r, Win G c r) : CopsWin G k := by
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin k) := by
    rw [Function.Embedding.nonempty_iff_card_le]; simpa using hk
  have hs : Function.Surjective (Function.invFun e) := Function.invFun_surjective e.injective
  exact ⟨c ∘ Function.invFun e, fun r => (h r).reindex _ hs⟩

/-- Cops on all neighbours of one vertex win at once. -/
lemma win_small (hG : G.Connected) (hcom : ∀ u v, ∃ w, Step G u w ∧ Step G w v) (v : V)
    (h1 : 1 < Fintype.card V) {k : ℕ} (hk : #(nb G v) ≤ k) : CopsWin G k := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 h1
  obtain ⟨x, hx⟩ := hG.preconnected.exists_adj_of_nontrivial v
  have : Nonempty (nb G v) := ⟨⟨x, mem_nb.2 hx⟩⟩
  refine copsWin_of_index (ι := nb G v) (by simpa using hk) (fun y => y.1) fun r => ?_
  obtain ⟨w, h2, h3⟩ := hcom v r
  rcases h2 with rfl | h2
  · rcases h3 with rfl | h3
    · exact Win.capture _ _ ⟨x, mem_nb.2 hx⟩ (Or.inr hx.symm)
    · exact Win.capture _ _ ⟨r, mem_nb.2 h3⟩ (Or.inl rfl)
  · exact Win.capture _ _ ⟨w, mem_nb.2 h2⟩ h3

lemma sum_ite_le_card {f : V → ℝ} {p : V → Prop} [DecidablePred p] {a : ℝ} (h : ∀ q, p q → f q ≤ a) {m : ℕ}
    (hm : #(univ.filter p) ≤ m) (ha : 0 ≤ a) : ∑ q, (if p q then f q else 0) ≤ m * a := by
  rw [← sum_filter]
  calc _ ≤ ∑ q ∈ univ.filter p, a := sum_le_sum fun q hq => h q (mem_filter.1 hq).2
    _ = #(univ.filter p) * a := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) ha

/-- Degrees are at most `2 L s` when all are at least `s`. -/
lemma deg_upper (L : ℕ) (hL : ∀ u v, u ≠ v → #(univ.filter fun w => G.Adj u w ∧ G.Adj w v) ≤ L)
    {s : ℝ} (hs : 2 ≤ s) (hsn : (Fintype.card V : ℝ) = s ^ 2) (hd : ∀ v, s ≤ #(nb G v)) (r : V) :
    (#(nb G r) : ℝ) ≤ 2 * L * s := by
  have h1 : (#(nb G r) : ℝ) * s ≤ ∑ u ∈ nb G r, (#(nb G u) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun u _ => hd u
  have h2 : ∑ u ∈ nb G r, #(nb G u) = ∑ q, #(univ.filter fun w => G.Adj r w ∧ G.Adj w q) := by
    simp only [nb, card_filter, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    by_cases h : G.Adj r u <;> simp [h]
  have h3 : ∑ q, #(univ.filter fun w => G.Adj r w ∧ G.Adj w q) ≤ #(nb G r) + Fintype.card V * L := by
    rw [← sum_erase_add _ _ (mem_univ r), add_comm]
    refine add_le_add (card_le_card fun w hw => ?_) ?_
    · rw [mem_nb]; exact (mem_filter.1 hw).2.1
    · refine (sum_le_sum fun q hq => hL r q (ne_of_mem_erase hq).symm).trans ?_
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_univ _)
  have h4 : ∑ u ∈ nb G r, (#(nb G u) : ℝ) ≤ #(nb G r) + s ^ 2 * L := by
    rw [← hsn]; exact_mod_cast h2 ▸ h3
  have h5 : (0 : ℝ) ≤ #(nb G r) := Nat.cast_nonneg _
  have h6 : (#(nb G r) : ℝ) * (s / 2) ≤ s ^ 2 * L := by nlinarith
  nlinarith

/-- The finite statement. `κ₀` comes from the covering theorem. -/
theorem finite {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (L : ℕ) (hL1 : 1 ≤ L) : ∃ κ₀ > (0 : ℝ),
    ∀ (V : Type*) [Fintype V] (G : SimpleGraph V) (s t : ℝ),
      (∀ u v, ∃ w, Step G u w ∧ Step G w v) →
      (∀ u v, u ≠ v → #(univ.filter fun w => G.Adj u w ∧ G.Adj w v) ≤ L) →
      (Fintype.card V : ℝ) = s ^ 2 → 2 ≤ s → 1 ≤ ε * s → 1 ≤ t → (∀ v, s ≤ #(nb G v)) →
      s ^ 2 * Real.exp (-(ε ^ 2 / (L * (2 * L / s)))) + s ^ 2 * Real.exp (2 * (8 * L ^ 2) - t) < 1 →
      L * t * (2 * L / s) ≤ κ₀ →
      ∀ k : ℕ, s + 3 + ((12 * ε + 4 * (L * t * (2 * L / s))) * (2 * L * s)) ≤ k → CopsWin G k := by
  obtain ⟨κ₀, hκ₀, hturn⟩ := turn hε hε1 L
  refine ⟨κ₀, hκ₀, ?_⟩
  intro V _ G s t hcom hL hn hs hεs ht hd hexp hκ k hk
  have hs0 : 0 < s := by linarith
  have hL0 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hup := deg_upper L hL hs hn hd
  have hdp : ∀ v, (0 : ℝ) < #(nb G v) := fun v => hs0.trans_le (hd v)
  have hn0 : (0 : ℝ) < Fintype.card V := by rw [hn]; positivity
  have : Nonempty V := Fintype.card_pos_iff.1 (by exact_mod_cast hn0)
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hnd
  -- the distribution
  let D : V → ℝ := fun p => ∑ q ∈ nb G p, (1 : ℝ) / #(nb G q)
  have hDl : ∀ p, #(nb G p) * (1 / (2 * L * s)) ≤ D p := by
    intro p
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun q _ => one_div_le_one_div_of_le (hdp q) (hup q)
  have hDu : ∀ p, D p ≤ #(nb G p) * (1 / s) := by
    intro p
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun q _ => one_div_le_one_div_of_le hs0 (hd q)
  have hD0 : ∀ p, 0 < D p := fun p => lt_of_lt_of_le (by have := hdp p; positivity) (hDl p)
  let π : V → ℝ := fun p => D p / n
  let κ : V → V → ℝ := fun p q => if G.Adj p q then (1 / #(nb G q)) / D p else 0
  have hπ0 : ∀ p, 0 ≤ π p := fun p => div_nonneg (hD0 p).le hn0.le
  have hκ0 : ∀ p q, 0 ≤ κ p q := by
    intro p q; simp only [κ]; split_ifs
    · have := hD0 p; positivity
    · rfl
  have hκ1 : ∀ p, ∑ q, κ p q = 1 := by
    intro p
    simp only [κ]
    rw [← sum_filter, ← sum_div]
    exact div_self (hD0 p).ne'
  have hκu : ∀ p q, κ p q ≤ 2 * L / s := by
    intro p q; simp only [κ]; split_ifs
    · rw [div_le_iff₀ (hD0 p)]
      calc 1 / (#(nb G q) : ℝ) ≤ 1 / s := one_div_le_one_div_of_le hs0 (hd q)
        _ = 2 * L / s * (s * (1 / (2 * L * s))) := by field_simp
        _ ≤ 2 * L / s * (#(nb G p) * (1 / (2 * L * s))) := by gcongr; exact hd p
        _ ≤ _ := by gcongr; exact hDl p
    · positivity
  have hπκ : ∀ p q, π p * κ p q = if G.Adj p q then 1 / (n * #(nb G q)) else 0 := by
    intro p q; simp only [π, κ]; split_ifs
    · have := (hD0 p).ne'; have := (hdp q).ne'; field_simp
    · simp
  have hsym : ∀ q, (univ.filter fun p => G.Adj p q) = nb G q := by
    intro q; ext p; simp [nb, G.adj_comm]
  have hπ1 : ∑ p, π p = 1 := by
    have : ∀ p, π p = ∑ q, π p * κ p q := fun p => by rw [← mul_sum, hκ1, mul_one]
    rw [sum_congr rfl fun p _ => this p, sum_comm]
    have h2 : ∀ q, ∑ p, π p * κ p q = 1 / n := by
      intro q
      simp only [hπκ]
      rw [← sum_filter, hsym, sum_const, nsmul_eq_mul]
      have := (hdp q).ne'; field_simp
    rw [sum_congr rfl fun q _ => h2 q, sum_const, card_univ, nsmul_eq_mul, ← hnd]
    field_simp
  have hπu : ∀ p, π p ≤ 2 * L / n := by
    intro p
    simp only [π]
    gcongr
    refine (hDu p).trans ?_
    calc _ ≤ 2 * L * s * (1 / s) := by gcongr; exact hup p
      _ = _ := by field_simp
  -- the number of cops with plans
  set K := ⌈s⌉₊ with hKd
  have hKs : s ≤ K := Nat.le_ceil s
  have hKs1 : (K : ℝ) ≤ s + 1 := (Nat.ceil_lt_add_one hs0.le).le
  have hK0 : 0 < K := Nat.ceil_pos.2 hs0
  let X : V → V → ℝ := fun u p => if p ≠ u then ∑ q, (if G.Adj q u then κ p q else 0) else 0
  have hXc : ∀ u p, X u p ≤ L * (2 * L / s) := by
    intro u p; simp only [X]; split_ifs with h
    · have h2 : ∀ q, (if G.Adj q u then κ p q else 0)
          = if G.Adj p q ∧ G.Adj q u then κ p q else 0 := by
        intro q; by_cases h3 : G.Adj p q <;> by_cases h4 : G.Adj q u <;> simp [h3, h4, κ]
      rw [sum_congr rfl fun q _ => h2 q]
      exact sum_ite_le_card (fun q _ => hκu p q) (hL p u h) (by positivity)
    · positivity
  have hX0 : ∀ u p, 0 ≤ X u p := by
    intro u p; simp only [X]; split_ifs
    · exact sum_nonneg fun q _ => by split_ifs <;> [exact hκ0 _ _; rfl]
    · rfl
  have hμ : ∀ u ∈ (univ : Finset V), 1 - ε ≤ K * ∑ p, π p * X u p := by
    intro u _
    have h2 : ∑ p, π p * X u p = ∑ q ∈ nb G u, (#(nb G q) - 1) * (1 / (n * #(nb G q))) := by
      have h3 : ∀ p, π p * X u p
          = ∑ q ∈ nb G u, if p ≠ u ∧ G.Adj p q then 1 / (n * #(nb G q)) else 0 := by
        intro p
        simp only [X]
        by_cases h : p = u
        · simp [h]
        · rw [ite_eq_left h, ← sum_filter, hsym, mul_sum]
          refine sum_congr rfl fun q _ => ?_
          rw [hπκ]; simp [h]
      rw [sum_congr rfl fun p _ => h3 p, sum_comm]
      refine sum_congr rfl fun q hq => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 1
      have h4 : (univ.filter fun p => p ≠ u ∧ G.Adj p q) = (nb G q).erase u := by
        ext p; simp [nb, G.adj_comm]
      have h5 : u ∈ nb G q := mem_nb.2 (mem_nb.1 hq).symm
      rw [h4, card_erase_of_mem h5, Nat.cast_sub (card_pos.2 ⟨u, h5⟩)]; simp
    have h6 : s * ((1 - ε) / n) ≤ ∑ p, π p * X u p := by
      rw [h2]
      calc s * ((1 - ε) / n) ≤ #(nb G u) * ((1 - ε) / n) := by
            have := hd u
            have : 0 ≤ (1 - ε) / n := div_nonneg (by linarith) hn0.le
            gcongr
        _ = ∑ q ∈ nb G u, (1 - ε) / n := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            refine sum_le_sum fun q _ => ?_
            have h7 := hdp q
            have h8 : 1 ≤ ε * #(nb G q) := hεs.trans (by gcongr; exact hd q)
            rw [div_le_iff₀ hn0]
            have h9 : ((#(nb G q) : ℝ) - 1) * (1 / (n * #(nb G q))) * n
                = (#(nb G q) - 1) / #(nb G q) := by field_simp
            rw [h9, le_div_iff₀ h7]; linarith
    have h7 : 0 ≤ (1 - ε) / n := div_nonneg (by linarith) hn0.le
    calc 1 - ε = s * (s * ((1 - ε) / n)) := by rw [hn]; field_simp
      _ ≤ K * (s * ((1 - ε) / n)) := by gcongr
      _ ≤ _ := by gcongr
  have hB : ∀ q, K * (∑ p, π p * if G.Adj p q then 1 else 0) ≤ 8 * L ^ 2 := by
    intro q
    have h2 : ∑ p, π p * (if G.Adj p q then (1 : ℝ) else 0) ≤ 2 * L * s * (2 * L / n) := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [← sum_filter, hsym]
      calc _ ≤ ∑ p ∈ nb G q, 2 * L / n := sum_le_sum fun p _ => hπu p
        _ = #(nb G q) * (2 * L / n) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by gcongr; exact hup q
    calc _ ≤ (2 * s) * (2 * L * s * (2 * L / n)) := by
          gcongr
          linarith
      _ = _ := by rw [hn]; field_simp; ring
  obtain ⟨P, hP1, hP2⟩ := places π hπ0 hπ1 K hK0 univ X (L * (2 * L / s)) ε (8 * L ^ 2) t
    (by positivity) hε (by linarith) hX0 hXc hμ (fun q p => G.Adj p q) hB (by rw [← hnd, hn]; exact hexp)
  have hKk : K ≤ k := by
    have h2 : 0 ≤ (12 * ε + 4 * (L * t * (2 * L / s))) * (2 * L * s) := by positivity
    have : (K : ℝ) ≤ k := by linarith
    exact_mod_cast this
  set x₀ : V := Classical.arbitrary V
  -- the cops: `K` with plans and `k - K` extra
  have : Nonempty (Fin K) := ⟨⟨0, hK0⟩⟩
  refine copsWin_of_index (ι := Fin K ⊕ Fin (k - K)) (by simp; omega)
    (Sum.elim P fun _ => x₀) fun r => ?_
  set κ' := L * t * (2 * L / s) with hκ'
  have hκ'0 : 0 ≤ κ' := by positivity
  have hcount : ∀ q, ∑ i, (if G.Adj (P i) q then 2 * L / s else 0) ≤ t * (2 * L / s) := by
    intro q
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    gcongr; exact hP2 q
  obtain ⟨f, hf1, hf2⟩ := hturn V G K P (fun i q => κ (P i) q) (nb G r) (fun q => q ≠ r)
    (3 * ε + κ') κ' hκ (by positivity) hκ'0 (fun i q => hκ0 _ _) (fun i => hκ1 _)
    (fun i q h => by by_contra h2; exact h (by simp [κ, h2]))
    (fun q hq => by
      refine (card_le_card fun u hu => ?_).trans (hL r q (Ne.symm hq))
      rw [mem_filter, mem_nb] at hu
      simp [hu.1, hu.2.symm])
    (fun u _ => by
      have h2 : ∀ i, X u (P i) - κ (P i) r ≤
          ∑ q, if P i ≠ u ∧ q ≠ r ∧ G.Adj q u then κ (P i) q else 0 := by
        intro i
        by_cases h : P i = u
        · simp only [X, h, ne_eq, not_true_eq_false, ite_false, false_and, sum_const_zero]
          linarith [hκ0 u r]
        · simp only [X]
          rw [ite_eq_left h, ← sum_erase_add _ _ (mem_univ r), ← sum_erase_add _ _ (mem_univ r)]
          have h3 : ∑ q ∈ univ.erase r, (if P i ≠ u ∧ q ≠ r ∧ G.Adj q u then κ (P i) q else 0)
              = ∑ q ∈ univ.erase r, if G.Adj q u then κ (P i) q else 0 :=
            sum_congr rfl fun q hq => by simp [h, ne_of_mem_erase hq]
          rw [h3]
          have h4 : (if G.Adj r u then κ (P i) r else 0) ≤ κ (P i) r := by
            split_ifs <;> [rfl; exact hκ0 _ _]
          simp only [ne_eq, not_true_eq_false, false_and, and_false, ite_false]
          linarith
      refine le_trans ?_ ((sum_le_sum fun i _ => h2 i).trans (le_of_eq (by congr!)))
      rw [sum_sub_distrib]
      have h3 : ∑ i, κ (P i) r ≤ κ' := by
        refine (sum_le_sum fun i _ => ?_).trans ((hcount r).trans ?_)
        · by_cases h : G.Adj (P i) r
          · rw [ite_eq_left h]; exact hκu _ _
          · simp [h, κ]
        · rw [hκ', mul_assoc]
          exact le_mul_of_one_le_left (by positivity) hL0
      have := hP1 u (mem_univ _)
      linarith)
    (fun i u _ h => by
      have h2 := hXc u (P i)
      simp only [X] at h2
      rw [ite_eq_left h] at h2
      refine h2.trans ?_
      rw [hκ', mul_assoc]
      gcongr
      exact le_mul_of_one_le_left (by positivity) ht)
    (fun u _ v _ huv => by
      rw [sum_comm]
      have h2 : ∀ q, ∑ i, (if G.Adj q u ∧ G.Adj q v then κ (P i) q else 0)
          = if G.Adj u q ∧ G.Adj q v then ∑ i, κ (P i) q else 0 := by
        intro q
        by_cases h : G.Adj q u ∧ G.Adj q v
        · rw [ite_eq_left ⟨h.1.symm, h.2⟩]; simp [h]
        · rw [ite_eq_right (fun h' => h ⟨h'.1.symm, h'.2⟩)]; simp [h]
      rw [sum_congr rfl fun q _ => h2 q, hκ', mul_assoc]
      refine sum_ite_le_card (fun q _ => ?_) (hL u v huv) (by positivity)
      refine (sum_le_sum fun i _ => ?_).trans (hcount q)
      by_cases h : G.Adj (P i) q
      · rw [ite_eq_left h]; exact hκu _ _
      · simp [h, κ])
  -- the places that the extra cops must watch
  set B := insert r ((nb G r).filter fun u => ∀ i, ¬ G.Adj (f i) u) with hBd
  have hBc : #B ≤ k - K := by
    have h2 : (#B : ℝ) ≤ (12 * ε + 4 * κ') * (2 * L * s) + 1 := by
      have h3 := card_insert_le r ((nb G r).filter fun u => ∀ i, ¬ G.Adj (f i) u)
      have h3' : (#B : ℝ) ≤ #((nb G r).filter fun u => ∀ i, ¬ G.Adj (f i) u) + 1 := by
        exact_mod_cast h3
      have h4 : (6 * ε + 2 * (3 * ε + κ' + κ')) * (#(nb G r) : ℝ)
          ≤ (12 * ε + 4 * κ') * (2 * L * s) := by
        have h5 : 6 * ε + 2 * (3 * ε + κ' + κ') = 12 * ε + 4 * κ' := by ring
        rw [h5]; gcongr; exact hup r
      linarith
    have h6 : ((#B + K : ℕ) : ℝ) ≤ k := by push_cast; linarith
    have h7 : #B + K ≤ k := by exact_mod_cast h6
    omega
  obtain ⟨e⟩ : Nonempty (B ↪ Fin (k - K)) := by
    rw [Function.Embedding.nonempty_iff_card_le]; simpa using hBc
  have : Nonempty B := ⟨⟨r, by rw [hBd]; exact mem_insert_self _ _⟩⟩
  let g : Fin (k - K) → V := fun j => (Function.invFun e j : B)
  choose m hm1 hm2 using fun j => hcom x₀ (g j)
  refine Win.step _ (Sum.elim f m) r ?_ ?_
  · rintro (i | j)
    · exact hf1 i
    · exact hm1 j
  · intro r' hr'
    have hwatch : ∀ u ∈ B, Win G (Sum.elim f m) u := by
      intro u hu
      refine Win.capture _ _ (Sum.inr (e ⟨u, hu⟩)) ?_
      have h2 : g (e ⟨u, hu⟩) = u := by
        simp only [g]; rw [Function.leftInverse_invFun e.injective]
      have := hm2 (e ⟨u, hu⟩)
      rw [h2] at this; exact this
    rcases hr' with rfl | hr'
    · exact hwatch _ (mem_insert_self _ _)
    · by_cases h : ∀ i, ¬ G.Adj (f i) r'
      · exact hwatch _ (mem_insert_of_mem (mem_filter.2 ⟨mem_nb.2 hr', h⟩))
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact Win.capture _ _ (Sum.inl i) (Or.inr hi)

end Root
