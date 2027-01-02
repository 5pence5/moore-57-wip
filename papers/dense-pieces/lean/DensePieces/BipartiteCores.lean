import DensePieces.HookedCycles
/-! # Small dense pieces in bipartite graphs of any girth close to the Moore bound

The count of hooked cycles is made on one side of the graph at a time. -/
set_option linter.unusedSectionVars false
open Finset
namespace HookedCycles
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Closed walks that start on the larger side of a bipartite graph. -/
lemma closed_walks_side [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (b : Bool)
    (hb : ∀ b', (univ.filter fun v => c v = b').card ≤ (univ.filter fun v => c v = b).card)
    {k : ℕ} (hk : ∀ v, k ≤ G.degree v) (m : ℕ) :
    k ^ (2 * m) ≤ ∑ u ∈ univ.filter (fun v => c v = b), (G.adjMatrix ℕ ^ (2 * m)) u u := by
  set A := G.adjMatrix ℕ with hA
  set S := univ.filter fun v => c v = b with hS
  have hsym : ∀ n, (A ^ n).transpose = A ^ n := by
    intro n; rw [Matrix.transpose_pow, hA, SimpleGraph.transpose_adjMatrix]
  have hrow : ∀ n u, k ^ n ≤ ∑ v, (A ^ n) u v := by
    intro n
    induction n with
    | zero => intro u; simp [Matrix.one_apply]
    | succ n ih =>
      intro u
      have h1 : ∀ v, (A ^ (n + 1)) u v = ∑ j, A u j * (A ^ n) j v := fun v => by
        rw [pow_succ', Matrix.mul_apply]
      simp only [h1]
      rw [sum_comm]
      simp only [← mul_sum]
      calc k ^ (n + 1) = k * k ^ n := pow_succ' _ _
        _ ≤ (∑ j, A u j) * k ^ n := by
            gcongr
            have : ∑ j, A u j = G.degree u := by
              simp [hA, SimpleGraph.adjMatrix_apply, SimpleGraph.card_neighborFinset_eq_degree,
                ← SimpleGraph.neighborFinset_eq_filter]
            rw [this]; exact hk u
        _ = ∑ j, A u j * k ^ n := sum_mul _ _ _
        _ ≤ _ := sum_le_sum fun j _ => Nat.mul_le_mul_left _ (ih j)
  have hside : ∀ n, ∃ b', ∀ u ∈ S, ∀ v, (A ^ n) u v ≠ 0 → c v = b' := by
    intro n
    induction n with
    | zero =>
      refine ⟨b, fun u hu v hv => ?_⟩
      have : u = v := by
        by_contra h; exact hv (by simp [h])
      exact this ▸ (mem_filter.1 hu).2
    | succ n ih =>
      obtain ⟨b', hb'⟩ := ih
      refine ⟨!b', fun u hu v hv => ?_⟩
      rw [pow_succ, Matrix.mul_apply] at hv
      obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hv
      have h1 := hb' u hu j (left_ne_zero_of_mul hj)
      have h2 : G.Adj j v := by
        by_contra h; exact right_ne_zero_of_mul hj (by simp [hA, SimpleGraph.adjMatrix_apply, h])
      have h3 := hc j v h2
      rw [h1] at h3
      revert h3; cases c v <;> cases b' <;> simp
  obtain ⟨b', hb'⟩ := hside m
  set S' := univ.filter fun v => c v = b' with hS'
  have hrow' : ∀ u ∈ S, k ^ m ≤ ∑ v ∈ S', (A ^ m) u v := by
    intro u hu
    refine (hrow m u).trans (le_of_eq ?_)
    symm
    refine sum_subset (subset_univ _) fun v _ hv => ?_
    by_contra h
    exact hv (mem_filter.2 ⟨mem_univ _, hb' u hu v h⟩)
  have htr : ∑ p ∈ S ×ˢ S', (A ^ m) p.1 p.2 ^ 2 ≤ ∑ u ∈ S, (A ^ (2 * m)) u u := by
    rw [sum_product, two_mul, pow_add]
    refine sum_le_sum fun u _ => ?_
    rw [Matrix.mul_apply]
    refine (sum_le_sum_of_subset (subset_univ _)).trans (le_of_eq ?_)
    refine sum_congr rfl fun v _ => ?_
    have : (A ^ m) v u = (A ^ m) u v := congrFun (congrFun (hsym m) u) v
    rw [this, sq]
  have hcs := sq_sum_le_card_mul_sum_sq (s := S ×ˢ S') (f := fun p => (A ^ m) p.1 p.2)
  have hsum : S.card * k ^ m ≤ ∑ p ∈ S ×ˢ S', (A ^ m) p.1 p.2 := by
    rw [sum_product]
    calc _ = ∑ _u ∈ S, k ^ m := by simp
      _ ≤ _ := sum_le_sum fun u hu => hrow' u hu
  have hV : 0 < S.card := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have h0 : 0 < (univ.filter fun w => c w = c v).card := card_pos.2 ⟨v, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    exact lt_of_lt_of_le h0 (hb (c v))
  rw [card_product] at hcs
  have h1 := (Nat.pow_le_pow_left hsum 2).trans hcs
  have h2 : S.card * S'.card ≤ S.card * S.card := Nat.mul_le_mul_left _ (hb b')
  refine Nat.le_of_mul_le_mul_left (c := S.card * S.card) ?_ (Nat.mul_pos hV hV)
  calc _ = (S.card * k ^ m) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm m 2]; ring
    _ ≤ _ := h1
    _ ≤ _ := Nat.mul_le_mul h2 htr

/-- The general form. A labelling in `P` keeps the parity of the hook positions, and `T` holds the hooks
at even positions. -/
theorem side_core (D h n K : ℕ) (C : ℝ) (hD : 2 ≤ D) (hh : 0 < h) (hn1 : 1 ≤ n) (hn2 : D = 2 → 2 ≤ n)
    (hev : Even (h * (D - 1))) (hL : 2 * D < h * (D - 1))
    (P : Finset (Equiv.Perm (Fin h))) (T : Finset (Fin h))
    (hP : ∀ σ ∈ P, ∀ i, (Even ((σ.symm i).1 * (D - 1)) ↔ Even (i.1 * (D - 1))))
    (hT : ∀ i : Fin h, Even (i.1 * (D - 1)) → i ∈ T)
    (hC : 2 * (T.card : ℝ) * n * C ^ h < (P.card : ℝ)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type*) [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (c : G.Coloring Bool), ((2 * D + 1 : ℕ) : ℕ∞) ≤ G.egirth →
      (∀ b, ((univ.filter fun v => c v = b).card : ℝ) ≤ C * (k : ℝ) ^ D) → (∀ v, k ≤ G.degree v) →
      (∀ v, G.degree v ≤ K * k) →
      ∃ U : Finset V, U.card ≤ h + (n + 1) * (h * (D - 1)) ∧ IsCore D G U := by
  classical
  set L := h * (D - 1) with hLd
  have : NeZero L := ⟨by omega⟩
  set B := max (max K (2 * ⌈C⌉₊)) 1 with hBd
  set e := P.card * ((h + L) ^ (h + L) * B ^ (h + L)) + h.factorial * h.factorial *
        ((h + 2 * L) ^ (h + 2 * L) * B ^ (h + 2 * L)) with he
  have hδ : 0 < (P.card : ℝ) - 2 * T.card * n * C ^ h := by linarith
  set δ := (P.card : ℝ) - 2 * T.card * n * C ^ h with hδd
  refine ⟨⌈(e : ℝ) / δ⌉₊ + 1, fun k hk V _ _ G _ c hg hn hlow hdeg => ?_⟩
  by_contra hcon
  push Not at hcon
  have hk1 : 1 ≤ k := by omega
  have hc : ∀ u v, G.Adj u v → c u ≠ c v := fun u v h => c.valid h
  obtain ⟨b, hb⟩ : ∃ b, ∀ b', (univ.filter fun v => c v = b').card ≤ (univ.filter fun v => c v = b).card := by
    obtain ⟨b, _, hb⟩ := exists_max_image (univ : Finset Bool)
      (fun b => (univ.filter fun v => c v = b).card) univ_nonempty
    exact ⟨b, fun b' => hb b' (mem_univ _)⟩
  set N := (univ.filter fun v => c v = b).card with hN
  have hnB : Fintype.card V ≤ B * k ^ D := by
    have h1 : Fintype.card V ≤ 2 * N := by
      rw [← card_univ, ← card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => c v = true)]
      have h2 := hb true
      have h3 := hb false
      simp only [Bool.not_eq_true]
      omega
    have h2 : (N : ℝ) ≤ ⌈C⌉₊ * (k : ℝ) ^ D := (hn b).trans (by gcongr; exact Nat.le_ceil C)
    have h3 : N ≤ ⌈C⌉₊ * k ^ D := by exact_mod_cast h2
    have h4 : 2 * ⌈C⌉₊ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
    calc _ ≤ 2 * N := h1
      _ ≤ 2 * ⌈C⌉₊ * k ^ D := by rw [mul_assoc]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ h4
  -- colours along a cycle
  have hcol : ∀ f ∈ Homs D h L G, c (f (.inr 0)) = b →
      ∀ i : ℕ, (c (f (.inr (i : ZMod L))) = b ↔ Even i) := by
    intro f hf hs i
    induction i with
    | zero => simpa using hs
    | succ i ih =>
      have h1 := hc _ _ (mem_homs.1 hf (.inl (i : ZMod L)))
      change c (f (.inr (i : ZMod L))) ≠ c (f (.inr ((i : ZMod L) + 1))) at h1
      rw [Nat.cast_succ, Nat.even_add_one, ← ih]
      revert h1
      cases c (f (.inr (i : ZMod L))) <;> cases c (f (.inr ((i : ZMod L) + 1))) <;> cases b <;> simp
  set R : Finset (Fin h → V) := Fintype.piFinset fun i : Fin h =>
    univ.filter fun v => (c v = b ↔ ¬ Even (i.1 * (D - 1))) with hR
  have hRc : R.card ≤ N ^ h := by
    rw [hR, Fintype.card_piFinset]
    calc _ ≤ ∏ _i : Fin h, N := by
          refine prod_le_prod fun i _ => ?_
          by_cases h1 : Even (i.1 * (D - 1))
          · refine le_trans (le_of_eq ?_) (hb (!b))
            congr 1; ext v
            simp only [h1, mem_filter, mem_univ, true_and, not_true, iff_false]
            cases c v <;> cases b <;> simp
          · refine le_of_eq ?_
            rw [hN]; congr 1; ext v
            simp [h1]
      _ = _ := by simp
  have hmain := main_gen (G := G) (B := B) (n := n) hD hLd (by
      obtain ⟨r, hr⟩ := hev; omega) hn1 hn2
    hk1 hg hnB
    (fun v => (hdeg v).trans (Nat.mul_le_mul_right _
      ((le_max_left K _).trans (le_max_left _ _))))
    (le_max_right _ _) hcon (fun f => f (.inr 0) ∈ univ.filter fun v => c v = b) P T R (by
      obtain ⟨m, hm⟩ := hev
      have h1 := closed_walks_side G c hc b hb hlow m
      rw [← two_mul] at hm
      rw [← hm] at h1
      convert homs_lower_on G (D := D) (h := h) hlow _ h1) (by
      intro f hf g _ hsf hsg i hi
      refine hT i ((hcol f hf (mem_filter.1 hsf).2 _).1 ?_)
      have := (mem_filter.1 hsg).2
      rw [hi] at this
      exact this) (by
      intro σ hσ f hf hs
      rw [hR, Fintype.mem_piFinset]
      intro i
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h1 := hcol f hf (mem_filter.1 hs).2 ((σ.symm i).1 * (D - 1))
      have h2 := hc _ _ (mem_homs.1 hf (.inr (σ.symm i)))
      change c (f (.inr (((σ.symm i).1 * (D - 1) : ℕ) : ZMod L))) ≠ c (f (.inl (σ.symm i))) at h2
      change c (f (.inl (σ.symm i))) = b ↔ _
      rw [← hP σ hσ i, ← h1]
      revert h2
      cases c (f (.inr (((σ.symm i).1 * (D - 1) : ℕ) : ZMod L))) <;> cases c (f (.inl (σ.symm i))) <;>
        cases b <;> simp)
  rw [← he] at hmain
  have hmain1 := hmain.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * T.card * n) hRc) _)
  have hmain' : (P.card : ℝ) * (k : ℝ) ^ (D * h) ≤
      2 * T.card * n * (N : ℝ) ^ h + e * (k : ℝ) ^ (D * h - 1) := by exact_mod_cast hmain1
  have hp : (k : ℝ) ^ (D * h) = k * (k : ℝ) ^ (D * h - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))]
  have hV : (N : ℝ) ^ h ≤ C ^ h * (k : ℝ) ^ (D * h) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hn b) h
  have hkpos : (0 : ℝ) < (k : ℝ) ^ (D * h - 1) := by positivity
  have h5 : 2 * T.card * n * (N : ℝ) ^ h ≤ 2 * T.card * n * (C ^ h * (k : ℝ) ^ (D * h)) := by
    gcongr
  have h6 : (δ * k) * (k : ℝ) ^ (D * h - 1) ≤ e * (k : ℝ) ^ (D * h - 1) := by
    have : (δ * k) * (k : ℝ) ^ (D * h - 1) = δ * (k : ℝ) ^ (D * h) := by rw [hp]; ring
    rw [this, hδd]; nlinarith
  have h7 : δ * k ≤ e := le_of_mul_le_mul_right h6 hkpos
  have h8 : (e : ℝ) / δ < k := by
    have h9 := Nat.le_ceil ((e : ℝ) / δ)
    have h10 : ((⌈(e : ℝ) / δ⌉₊ : ℕ) : ℝ) < k := by exact_mod_cast (show _ < k by omega)
    linarith
  rw [div_lt_iff₀ hδ] at h8
  linarith

lemma egirth_succ {G : SimpleGraph V} {D : ℕ} (h : ((2 * D + 2 : ℕ) : ℕ∞) ≤ G.egirth) :
    ((2 * D + 1 : ℕ) : ℕ∞) ≤ G.egirth := le_trans (by exact_mod_cast Nat.le_succ _) h

/-- **Bipartite graphs, `D` odd.** Let `D ≥ 3` be odd and `C ^ 4 < 3`. For all large `k`, a bipartite graph of girth
at least `2 D + 2` with at most `C k ^ D` vertices on each side and all degrees between `k` and `K k` has a `D`-core
on at most `4 (2 D - 1)` vertices. -/
theorem bipartite_odd (D K : ℕ) (C : ℝ) (hD : 3 ≤ D) (hodd : Odd D) (hC : C ^ 4 < 3) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type*) [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (c : G.Coloring Bool), ((2 * D + 2 : ℕ) : ℕ∞) ≤ G.egirth →
      (∀ b, ((univ.filter fun v => c v = b).card : ℝ) ≤ C * (k : ℝ) ^ D) → (∀ v, k ≤ G.degree v) →
      (∀ v, G.degree v ≤ K * k) → ∃ U : Finset V, U.card ≤ 4 * (2 * D - 1) ∧ IsCore D G U := by
  classical
  have he : Even (D - 1) := by obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩
  obtain ⟨k₀, h⟩ := side_core D 4 1 K C (by omega) (by omega) le_rfl (by omega) (he.mul_left _) (by omega)
    univ univ (fun _ _ _ => iff_of_true (he.mul_left _) (he.mul_left _)) (fun _ _ => mem_univ _) (by
      rw [card_univ, card_univ, Fintype.card_perm, Fintype.card_fin]
      norm_num [Nat.factorial]; linarith)
  refine ⟨k₀, fun k hk V _ _ G _ c h1 h2 h3 h4 => ?_⟩
  obtain ⟨U, h5, h6⟩ := h k hk V G c (egirth_succ h1) h2 h3 h4
  exact ⟨U, h5.trans (by omega), h6⟩

/-- The labellings of six hooks that keep parity. -/
def evenPerms : Finset (Equiv.Perm (Fin 6)) :=
  univ.filter fun σ => ∀ i : Fin 6, (σ.symm i).1 % 2 = i.1 % 2

theorem card_evenPerms : evenPerms.card = 36 := by decide +kernel

lemma even_core (D n K : ℕ) (C : ℝ) (hD : 2 ≤ D) (he : Even D) (hn1 : 1 ≤ n) (hn2 : D = 2 → 2 ≤ n)
    (hC : n * C ^ 6 < 6) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type*) [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (c : G.Coloring Bool), ((2 * D + 2 : ℕ) : ℕ∞) ≤ G.egirth →
      (∀ b, ((univ.filter fun v => c v = b).card : ℝ) ≤ C * (k : ℝ) ^ D) → (∀ v, k ≤ G.degree v) →
      (∀ v, G.degree v ≤ K * k) → ∃ U : Finset V, U.card ≤ 6 + (n + 1) * (6 * (D - 1)) ∧ IsCore D G U := by
  classical
  have ho : ¬ Even (D - 1) := by obtain ⟨r, hr⟩ := he; rintro ⟨s, hs⟩; omega
  have hi : ∀ i : ℕ, Even (i * (D - 1)) ↔ i % 2 = 0 := fun i => by
    rw [Nat.even_mul, Nat.even_iff (n := i)]; simp [ho]
  obtain ⟨k₀, h⟩ := side_core D 6 n K C hD (by omega) hn1 hn2 ((by decide : Even 6).mul_right _) (by omega)
    evenPerms (univ.filter fun i : Fin 6 => i.1 % 2 = 0)
    (fun σ hσ i => by rw [hi, hi, (mem_filter.1 hσ).2 i]) (fun i h => mem_filter.2 ⟨mem_univ _, (hi _).1 h⟩) (by
      rw [card_evenPerms, show (univ.filter fun i : Fin 6 => i.1 % 2 = 0).card = 3 by decide]
      push_cast; linarith)
  exact ⟨k₀, fun k hk V _ _ G _ c h1 h2 h3 h4 => h k hk V G c (egirth_succ h1) h2 h3 h4⟩

/-- **Bipartite graphs, `D` even.** The same for even `D ≥ 4` with `C ^ 6 < 6` and at most `6 (2 D - 1)` vertices. -/
theorem bipartite_even (D K : ℕ) (C : ℝ) (hD : 4 ≤ D) (he : Even D) (hC : C ^ 6 < 6) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type*) [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (c : G.Coloring Bool), ((2 * D + 2 : ℕ) : ℕ∞) ≤ G.egirth →
      (∀ b, ((univ.filter fun v => c v = b).card : ℝ) ≤ C * (k : ℝ) ^ D) → (∀ v, k ≤ G.degree v) →
      (∀ v, G.degree v ≤ K * k) → ∃ U : Finset V, U.card ≤ 6 * (2 * D - 1) ∧ IsCore D G U := by
  obtain ⟨k₀, h⟩ := even_core D 1 K C (by omega) he le_rfl (by omega) (by simpa using hC)
  refine ⟨k₀, fun k hk V _ _ G _ c h1 h2 h3 h4 => ?_⟩
  obtain ⟨U, h5, h6⟩ := h k hk V G c h1 h2 h3 h4
  exact ⟨U, h5.trans (by omega), h6⟩

/-- **Bipartite graphs of girth six.** If `C ^ 6 < 3`, then for all large `k` a bipartite graph of girth at least 6 with
at most `C k ^ 2` vertices on each side and all degrees between `k` and `K k` has at most 24 vertices, each with three
neighbours among them. -/
theorem bipartite_two (K : ℕ) (C : ℝ) (hC : C ^ 6 < 3) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type*) [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (c : G.Coloring Bool), 6 ≤ G.egirth →
      (∀ b, ((univ.filter fun v => c v = b).card : ℝ) ≤ C * (k : ℝ) ^ 2) → (∀ v, k ≤ G.degree v) →
      (∀ v, G.degree v ≤ K * k) →
      ∃ U : Finset V, U.Nonempty ∧ U.card ≤ 24 ∧ ∀ u ∈ U, 3 ≤ (U.filter fun w => G.Adj u w).card := by
  obtain ⟨k₀, h⟩ := even_core 2 2 K C le_rfl (by decide) (by omega) (by omega) (by push_cast; linarith)
  refine ⟨k₀, fun k hk V _ _ G _ c h1 h2 h3 h4 => ?_⟩
  obtain ⟨U, h5, h6⟩ := h k hk V G c (by exact_mod_cast h1) h2 h3 h4
  exact ⟨U, h6.1, h5, h6.three⟩

end HookedCycles
