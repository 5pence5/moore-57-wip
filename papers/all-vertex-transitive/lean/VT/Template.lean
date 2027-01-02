import UniformPaths.Orbits

/-!
# The template

In a vertex-transitive graph `G` of degree `d` there are a union `H` of orbits of edges and disjoint
sets `P`, `M` such that the bipartite graph `F = H[P, M]` has large degrees, expands, and contains a
fixed part of every orbit in `H`. This is Lemma 5.1 of the draft "Hamilton cycles in Cayley graphs of
polylogarithmic degree" (Bradač, Bucić, Christoph, Hunter, Janzer, Müyesser) with orbits of edges in
place of generators. The proof follows theirs; the Lean text is our own.
-/

open Finset Classical

namespace VT

open UniformPaths

variable {V : Type} [Fintype V] {G H : SimpleGraph V}

/-- The edges from `P` to `M`. -/
noncomputable def eb (H : SimpleGraph V) (P M : Finset V) : ℕ :=
  #{e ∈ P ×ˢ M | H.Adj e.1 e.2}

lemma eb_sum (H : SimpleGraph V) (P M : Finset V) :
    (eb H P M : ℝ) = ∑ x ∈ P, ∑ y ∈ M, if H.Adj x y then (1 : ℝ) else 0 := by
  unfold eb; rw [card_filter, Nat.cast_sum, sum_product]; push_cast; rfl

/-- Some bipartition cuts half of the edges. -/
lemma half_cut (G : SimpleGraph V) {d : ℕ} (hreg : ∀ x, #{y | G.Adj x y} = d) :
    ∃ A : Finset V, (Fintype.card V * d : ℝ) ≤ 4 * eb G A Aᶜ := by
  let S : Bool → ℝ := fun b => if b then 1 else -1
  let E : (V → Bool) → ℝ := fun s => ∑ x, ∑ y, if G.Adj x y then S (s x) * S (s y) else 0
  have hE : ∑ s, E s = 0 := by
    simp only [E]
    rw [sum_comm]
    refine sum_eq_zero fun x _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    by_cases h : G.Adj x y
    · simp only [h, if_true]
      let f : (V → Bool) ≃ (V → Bool) := Function.Involutive.toPerm
        (fun s => Function.update s x (!s x)) (fun s => by ext z; by_cases hz : z = x <;> simp [hz])
      have h1 := Equiv.sum_comp f (fun s => S (s x) * S (s y))
      have h2 : ∀ s, S (f s x) * S (f s y) = -(S (s x) * S (s y)) := by
        intro s
        have e1 : f s x = !s x := by simp [f, Function.Involutive.toPerm]
        have e2 : f s y = s y := by
          simp [f, Function.Involutive.toPerm, Function.update_of_ne h.ne']
        rw [e1, e2]; cases s x <;> cases s y <;> simp [S]
      rw [sum_congr rfl fun s _ => h2 s, sum_neg_distrib] at h1
      linarith
    · simp [h]
  obtain ⟨s, hs⟩ : ∃ s, E s ≤ 0 := by
    by_contra hc
    push Not at hc
    have := sum_pos (fun s _ => hc s) (univ_nonempty (α := V → Bool))
    linarith
  let A : Finset V := {x | s x = true}
  refine ⟨A, ?_⟩
  have mA : ∀ x, x ∈ A ↔ s x = true := fun x => by simp [A]
  have e1 : ∀ P M : Finset V, (eb G P M : ℝ) =
      ∑ x, ∑ y, if G.Adj x y then (if x ∈ P then 1 else 0) * (if y ∈ M then (1 : ℝ) else 0) else 0 := by
    intro P M
    have h1 : ∀ x y, (if G.Adj x y then (if x ∈ P then 1 else 0) * (if y ∈ M then (1 : ℝ) else 0) else 0) =
        if x ∈ P then (if y ∈ M then (if G.Adj x y then (1 : ℝ) else 0) else 0) else 0 := by
      intro x y; split_ifs <;> simp
    have h2 : ∀ x, ∑ y, (if x ∈ P then (if y ∈ M then (if G.Adj x y then (1 : ℝ) else 0) else 0) else 0) =
        if x ∈ P then ∑ y ∈ M, (if G.Adj x y then (1 : ℝ) else 0) else 0 := by
      intro x; split_ifs <;> simp [sum_ite_mem]
    simp only [eb_sum, h1, h2, sum_ite_mem, univ_inter]
  have sym : (eb G A Aᶜ : ℝ) = eb G Aᶜ A := by
    rw [e1, e1, sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [G.adj_comm y x, mul_comm]
  have tot : ∑ x : V, ∑ y, (if G.Adj x y then (1 : ℝ) else 0) = Fintype.card V * d := by
    have : ∀ x, ∑ y, (if G.Adj x y then (1 : ℝ) else 0) = d := fun x => by
      rw [sum_boole, hreg]
    simp [this]
  have key : E s = Fintype.card V * d - 2 * (eb G A Aᶜ + eb G Aᶜ A) := by
    rw [e1, e1, ← tot, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [mem_compl, mA, S]
    by_cases h : G.Adj x y <;> cases s x <;> cases s y <;> simp [h] <;> norm_num
  rw [key, ← sym] at hs
  linarith

/-- What we need from the template. -/
structure Template (G H : SimpleGraph V) (P M : Finset V) (d k : ℕ) (L : ℝ) : Prop where
  le : H ≤ G
  inv : Inv (Sym' G G) H
  reg : ∀ x, #{y | H.Adj x y} = k
  disj : Disjoint P M
  ne : (P ∪ M).Nonempty
  degP : ∀ x ∈ P, (d : ℝ) / 16 ≤ #{y ∈ M | H.Adj x y}
  degM : ∀ x ∈ M, (d : ℝ) / 16 ≤ #{y ∈ P | H.Adj x y}
  /-- A fixed part of every orbit: `v` is the degree of the orbit `O`. -/
  dens : ∀ (O : SimpleGraph V) (v : ℕ), O ≤ H → Inv (Sym' G G) O → (∀ x, #{y | O.Adj x y} = v) →
    (v : ℝ) * (#P + #M) / 16 ≤ eb O P M
  exp : ∀ B ⊆ P ∪ M, 2 * #B ≤ #(P ∪ M) → (d : ℝ) * #B / (64 * L) ≤
    eb H (P ∩ B) (M \ B) + eb H (P \ B) (M ∩ B)

lemma eb_split (H : SimpleGraph V) {P M B : Finset V} :
    (eb H P M : ℝ) = eb H (P ∩ B) (M ∩ B) + eb H (P \ B) (M \ B) +
      (eb H (P ∩ B) (M \ B) + eb H (P \ B) (M ∩ B)) := by
  simp only [eb_sum]
  have h1 : ∀ x, ∑ y ∈ M, (if H.Adj x y then (1 : ℝ) else 0) =
      ∑ y ∈ M ∩ B, (if H.Adj x y then (1 : ℝ) else 0) + ∑ y ∈ M \ B, if H.Adj x y then (1 : ℝ) else 0 :=
    fun x => (sum_inter_add_sum_sdiff _ _ _).symm
  rw [← sum_inter_add_sum_sdiff P B]
  simp only [h1, sum_add_distrib]
  ring

/-- **The template exists.** -/
theorem exists_template [Nonempty V] (trans : ∀ x y, ∃ σ ∈ Sym' G G, σ x = y) {d : ℕ} (hd : 0 < d)
    (hreg : ∀ x, #{y | G.Adj x y} = d) {L : ℝ} (hL : 1 ≤ L) (hLn : Real.log (Fintype.card V) ≤ L) :
    ∃ (H : SimpleGraph V) (P M : Finset V) (k : ℕ), Template G H P M d k L := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hL0 : 0 < L := by linarith
  let κ : SimpleGraph V → ℕ := fun H => #{y | H.Adj v₀ y}
  have reg : ∀ H, Inv (Sym' G G) H → ∀ x, #{y | H.Adj x y} = κ H := by
    intro H hH x
    obtain ⟨σ, hσ, rfl⟩ := trans v₀ x
    simp only [κ]
    refine (card_bij (fun y _ => σ y) (fun y hy => ?_) (fun _ _ _ _ h => σ.injective h) ?_).symm
    · exact mem_filter.2 ⟨mem_univ _, (hH σ hσ _ _).2 (mem_filter.1 hy).2⟩
    · intro y hy
      refine ⟨σ.symm y, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
      rw [← hH σ hσ]; simpa using (mem_filter.1 hy).2
  let m : Finset V → Finset V → ℝ := fun P M => #P + #M
  let num : SimpleGraph V → Finset V → Finset V → ℝ := fun H P M =>
    2 * eb H P M / m P M - κ H / 8
  let val : SimpleGraph V → Finset V → Finset V → ℝ := fun H P M => num H P M / m P M ^ (1 / L)
  have : Fintype (SimpleGraph V) := Fintype.ofFinite _
  let Cand : Finset (SimpleGraph V × Finset V × Finset V) :=
    {t | t.1 ≤ G ∧ Inv (Sym' G G) t.1 ∧ Disjoint t.2.1 t.2.2 ∧ (t.2.1 ∪ t.2.2).Nonempty}
  have mC : ∀ H P M, (H, P, M) ∈ Cand ↔ H ≤ G ∧ Inv (Sym' G G) H ∧ Disjoint P M ∧ (P ∪ M).Nonempty :=
    fun H P M => by simp [Cand]
  obtain ⟨A, hA⟩ := half_cut G hreg
  have cA : (G, A, Aᶜ) ∈ Cand := (mC _ _ _).2 ⟨le_rfl, fun σ hσ => hσ.1, disjoint_compl_right,
    ⟨v₀, by simp⟩⟩
  obtain ⟨⟨H, P, M⟩, h0, hmax⟩ := exists_max_image Cand (fun t => val t.1 t.2.1 t.2.2) ⟨_, cA⟩
  obtain ⟨hHG, hinv, hdis, hne⟩ := (mC _ _ _).1 h0
  have mpos : ∀ P M : Finset V, (P ∪ M).Nonempty → 1 ≤ m P M := by
    intro P M h
    have h1 := card_pos.2 h
    have h2 := card_union_le P M
    have : 1 ≤ #P + #M := by omega
    simp only [m]; exact_mod_cast this
  have mn : ∀ P M : Finset V, Disjoint P M → m P M ≤ Fintype.card V := by
    intro P M h
    simp only [m]; rw [← Nat.cast_add, ← card_union_of_disjoint h]; exact_mod_cast card_le_univ _
  have hm1 := mpos P M hne
  have hm0 : 0 < m P M := by linarith
  have hp1 : 1 ≤ m P M ^ (1 / L) := Real.one_le_rpow hm1 (by positivity)
  have hp0 : 0 < m P M ^ (1 / L) := by linarith
  have hroot : ∀ t : ℝ, 1 ≤ t → t ≤ Fintype.card V → t ^ (1 / L) ≤ 3 := by
    intro t h1 h2
    have h3 : Real.log t ≤ L := (Real.log_le_log (by linarith) h2).trans hLn
    rw [Real.rpow_def_of_pos (by linarith)]
    refine (Real.exp_le_exp.2 (show Real.log t * (1 / L) ≤ 1 from ?_)).trans
      (Real.exp_one_lt_d9.le.trans (by norm_num))
    rw [mul_one_div, div_le_one hL0]; exact h3
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  -- the value is at least d / 8
  have hQ : (d : ℝ) / 8 ≤ num H P M := by
    have h1 := hmax _ cA
    have h2 : m A Aᶜ = Fintype.card V := by
      simp only [m]; rw [← Nat.cast_add, card_add_card_compl]
    have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨v₀⟩
    have h3 : 3 * (d : ℝ) / 8 ≤ num G A Aᶜ := by
      simp only [num]; rw [h2]
      have h4 : (d : ℝ) / 2 ≤ 2 * eb G A Aᶜ / Fintype.card V := by
        rw [le_div_iff₀ hn0]; linarith
      have h5 : κ G = d := hreg v₀
      rw [h5]; linarith
    have h4 : (d : ℝ) / 8 ≤ val G A Aᶜ := by
      simp only [val]
      have h5 := hroot (m A Aᶜ) (by rw [h2]; exact_mod_cast Fintype.card_pos_iff.2 ⟨v₀⟩) h2.le
      have h6 : 0 < m A Aᶜ ^ (1 / L) := Real.rpow_pos_of_pos (by rw [h2]; exact hn0) _
      rw [le_div_iff₀ h6]
      nlinarith
    refine (h4.trans h1).trans ?_
    simp only [val]
    exact div_le_self (by
      have := h4.trans h1
      simp only [val] at this
      by_contra h7
      have := div_neg_of_neg_of_pos (not_le.1 h7) hp0
      linarith) hp1
  have hQ0 : 0 < num H P M := by linarith
  have hκ0 : (0 : ℝ) ≤ κ H := Nat.cast_nonneg _
  have hR : (d : ℝ) / 8 ≤ 2 * eb H P M / m P M := by simp only [num] at hQ; linarith
  -- comparison with a smaller pair
  have cmp : ∀ P' M' : Finset V, P' ⊆ P → M' ⊆ M → (P' ∪ M').Nonempty →
      num H P' M' ≤ num H P M * (m P' M' / m P M) ^ (1 / L) := by
    intro P' M' h1 h2 h3
    have h4 := hmax (H, P', M') ((mC _ _ _).2 ⟨hHG, hinv, disjoint_of_subset_left h1
      (disjoint_of_subset_right h2 hdis), h3⟩)
    have h5 := mpos _ _ h3
    simp only [val] at h4
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)] at h4
    rw [Real.div_rpow (by linarith) (by linarith)]
    refine h4.trans (le_of_eq ?_); ring
  -- deleting one vertex
  have del : ∀ P' M' : Finset V, P' ⊆ P → M' ⊆ M → m P' M' = m P M - 1 → (2 : ℝ) ≤ m P M →
      ∀ δ : ℝ, (eb H P M : ℝ) = eb H P' M' + δ → (d : ℝ) / 16 ≤ δ := by
    intro P' M' h1 h2 h3 h4 δ h5
    have h6 : (P' ∪ M').Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, union_eq_empty] at h
      simp only [m] at h3; rw [h.1, h.2] at h3; simp at h3
      have : m P M = 1 := by simp only [m]; linarith
      linarith
    have h7 := cmp P' M' h1 h2 h6
    have h8 : (m P' M' / m P M) ^ (1 / L) ≤ 1 := by
      refine Real.rpow_le_one (div_nonneg (by rw [h3]; linarith) hm0.le) ?_ (by positivity)
      rw [div_le_one hm0]; linarith
    have h9 : num H P' M' ≤ num H P M := h7.trans (mul_le_of_le_one_right hQ0.le h8)
    have h10 : 2 * (eb H P' M' : ℝ) / m P' M' ≤ 2 * eb H P M / m P M := by
      simp only [num] at h9; linarith
    have hm' : 0 < m P' M' := by rw [h3]; linarith
    rw [div_le_iff₀ hm', h3] at h10
    have h11 : 2 * (eb H P M : ℝ) / m P M * m P M = 2 * eb H P M := by field_simp
    have h12 : 2 * (eb H P M : ℝ) / m P M * (m P M - 1) = 2 * eb H P M - 2 * eb H P M / m P M := by
      rw [mul_sub, h11, mul_one]
    rw [h12] at h10
    linarith
  have two : (2 : ℝ) ≤ m P M := by
    have h1 : 0 < eb H P M := by
      have : (0 : ℝ) < 2 * eb H P M / m P M := by linarith
      have := (div_pos_iff_of_pos_right hm0).1 this
      have : (0 : ℝ) < eb H P M := by linarith
      exact_mod_cast this
    obtain ⟨e, he⟩ := card_pos.1 h1
    obtain ⟨h2, h3⟩ := mem_product.1 (mem_filter.1 he).1
    have h4 := card_pos.2 ⟨_, h2⟩
    have h5 := card_pos.2 ⟨_, h3⟩
    have : 2 ≤ #P + #M := by omega
    simp only [m]; exact_mod_cast this
  refine ⟨H, P, M, κ H, hHG, hinv, reg H hinv, hdis, hne, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine del (P.erase x) M (erase_subset _ _) le_rfl ?_ two _ ?_
    · simp only [m]; rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.2 ⟨x, hx⟩)]; push_cast; ring
    · rw [eb_sum, eb_sum, ← sum_erase_add _ _ hx, sum_boole]
  · intro x hx
    refine del P (M.erase x) le_rfl (erase_subset _ _) ?_ two _ ?_
    · simp only [m]; rw [card_erase_of_mem hx, Nat.cast_sub (card_pos.2 ⟨x, hx⟩)]; push_cast; ring
    · rw [eb_sum, eb_sum, sum_comm, sum_comm (s := P) (t := M.erase x), ← sum_erase_add _ _ hx]
      congr 1
      rw [sum_boole]; simp only [H.adj_comm]
  · intro O v hO hOi hOv
    let H' := H \ O
    have h1 : Inv (Sym' G G) H' := by
      intro σ hσ x y
      simp only [H', SimpleGraph.sdiff_adj, hinv σ hσ, hOi σ hσ]
    have h2 := hmax (H', P, M) ((mC _ _ _).2 ⟨sdiff_le.trans hHG, h1, hdis, hne⟩)
    have h3 : (κ H : ℝ) = κ H' + v := by
      have : κ H = κ H' + v := by
        rw [← hOv v₀]; simp only [κ]
        have hd : Disjoint ({y | H'.Adj v₀ y} : Finset V) ({y | O.Adj v₀ y} : Finset V) := by
          rw [disjoint_left]; intro y h h'
          exact ((SimpleGraph.sdiff_adj _ _ _ _).1 (mem_filter.1 h).2).2 (mem_filter.1 h').2
        refine Eq.trans ?_ ((card_union_of_disjoint hd).trans (by congr))
        · congr 1; ext y
          simp only [H', mem_union, mem_filter, mem_univ, true_and, SimpleGraph.sdiff_adj]
          constructor
          · intro h; by_cases h' : O.Adj v₀ y
            · exact Or.inr h'
            · exact Or.inl ⟨h, h'⟩
          · rintro (h | h)
            · exact h.1
            · exact hO h
      exact_mod_cast this
    have h4 : (eb H P M : ℝ) = eb H' P M + eb O P M := by
      simp only [eb_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases k1 : O.Adj x y
      · have := hO k1; simp [H', k1, this]
      · by_cases k2 : H.Adj x y <;> simp [H', k1, k2]
    have h5 : num H' P M ≤ num H P M := by
      simp only [val] at h2
      exact (div_le_div_iff_of_pos_right hp0).1 h2
    simp only [num] at h5
    rw [h3, h4] at h5
    have h6 : 2 * ((eb H' P M : ℝ) + eb O P M) / m P M =
        2 * eb H' P M / m P M + 2 * eb O P M / m P M := by ring
    rw [h6] at h5
    have h7 : (v : ℝ) / 8 ≤ 2 * eb O P M / m P M := by linarith
    rw [le_div_iff₀ hm0] at h7
    simp only [m] at h7; linarith
  · intro B hB hB2
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · simp only [card_empty, Nat.cast_zero, mul_zero, zero_div]; positivity
    have cB : (#B : ℝ) = m (P ∩ B) (M ∩ B) := by
      have h1 : B = (P ∩ B) ∪ (M ∩ B) := by
        rw [← union_inter_distrib_right]; exact (inter_eq_right.2 hB).symm
      have h2 : Disjoint (P ∩ B) (M ∩ B) := disjoint_of_subset_left inter_subset_left
        (disjoint_of_subset_right inter_subset_left hdis)
      have := card_union_of_disjoint h2
      rw [← h1] at this; simp only [m]; exact_mod_cast this
    have cC : m P M - #B = m (P \ B) (M \ B) := by
      rw [cB]; simp only [m]
      have h1 := card_sdiff_add_card_inter P B
      have h2 := card_sdiff_add_card_inter M B
      have h3 : (#P : ℝ) = #(P \ B) + #(P ∩ B) := by exact_mod_cast h1.symm
      have h4 : (#M : ℝ) = #(M \ B) + #(M ∩ B) := by exact_mod_cast h2.symm
      rw [h3, h4]; ring
    have hB2' : 2 * (#B : ℝ) ≤ m P M := by
      rw [card_union_of_disjoint hdis] at hB2; simp only [m]; exact_mod_cast hB2
    have hB0 : (0 : ℝ) < #B := by exact_mod_cast card_pos.2 hBne
    have q1 := cmp (P ∩ B) (M ∩ B) inter_subset_left inter_subset_left (by
      rw [← union_inter_distrib_right, inter_eq_right.2 hB]; exact hBne)
    have q2 := cmp (P \ B) (M \ B) sdiff_subset sdiff_subset (by
      by_contra h
      rw [not_nonempty_iff_eq_empty, union_eq_empty] at h
      simp only [m] at cC
      rw [h.1, h.2] at cC; simp at cC
      have : m P M = #B := by simp only [m]; linarith
      linarith)
    rw [← cB] at q1
    rw [← cC] at q2
    have r1 : (#B / m P M) ^ (1 / L) ≤ 1 - 1 / (4 * L) := by
      have h1 : (#B / m P M) ^ (1 / L) ≤ (1 / 2 : ℝ) ^ (1 / L) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        rw [div_le_iff₀ hm0]; linarith
      refine h1.trans ?_
      rw [Real.rpow_def_of_pos (by norm_num)]
      have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
      have h3 := Real.log_two_gt_d9
      have h4 := Real.log_two_lt_d9
      have h5 : Real.exp (-(1 / (2 * L))) ≤ 1 - 1 / (2 * L) / 2 := by
        refine le_trans (le_of_eq rfl) ?_
        have hu0 : 0 ≤ 1 / (2 * L) := by positivity
        have hu1 : 1 / (2 * L) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        have hh := Real.quadratic_le_exp_of_nonneg hu0
        set u := 1 / (2 * L)
        have hp : 0 < 1 + u + u ^ 2 / 2 := by positivity
        rw [Real.exp_neg]
        refine (inv_anti₀ hp hh).trans ?_
        rw [inv_le_iff_one_le_mul₀ hp]
        nlinarith [mul_nonneg hu0 (sub_nonneg.2 hu1), mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.2 hu1)]
      have h6 : Real.log (1 / 2) * (1 / L) ≤ -(1 / (2 * L)) := by
        rw [h2]
        have : 1 / (2 * L) = 1 / 2 * (1 / L) := by field_simp
        rw [this]
        have : 0 < 1 / L := by positivity
        nlinarith
      refine (Real.exp_le_exp.2 h6).trans (h5.trans (le_of_eq ?_))
      field_simp; ring
    have r2 : ((m P M - #B) / m P M) ^ (1 / L) ≤ 1 := by
      refine Real.rpow_le_one (div_nonneg (by linarith) hm0.le) ?_ (by positivity)
      rw [div_le_one hm0]; linarith
    have s1 : num H (P ∩ B) (M ∩ B) ≤ num H P M * (1 - 1 / (4 * L)) :=
      q1.trans (mul_le_mul_of_nonneg_left r1 hQ0.le)
    have s2 : num H (P \ B) (M \ B) ≤ num H P M := q2.trans (mul_le_of_le_one_right hQ0.le r2)
    have t1 := mul_le_mul_of_nonneg_left s1 hB0.le
    have hc0 : 0 < m P M - #B := by linarith
    have t2 := mul_le_mul_of_nonneg_left s2 hc0.le
    have u1 : #B * num H (P ∩ B) (M ∩ B) = 2 * eb H (P ∩ B) (M ∩ B) - #B * (κ H / 8) := by
      simp only [num]; rw [← cB]; field_simp
    have u2 : (m P M - #B) * num H (P \ B) (M \ B) =
        2 * eb H (P \ B) (M \ B) - (m P M - #B) * (κ H / 8) := by
      simp only [num]; rw [← cC]; field_simp
    have u3 : m P M * num H P M = 2 * eb H P M - m P M * (κ H / 8) := by
      simp only [num]; field_simp
    rw [u1] at t1; rw [u2] at t2
    have u4 := eb_split H (P := P) (M := M) (B := B)
    have u5 : (#B : ℝ) * (num H P M * (1 / (4 * L))) ≤
        2 * (eb H (P ∩ B) (M \ B) + eb H (P \ B) (M ∩ B)) := by
      have : (#B : ℝ) * (num H P M * (1 - 1 / (4 * L))) =
        #B * num H P M - #B * (num H P M * (1 / (4 * L))) := by ring
      rw [this] at t1
      have : (m P M - #B) * num H P M = m P M * num H P M - #B * num H P M := by ring
      rw [this, u3] at t2
      linarith
    have u6 : (#B : ℝ) * (d / 8 * (1 / (4 * L))) ≤ #B * (num H P M * (1 / (4 * L))) := by gcongr
    have u7 : (d : ℝ) * #B / (64 * L) = #B * (d / 8 * (1 / (4 * L))) / 2 := by field_simp; norm_num
    rw [u7]; linarith

end VT
