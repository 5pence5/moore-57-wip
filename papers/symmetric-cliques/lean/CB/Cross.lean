import Mathlib

/-!
# Counting the vertices that lie in cliques of different classes
-/

open Finset Classical

namespace CB

/-- The neighbours of a set of vertices. -/
noncomputable def nb {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Finset V) : Finset V :=
  {y | y ∉ X ∧ ∃ x ∈ X, G.Adj x y}

/-- `mem v c` says that the vertex `v` is in the clique `c`. The cliques are divided into classes by
`cl`, and `Z` contains all vertices that are in cliques of different classes. -/
theorem cross_count {V C X : Type*} [Fintype V] [Fintype C] (G : SimpleGraph V) (mem : V → C → Prop)
    (edges : ∀ v w, G.Adj v w → ∃ c, mem v c ∧ mem w c) (every : ∀ v, ∃ c, mem v c)
    (μ : C → ℝ) (κ : ℕ) (h0 : ∀ c, 0 ≤ μ c) (h1 : ∀ c, 1 ≤ #{v | mem v c} * μ c)
    (h2 : ∀ c, 1 ≤ κ * μ c) (load : ∀ v, ∑ c with mem v c, μ c ≤ 1 / 2)
    (sep : ∀ Y : Finset V, Y.Nonempty → (∃ u, u ∉ Y ∧ u ∉ nb G Y) → κ ≤ #(nb G Y))
    (cl : C → X) (Z : Finset V)
    (hZ : ∀ v c c', mem v c → mem v c' → cl c ≠ cl c' → v ∈ Z) :
    2 * (#(univ.image cl) - 1) ≤ #Z := by
  let S := univ.image cl
  let σ : X → ℝ := fun x => ∑ v ∈ Z, ∑ c with mem v c ∧ cl c = x, μ c
  let inn : X → Finset V := fun x => {v | ∀ c, mem v c → cl c = x}
  let bad : X → Prop := fun x => (inn x).Nonempty ∧ ∀ v, ∃ c, mem v c ∧ cl c = x
  have hσ0 : ∀ x, 0 ≤ σ x := fun x => sum_nonneg fun v _ => sum_nonneg fun c _ => h0 c
  have big : ∀ x ∈ S, ¬ bad x → 1 ≤ σ x := by
    intro x hx hb
    by_cases hi : (inn x).Nonempty
    · have : ∃ u, ∀ c, mem u c → cl c ≠ x := by
        by_contra hcon
        push Not at hcon
        exact hb ⟨hi, hcon⟩
      obtain ⟨u, hu⟩ := this
      have hN : ∀ y ∈ nb G (inn x), y ∈ Z ∧ ∃ c, mem y c ∧ cl c = x := by
        intro y hy
        simp only [nb, inn, mem_filter, mem_univ, true_and] at hy
        obtain ⟨h3, v, hv, hvy⟩ := hy
        push Not at h3
        obtain ⟨c', hc', hne⟩ := h3
        obtain ⟨c, hc, hcy⟩ := edges v y hvy
        exact ⟨hZ y c c' hcy hc' (by rw [hv c hc]; exact hne.symm), c, hcy, hv c hc⟩
      have hκ := sep (inn x) hi ⟨u, fun h => by
        obtain ⟨c, hc⟩ := every u
        exact hu c hc ((mem_filter.1 h).2 c hc), fun h => by
        obtain ⟨-, c, hc, h'⟩ := hN u h
        exact hu c hc h'⟩
      have hκ0 : (0 : ℝ) < κ := by
        obtain ⟨c, -⟩ := every u
        have := h2 c
        rcases Nat.eq_zero_or_pos κ with h | h
        · rw [h] at this; norm_num at this
        · exact_mod_cast h
      calc (1 : ℝ) = κ * (1 / κ) := by field_simp
        _ ≤ #(nb G (inn x)) * (1 / κ) := by gcongr
        _ = ∑ v ∈ nb G (inn x), (1 / κ : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ nb G (inn x), ∑ c with mem v c ∧ cl c = x, μ c := by
            refine sum_le_sum fun v hv => ?_
            obtain ⟨-, c, hc, h'⟩ := hN v hv
            have h3 : 1 / (κ : ℝ) ≤ μ c := by
              rw [div_le_iff₀ hκ0, mul_comm]; exact h2 c
            exact h3.trans (single_le_sum (f := μ) (fun c _ => h0 c)
              (mem_filter.2 ⟨mem_univ c, hc, h'⟩))
        _ ≤ σ x := sum_le_sum_of_subset_of_nonneg (fun y hy => (hN y hy).1)
            fun v _ _ => sum_nonneg fun c _ => h0 c
    · obtain ⟨c, -, rfl⟩ := mem_image.1 hx
      have hN : ∀ v, mem v c → v ∈ Z := by
        intro v hv
        by_contra hv'
        refine hi ⟨v, mem_filter.2 ⟨mem_univ _, fun c' hc' => ?_⟩⟩
        by_contra hne
        exact hv' (hZ v c' c hc' hv hne)
      calc (1 : ℝ) ≤ #{v | mem v c} * μ c := h1 c
        _ = ∑ v with mem v c, μ c := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v with mem v c, ∑ c' with mem v c' ∧ cl c' = cl c, μ c' := by
            refine sum_le_sum fun v hv => ?_
            exact single_le_sum (f := μ) (fun c _ => h0 c)
              (mem_filter.2 ⟨mem_univ c, (mem_filter.1 hv).2, rfl⟩)
        _ ≤ σ (cl c) := sum_le_sum_of_subset_of_nonneg
            (fun y hy => hN y (mem_filter.1 hy).2) fun v _ _ => sum_nonneg fun c _ => h0 c
  have hbad : #{x ∈ S | bad x} ≤ 1 := by
    refine card_le_one.2 fun x hx y hy => ?_
    obtain ⟨-, -, h3⟩ := mem_filter.1 hx
    obtain ⟨-, ⟨v, hv⟩, -⟩ := mem_filter.1 hy
    obtain ⟨c, hc, rfl⟩ := h3 v
    exact (mem_filter.1 hv).2 c hc
  have tot : ∑ x ∈ S, σ x ≤ #Z * (1 / 2) := by
    calc ∑ x ∈ S, σ x = ∑ v ∈ Z, ∑ x ∈ S, ∑ c with mem v c ∧ cl c = x, μ c := sum_comm
      _ = ∑ v ∈ Z, ∑ c with mem v c, μ c := by
          refine sum_congr rfl fun v _ => ?_
          rw [← sum_fiberwise_of_maps_to (s := ({c | mem v c} : Finset C)) (t := S) (g := cl)
            fun c _ => mem_image_of_mem _ (mem_univ c)]
          refine sum_congr rfl fun x _ => ?_
          rw [filter_filter]
      _ ≤ ∑ v ∈ Z, (1 / 2 : ℝ) := sum_le_sum fun v _ => load v
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have low : (#{x ∈ S | ¬ bad x} : ℝ) ≤ ∑ x ∈ S, σ x := by
    calc (#{x ∈ S | ¬ bad x} : ℝ) = ∑ x ∈ S with ¬ bad x, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ S with ¬ bad x, σ x := sum_le_sum fun x hx =>
          big x (mem_filter.1 hx).1 (mem_filter.1 hx).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hσ0 x
  have h3 : #{x ∈ S | bad x} + #{x ∈ S | ¬ bad x} = #S := by
    convert card_filter_add_card_filter_not (s := S) bad
  have h4 : (2 * #{x ∈ S | ¬ bad x} : ℝ) ≤ #Z := by linarith
  have h5 : 2 * #{x ∈ S | ¬ bad x} ≤ #Z := by exact_mod_cast h4
  change 2 * (#S - 1) ≤ _
  omega

/-- The same with a name for the set of classes. -/
theorem cross_count' {V C X : Type*} [Fintype V] [Fintype C] (G : SimpleGraph V)
    (mem : V → C → Prop)
    (edges : ∀ v w, G.Adj v w → ∃ c, mem v c ∧ mem w c) (every : ∀ v, ∃ c, mem v c)
    (μ : C → ℝ) (κ : ℕ) (h0 : ∀ c, 0 ≤ μ c) (h1 : ∀ c, 1 ≤ #{v | mem v c} * μ c)
    (h2 : ∀ c, 1 ≤ κ * μ c) (load : ∀ v, ∑ c with mem v c, μ c ≤ 1 / 2)
    (sep : ∀ Y : Finset V, Y.Nonempty → (∃ u, u ∉ Y ∧ u ∉ nb G Y) → κ ≤ #(nb G Y))
    (cl : C → X) (Z : Finset V)
    (hZ : ∀ v c c', mem v c → mem v c' → cl c ≠ cl c' → v ∈ Z) (S : Finset X)
    (hS : ∀ x, x ∈ S → ∃ c, cl c = x) : 2 * (#S - 1) ≤ #Z := by
  have h := cross_count G mem edges every μ κ h0 h1 h2 load sep cl Z hZ
  have h' : #S ≤ #(univ.image cl) := card_le_card fun x hx => by
    obtain ⟨c, rfl⟩ := hS x hx; exact mem_image_of_mem _ (mem_univ c)
  omega

end CB
