import PairCounts.Core

/-!
# Sets determined by their pair counts: the theorem, and why its limit cannot be raised
-/

set_option linter.unusedSectionVars false

namespace PairCounts

open Finset
open scoped Classical

variable {X ι κ : Type*} [Fintype X] [Fintype ι] [Fintype κ]

theorem card_T_sub (F : ι → Finset X) (U : Finset ι) [DecidableEq U] (x y : X) :
    #(T (fun i : U => F i) x ∩ T (fun i : U => F i) y) = #{i ∈ U | x ∈ F i ∧ y ∈ F i} := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1; ext z; simp; tauto

theorem exists_match {α β : Type*} [Fintype α] (f g : α → β)
    (h : ∀ c, #{x | f x = c} = #{x | g x = c}) : ∃ e : Equiv.Perm α, ∀ x, g (e x) = f x := by
  have e1 : ∀ c, Nonempty ({x // f x = c} ≃ {x // g x = c}) := fun c =>
    ⟨Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h c)⟩
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight fun c => (e1 c).some).trans
    (Equiv.sigmaFiberEquiv g)), fun x => ?_⟩
  exact ((e1 (f x)).some ⟨x, rfl⟩).2

theorem match_aux {N : ι → Finset X} {N' : κ → Finset X} {M n : ℕ}
    (hM : ∀ i j, i ≠ j → #(N i ∩ N j) ≤ M) (hn : ∀ i, n ≤ #(N i)) :
    ∀ (m : ℕ) (S : Finset ι) (S' : Finset κ), #S = m → #S' = m →
      (∀ x y, #{i ∈ S | x ∈ N i ∧ y ∈ N i} = #{j ∈ S' | x ∈ N' j ∧ y ∈ N' j}) →
      M * (m + 2) < 2 * n → S.val.map N = S'.val.map N' := by
  intro m
  induction m with
  | zero => intro S S' h1 h2 _ _; rw [card_eq_zero.1 h1, card_eq_zero.1 h2]; rfl
  | succ m ih =>
    intro S S' h1 h2 h hm
    obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ S, ∃ j ∈ S', N i = N' j := by
      by_contra hc; push Not at hc
      have : Nonempty S := by
        obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #S); exact ⟨⟨i, hi⟩⟩
      have h3 := two_mul_le (N := fun i : S => N i) (N' := fun j : S' => N' j) (M := M) (n := n)
        (fun x y => by rw [card_T_sub, card_T_sub, h]) (fun i j => hc i i.2 j j.2)
        (fun i j hij => hM i j (fun h => hij (Subtype.ext h))) (fun i => hn i)
      rw [Fintype.card_coe, h1] at h3; omega
    have e := ih (S.erase i) (S'.erase j) (by rw [card_erase_of_mem hi]; omega)
      (by rw [card_erase_of_mem hj]; omega) (fun x y => by
        have := h x y
        rw [← insert_erase hi, ← insert_erase hj, filter_insert, filter_insert, hij] at this
        split_ifs at this
        · rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp)] at this; omega
        · exact this) (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hm)
    rw [← insert_erase hi, ← insert_erase hj, insert_val_of_notMem (notMem_erase _ _),
      insert_val_of_notMem (notMem_erase _ _), Multiset.map_cons, Multiset.map_cons, e, hij]

/-- **Theorem.** Sets with at least `n` points, any two sharing at most `M`, are determined up to
order by their pair counts if there are fewer than `2 n / M - 2` of them. -/
theorem unique {N N' : ι → Finset X} {M n : ℕ} (h : SamePairs N N')
    (hM : ∀ i j, i ≠ j → #(N i ∩ N j) ≤ M) (hn : ∀ i, n ≤ #(N i))
    (hm : M * (Fintype.card ι + 2) < 2 * n) : ∃ σ : Equiv.Perm ι, ∀ i, N' i = N (σ i) := by
  suffices h' : ∀ c, #{x | N' x = c} = #{x | N x = c} by
    obtain ⟨σ, hσ⟩ := exists_match N' N (fun c => by convert h' c); exact ⟨σ, fun i => (hσ i).symm⟩
  intro c
  have e := congrArg (Multiset.count c) (match_aux (N' := N') hM hn _ univ univ card_univ card_univ
    (fun x y => by have := h x y; simpa [T, ← filter_and] using this) hm)
  rw [Multiset.count_map, Multiset.count_map] at e
  simpa [card_def, eq_comm] using e.symm

/-- The same, when all but the sets indexed by `S` are known. -/
theorem restore {N N' : ι → Finset X} {M n : ℕ} (S : Finset ι) (hS : ∀ i ∉ S, N i = N' i)
    (h : SamePairs N N') (hM : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → #(N i ∩ N j) ≤ M)
    (hn : ∀ i ∈ S, n ≤ #(N i)) (hm : M * (#S + 2) < 2 * n) :
    ∃ σ : Equiv.Perm ι, (∀ i ∉ S, σ i = i) ∧ ∀ i, N' i = N (σ i) := by
  have key : ∀ (F : ι → Finset X) (x y : X), #(T F x ∩ T F y) =
      #{i ∈ S | x ∈ F i ∧ y ∈ F i} + #{i ∈ Sᶜ | x ∈ F i ∧ y ∈ F i} := by
    intro F x y
    rw [← card_union_of_disjoint]
    · congr 1; ext z; simp; tauto
    · rw [disjoint_left]; intro z hz; simp at hz ⊢; tauto
  obtain ⟨σ, hσ⟩ := unique (N := fun i : S => N i) (N' := fun i : S => N' i) (M := M) (n := n)
    (fun x y => by
      have h1 := h x y
      rw [key N, key N'] at h1
      have h2 : ({i ∈ Sᶜ | x ∈ N i ∧ y ∈ N i} : Finset ι) = {i ∈ Sᶜ | x ∈ N' i ∧ y ∈ N' i} :=
        filter_congr fun i hi => by rw [hS i (mem_compl.1 hi)]
      rw [h2] at h1; rw [card_T_sub, card_T_sub]; omega)
    (fun i j hij => hM i i.2 j j.2 fun h => hij (Subtype.ext h)) (fun i => hn i i.2)
    (by rwa [Fintype.card_coe])
  refine ⟨Equiv.Perm.ofSubtype σ, fun i hi => Equiv.Perm.ofSubtype_apply_of_not_mem σ hi, fun i => ?_⟩
  by_cases hi : i ∈ S
  · rw [Equiv.Perm.ofSubtype_apply_of_mem σ hi]; exact hσ ⟨i, hi⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ hi, hS i hi]

/-- Erased sets of a design: every point is on `r` sets and every two points on `l`, before and
after. At `l = M = 1` and sets of `q + 1` points this says that `2 q - 1` erased lines of a
projective plane of order `q` can be restored in only one way. -/
theorem restore_design {N N' : ι → Finset X} {M n r l : ℕ} (S : Finset ι)
    (hS : ∀ i ∉ S, N i = N' i) (h1 : ∀ x, #(T N x) = r) (h1' : ∀ x, #(T N' x) = r)
    (h2 : ∀ x y, x ≠ y → #(T N x ∩ T N y) = l) (h2' : ∀ x y, x ≠ y → #(T N' x ∩ T N' y) = l)
    (hM : ∀ i j, i ≠ j → #(N i ∩ N j) ≤ M) (hn : ∀ i, n ≤ #(N i)) (hm : M * (#S + 2) < 2 * n) :
    ∃ σ : Equiv.Perm ι, (∀ i ∉ S, σ i = i) ∧ ∀ i, N' i = N (σ i) :=
  restore S hS (fun x y => by
    by_cases hxy : x = y
    · subst hxy; rw [inter_self, inter_self, h1, h1']
    · rw [h2 x y hxy, h2' x y hxy]) (fun i _ j _ => hM i j) (fun i _ => hn i) hm

/-! ### The limit cannot be raised -/

/-- Rows and columns of a `q × q` grid; the rows get the extra point `b`, the columns `!b`. -/
def line (q : ℕ) (b : Bool) : Fin q ⊕ Fin q → (Fin q × Fin q) ⊕ Bool → Prop
  | .inl i, .inl c => c.1 = i
  | .inr j, .inl c => c.2 = j
  | .inl _, .inr e => e = b
  | .inr _, .inr e => e = !b

/-- The same with every point repeated `M` times. -/
noncomputable def grid (q M : ℕ) (b : Bool) (i : Fin q ⊕ Fin q) :
    Finset (((Fin q × Fin q) ⊕ Bool) × Fin M) := {x | line q b i x.1}

theorem card_times {α : Type*} [Fintype α] (M : ℕ) (p : α → Prop)
    [DecidablePred fun x : α × Fin M => p x.1] :
    #{x : α × Fin M | p x.1} = #{a | p a} * M := by
  have : ({x : α × Fin M | p x.1} : Finset _) = ({a | p a} : Finset α) ×ˢ univ := by ext; simp
  rw [this, card_product, card_univ, Fintype.card_fin]

theorem card_sum {α β : Type*} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) [DecidablePred p] :
    #{x | p x} = #{a | p (.inl a)} + #{b | p (.inr b)} := by
  rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]

theorem card_grid (q M : ℕ) (b : Bool) (i : Fin q ⊕ Fin q) : #(grid q M b i) = (q + 1) * M := by
  rw [grid, card_times, card_sum]
  congr 2
  · rcases i with i | i
    · calc _ = #(({i} : Finset (Fin q)) ×ˢ (univ : Finset (Fin q))) := by
            congr 1; ext ⟨a, c⟩; simp [line, eq_comm]
        _ = q := by simp
    · calc _ = #((univ : Finset (Fin q)) ×ˢ ({i} : Finset (Fin q))) := by
            congr 1; ext ⟨a, c⟩; simp [line, eq_comm]
        _ = q := by simp
  · rcases i with i | i
    · exact card_eq_one.2 ⟨b, by ext e; rw [mem_filter, mem_singleton]; simp only [mem_univ, true_and, line]⟩
    · exact card_eq_one.2 ⟨!b, by ext e; rw [mem_filter, mem_singleton]; simp only [mem_univ, true_and, line]⟩

theorem grid_inter (q M : ℕ) (b : Bool) (i j : Fin q ⊕ Fin q) (hij : i ≠ j) :
    #(grid q M b i ∩ grid q M b j) ≤ M := by
  have e : #(grid q M b i ∩ grid q M b j) = #{x | line q b i x ∧ line q b j x} * M := by
    rw [grid, grid, ← filter_and]
    convert card_times M fun x => line q b i x ∧ line q b j x
  rw [e]
  refine (Nat.mul_le_mul_right M (?_ : _ ≤ 1)).trans (one_mul M).le
  rw [card_le_one]
  have nn : ∀ t : Bool, t ≠ !t := by decide
  intro x hx y hy
  rw [mem_filter] at hx hy
  obtain ⟨-, h1, h2⟩ := hx
  obtain ⟨-, h3, h4⟩ := hy
  rcases i with i | i <;> rcases j with j | j <;> rcases x with ⟨a, c⟩ | a <;>
    rcases y with ⟨a', c'⟩ | a' <;> simp only [line] at h1 h2 h3 h4 <;> subst_vars <;>
    first | rfl | exact absurd rfl hij | exact absurd ‹_ = !_› (nn _)

theorem card_one {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p] (c : α)
    (h : ∀ i, p i ↔ i = c) : #{i | p i} = 1 :=
  card_eq_one.2 ⟨c, by ext; simp [h]⟩

theorem card_none {α : Type*} [Fintype α] {p : α → Prop} [DecidablePred p] (h : ∀ i, ¬ p i) :
    #{i | p i} = 0 := by simp [h]

theorem card_every {q : ℕ} {p : Fin q → Prop} [DecidablePred p] (h : ∀ i, p i) :
    #{i | p i} = q := by simp [h]

theorem grid_pairs (q M : ℕ) : SamePairs (grid q M true) (grid q M false) := by
  rintro ⟨x, u⟩ ⟨y, v⟩
  simp only [T, grid, mem_filter, mem_univ, true_and, ← filter_and]
  rw [card_sum fun a => line q true a x ∧ line q true a y,
    card_sum fun a => line q false a x ∧ line q false a y]
  rcases x with ⟨a, c⟩ | a <;> rcases y with ⟨a', c'⟩ | a'
  · rfl
  · cases a'
    · rw [card_none (by simp [line]), card_one c (by simp [line, eq_comm]),
        card_one a (by simp [line, eq_comm]), card_none (by simp [line])]
    · rw [card_one a (by simp [line, eq_comm]), card_none (by simp [line]),
        card_none (by simp [line]), card_one c (by simp [line, eq_comm])]
  · cases a
    · rw [card_none (by simp [line]), card_one c' (by simp [line, eq_comm]),
        card_one a' (by simp [line, eq_comm]), card_none (by simp [line])]
    · rw [card_one a' (by simp [line, eq_comm]), card_none (by simp [line]),
        card_none (by simp [line]), card_one c' (by simp [line, eq_comm])]
  · cases a <;> cases a'
    · rw [card_none (by simp [line]), card_every (by simp [line]),
        card_every (by simp [line]), card_none (by simp [line])]; omega
    · rw [card_none (by simp [line]), card_none (by simp [line]),
        card_none (by simp [line]), card_none (by simp [line])]
    · rw [card_none (by simp [line]), card_none (by simp [line]),
        card_none (by simp [line]), card_none (by simp [line])]
    · rw [card_every (by simp [line]), card_none (by simp [line]),
        card_none (by simp [line]), card_every (by simp [line])]; omega

/-- For every `q ≥ 2` and `M ≥ 1` there are `2 q` sets of `n = (q + 1) M` points, any two sharing at
most `M`, that are not determined by their pair counts. Here `M (2 q + 2) = 2 n`, so the strict
inequality in `unique` cannot be replaced by `≤`. -/
theorem sharp (q M : ℕ) (hq : 2 ≤ q) (hM : 1 ≤ M) :
    SamePairs (grid q M true) (grid q M false) ∧
    (∀ i j, i ≠ j → #(grid q M true i ∩ grid q M true j) ≤ M) ∧
    (∀ i, #(grid q M true i) = (q + 1) * M) ∧
    M * (Fintype.card (Fin q ⊕ Fin q) + 2) = 2 * ((q + 1) * M) ∧
    ¬ ∃ σ : Equiv.Perm (Fin q ⊕ Fin q), ∀ i, grid q M false i = grid q M true (σ i) := by
  refine ⟨grid_pairs q M, grid_inter q M true, card_grid q M true, by simp; ring, ?_⟩
  rintro ⟨σ, h⟩
  have h1 := h (.inl ⟨0, by omega⟩)
  have mem : ∀ b i x (u : Fin M), (x, u) ∈ grid q M b i ↔ line q b i x := fun b i x u => by simp [grid]
  have h2 : ∀ x, line q false (.inl ⟨0, by omega⟩) x ↔ line q true (σ (.inl ⟨0, by omega⟩)) x :=
    fun x => by rw [← mem _ _ x ⟨0, hM⟩, ← mem _ _ x ⟨0, hM⟩, h1]
  rcases hs : σ (.inl ⟨0, by omega⟩) with i | i <;> rw [hs] at h2
  · have := h2 (.inr true); simp [line] at this
  · have a1 := (h2 (.inl (⟨0, by omega⟩, ⟨0, by omega⟩))).1 rfl
    have a2 := (h2 (.inl (⟨0, by omega⟩, ⟨1, by omega⟩))).1 rfl
    simp only [line] at a1 a2
    rw [← a1] at a2; simp at a2

end PairCounts
