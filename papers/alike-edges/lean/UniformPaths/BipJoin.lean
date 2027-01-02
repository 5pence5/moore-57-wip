import UniformPaths.Assemble
import UniformPaths.Normal

/-!
# Joining bipartite pieces

An Euler tour uses every connecting edge. So if the connecting edges are balanced in a bipartite
piece, the pairs in that piece are balanced too, and the path theorem for bipartite expanders
applies after a small change.
-/

open Finset Classical

namespace UniformPaths

/-- **Assumption** (Bradač and Janzer, arXiv 2605.15043, a special case of Theorem 6.4). In a
bipartite expander with equal parts and nearly equal degrees, a few given pairs, each with one vertex
in each part, can be joined by disjoint paths that together contain every vertex. -/
def PathCoverBip (a : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (d : ℕ)
    (γ : ℝ) (ι : Type) [Fintype ι] [Nonempty ι] (s e : ι → W) (c : W → Bool),
    (∀ x y, H.Adj x y → c x ≠ c y) → #{x | c x = true} = #{x | c x = false} →
    (∀ x, H.degree x ≤ d ∧ d ≤ H.degree x + Fintype.card ι) →
    0 < γ → γ ≤ 1 → Expands H d γ →
    Function.Injective s → Function.Injective e → (∀ i, c (s i) = true) →
    (∀ i, c (e i) = false) →
    C * (Fintype.card ι * Real.log (Fintype.card W) / γ) ^ a ≤ d →
    ∃ P : ι → List W, Covers H s e P

section euler

variable {P E : Type*} [Fintype P] {p q : E → P}

/-- A connected set of edges, even at every piece, has a closed trail that uses all of them. -/
theorem euler (T : Finset E) (q₀ : P) (even : ∑ e ∈ T, uu p q e = 0)
    (conn : ∀ X : Finset P, q₀ ∈ X → X ≠ univ → ∃ e ∈ T, ∃ i, src p q (e, i) ∈ X ∧
      tgt p q (e, i) ∉ X) :
    ∃ l, Tr p q q₀ q₀ l ∧ (l.map Prod.fst).Nodup ∧ (l.map Prod.fst).toFinset = T ∧
      ∀ c, c = q₀ ∨ ∃ d ∈ l, src p q d = c := by
  suffices key : ∀ n, ∀ l, Tr p q q₀ q₀ l → (l.map Prod.fst).Nodup → (∀ d ∈ l, d.1 ∈ T) →
      (∀ c, c = q₀ ∨ ∃ d ∈ l, src p q d = c) → #(T \ (l.map Prod.fst).toFinset) ≤ n →
      ∃ l, Tr p q q₀ q₀ l ∧ (l.map Prod.fst).Nodup ∧ (l.map Prod.fst).toFinset = T ∧
        ∀ c, c = q₀ ∨ ∃ d ∈ l, src p q d = c by
    obtain ⟨l, h1, h2, h3, h4⟩ := closed_trail T q₀ even conn
    exact key _ l h1 h2 h3 h4 le_rfl
  intro n
  induction n with
  | zero =>
    intro l h1 h2 h3 h4 h5
    refine ⟨l, h1, h2, Finset.Subset.antisymm ?_ ?_, h4⟩
    · intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx); exact h3 d hd
    · exact sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (Nat.le_zero.1 h5))
  | succ n ih =>
    intro l h1 h2 h3 h4 h5
    have k2 : (l.map Prod.fst).toFinset ⊆ T := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact h3 d hd
    set T₁ := T \ (l.map Prod.fst).toFinset with hT₁
    rcases T₁.eq_empty_or_nonempty with h0 | ⟨e, heT₁⟩
    · exact ⟨l, h1, h2, Finset.Subset.antisymm k2 (sdiff_eq_empty_iff_subset.1 h0), h4⟩
    obtain ⟨he, hel'⟩ := mem_sdiff.1 heT₁
    have hel : ∀ d ∈ l, d.1 ≠ e := fun d hd h =>
      hel' (List.mem_toFinset.2 (List.mem_map.2 ⟨d, hd, h⟩))
    set a := src p q (e, true) with ha
    set b := tgt p q (e, true) with hb
    have s1 : ∑ x ∈ T₁, uu p q x = 0 := by
      have k1 : ∑ x ∈ (l.map Prod.fst).toFinset, uu p q x = 0 := by
        rw [List.sum_toFinset _ h2, List.map_map]
        have := h1.sum
        rw [two_dl] at this; exact this
      have := sum_sdiff k2 (f := uu p q)
      rwa [k1, even, add_zero] at this
    have s2 : ∑ x ∈ T₁.erase e, uu p q x = dl b + dl a := by
      have k := add_sum_erase T₁ (uu p q) heT₁
      rw [s1, uu_dart (e, true), ← ha, ← hb] at k
      have h3 := congrArg (fun w => dl b + dl a + w) k
      simp only [add_zero] at h3
      rw [← h3]
      calc _ = (dl a + dl a) + (dl b + dl b) + ∑ x ∈ T₁.erase e, uu p q x := by
            rw [two_dl, two_dl]; simp
        _ = _ := by abel
    obtain ⟨l', k1, k3, k4⟩ := trail_exists _ _ b a rfl s2
    obtain ⟨A, B, rfl, j1, j2⟩ := h1.split (h4 a)
    have hl' : ∀ d ∈ l', d.1 ∈ T ∧ d.1 ∉ ((A ++ B).map Prod.fst) ∧ d.1 ≠ e := by
      intro d hd
      have := k4 d hd
      rw [mem_erase, hT₁, mem_sdiff, List.mem_toFinset] at this
      exact ⟨this.2.1, this.2.2, this.1⟩
    have hperm : (A ++ ((e, true) :: l') ++ B).Perm (((e, true) :: l') ++ (A ++ B)) := by
      rw [List.append_assoc]
      exact (List.perm_append_comm_assoc _ _ _)
    refine ih (A ++ ((e, true) :: l') ++ B)
      ((j1.append (show Tr p q a a ((e, true) :: l') from ⟨rfl, k1⟩)).append j2) ?_ ?_ ?_ ?_
    · rw [(hperm.map Prod.fst).nodup_iff, List.map_append, List.nodup_append, List.map_cons,
        List.nodup_cons]
      refine ⟨⟨fun h => ?_, k3⟩, h2, ?_⟩
      · obtain ⟨d, hd, e'⟩ := List.mem_map.1 h
        exact (hl' d hd).2.2 e'
      · intro x hx y hy hxy
        subst hxy
        rcases List.mem_cons.1 hx with rfl | hx
        · obtain ⟨d, hd, e'⟩ := List.mem_map.1 hy
          exact hel d hd e'
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
          exact (hl' d hd).2.1 hy
    · intro d hd
      rcases List.mem_append.1 (hperm.mem_iff.1 hd) with hd | hd
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact he
        · exact (hl' d hd).1
      · exact h3 d hd
    · intro c
      refine (h4 c).imp id fun ⟨d, hd, h⟩ => ⟨d, hperm.mem_iff.2 (List.mem_append_right _ hd), h⟩
    · have hlt : #(T \ ((A ++ ((e, true) :: l') ++ B).map Prod.fst).toFinset) < #T₁ := by
        refine card_lt_card ⟨fun x hx => ?_, fun h => ?_⟩
        · obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
          refine mem_sdiff.2 ⟨hx1, fun h => hx2 ?_⟩
          rw [List.mem_toFinset, (hperm.map Prod.fst).mem_iff, List.map_append, List.mem_append]
          exact Or.inr (List.mem_toFinset.1 h)
        · refine (mem_sdiff.1 (h heT₁)).2 ?_
          rw [List.mem_toFinset, (hperm.map Prod.fst).mem_iff]
          simp
      omega

end euler

/-- Balanced pairs in a regular bipartite expander, from `PathCoverBip`. -/
theorem balanced_cover {a : ℕ} (hp : PathCoverBip a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (d : ℕ) (γ : ℝ) (ι : Type)
      [Fintype ι] [Nonempty ι] (s e : ι → W) (c : W → Bool),
      (∀ x y, H.Adj x y → c x ≠ c y) → (∀ x, #{y | H.Adj x y} = d) → 0 < γ → γ ≤ 1 →
      Expands H d γ → Function.Injective s → Function.Injective e → (∀ i j, s i ≠ e j) →
      (#{i | c (s i) = true} + #{i | c (e i) = true} = Fintype.card ι) →
      3 * Fintype.card ι ≤ d → 2 * Fintype.card ι ≤ γ * d →
      C * (Fintype.card ι * Real.log (Fintype.card W) / γ) ^ a ≤ d →
      ∃ P : ι → List W, Covers H s e P := by
  obtain ⟨C, hC, hp⟩ := hp
  refine ⟨C * 2 ^ a, by positivity, ?_⟩
  intro W _ H d γ ι _ _ s e c hc hreg hγ hγ1 hex hs he hse hbal hd3 hdγ hd
  set m := Fintype.card ι with hm
  have hm0 : 0 < m := Fintype.card_pos
  have hd0 : 0 < d := by omega
  let bad : Finset ι := {i | c (s i) = c (e i)}
  -- new ends
  obtain ⟨b, binj, hb⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i : ι => ({y | H.Adj (e i) y ∧ y ∉ univ.image s ∧ y ∉ univ.image e} : Finset W))).1 (by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    refine le_trans ?_ (card_le_card (subset_biUnion_of_mem _ hi))
    have h1 : ({y | H.Adj (e i) y} : Finset W) ⊆
        ({y | H.Adj (e i) y ∧ y ∉ univ.image s ∧ y ∉ univ.image e} : Finset W) ∪
          (univ.image s ∪ univ.image e) := by
      intro y hy
      simp only [mem_union, mem_filter, mem_univ, true_and] at hy ⊢
      tauto
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := card_union_le (univ.image s) (univ.image e)
    have h4 : #(univ.image s) ≤ m := card_image_le
    have h5 : #(univ.image e) ≤ m := card_image_le
    have h6 : #S ≤ m := card_le_univ _
    rw [hreg] at h2
    omega)
  simp only [mem_filter, mem_univ, true_and, mem_image, not_exists] at hb
  let e' : ι → W := fun i => if i ∈ bad then b i else e i
  let R : Finset W := bad.image e
  have hRm : #R ≤ m := card_image_le.trans (card_le_univ _)
  have sR : ∀ i, s i ∉ R := fun i h => by
    obtain ⟨j, -, h⟩ := mem_image.1 h; exact hse i j h.symm
  have e'R : ∀ i, e' i ∉ R := fun i h => by
    obtain ⟨j, hj, h⟩ := mem_image.1 h
    simp only [e'] at h
    split_ifs at h with hi
    · exact (hb i).2.2 j h
    · exact hi (he h ▸ hj)
  have ce' : ∀ i, c (e' i) ≠ c (s i) := fun i => by
    simp only [e']
    split_ifs with hi
    · have h1 : c (s i) = c (e i) := (mem_filter.1 hi).2
      rw [h1]; exact (hc _ _ (hb i).1).symm
    · intro h; exact hi (mem_filter.2 ⟨mem_univ _, h.symm⟩)
  have e'inj : Function.Injective e' := by
    intro i j h
    simp only [e'] at h
    split_ifs at h
    · exact binj h
    · exact absurd h.symm ((hb i).2.2 j)
    · exact absurd h ((hb j).2.2 i)
    · exact he h
  have se' : ∀ i j, s i ≠ e' j := by
    intro i j h
    simp only [e'] at h
    split_ifs at h
    · exact (hb j).2.1 i h
    · exact hse i j h
  let W' := {w // w ∉ R}
  let H' : SimpleGraph W' := H.comap Subtype.val
  let σ : ι → W' := fun i => if c (s i) = true then ⟨s i, sR i⟩ else ⟨e' i, e'R i⟩
  let τ : ι → W' := fun i => if c (s i) = true then ⟨e' i, e'R i⟩ else ⟨s i, sR i⟩
  have cσ : ∀ i, c (σ i).1 = true := fun i => by
    simp only [σ]; split_ifs with h
    · exact h
    · have := ce' i; simp only [Bool.not_eq_true] at h; rw [h] at this; simpa using this
  have cτ : ∀ i, c (τ i).1 = false := fun i => by
    simp only [τ]; split_ifs with h
    · have := ce' i; rw [h] at this; simpa using this
    · simpa using h
  have σinj : Function.Injective σ := by
    intro i j h
    have h := congrArg Subtype.val h
    simp only [σ] at h
    split_ifs at h
    · exact hs h
    · exact absurd h (se' _ _)
    · exact absurd h.symm (se' _ _)
    · exact e'inj h
  have τinj : Function.Injective τ := by
    intro i j h
    have h := congrArg Subtype.val h
    simp only [τ] at h
    split_ifs at h
    · exact e'inj h
    · exact absurd h.symm (se' _ _)
    · exact absurd h (se' _ _)
    · exact hs h
  -- equal parts
  have parts : #{w | c w = true} = #{w | c w = false} := by
    refine Nat.eq_of_mul_eq_mul_right hd0 ?_
    have cnt : ∀ i, #{x : W × W | H.Adj x.1 x.2 ∧ c x.1 = i} = #{w | c w = i} * d := by
      intro i
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := ({w | c w = i} : Finset W))
        (fun x hx => by simp at hx ⊢; exact hx.2), ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun v hv => ?_
      rw [← hreg v]
      refine card_bij (fun x _ => x.2) ?_ ?_ ?_
      · rintro ⟨a, b⟩ h; simp only [mem_filter, mem_univ, true_and] at h ⊢; rw [← h.2]; exact h.1.1
      · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e
        simp only [mem_filter, mem_univ, true_and] at h h' e; rw [h.2, h'.2, e]
      · intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb hv ⊢
        exact ⟨(v, b), ⟨⟨hb, hv⟩, rfl⟩, rfl⟩
    rw [← cnt, ← cnt]
    refine card_bij (fun x _ => x.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
    · rintro ⟨x, y⟩ h
      simp only [mem_filter, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at h ⊢
      have := hc _ _ h.1; rw [h.2] at this
      exact ⟨h.1.symm, by simpa using this.symm⟩
    · rintro ⟨x, y⟩ h
      simp only [mem_filter, mem_univ, true_and] at h
      have := hc _ _ h.1; rw [h.2] at this
      exact ⟨(y, x), by simpa using ⟨h.1.symm, by simpa using this.symm⟩, rfl⟩
  have Rc : #{w ∈ R | c w = true} = #{w ∈ R | c w = false} := by
    have im : ∀ j, #{w ∈ R | c w = j} = #{i | c (s i) = j ∧ c (e i) = j} := by
      intro j
      rw [← card_image_of_injective _ he]
      congr 1; ext w
      simp only [R, bad, mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, h1, rfl⟩, h2⟩; exact ⟨i, ⟨h1.trans h2, h2⟩, rfl⟩
      · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨i, h1.trans h2.symm, rfl⟩, h2⟩
    rw [im, im]
    have k1 : #{i | c (s i) = true} = #{i | c (s i) = true ∧ c (e i) = true} +
        #{i | c (s i) = true ∧ c (e i) = false} := by
      rw [← card_filter_add_card_filter_not (s := ({i | c (s i) = true} : Finset ι))
        (fun i => c (e i) = true), filter_filter, filter_filter]
      simp
    have k2 : #{i | c (e i) = false} = #{i | c (s i) = true ∧ c (e i) = false} +
        #{i | c (s i) = false ∧ c (e i) = false} := by
      rw [← card_filter_add_card_filter_not (s := ({i | c (e i) = false} : Finset ι))
        (fun i => c (s i) = true), filter_filter, filter_filter]
      simp only [Bool.not_eq_true]
      congr 2 <;> ext i <;> simp [and_comm]
    have k3 : #{i | c (e i) = true} + #{i | c (e i) = false} = m := by
      have := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => c (e i) = true)
      simpa using this
    omega
  have sub : ∀ (Q : W → Prop) [DecidablePred Q], #{w : W' | Q w.1} + #{w ∈ R | Q w} = #{w | Q w} := by
    intro Q _
    have : #{w : W' | Q w.1} = #{w | w ∉ R ∧ Q w} := by
      refine card_bij (fun w _ => w.1) (fun w h => by simpa using ⟨w.2, (mem_filter.1 h).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) fun w h => ?_
      have h := (mem_filter.1 h).2
      exact ⟨⟨w, h.1⟩, by simpa using h.2, rfl⟩
    rw [this, ← card_union_of_disjoint]
    · congr 1; ext w; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
    · rw [disjoint_left]; intro w h1 h2
      exact (mem_filter.1 h1).2.1 (mem_filter.1 h2).1
  have parts' : #{w : W' | c w.1 = true} = #{w : W' | c w.1 = false} := by
    have h1 := sub (fun w => c w = true)
    have h2 := sub (fun w => c w = false)
    omega
  have degs : ∀ w : W', H'.degree w ≤ d ∧ d ≤ H'.degree w + m := by
    intro w
    have h1 := sub (fun y => H.Adj w.1 y)
    rw [hreg] at h1
    have h2 : #{y ∈ R | H.Adj w.1 y} ≤ m := (card_filter_le _ _).trans hRm
    have h3 : H'.degree w = #{y : W' | H.Adj w.1 y.1} := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext y; simp [H']
    omega
  have le01 : ∀ (p : Prop) [Decidable p], (if p then (1 : ℝ) else 0) ≤ 1 := fun p _ => by
    split <;> norm_num
  have hex' : Expands H' d (γ / 2) := by
    intro S hS
    let S' : Finset W := S.image Subtype.val
    have hS' : #S' = #S := card_image_of_injective _ Subtype.val_injective
    have hWW : Fintype.card W' ≤ Fintype.card W := Fintype.card_subtype_le _
    have h1 := hex S' (by rw [hS']; omega)
    rw [hS'] at h1
    have memS : ∀ w : W', w.1 ∈ S' ↔ w ∈ S := fun w =>
      ⟨fun h => by obtain ⟨w', h1, h2⟩ := mem_image.1 h; rwa [← Subtype.ext h2], mem_image_of_mem _⟩
    have h2 : edgeSum H (fun x y => if x ∈ S' ∧ y ∉ S' then 1 else 0) ≤
        edgeSum H' (fun x y => if x ∈ S ∧ y ∉ S then 1 else 0) + #S * m := by
      have e1 : ∀ φ : W → ℝ, (∀ w ∈ R, φ w = 0) → ∑ w, φ w = ∑ w : W', φ w.1 := by
        intro φ h0
        rw [← sum_subtype ({w | w ∉ R} : Finset W) (by simp) φ]
        symm
        refine sum_subset (subset_univ _) fun w _ hw => h0 w (by simpa using hw)
      have e2 : ∀ φ : W → ℝ, ∑ w, φ w = ∑ w : W', φ w.1 + ∑ w ∈ R, φ w := by
        intro φ
        rw [← sum_subtype ({w | w ∉ R} : Finset W) (by simp) φ, ← sum_filter_add_sum_filter_not
          univ (fun w => w ∉ R) φ]
        congr 2; ext w; simp
      unfold edgeSum
      rw [e1 _ (fun w hw => ?_)]
      swap
      · have : w ∉ S' := by
          intro h; obtain ⟨w', -, rfl⟩ := mem_image.1 h; exact w'.2 hw
        simp [this]
      have e3 : (#S : ℝ) * m = ∑ x : W', if x ∈ S then (m : ℝ) else 0 := by simp
      rw [e3, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [e2]
      refine add_le_add (le_of_eq ?_) ?_
      · refine sum_congr rfl fun y _ => ?_
        simp only [memS]; rfl
      · by_cases hx : x ∈ S
        · rw [ite_eq_left hx]
          calc _ ≤ ∑ w ∈ R, (1 : ℝ) := sum_le_sum fun y _ => by
                split
                · exact le01 _
                · norm_num
            _ ≤ m := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hRm
        · rw [ite_eq_right hx]
          refine le_of_eq (sum_eq_zero fun y _ => ?_)
          simp [memS, hx]
    have h3 : (#S : ℝ) * m ≤ γ / 2 * d * #S := by
      have : (m : ℝ) ≤ γ / 2 * d := by linarith
      nlinarith [(Nat.cast_nonneg #S : (0 : ℝ) ≤ #S)]
    have h1' : γ * d * #S ≤ edgeSum H (fun x y => if x ∈ S' ∧ y ∉ S' then 1 else 0) := h1
    have h5 : γ / 2 * d * #S ≤ edgeSum H' (fun x y => if x ∈ S ∧ y ∉ S then 1 else 0) := by linarith
    convert h5
  have hW'1 : 1 ≤ Fintype.card W' := Fintype.card_pos_iff.2 ⟨σ (Classical.arbitrary ι)⟩
  obtain ⟨P, hP⟩ := hp W' H' d (γ / 2) ι σ τ (fun w => c w.1) (fun x y h => hc _ _ h) parts' degs
    (by positivity) (by linarith) hex' σinj τinj cσ cτ (by
      refine le_trans ?_ hd
      have h1 : Real.log (Fintype.card W') ≤ Real.log (Fintype.card W) :=
        Real.log_le_log (by exact_mod_cast hW'1) (by exact_mod_cast Fintype.card_subtype_le _)
      have h2 : 0 ≤ Real.log (Fintype.card W') := Real.log_nonneg (by exact_mod_cast hW'1)
      calc C * (m * Real.log (Fintype.card W') / (γ / 2)) ^ a
          ≤ C * (m * Real.log (Fintype.card W) / (γ / 2)) ^ a := by gcongr
        _ = C * 2 ^ a * (m * Real.log (Fintype.card W) / γ) ^ a := by
            rw [mul_assoc, ← mul_pow]; congr 2; field_simp)
  -- undo the changes
  let P₁ : ι → List W := fun i =>
    (if c (s i) = true then P i else (P i).reverse).map Subtype.val
  have m₁ : ∀ i w, w ∈ P₁ i ↔ ∃ h : w ∉ R, (⟨w, h⟩ : W') ∈ P i := by
    intro i w
    simp only [P₁]
    split_ifs <;> simp [W']
  have c₁ : ∀ i, (P₁ i).IsChain H.Adj := by
    intro i
    simp only [P₁]
    rw [List.isChain_map]
    split_ifs
    · exact hP.chain i
    · rw [List.isChain_reverse]
      exact (hP.chain i).imp fun _ _ h => SimpleGraph.Adj.symm h
  have hd₁ : ∀ i, (P₁ i).head? = some (s i) := by
    intro i
    simp only [P₁]
    rw [List.head?_map]
    have h1 := hP.head i; have h2 := hP.last i
    simp only [σ, τ] at h1 h2
    split_ifs at h1 h2 ⊢
    · rw [h1]; rfl
    · rw [List.head?_reverse, h2]; rfl
  have ls₁ : ∀ i, (P₁ i).getLast? = some (e' i) := by
    intro i
    simp only [P₁]
    rw [List.getLast?_map]
    have h1 := hP.head i; have h2 := hP.last i
    simp only [σ, τ] at h1 h2
    split_ifs at h1 h2 ⊢
    · rw [h2]; rfl
    · rw [List.getLast?_reverse, h1]; rfl
  have nd₁ : ∀ i, (P₁ i).Nodup := by
    intro i
    simp only [P₁]
    refine List.Nodup.map Subtype.val_injective ?_
    split_ifs
    · exact hP.nodup i
    · exact List.nodup_reverse.2 (hP.nodup i)
  have eR : ∀ i, i ∈ bad → e i ∈ R := fun i hi => mem_image_of_mem _ hi
  let P₂ : ι → List W := fun i => if i ∈ bad then P₁ i ++ [e i] else P₁ i
  have m₂ : ∀ i w, w ∈ P₂ i ↔ w ∈ P₁ i ∨ (i ∈ bad ∧ w = e i) := by
    intro i w
    simp only [P₂]
    split_ifs with h <;> simp [h]
  refine ⟨P₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [P₂]
    split_ifs with hi
    · rw [List.isChain_append]
      refine ⟨c₁ i, by simp, ?_⟩
      intro x hx y hy
      rw [ls₁ i] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx hy
      subst hx; subst hy
      simp only [e', hi, ite_true]
      exact (hb i).1.symm
    · exact c₁ i
  · intro i
    simp only [P₂]
    split_ifs
    · rw [List.head?_append, hd₁ i]; rfl
    · exact hd₁ i
  · intro i
    simp only [P₂]
    split_ifs with hi
    · simp
    · rw [ls₁ i]; simp [e', hi]
  · intro i
    simp only [P₂]
    split_ifs with hi
    · rw [List.nodup_append]
      refine ⟨nd₁ i, by simp, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton] at hy
      obtain ⟨h, -⟩ := (m₁ i x).1 hx
      exact h (hxy.trans hy ▸ eR i hi)
    · exact nd₁ i
  · intro i j w h1 h2
    rw [m₂] at h1 h2
    rcases h1 with h1 | ⟨h1, rfl⟩ <;> rcases h2 with h2 | ⟨h2, h3⟩
    · obtain ⟨k1, k2⟩ := (m₁ _ _).1 h1
      obtain ⟨_, k3⟩ := (m₁ _ _).1 h2
      exact hP.disj _ _ _ k2 k3
    · obtain ⟨k1, -⟩ := (m₁ _ _).1 h1
      exact absurd (h3 ▸ eR j h2) k1
    · obtain ⟨k1, -⟩ := (m₁ _ _).1 h2
      exact absurd (eR i h1) k1
    · exact he h3
  · intro w
    by_cases hw : w ∈ R
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hw
      exact ⟨i, (m₂ _ _).2 (Or.inr ⟨hi, rfl⟩)⟩
    · obtain ⟨i, hi⟩ := hP.cover ⟨w, hw⟩
      exact ⟨i, (m₂ _ _).2 (Or.inl ((m₁ _ _).2 ⟨hw, hi⟩))⟩

end UniformPaths
