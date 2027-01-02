import UniformPaths.Match

/-!
# A basis of vectors whose labels do not meet, with constant 3

`exists_basis` of `UniformPaths.Match` with a better count of the labels: 3 in place of 4.
-/

open Finset Classical Submodule UniformPaths

namespace CB

variable {K W E X : Type*} [Field K] [AddCommGroup W] [Module K W] {v : E → W} {a b : E → X}

lemma labels_cons (F : Finset E) (e : E) (L : List E) :
    labels a b F (e :: L) ⊆ labels a b F L ∪ ({a e, b e} ∪
      (bl a b F e).biUnion fun f => {a f, b f} \ {a e, b e}) := by
  intro x hx
  simp only [labels, bls, List.toFinset_cons, mem_union, mem_image, mem_insert, List.mem_toFinset,
    mem_biUnion, mem_sdiff, mem_singleton] at hx ⊢
  rcases hx with ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · rcases hf with (rfl | hf) | hf | hf
    · tauto
    · exact Or.inl (Or.inl ⟨f, Or.inl hf, rfl⟩)
    · by_cases h : a f = a e ∨ a f = b e
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨f, hf, Or.inl rfl, h⟩)
    · exact Or.inl (Or.inl ⟨f, Or.inr hf, rfl⟩)
  · rcases hf with (rfl | hf) | hf | hf
    · tauto
    · exact Or.inl (Or.inr ⟨f, Or.inl hf, rfl⟩)
    · by_cases h : b f = a e ∨ b f = b e
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨f, hf, Or.inr rfl, h⟩)
    · exact Or.inl (Or.inr ⟨f, Or.inr hf, rfl⟩)

lemma other_label {e f : E} (h : Meet a b e f) : #(({a f, b f} : Finset X) \ {a e, b e}) ≤ 1 := by
  have : (({a f, b f} : Finset X) \ {a e, b e}) ⊆ {a f} ∨
      (({a f, b f} : Finset X) \ {a e, b e}) ⊆ {b f} := by
    rcases h with h | h | h | h
    · right; intro x hx; simp only [mem_sdiff, mem_insert, mem_singleton] at hx ⊢; grind
    · left; intro x hx; simp only [mem_sdiff, mem_insert, mem_singleton] at hx ⊢; grind
    · right; intro x hx; simp only [mem_sdiff, mem_insert, mem_singleton] at hx ⊢; grind
    · left; intro x hx; simp only [mem_sdiff, mem_insert, mem_singleton] at hx ⊢; grind
  rcases this with h | h <;> simpa using card_le_card h

lemma labels_card3 {F : Finset E} (_ : Good K v a b F) (L : List E) (hV : Valid K v a b F L) :
    #(labels a b F L) ≤ 3 * #(bls a b F L) := by
  induction L with
  | nil => simp [labels, bls]
  | cons e L ih =>
    obtain ⟨k1, k2, k3, k4, k5⟩ := hV
    have hd : Disjoint (bl a b F e) (bls a b F L) := by
      rw [disjoint_left]
      intro x hx hx'
      exact not_meet_of_labels k3 k4 (Or.inr hx') (mem_filter.1 hx).2
    have h1 := card_le_card (labels_cons (a := a) (b := b) F e L)
    have h2 : #((bl a b F e).biUnion fun f => ({a f, b f} : Finset X) \ {a e, b e}) ≤
        #(bl a b F e) * 1 := card_biUnion_le_card_mul _ _ _ fun f hf =>
          other_label (mem_filter.1 hf).2
    have h3 : #({a e, b e} : Finset X) ≤ 2 := card_le_two
    have h4 := card_union_le (labels a b F L) ({a e, b e} ∪
      (bl a b F e).biUnion fun f => ({a f, b f} : Finset X) \ {a e, b e})
    have h5 := card_union_le ({a e, b e} : Finset X)
      ((bl a b F e).biUnion fun f => ({a f, b f} : Finset X) \ {a e, b e})
    have := ih k1; have := card_pos.2 k5
    simp only [bls]
    rw [card_union_of_disjoint hd]
    omega

/-- **A basis without common labels.** -/
theorem exists_basis_of (k : ℕ) (v : E → W) (a b : E → X) [FiniteDimensional K W]
    (hlab : ∀ F L, Good K v a b F → Valid K v a b F L → #(labels a b F L) ≤ k * #(bls a b F L))
    (H : ∀ (I : Finset E) (Z : Finset X), LinearIndepOn K v (I : Set E) →
      (∃ e, v e ∉ span K (v '' (I : Set E))) →
      #Z ≤ k * (Module.finrank K (span K (Set.range v)) - #I - 1) →
      ∃ e, v e ∉ span K (v '' (I : Set E)) ∧ a e ∉ Z ∧ b e ∉ Z) :
    ∃ F : Finset E, Good K v a b F ∧ ∀ e, v e ∈ span K (v '' (F : Set E)) := by
  set r := Module.finrank K (span K (Set.range v)) with hr
  have card_le : ∀ F : Finset E, LinearIndepOn K v (F : Set E) → #F ≤ r := by
    intro F hF
    have h1 : Module.finrank K (span K (v '' (F : Set E))) = #F := by
      have := finrank_span_eq_card (R := K) (b := fun x : F => v x) hF
      rw [Fintype.card_coe] at this
      rw [← this, Set.image_eq_range]; rfl
    rw [← h1]
    exact Submodule.finrank_mono (span_mono (Set.image_subset_range _ _))
  -- the most members
  obtain ⟨F₀, hF₀, hmaxF⟩ : ∃ F, Good K v a b F ∧ ∀ F', Good K v a b F' → #F' ≤ #F := by
    obtain ⟨F, h1, h2⟩ := Nat.findGreatest_spec (P := fun n => ∃ F, Good K v a b F ∧ #F = n)
      (n := r) (Nat.zero_le _) ⟨∅, ⟨by simp, by simp⟩, rfl⟩
    exact ⟨F, h1, fun F' h' => h2 ▸ Nat.le_findGreatest (card_le F' h'.1) ⟨F', h', rfl⟩⟩
  by_contra hcon
  push Not at hcon
  -- the largest weight
  let P : ℕ → Prop := fun n => ∃ F L, Good K v a b F ∧ #F = #F₀ ∧ Valid K v a b F L ∧
    wt a b r F L = n
  have lenr : ∀ F L, Good K v a b F → Valid K v a b F L → L.length ≤ r := fun F L h1 h2 =>
    (length_le L h2).trans ((card_le_card (bls_subset F L)).trans (card_le F h1.1))
  have hPb : ∀ n, P n → n ≤ 3 * 4 ^ r * r := by
    rintro n ⟨F, L, h1, h2, h3, rfl⟩
    exact (wt_le r F L).trans (Nat.mul_le_mul_left _ (lenr F L h1 h3))
  obtain ⟨F, L, h1, h2, h3, h4⟩ := Nat.findGreatest_spec (P := P) (n := 3 * 4 ^ r * r)
    (Nat.zero_le _) ⟨F₀, [], hF₀, rfl, trivial, rfl⟩
  have hmaxW : ∀ n, P n → n ≤ wt a b r F L := fun n hn =>
    h4 ▸ Nat.le_findGreatest (hPb n hn) hn
  obtain ⟨e₀, he₀⟩ := hcon F h1
  have hsub : F \ bls a b F L ⊆ F := sdiff_subset
  have hcard : #(F \ bls a b F L) + #(bls a b F L) = #F :=
    card_sdiff_add_card_eq_card (bls_subset F L)
  have hFr : #F + 1 ≤ r := by
    have h0 : e₀ ∉ F := fun h => he₀ (subset_span ⟨e₀, h, rfl⟩)
    rw [← card_insert_of_notMem h0]
    refine card_le _ ?_
    rw [coe_insert]
    exact h1.1.insert he₀
  obtain ⟨e, he, hea, heb⟩ := H (F \ bls a b F L) (labels a b F L)
    (h1.1.mono (by exact_mod_cast hsub))
    ⟨e₀, fun h => he₀ (span_mono (Set.image_mono (by exact_mod_cast hsub)) h)⟩
    ((hlab F L h1 h3).trans (Nat.mul_le_mul_left _ (by omega)))
  by_cases hne : (bl a b F e).Nonempty
  · have h5 := hmaxW _ ⟨F, e :: L, h1, h2, ⟨h3, he, hea, heb, hne⟩, rfl⟩
    have h6 := bl_card_le h1 e
    simp only [wt] at h5
    have : 0 < (3 - #(bl a b F e)) * 4 ^ (r - L.length) := Nat.mul_pos (by omega) (by positivity)
    omega
  · obtain ⟨F', k1, k2⟩ := improve r L F e (lenr F L h1 h3) h1 h3 he hea heb
      (not_nonempty_iff_eq_empty.1 hne)
    rcases k2 with k2 | ⟨k2, L', -, k3, k4⟩
    · have := hmaxF F' k1; omega
    · have h5 := hmaxW _ ⟨F', L', k1, k2.trans h2, k3, rfl⟩
      have : 0 < 4 ^ (r + 1 - L.length) := by positivity
      omega

/-- Two labels at each member. -/
theorem exists_basis3 (v : E → W) (a b : E → X) [FiniteDimensional K W]
    (H : ∀ (I : Finset E) (Z : Finset X), LinearIndepOn K v (I : Set E) →
      (∃ e, v e ∉ span K (v '' (I : Set E))) →
      #Z ≤ 3 * (Module.finrank K (span K (Set.range v)) - #I) →
      ∃ e, v e ∉ span K (v '' (I : Set E)) ∧ a e ∉ Z ∧ b e ∉ Z) :
    ∃ F : Finset E, Good K v a b F ∧ ∀ e, v e ∈ span K (v '' (F : Set E)) :=
  exists_basis_of 3 v a b (fun _ L h1 h2 => labels_card3 h1 L h2) fun I Z h1 h2 h3 =>
    H I Z h1 h2 (h3.trans (by omega))

/-- One label at each member: this is Rado's theorem for vectors. -/
theorem exists_basis1 (v : E → W) (a : E → X) [FiniteDimensional K W]
    (H : ∀ (I : Finset E) (Z : Finset X), LinearIndepOn K v (I : Set E) →
      (∃ e, v e ∉ span K (v '' (I : Set E))) →
      #Z ≤ Module.finrank K (span K (Set.range v)) - #I - 1 →
      ∃ e, v e ∉ span K (v '' (I : Set E)) ∧ a e ∉ Z) :
    ∃ F : Finset E, Good K v a a F ∧ ∀ e, v e ∈ span K (v '' (F : Set E)) := by
  refine exists_basis_of 1 v a a (fun F L _ h2 => ?_) fun I Z h1 h2 h3 => ?_
  · have : labels a a F L ⊆ (bls a a F L).image a := by
      intro x hx
      have key : ∀ L : List E, Valid K v a a F L → ∀ e ∈ L, ∃ f ∈ bls a a F L, a f = a e := by
        intro L
        induction L with
        | nil => simp
        | cons e L ih =>
          rintro ⟨k1, -, -, -, f, hf⟩ e' he'
          rcases List.mem_cons.1 he' with rfl | he'
          · refine ⟨f, mem_union_left _ hf, ?_⟩
            have := (mem_filter.1 hf).2
            unfold Meet at this; simp only [or_self] at this; exact this.symm
          · obtain ⟨f, hf, h⟩ := ih k1 e' he'
            exact ⟨f, mem_union_right _ hf, h⟩
      simp only [labels, union_self, mem_image, mem_union, List.mem_toFinset] at hx ⊢
      obtain ⟨e, he | he, rfl⟩ := hx
      · exact key L h2 e he
      · exact ⟨e, he, rfl⟩
    rw [one_mul]; exact (card_le_card this).trans card_image_le
  · obtain ⟨e, h4, h5⟩ := H I Z h1 h2 (by omega)
    exact ⟨e, h4, h5, h5⟩

end CB
