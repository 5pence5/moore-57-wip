import Mathlib

/-!
# A basis of vectors whose labels do not meet

Every index `e` has a vector `v e` and two labels `a e`, `b e`. If outside every small set of labels
there are still vectors outside every given span, then some linearly independent indices span
everything, no two with a common label. This is the exchange argument of Haxell's theorem, for
linear independence in place of a system of representatives.
-/

open Finset Classical Submodule

namespace UniformPaths

variable {K W E X : Type*} [Field K] [AddCommGroup W] [Module K W] (v : E → W) (a b : E → X)

/-- `e` and `f` have a common label. -/
def Meet (e f : E) : Prop := a e = a f ∨ a e = b f ∨ b e = a f ∨ b e = b f

/-- The members of `F` that meet `e`. -/
noncomputable def bl (F : Finset E) (e : E) : Finset E := {f ∈ F | Meet a b e f}

/-- The members of `F` that meet a member of the list. -/
noncomputable def bls (F : Finset E) : List E → Finset E
  | [] => ∅
  | e :: L => bl a b F e ∪ bls F L

/-- The labels of the list and of the members of `F` that meet it. -/
noncomputable def labels (F : Finset E) (L : List E) : Finset X :=
  (L.toFinset ∪ bls a b F L).image a ∪ (L.toFinset ∪ bls a b F L).image b

variable (K) in
/-- The list of attempts, last one first. -/
def Valid (F : Finset E) : List E → Prop
  | [] => True
  | e :: L => Valid F L ∧ v e ∉ span K (v '' ↑(F \ bls a b F L)) ∧ a e ∉ labels a b F L ∧
      b e ∉ labels a b F L ∧ (bl a b F e).Nonempty

/-- The earliest attempts weigh most; fewer obstacles weigh more. -/
noncomputable def wt (M : ℕ) (F : Finset E) : List E → ℕ
  | [] => 0
  | e :: L => wt M F L + (3 - #(bl a b F e)) * 4 ^ (M - L.length)

variable (K) in
/-- Independent, and no two members meet. -/
def Good (F : Finset E) : Prop :=
  LinearIndepOn K v (F : Set E) ∧ ∀ e ∈ F, ∀ f ∈ F, Meet a b e f → e = f

variable {v a b}

lemma Meet.symm {e f : E} (h : Meet a b e f) : Meet a b f e := by
  unfold Meet at *; tauto

lemma meet_self (e : E) : Meet a b e e := Or.inl rfl

lemma bls_subset (F : Finset E) (L : List E) : bls a b F L ⊆ F := by
  induction L with
  | nil => simp [bls]
  | cons e L ih => exact union_subset (filter_subset _ _) ih

lemma mem_bls {F : Finset E} {L : List E} {f : E} :
    f ∈ bls a b F L ↔ f ∈ F ∧ ∃ e ∈ L, Meet a b e f := by
  induction L with
  | nil => simp [bls]
  | cons e L ih => simp only [bls, bl, mem_union, mem_filter, ih, List.mem_cons, exists_eq_or_imp]; tauto

lemma not_meet_of_labels {F : Finset E} {L : List E} {e f : E} (ha : a e ∉ labels a b F L)
    (hb : b e ∉ labels a b F L) (hf : f ∈ L ∨ f ∈ bls a b F L) : ¬ Meet a b e f := by
  have h : f ∈ L.toFinset ∪ bls a b F L := by simpa using hf
  have h1 : a f ∈ labels a b F L := mem_union_left _ (mem_image_of_mem _ h)
  have h2 : b f ∈ labels a b F L := mem_union_right _ (mem_image_of_mem _ h)
  rintro (h | h | h | h) <;> simp_all

lemma bl_card_le {F : Finset E} (hF : Good K v a b F) (e : E) : #(bl a b F e) ≤ 2 := by
  have h1 : ∀ x : X, #{f ∈ F | x = a f ∨ x = b f} ≤ 1 := by
    intro x
    rw [card_le_one]
    intro f hf g hg
    simp only [mem_filter] at hf hg
    refine hF.2 f hf.1 g hg.1 ?_
    unfold Meet
    rcases hf.2 with h | h <;> rcases hg.2 with h' | h' <;> simp [← h, ← h']
  calc #(bl a b F e) ≤ #({f ∈ F | a e = a f ∨ a e = b f} ∪ {f ∈ F | b e = a f ∨ b e = b f}) := by
        refine card_le_card fun f hf => ?_
        have h := (mem_filter.1 hf).1
        rcases (mem_filter.1 hf).2 with h1 | h1 | h1 | h1
        · exact mem_union_left _ (mem_filter.2 ⟨h, Or.inl h1⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨h, Or.inr h1⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨h, Or.inl h1⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨h, Or.inr h1⟩)
    _ ≤ _ := card_union_le _ _
    _ ≤ 1 + 1 := add_le_add (h1 _) (h1 _)

/-- Exchange: one member of `B` can be replaced by `e`. -/
lemma exchange {A B : Finset E} {e : E} (h1 : v e ∈ span K (v '' ↑A))
    (h2 : v e ∉ span K (v '' ↑(A \ B))) :
    ∃ f ∈ A, f ∈ B ∧ v f ∈ span K (v '' ↑(insert e (A.erase f))) := by
  have hex : (A.powerset.filter fun S => A \ B ⊆ S ∧ v e ∉ span K (v '' (S : Set E))).Nonempty :=
    ⟨A \ B, mem_filter.2 ⟨mem_powerset.2 sdiff_subset, Subset.rfl, h2⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ card hex
  simp only [mem_filter, mem_powerset] at hS
  obtain ⟨hSA, hBS, hSe⟩ := hS
  obtain ⟨f, hfA, hfS⟩ : ∃ f ∈ A, f ∉ S := by
    by_contra hcon
    push Not at hcon
    exact hSe (by rwa [Subset.antisymm hSA hcon])
  refine ⟨f, hfA, by_contra fun hB => hfS (hBS (mem_sdiff.2 ⟨hfA, hB⟩)), ?_⟩
  have h3 : v e ∈ span K (v '' ↑(insert f S)) := by
    by_contra hcon
    have := hmax (insert f S) (by
      simp only [mem_filter, mem_powerset]
      exact ⟨insert_subset hfA hSA, hBS.trans (subset_insert _ _), hcon⟩)
    rw [card_insert_of_notMem hfS] at this; omega
  rw [coe_insert, Set.image_insert_eq] at h3
  have h4 := mem_span_insert_exchange h3 hSe
  rw [← Set.image_insert_eq] at h4
  refine span_mono (Set.image_mono ?_) h4
  rw [← coe_insert]
  exact_mod_cast insert_subset_insert e fun x hx =>
    mem_erase.2 ⟨by rintro rfl; exact hfS hx, hSA hx⟩

/-- After the exchange, spans of sets that contain `A` are the same. -/
lemma span_exchange {A D : Finset E} {e f : E} (hAD : A ⊆ D) (h1 : v e ∈ span K (v '' ↑A))
    (h2 : v f ∈ span K (v '' ↑(insert e (A.erase f)))) :
    span K (v '' ↑(insert e (D.erase f))) = span K (v '' ↑D) := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases mem_insert.1 (by exact_mod_cast hx) with rfl | hx
    · exact span_mono (Set.image_mono (by exact_mod_cast hAD)) h1
    · exact subset_span ⟨x, by exact_mod_cast mem_of_mem_erase hx, rfl⟩
  · rw [span_le]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxf : x = f
    · subst hxf
      refine span_mono (Set.image_mono ?_) h2
      exact_mod_cast insert_subset_insert e (erase_subset_erase _ hAD)
    · exact subset_span ⟨x, by
        have : x ∈ insert e (D.erase f) := mem_insert_of_mem (mem_erase.2 ⟨hxf, by exact_mod_cast hx⟩)
        exact_mod_cast this, rfl⟩

lemma indep_insert {F : Finset E} {e : E} (hF : LinearIndepOn K v (F : Set E))
    (he : v e ∉ span K (v '' (F : Set E))) : LinearIndepOn K v ((insert e F : Finset E) : Set E) := by
  rw [coe_insert]; exact hF.insert he

section swap

variable {F : Finset E} {e f : E}

lemma bl_swap {g : E} (hg : ¬ Meet a b g e) :
    bl a b (insert e (F.erase f)) g = (bl a b F g).erase f := by
  ext x
  simp only [bl, mem_filter, mem_insert, mem_erase]
  constructor
  · rintro ⟨rfl | h, h2⟩
    · exact absurd h2 hg
    · exact ⟨h.1, h.2, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩

lemma bls_swap {L : List E} (hL : ∀ g ∈ L, ¬ Meet a b g e) (hf : f ∉ bls a b F L) :
    bls a b (insert e (F.erase f)) L = bls a b F L := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    simp only [bls, mem_union, not_or] at hf ⊢
    rw [ih (fun g hg => hL g (List.mem_cons_of_mem _ hg)) hf.2, bl_swap (hL g (by simp)),
      erase_eq_of_notMem hf.1]

lemma valid_swap {L : List E} {A : Finset E} (hL : ∀ g ∈ L, ¬ Meet a b g e)
    (heF : e ∉ bls a b F L)
    (hA : A = F \ bls a b F L) (hf : f ∈ A) (h1 : v e ∈ span K (v '' ↑A))
    (h2 : v f ∈ span K (v '' ↑(insert e (A.erase f)))) (hV : Valid K v a b F L) :
    Valid K v a b (insert e (F.erase f)) L ∧
      ∀ M, wt a b M (insert e (F.erase f)) L = wt a b M F L := by
  have hfL : f ∉ bls a b F L := by rw [hA] at hf; exact (mem_sdiff.1 hf).2
  suffices key : ∀ L', bls a b F L' ⊆ bls a b F L → (∀ g ∈ L', g ∈ L) → Valid K v a b F L' →
      Valid K v a b (insert e (F.erase f)) L' ∧
      ∀ M, wt a b M (insert e (F.erase f)) L' = wt a b M F L' from key L Subset.rfl (fun _ h => h) hV
  intro L' hs hm hV'
  induction L' with
  | nil => exact ⟨trivial, fun _ => rfl⟩
  | cons g L' ih =>
    obtain ⟨k1, k2, k3, k4, k5⟩ := hV'
    have hs' : bls a b F L' ⊆ bls a b F L := (subset_union_right).trans hs
    obtain ⟨i1, i2⟩ := ih hs' (fun x hx => hm x (List.mem_cons_of_mem _ hx)) k1
    have e1 : bls a b (insert e (F.erase f)) L' = bls a b F L' :=
      bls_swap (fun x hx => hL x (hm x (List.mem_cons_of_mem _ hx))) fun h => hfL (hs' h)
    have e2 : bl a b (insert e (F.erase f)) g = bl a b F g := by
      rw [bl_swap (hL g (hm g (by simp))), erase_eq_of_notMem fun h => hfL (hs (mem_union_left _ h))]
    have e3 : labels a b (insert e (F.erase f)) L' = labels a b F L' := by
      unfold labels; rw [e1]
    have e4 : insert e (F.erase f) \ bls a b F L' = insert e ((F \ bls a b F L').erase f) := by
      ext x
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h.1, h.2, h'⟩
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, fun h => heF (hs' h)⟩
        · exact ⟨Or.inr ⟨h.1, h.2.1⟩, h.2.2⟩
    refine ⟨⟨i1, ?_, by rwa [e3], by rwa [e3], by rwa [e2]⟩, fun M => ?_⟩
    · rw [e1, e4, span_exchange (A := A) (by rw [hA]; exact sdiff_subset_sdiff Subset.rfl hs') h1 h2]
      exact k2
    · simp only [wt, i2, e2]

lemma good_swap {A : Finset E} (hF : Good K v a b F) (hAF : A ⊆ F) (hf : f ∈ A)
    (he : bl a b F e = ∅) (h2 : v f ∈ span K (v '' ↑(insert e (A.erase f)))) :
    Good K v a b (insert e (F.erase f)) ∧ #(insert e (F.erase f)) = #F := by
  have hno : ∀ x ∈ F, ¬ Meet a b e x := fun x hx h => by
    have : x ∈ bl a b F e := mem_filter.2 ⟨hx, h⟩
    rw [he] at this; simp at this
  have heF : e ∉ F := fun h => hno e h (meet_self e)
  refine ⟨⟨indep_insert (hF.1.mono (by exact_mod_cast erase_subset f F)) fun hcon => ?_, ?_⟩, ?_⟩
  · have h3 : v f ∈ span K (v '' ↑(F.erase f)) := by
      refine (span_le.2 ?_) h2
      rintro _ ⟨x, hx, rfl⟩
      rcases mem_insert.1 (by exact_mod_cast hx) with rfl | hx
      · exact hcon
      · exact subset_span ⟨x, by exact_mod_cast erase_subset_erase f hAF hx, rfl⟩
    have h4 := (linearIndepOn_iff_notMem_span.1 hF.1) f (by exact_mod_cast hAF hf)
    exact h4 (by rwa [coe_erase] at h3)
  · intro x hx y hy hm
    rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
    · rfl
    · exact absurd hm (hno y (mem_of_mem_erase hy))
    · exact absurd hm.symm (hno x (mem_of_mem_erase ‹x ∈ F.erase f›))
    · exact hF.2 x (mem_of_mem_erase ‹_›) y (mem_of_mem_erase ‹_›) hm
  · rw [card_insert_of_notMem fun h => heF (mem_of_mem_erase h), card_erase_add_one (hAF hf)]

end swap

/-- An attempt without obstacles leads to more members or to a larger weight. -/
lemma improve (M : ℕ) (L : List E) : ∀ (F : Finset E) (e : E), L.length ≤ M → Good K v a b F →
    Valid K v a b F L → v e ∉ span K (v '' ↑(F \ bls a b F L)) → a e ∉ labels a b F L →
    b e ∉ labels a b F L → bl a b F e = ∅ →
    ∃ F', Good K v a b F' ∧ (#F < #F' ∨ #F' = #F ∧ ∃ L', L'.length ≤ L.length ∧
      Valid K v a b F' L' ∧ wt a b M F L + 4 ^ (M + 1 - L.length) ≤ wt a b M F' L') := by
  induction L with
  | nil =>
    intro F e _ hF _ he _ _ hb
    have hno : ∀ x ∈ F, ¬ Meet a b e x := fun x hx h => by
      have : x ∈ bl a b F e := mem_filter.2 ⟨hx, h⟩
      rw [hb] at this; simp at this
    simp only [bls, sdiff_empty] at he
    refine ⟨insert e F, ⟨indep_insert hF.1 he, ?_⟩, Or.inl ?_⟩
    · intro x hx y hy hm
      rcases mem_insert.1 hx with rfl | hx <;> rcases mem_insert.1 hy with rfl | hy
      · rfl
      · exact absurd hm (hno y hy)
      · exact absurd hm.symm (hno x ‹_›)
      · exact hF.2 x ‹_› y ‹_› hm
    · rw [card_insert_of_notMem fun h => hno e h (meet_self e)]; omega
  | cons g L ih =>
    intro F e hM hF hV he ha hb hbl
    obtain ⟨k1, k2, k3, k4, k5⟩ := hV
    simp only [List.length_cons] at hM ⊢
    have mono : labels a b F L ⊆ labels a b F (g :: L) := by
      have : L.toFinset ∪ bls a b F L ⊆ (g :: L).toFinset ∪ bls a b F (g :: L) := by
        intro x hx; simp only [bls, mem_union, List.mem_toFinset, List.mem_cons] at hx ⊢; tauto
      exact union_subset_union (image_subset_image this) (image_subset_image this)
    have ha' := fun h => ha (mono h)
    have hb' := fun h => hb (mono h)
    have pw : 4 ^ (M + 1 - L.length) = 4 * 4 ^ (M - L.length) := by
      rw [← pow_succ']; congr 1; omega
    have pw' : M + 1 - (L.length + 1) = M - L.length := by omega
    have w1 : (3 - #(bl a b F g)) * 4 ^ (M - L.length) ≤ 2 * 4 ^ (M - L.length) := by
      refine Nat.mul_le_mul_right _ ?_
      have := card_pos.2 k5; omega
    rw [pw']
    by_cases hc : v e ∈ span K (v '' ↑(F \ bls a b F L))
    swap
    · obtain ⟨F', h1, h2⟩ := ih F e (by omega) hF k1 hc ha' hb' hbl
      refine ⟨F', h1, h2.imp id fun ⟨h3, L', h4, h5, h6⟩ => ⟨h3, L', by omega, h5, ?_⟩⟩
      simp only [wt]; rw [pw] at h6; omega
    have hsd : F \ bls a b F (g :: L) = (F \ bls a b F L) \ bl a b F g := by
      simp only [bls]; rw [sdiff_sdiff_left]; congr 1; exact union_comm _ _
    rw [hsd] at he
    obtain ⟨f, hfA, hfB, hf⟩ := exchange hc he
    have hL : ∀ x ∈ L, ¬ Meet a b x e := fun x hx h =>
      not_meet_of_labels ha' hb' (Or.inl hx) h.symm
    have hge : ¬ Meet a b g e := fun h => not_meet_of_labels ha hb (Or.inl (by simp)) h.symm
    have heb : e ∉ bls a b F L := fun h => not_meet_of_labels ha' hb' (Or.inr h) (meet_self e)
    obtain ⟨i1, i2⟩ := valid_swap hL heb rfl hfA hc hf k1
    obtain ⟨j1, j2⟩ := good_swap hF sdiff_subset hfA hbl hf
    set F₁ := insert e (F.erase f) with hF₁
    have e1 : bls a b F₁ L = bls a b F L := bls_swap hL (mem_sdiff.1 hfA).2
    have e3 : labels a b F₁ L = labels a b F L := by unfold labels; rw [e1]
    have e2 : bl a b F₁ g = (bl a b F g).erase f := bl_swap hge
    have e4 : F₁ \ bls a b F L = insert e ((F \ bls a b F L).erase f) := by
      ext x
      simp only [hF₁, mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h.1, h.2, h'⟩
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, heb⟩
        · exact ⟨Or.inr ⟨h.1, h.2.1⟩, h.2.2⟩
    have hg1 : v g ∉ span K (v '' ↑(F₁ \ bls a b F₁ L)) := by
      rw [e1, e4, span_exchange Subset.rfl hc hf]; exact k2
    by_cases hne : (bl a b F₁ g).Nonempty
    · refine ⟨F₁, j1, Or.inr ⟨j2, g :: L, le_rfl, ⟨i1, hg1, by rwa [e3], by rwa [e3], hne⟩, ?_⟩⟩
      have c1 : #(bl a b F₁ g) + 1 = #(bl a b F g) := by rw [e2, card_erase_add_one hfB]
      have c2 := bl_card_le hF g
      simp only [wt, i2]
      have : 3 - #(bl a b F₁ g) = (3 - #(bl a b F g)) + 1 := by omega
      rw [this, add_mul]; omega
    · obtain ⟨F', h1, h2⟩ := ih F₁ g (by omega) j1 i1 hg1 (by rwa [e3]) (by rwa [e3])
        (not_nonempty_iff_eq_empty.1 hne)
      rw [j2, i2] at h2
      refine ⟨F', h1, h2.imp id fun ⟨h3, L', h4, h5, h6⟩ => ⟨h3, L', by omega, h5, ?_⟩⟩
      simp only [wt]; rw [pw] at h6; omega

lemma length_le {F : Finset E} (L : List E) (hV : Valid K v a b F L) :
    L.length ≤ #(bls a b F L) := by
  induction L with
  | nil => simp
  | cons g L ih =>
    obtain ⟨k1, k2, k3, k4, k5⟩ := hV
    have hd : Disjoint (bl a b F g) (bls a b F L) := by
      rw [disjoint_left]
      intro x hx hx'
      exact not_meet_of_labels k3 k4 (Or.inr hx') (mem_filter.1 hx).2
    simp only [bls, List.length_cons]
    rw [card_union_of_disjoint hd]
    have := ih k1; have := card_pos.2 k5; omega

lemma labels_card {F : Finset E} (L : List E) (hV : Valid K v a b F L) :
    #(labels a b F L) ≤ 4 * #(bls a b F L) := by
  have h1 := length_le L hV
  have h2 : #(L.toFinset ∪ bls a b F L) ≤ 2 * #(bls a b F L) := by
    refine (card_union_le _ _).trans ?_
    have := L.toFinset_card_le; omega
  refine (card_union_le _ _).trans ?_
  have h3 := card_image_le (s := L.toFinset ∪ bls a b F L) (f := a)
  have h4 := card_image_le (s := L.toFinset ∪ bls a b F L) (f := b)
  omega

lemma wt_le (M : ℕ) (F : Finset E) (L : List E) : wt a b M F L ≤ 3 * 4 ^ M * L.length := by
  induction L with
  | nil => simp [wt]
  | cons g L ih =>
    simp only [wt, List.length_cons]
    have : (3 - #(bl a b F g)) * 4 ^ (M - L.length) ≤ 3 * 4 ^ M :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
    nlinarith

/-- **A basis without common labels.** -/
theorem exists_basis [FiniteDimensional K W]
    (H : ∀ (I : Finset E) (Z : Finset X), LinearIndepOn K v (I : Set E) →
      (∃ e, v e ∉ span K (v '' (I : Set E))) →
      #Z ≤ 4 * (Module.finrank K (span K (Set.range v)) - #I) →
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
  have hFr := card_le F h1.1
  obtain ⟨e, he, hea, heb⟩ := H (F \ bls a b F L) (labels a b F L)
    (h1.1.mono (by exact_mod_cast hsub))
    ⟨e₀, fun h => he₀ (span_mono (Set.image_mono (by exact_mod_cast hsub)) h)⟩
    ((labels_card L h3).trans (by omega))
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

end UniformPaths
