import PermCode.Basic

/-!
# Joining codes along a pairwise balanced design (Bereg–Dukes, Theorem 3.1)
-/

namespace PermCode

open Function

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- A pairwise balanced design: every pair of distinct points lies in exactly one block. -/
def IsPBD (blocks : Finset (Finset V)) : Prop :=
  ∀ x y : V, x ≠ y → ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B

namespace Join

variable (blocks : Finset (Finset V)) (hP : IsPBD blocks)
  (code : ∀ B ∈ blocks, IPC {x // x ∈ B} r)

/-- The block through two distinct points. -/
noncomputable def blk (i x : V) (h : i ≠ x) : Finset V := (hP i x h).exists.choose

lemma blk_spec (i x : V) (h : i ≠ x) :
    blk blocks hP i x h ∈ blocks ∧ i ∈ blk blocks hP i x h ∧ x ∈ blk blocks hP i x h :=
  (hP i x h).exists.choose_spec

lemma blk_uniq (i x : V) (h : i ≠ x) (B : Finset V) (hB : B ∈ blocks) (hi : i ∈ B)
    (hx : x ∈ B) : B = blk blocks hP i x h :=
  (hP i x h).unique ⟨hB, hi, hx⟩ (blk_spec blocks hP i x h)

/-- The value of word `(i, j)` of the code on block `B`, at the point `x`. -/
def g (B : Finset V) (hB : B ∈ blocks) (i x : V) (hi : i ∈ B) (hx : x ∈ B) (j : Fin r) : V :=
  ((code B hB).π ⟨i, hi⟩ j ⟨x, hx⟩).1

lemma g_congr (B B' : Finset V) (h : B = B') (hB : B ∈ blocks) (hB' : B' ∈ blocks) (i x : V)
    (hi : i ∈ B) (hx : x ∈ B) (hi' : i ∈ B') (hx' : x ∈ B') (j : Fin r) :
    g blocks code B hB i x hi hx j = g blocks code B' hB' i x hi' hx' j := by
  subst h; rfl

lemma g_mem (B : Finset V) (hB : B ∈ blocks) (i x : V) (hi : i ∈ B) (hx : x ∈ B) (j : Fin r) :
    g blocks code B hB i x hi hx j ∈ B :=
  ((code B hB).π ⟨i, hi⟩ j ⟨x, hx⟩).2

lemma g_self (B : Finset V) (hB : B ∈ blocks) (i : V) (hi : i ∈ B) (j : Fin r) :
    g blocks code B hB i i hi hi j = i := by
  unfold g
  rw [((code B hB).fix _ _ _).mpr rfl]

lemma g_eq_iff (B : Finset V) (hB : B ∈ blocks) (i x : V) (hi : i ∈ B) (hx : x ∈ B)
    (j : Fin r) (y : V) (hy : y ∈ B) :
    g blocks code B hB i x hi hx j = y ↔ (code B hB).π ⟨i, hi⟩ j ⟨x, hx⟩ = ⟨y, hy⟩ := by
  unfold g
  constructor
  · intro h; exact Subtype.ext h
  · intro h; rw [h]

lemma g_ne (B : Finset V) (hB : B ∈ blocks) (i x : V) (hi : i ∈ B) (hx : x ∈ B) (j : Fin r)
    (hxi : x ≠ i) : g blocks code B hB i x hi hx j ≠ i := by
  intro h
  rw [g_eq_iff blocks code B hB i x hi hx j i hi] at h
  have h2 := ((code B hB).fix ⟨i, hi⟩ j ⟨i, hi⟩).mpr rfl
  have h3 := ((code B hB).π _ j).injective (h.trans h2.symm)
  exact hxi (congrArg Subtype.val h3)

lemma g_fix (B : Finset V) (hB : B ∈ blocks) (i x : V) (hi : i ∈ B) (hx : x ∈ B) (j : Fin r) :
    g blocks code B hB i x hi hx j = x ↔ x = i := by
  rw [g_eq_iff blocks code B hB i x hi hx j x hx, (code B hB).fix]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- The joined word. -/
noncomputable def f (i : V) (j : Fin r) (x : V) : V :=
  if h : i = x then i else
    g blocks code (blk blocks hP i x h) (blk_spec blocks hP i x h).1 i x
      (blk_spec blocks hP i x h).2.1 (blk_spec blocks hP i x h).2.2 j

lemma f_eq (B : Finset V) (hB : B ∈ blocks) (i x : V) (hi : i ∈ B) (hx : x ∈ B) (j : Fin r) :
    f blocks hP code i j x = g blocks code B hB i x hi hx j := by
  unfold f
  split_ifs with h
  · subst h; rw [g_self]
  · exact g_congr blocks code _ _ (blk_uniq blocks hP i x h B hB hi hx).symm _ _ _ _ _ _ _ _ _

lemma f_self (i : V) (j : Fin r) : f blocks hP code i j i = i := by
  unfold f; simp

lemma f_mem (i x : V) (h : i ≠ x) (j : Fin r) :
    f blocks hP code i j x ∈ blk blocks hP i x h ∧ f blocks hP code i j x ≠ i := by
  have hs := blk_spec blocks hP i x h
  rw [f_eq blocks hP code _ hs.1 i x hs.2.1 hs.2.2 j]
  exact ⟨g_mem _ _ _ _ _ _ _ _ _, g_ne _ _ _ _ _ _ _ _ _ (Ne.symm h)⟩

lemma f_fix (i : V) (j : Fin r) (x : V) : f blocks hP code i j x = x ↔ x = i := by
  by_cases h : i = x
  · subst h; simp [f_self]
  · have hs := blk_spec blocks hP i x h
    rw [f_eq blocks hP code _ hs.1 i x hs.2.1 hs.2.2 j, g_fix]

lemma f_inj (i : V) (j : Fin r) : Injective (f blocks hP code i j) := by
  intro x y hxy
  by_cases hx : i = x
  · subst hx
    by_contra hne
    have := (f_mem blocks hP code i y hne j).2
    rw [← hxy, f_self] at this; exact this rfl
  by_cases hy : i = y
  · subst hy
    have := (f_mem blocks hP code i x hx j).2
    rw [hxy, f_self] at this; exact absurd rfl this
  obtain ⟨hxB, hxi⟩ := f_mem blocks hP code i x hx j
  obtain ⟨hyB, -⟩ := f_mem blocks hP code i y hy j
  set v := f blocks hP code i j x with hv
  have hsx := blk_spec blocks hP i x hx
  have hsy := blk_spec blocks hP i y hy
  have hvi : i ≠ v := Ne.symm hxi
  have e1 := blk_uniq blocks hP i v hvi _ hsx.1 hsx.2.1 hxB
  rw [← hxy] at hyB
  have e2 := blk_uniq blocks hP i v hvi _ hsy.1 hsy.2.1 hyB
  set B := blk blocks hP i x hx
  have hyB' : y ∈ B := by rw [e1, ← e2]; exact hsy.2.2
  have h1 := f_eq blocks hP code B hsx.1 i x hsx.2.1 hsx.2.2 j
  have h2 := f_eq blocks hP code B hsx.1 i y hsx.2.1 hyB' j
  have h3 := h1.symm.trans (hxy.trans h2)
  unfold g at h3
  have := ((code B hsx.1).π ⟨i, hsx.2.1⟩ j).injective (Subtype.ext h3)
  exact congrArg Subtype.val this

/-- Agreement points of words with different first labels lie in the block through them. -/
lemma agree_mem (i i' : V) (hii : i ≠ i') (j j' : Fin r) (x : V)
    (hx : f blocks hP code i j x = f blocks hP code i' j' x) : x ∈ blk blocks hP i i' hii := by
  have hxi : i ≠ x := by
    rintro rfl
    rw [f_self] at hx
    exact hii ((f_fix blocks hP code i' j' i).mp hx.symm)
  have hxi' : i' ≠ x := by
    rintro rfl
    rw [f_self] at hx
    exact hii ((f_fix blocks hP code i j i').mp hx).symm
  obtain ⟨h1, h1'⟩ := f_mem blocks hP code i x hxi j
  obtain ⟨h2, -⟩ := f_mem blocks hP code i' x hxi' j'
  rw [hx] at h1
  set a := f blocks hP code i' j' x
  have hax : x ≠ a := by
    intro h
    have : f blocks hP code i j x = x := by rw [hx]; exact h.symm
    exact hxi ((f_fix blocks hP code i j x).mp this).symm
  have s1 := blk_spec blocks hP i x hxi
  have s2 := blk_spec blocks hP i' x hxi'
  have u1 := blk_uniq blocks hP x a hax _ s1.1 s1.2.2 h1
  have u2 := blk_uniq blocks hP x a hax _ s2.1 s2.2.2 h2
  have hi' : i' ∈ blk blocks hP i x hxi := by rw [u1, ← u2]; exact s2.2.1
  have := blk_uniq blocks hP i i' hii _ s1.1 s1.2.1 hi'
  rw [← this]; exact s1.2.2

lemma f_agree (i : V) (j : Fin r) (i' : V) (j' : Fin r) (x y : V) (hne : (i, j) ≠ (i', j'))
    (hx : f blocks hP code i j x = f blocks hP code i' j' x)
    (hy : f blocks hP code i j y = f blocks hP code i' j' y) : x = y := by
  by_cases hii : i = i'
  · subst hii
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    have key : ∀ z, f blocks hP code i j z = f blocks hP code i j' z → z = i := by
      intro z hz
      by_contra hzi
      have hiz : i ≠ z := Ne.symm hzi
      have s := blk_spec blocks hP i z hiz
      rw [f_eq blocks hP code _ s.1 i z s.2.1 s.2.2 j,
        f_eq blocks hP code _ s.1 i z s.2.1 s.2.2 j'] at hz
      unfold g at hz
      have hz' := Subtype.ext hz
      have hi1 := ((code _ s.1).fix ⟨i, s.2.1⟩ j ⟨i, s.2.1⟩).mpr rfl
      have hi2 := ((code _ s.1).fix ⟨i, s.2.1⟩ j' ⟨i, s.2.1⟩).mpr rfl
      have := (code _ s.1).agree _ _ _ _ _ _ (by simp [hjj]) hz' (hi1.trans hi2.symm)
      exact hzi (congrArg Subtype.val this)
    rw [key x hx, key y hy]
  · have hxC := agree_mem blocks hP code i i' hii j j' x hx
    have hyC := agree_mem blocks hP code i i' hii j j' y hy
    set C := blk blocks hP i i' hii
    have s := blk_spec blocks hP i i' hii
    rw [f_eq blocks hP code C s.1 i x s.2.1 hxC j, f_eq blocks hP code C s.1 i' x s.2.2 hxC j']
      at hx
    rw [f_eq blocks hP code C s.1 i y s.2.1 hyC j, f_eq blocks hP code C s.1 i' y s.2.2 hyC j']
      at hy
    unfold g at hx hy
    have hne' : ((⟨i, s.2.1⟩ : {x // x ∈ C}), j) ≠ (⟨i', s.2.2⟩, j') := by
      intro h; apply hii
      exact congrArg Subtype.val (Prod.ext_iff.mp h).1
    have := (code C s.1).agree _ _ _ _ _ _ hne' (Subtype.ext hx) (Subtype.ext hy)
    exact congrArg Subtype.val this

end Join

/-- **Bereg–Dukes, Theorem 3.1.** Codes on the blocks of a pairwise balanced design join
into a code on all points. -/
theorem join (blocks : Finset (Finset V)) (hP : IsPBD blocks)
    (code : ∀ B ∈ blocks, IPC {x // x ∈ B} r) : Nonempty (IPC V r) :=
  ⟨{ π := fun i j => mkPerm _ (Join.f_inj blocks hP code i j)
     fix := fun i j x => by simpa using Join.f_fix blocks hP code i j x
     agree := fun i j i' j' x y hne hx hy => by
       simp only [mkPerm_apply] at hx hy
       exact Join.f_agree blocks hP code i j i' j' x y hne hx hy }⟩

/-- Version with the block codes given by sizes. -/
theorem join_of_sizes (blocks : Finset (Finset V)) (hP : IsPBD blocks)
    (hcode : ∀ B ∈ blocks, HasIPC B.card r) : HasIPC (Fintype.card V) r := by
  classical
  have code : ∀ B ∈ blocks, IPC {x // x ∈ B} r := fun B hB =>
    Classical.choice ((hcode B hB).of_card (by simp))
  obtain ⟨C⟩ := join blocks hP code
  exact HasIPC.mk C

end PermCode
