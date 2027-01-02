import MolsParity.Products

/-!
# Wilson's construction with blocks of composite order

The same array as in `Products.lean`, with the field `F` replaced by `F × Fin m` in the symbols.
Only the factor `F` has to carry a linear array.
-/

namespace MolsParity

variable {F : Type*} {k t u : ℕ}

/-- **Wilson's construction.** From an `OA(k + 1, t)`, an `OA(k, q * m + 1)`, an
`OA(k, u)` and an `OA(k, m)`, with `u < t` and `m > 0`, build arrays of order `q * m * t + u` with at
least `t` replaceable linear pieces of order `q`. The case `m = 1` is `exists_parityVector_wilson`. -/
theorem exists_parityVector_wilson_mul [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (hk2 : 2 ≤ k) (hk : k + 2 ≤ Fintype.card F) (B : OA (k + 1) t) {m : ℕ} (hm : 0 < m)
    (M : OA k m) (D : OA k (Fintype.card F * m + 1)) (E : OA k u) (hut : u < t) (ht : Fintype.card (Pairs k) ≤ t) (v : Pairs k → ZMod 2) :
    ∃ A : OA k (Fintype.card F * m * t + u), A.parityVector = v := by
  classical
  have hc : Fintype.card (F × Fin m) = Fintype.card F * m := by simp
  rw [← hc] at D
  obtain ⟨D', hD', hD0⟩ := exists_normalised D
  -- the last column of `B`
  let l : Fin t × Fin t → Fin t := fun r => B.entry r (Fin.last k)
  let ι := {r : Fin t × Fin t // ¬ (l r : ℕ) < u}
  let Q := ({r : Fin t × Fin t // (l r : ℕ) < u} × {y : Fin (Fintype.card (F × Fin m) + 1) ×
    Fin (Fintype.card (F × Fin m) + 1) // y ≠ (0, 0)}) ⊕ (Fin u × Fin u)
  let B₀ : Q → Fin k → (Fin t × (F × Fin m)) ⊕ Fin u := fun q i => match q with
    | .inl (r, y) => cell (B.entry r.1 i.castSucc) ⟨l r.1, r.2⟩ (D' y.1 i)
    | .inr z => .inr (E.entry z i)
  have hlast : ∀ i : Fin k, i.castSucc ≠ Fin.last k := fun i => (Fin.castSucc_lt_last i).ne
  have cell_inj : ∀ {s s' : Fin t} {w w' : Fin u} {o o' : Option (F × Fin m)}, cell s w o = cell s' w' o' →
      o = o' ∧ (o ≠ none → s = s') ∧ (o = none → w = w') := by
    intro s s' w w' o o' h
    rcases o with _ | f <;> rcases o' with _ | f' <;> simp_all [cell]
  have hnone : ∀ {i j : Fin k}, i ≠ j → ∀ {y}, y ≠ (0, 0) → D' y i = none → D' y j ≠ none := by
    intro i j hij y hy h1 h2
    exact hy ((hD' i j hij).1 (Prod.ext (h1.trans (hD0 i).symm) (h2.trans (hD0 j).symm)))
  refine exists_parityVector (F := F) (Q := Q) (ι := ι × (Fin m × Fin m)) (S := (Fin t × (F × Fin m)) ⊕ Fin u) hF hk2 hk
    (by simp; ring) ?_ B₀ (fun r i f => .inl (B.entry r.1.1 i.castSucc, (f, M.entry r.2 i))) ?_ v
  · -- there are at least `t` replaceable pieces
    have h0 := hlast ⟨0, by omega⟩
    let w : Fin t := ⟨t - 1, by omega⟩
    have hs := (B.sigma h0).apply_symm_apply
    have hl : ∀ s, l ((B.sigma h0).symm (s, w)) = w := fun s => congrArg Prod.snd (hs (s, w))
    have := Fintype.card_le_of_injective (fun s : Fin t =>
      (⟨(B.sigma h0).symm (s, w), by rw [hl]; simp only [w]; omega⟩ : ι)) (fun s s' h => by
        have h' : (B.sigma h0).symm (s, w) = (B.sigma h0).symm (s', w) := Subtype.ext_iff.1 h
        exact congrArg Prod.fst ((B.sigma h0).symm.injective h'))
    rw [Fintype.card_fin] at this
    have hm1 : 1 ≤ Fintype.card (Fin m × Fin m) := by
      rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos hm hm
    rw [Fintype.card_prod]
    exact (ht.trans this).trans (Nat.le_mul_of_pos_right _ hm1)
  · intro a i j hij
    have hcij : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective k).ne hij
    constructor
    · rintro ((⟨⟨r, hr⟩, ⟨y, hy⟩⟩ | z) | ⟨⟨⟨r, hr⟩, z₁⟩, x⟩) ((⟨⟨r', hr'⟩, ⟨y', hy'⟩⟩ | z') | ⟨⟨⟨r', hr'⟩, z₁'⟩, x'⟩) h
        <;> simp only [siteArray, B₀, Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h
      · obtain ⟨a1, a2, a3⟩ := cell_inj h1
        obtain ⟨b1, b2, b3⟩ := cell_inj h2
        have hyy : y = y' := (hD' i j hij).1 (Prod.ext a1 b1)
        have hl : ∀ {w w' : ℕ} (hw hw'), (⟨w, hw⟩ : Fin u) = ⟨w', hw'⟩ → w = w' :=
          fun _ _ h => congrArg Fin.val h
        have hrr : r = r' := by
          by_cases hi : D' y i = none
          · exact (B.isOA _ _ (hlast j)).1
              (Prod.ext (b2 (hnone hij hy hi)) (Fin.ext (hl _ _ (a3 hi))))
          · by_cases hj : D' y j = none
            · exact (B.isOA _ _ (hlast i)).1 (Prod.ext (a2 hi) (Fin.ext (hl _ _ (b3 hj))))
            · exact (B.isOA _ _ hcij).1 (Prod.ext (a2 hi) (b2 hj))
        subst hyy; subst hrr; rfl
      · exfalso
        have a1 := (cell_inj (s' := B.entry r i.castSucc) (o' := none) h1).1
        have b1 := (cell_inj (s' := B.entry r i.castSucc) (o' := none) h2).1
        exact hnone hij hy a1 b1
      · exfalso
        have a1 := (cell_inj (w' := ⟨l r, hr⟩) (o' := some _) h1)
        have b1 := (cell_inj (w' := ⟨l r, hr⟩) (o' := some _) h2)
        have : r = r' := (B.isOA _ _ hcij).1 (Prod.ext (a1.2.1 (by rw [a1.1]; simp))
          (b1.2.1 (by rw [b1.1]; simp)))
        subst this; exact hr' hr
      · exfalso
        have a1 := (cell_inj (s' := B.entry r' i.castSucc) (o' := none) h1.symm).1
        have b1 := (cell_inj (s' := B.entry r' i.castSucc) (o' := none) h2.symm).1
        exact hnone hij hy' a1 b1
      · have : z = z' := (E.isOA i j hij).1 (Prod.ext (Sum.inr.inj h1) (Sum.inr.inj h2))
        rw [this]
      · simp at h1
      · exfalso
        have a1 := (cell_inj (w' := ⟨l r', hr'⟩) (o' := some _) h1.symm)
        have b1 := (cell_inj (w' := ⟨l r', hr'⟩) (o' := some _) h2.symm)
        have : r' = r := (B.isOA _ _ hcij).1 (Prod.ext (a1.2.1 (by rw [a1.1]; simp))
          (b1.2.1 (by rw [b1.1]; simp)))
        subst this; exact hr hr'
      · simp at h1
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at h1 h2
        have : r = r' := (B.isOA _ _ hcij).1 (Prod.ext h1.1 h2.1)
        subst this
        have : z₁ = z₁' := (M.isOA i j hij).1 (Prod.ext h1.2.2 h2.2.2)
        subst this
        rw [lin_inj ((a _).injective.ne hij) h1.2.1 h2.2.1]
    · -- pairs with exactly one extra symbol
      have mixed : ∀ i j : Fin k, i ≠ j → ∀ (s : Fin t) (f : F × Fin m) (w : Fin u), ∃ q : Q,
          B₀ q i = .inl (s, f) ∧ B₀ q j = .inr w := by
        intro i j hij s f w
        obtain ⟨r, hr⟩ := (B.isOA _ _ (hlast i)).2 (s, ⟨w, w.isLt.trans hut⟩)
        obtain ⟨y, hy⟩ := (hD' i j hij).2 (some f, none)
        simp only [Prod.mk.injEq] at hr hy
        have hlr : (l r : ℕ) = w := congrArg Fin.val hr.2
        refine ⟨.inl (⟨r, by rw [hlr]; exact w.isLt⟩, ⟨y, ?_⟩), ?_, ?_⟩
        · rintro rfl; rw [hD0] at hy; simp at hy
        · simp [B₀, hy.1, cell, hr.1]
        · simp [B₀, hy.2, cell, hlr]
      rintro ⟨⟨s, f⟩ | w, ⟨s', f'⟩ | w'⟩
      · obtain ⟨r, hr⟩ := (B.isOA _ _ hcij).2 (s, s')
        simp only [Prod.mk.injEq] at hr
        by_cases hlr : (l r : ℕ) < u
        · obtain ⟨y, hy⟩ := (hD' i j hij).2 (some f, some f')
          simp only [Prod.mk.injEq] at hy
          refine ⟨.inl (.inl (⟨r, hlr⟩, ⟨y, ?_⟩)), ?_⟩
          · rintro rfl; rw [hD0] at hy; simp at hy
          · simp [siteArray, B₀, hy.1, hy.2, cell, hr.1, hr.2]
        · obtain ⟨z₁, hz⟩ := (M.isOA i j hij).2 (f.2, f'.2)
          simp only [Prod.mk.injEq] at hz
          obtain ⟨x, hx1, hx2⟩ := lin_surj ((a (⟨r, hlr⟩, z₁)).injective.ne hij) f.1 f'.1
          exact ⟨.inr ((⟨r, hlr⟩, z₁), x), by simp [siteArray, hx1, hx2, hr.1, hr.2, hz.1, hz.2]⟩
      · obtain ⟨q, h1, h2⟩ := mixed i j hij s f w'
        exact ⟨.inl q, by simp [siteArray, h1, h2]⟩
      · obtain ⟨q, h1, h2⟩ := mixed j i hij.symm s' f' w
        exact ⟨.inl q, by simp [siteArray, h1, h2]⟩
      · obtain ⟨z, hz⟩ := (E.isOA i j hij).2 (w, w')
        simp only [Prod.mk.injEq] at hz
        exact ⟨.inl (.inr z), by simp [siteArray, B₀, hz.1, hz.2]⟩

end MolsParity
