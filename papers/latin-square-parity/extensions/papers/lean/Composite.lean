import MolsParity.Products

/-!
# Composite regular blocks in Wilson's construction

Extension of the proof in MolsParity/Products.lean. The regular alphabet is
Fin m × F. A fixed OA at order m splits each regular block into m² sites.
Only the inner order needs to be an odd field order. All results in this file
are finite. No conclusion about the analytic sieve follows from them alone.
-/
namespace MolsParity

section
variable {F : Type*} {k m t u : ℕ}

/-- Prescribe the entire pair vector using the field inside each product block. -/
theorem exists_parityVector_composite [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (hk2 : 2 ≤ k) (hk : k + 2 ≤ Fintype.card F) (B : OA (k + 1) t)
    (J : OA k m) (hm : 0 < m) (D : OA k (m * Fintype.card F + 1))
    (E : OA k u) (hut : u < t) (ht : Fintype.card (Pairs k) ≤ t) (v : Pairs k → ZMod 2) :
    ∃ A : OA k (m * Fintype.card F * t + u), A.parityVector = v := by
  classical
  let G := Fin m × F
  have hcard : Fintype.card G = m * Fintype.card F := by simp [G]
  have DD : OA k (Fintype.card G + 1) := by rw [hcard]; exact D
  obtain ⟨D', hD', hD0⟩ := exists_normalised (F := G) DD
  -- the last column of `B`
  let l : Fin t × Fin t → Fin t := fun r => B.entry r (Fin.last k)
  let I := {r : Fin t × Fin t // ¬ (l r : ℕ) < u}
  let ι := I × (Fin m × Fin m)
  let Q := ({r : Fin t × Fin t // (l r : ℕ) < u} × {y : Fin (Fintype.card G + 1) ×
    Fin (Fintype.card G + 1) // y ≠ (0, 0)}) ⊕ (Fin u × Fin u)
  let B₀ : Q → Fin k → (Fin t × G) ⊕ Fin u := fun q i => match q with
    | .inl (r, y) => cell (B.entry r.1 i.castSucc) ⟨l r.1, r.2⟩ (D' y.1 i)
    | .inr z => .inr (E.entry z i)
  have hlast : ∀ i : Fin k, i.castSucc ≠ Fin.last k := fun i => (Fin.castSucc_lt_last i).ne
  have cell_inj : ∀ {s s' : Fin t} {w w' : Fin u} {o o' : Option G}, cell s w o = cell s' w' o' →
      o = o' ∧ (o ≠ none → s = s') ∧ (o = none → w = w') := by
    intro s s' w w' o o' h
    rcases o with _ | f <;> rcases o' with _ | f' <;> simp_all [cell]
  have hnone : ∀ {i j : Fin k}, i ≠ j → ∀ {y}, y ≠ (0, 0) → D' y i = none → D' y j ≠ none := by
    intro i j hij y hy h1 h2
    exact hy ((hD' i j hij).1 (Prod.ext (h1.trans (hD0 i).symm) (h2.trans (hD0 j).symm)))
  refine exists_parityVector (F := F) (Q := Q) (ι := ι) (S := (Fin t × G) ⊕ Fin u) hF hk2 hk
    (by simp [hcard, mul_comm]) ?_ B₀
    (fun r i f => .inl (B.entry r.1.1 i.castSucc, (J.entry r.2 i, f))) ?_ v
  · -- there are at least `t` replaceable pieces
    have h0 := hlast ⟨0, by omega⟩
    let w : Fin t := ⟨t - 1, by omega⟩
    have hs := (B.sigma h0).apply_symm_apply
    have hl : ∀ s, l ((B.sigma h0).symm (s, w)) = w := fun s => congrArg Prod.snd (hs (s, w))
    let d : Fin m := ⟨0, hm⟩
    have := Fintype.card_le_of_injective (fun s : Fin t =>
      (⟨⟨(B.sigma h0).symm (s, w), by rw [hl]; simp only [w]; omega⟩, (d, d)⟩ : ι)) (fun s s' h => by
        have h' : (B.sigma h0).symm (s, w) = (B.sigma h0).symm (s', w) :=
          Subtype.ext_iff.1 (congrArg Prod.fst h)
        exact congrArg Prod.fst ((B.sigma h0).symm.injective h'))
    rw [Fintype.card_fin] at this
    exact ht.trans this
  · intro a i j hij
    have hcij : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective k).ne hij
    constructor
    · rintro ((⟨⟨r, hr⟩, ⟨y, hy⟩⟩ | z) | ⟨⟨⟨r, hr⟩, z₁⟩, x⟩) ((⟨⟨r', hr'⟩, ⟨y', hy'⟩⟩ | z') | ⟨⟨⟨r', hr'⟩, z₂⟩, x'⟩) h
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
        have hz : z₁ = z₂ := (J.isOA _ _ hij).1 (Prod.ext (congrArg (@Prod.fst (Fin m) F) h1.2) (congrArg (@Prod.fst (Fin m) F) h2.2))
        subst hz
        rw [lin_inj ((a _).injective.ne hij) (congrArg (@Prod.snd (Fin m) F) h1.2) (congrArg (@Prod.snd (Fin m) F) h2.2)]
    · -- pairs with exactly one extra symbol
      have mixed : ∀ i j : Fin k, i ≠ j → ∀ (s : Fin t) (f : G) (w : Fin u), ∃ q : Q,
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
        · obtain ⟨z, hz⟩ := (J.isOA i j hij).2 (f.1, f'.1)
          simp only [Prod.mk.injEq] at hz
          obtain ⟨x, hx1, hx2⟩ := lin_surj ((a (⟨r, hlr⟩, z)).injective.ne hij) f.2 f'.2
          exact ⟨.inr ((⟨r, hlr⟩, z), x), by
            simp [siteArray, hx1, hx2, hr.1, hr.2, hz.1, hz.2]⟩
      · obtain ⟨q, h1, h2⟩ := mixed i j hij s f w'
        exact ⟨.inl q, by simp [siteArray, h1, h2]⟩
      · obtain ⟨q, h1, h2⟩ := mixed j i hij.symm s' f' w
        exact ⟨.inl q, by simp [siteArray, h1, h2]⟩
      · obtain ⟨z, hz⟩ := (E.isOA i j hij).2 (w, w')
        simp only [Prod.mk.injEq] at hz
        exact ⟨.inl (.inr z), by simp [siteArray, B₀, hz.1, hz.2]⟩

end

/-- Finite certificate with an odd prime power factor p. -/
theorem parityVector_of_factors {p k m t u : ℕ} (hk : 2 ≤ k)
    (hp : IsPrimePow p) (hp' : Odd p) (hkp : k + 2 ≤ p)
    (hm : 0 < m) (J : OA k m) (B : OA (k+1) t)
    (D : OA k (m*p+1)) (E : OA k u) (hu : u < t) (ht : (k-1)*(k-1) ≤ t)
    (v : Pairs k → ZMod 2) : ∃ A : OA k (m*p*t+u), A.parityVector = v := by
  classical
  obtain ⟨F, _, _, rfl⟩ := exists_field hp
  exact exists_parityVector_composite (F := F) (ringChar_ne_two hp') hk hkp B J hm D E
    hu ((card_pairs_le hk).trans ht) v

end MolsParity
#print axioms MolsParity.parityVector_of_factors
