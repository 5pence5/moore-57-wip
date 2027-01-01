import MolsParity.Explicit

/-!
# Orthogonal arrays of composite order

The product construction (MacNeish), and the construction of R. M. Wilson in the form needed here,
which leaves many replaceable linear pieces.
-/

namespace MolsParity

theorem OA.prod {k m n : ℕ} (A : OA k m) (B : OA k n) : Nonempty (OA k (m * n)) := by
  classical
  have hA : IsOA fun (r : (Fin m × Fin m) × (Fin n × Fin n)) (i : Fin k) =>
      (A.entry r.1 i, B.entry r.2 i) := fun i j hij =>
    (((Equiv.ofBijective _ (A.isOA i j hij)).prodCongr (Equiv.ofBijective _ (B.isOA i j hij))).trans
      (Equiv.prodProdProdComm _ _ _ _)).bijective
  exact ⟨(exists_OA_of_array (by simp) _ hA (Equiv.prodProdProdComm _ _ _ _)).choose⟩

/-- Keep only the first columns. -/
def OA.restrict {k K n : ℕ} (h : k ≤ K) (A : OA K n) : OA k n :=
  ⟨fun r i => A.entry r (Fin.castLE h i), fun _ _ hij =>
    A.isOA _ _ ((Fin.castLE_injective h).ne hij)⟩

/-- The one-point order. -/
theorem exists_OA_one (k : ℕ) : Nonempty (OA k 1) :=
  ⟨⟨fun _ _ => 0, fun _ _ _ => ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩⟩

theorem exists_OA_zero (k : ℕ) : Nonempty (OA k 0) :=
  ⟨⟨fun r _ => r.1, fun _ _ _ => ⟨fun x => x.1.elim0, fun y => y.1.elim0⟩⟩⟩

/-- `n` is *good* for `K` if each prime `p < K` dividing `n` divides it at least `K` times. -/
def Good (K n : ℕ) : Prop := ∀ p, p.Prime → p < K → p ∣ n → p ^ K ∣ n

/-- MacNeish's theorem, for good orders. -/
theorem exists_OA_of_good {K : ℕ} : ∀ n, Good K n → Nonempty (OA K n) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact fun _ => exists_OA_zero K
  | one => exact fun _ => exists_OA_one K
  | prime_pow p n hp hn =>
    intro h
    refine exists_OA_primePow (hp.isPrimePow.pow hn.ne') ?_
    rcases lt_or_ge p K with hpK | hpK
    · have h1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 (h p hp hpK (dvd_pow_self p hn.ne'))
      have h2 := Nat.lt_pow_self (n := n) hp.one_lt
      omega
    · exact (hpK.trans (Nat.le_self_pow hn.ne' p)).trans (Nat.le_succ _)
  | coprime a b ha hb hab iha ihb =>
    intro h
    obtain ⟨A⟩ := iha fun p hp hpK hpa =>
      (Nat.Coprime.pow_left K ((Nat.Coprime.coprime_dvd_left hpa hab))).dvd_of_dvd_mul_right
        (h p hp hpK (hpa.mul_right b))
    obtain ⟨B⟩ := ihb fun p hp hpK hpb =>
      (Nat.Coprime.pow_left K ((Nat.Coprime.coprime_dvd_left hpb hab.symm))).dvd_of_dvd_mul_left
        (h p hp hpK (hpb.mul_left a))
    exact A.prod B

/-- An orthogonal array on the symbols `Option F` with a row of `none`s. -/
theorem exists_normalised {F : Type*} [Fintype F] {k : ℕ} (D : OA k (Fintype.card F + 1)) :
    ∃ (D' : Fin (Fintype.card F + 1) × Fin (Fintype.card F + 1) → Fin k → Option F),
      IsOA D' ∧ ∀ i, D' (0, 0) i = none := by
  classical
  let e : Fin (Fintype.card F + 1) ≃ Option F := (Fintype.equivFinOfCardEq (by simp)).symm
  let c : Fin k → (Fin (Fintype.card F + 1) ≃ Option F) := fun i =>
    e.trans (Equiv.swap (e (D.entry (0, 0) i)) none)
  refine ⟨fun r i => c i (D.entry r i), fun i j hij => ?_, fun i => by simp [c]⟩
  exact ((Equiv.ofBijective _ (D.isOA i j hij)).trans ((c i).prodCongr (c j))).bijective

section wilson
variable {F : Type*} {k t u : ℕ}

/-- A cell of the construction: an ordinary symbol, or the extra symbol `w`. -/
def cell (s : Fin t) (w : Fin u) : Option F → (Fin t × F) ⊕ Fin u
  | some f => .inl (s, f)
  | none => .inr w

/-- **Wilson's construction.** From an `OA(k + 1, t)`, an `OA(k, q + 1)` and an `OA(k, u)` with
`u < t`, build arrays of order `q * t + u` with at least `t` replaceable linear pieces. -/
theorem exists_parityVector_wilson [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
    (hk2 : 2 ≤ k) (hk : k + 2 ≤ Fintype.card F) (B : OA (k + 1) t) (D : OA k (Fintype.card F + 1))
    (E : OA k u) (hut : u < t) (ht : Fintype.card (Pairs k) ≤ t) (v : Pairs k → ZMod 2) :
    ∃ A : OA k (Fintype.card F * t + u), A.parityVector = v := by
  classical
  obtain ⟨D', hD', hD0⟩ := exists_normalised D
  -- the last column of `B`
  let l : Fin t × Fin t → Fin t := fun r => B.entry r (Fin.last k)
  let ι := {r : Fin t × Fin t // ¬ (l r : ℕ) < u}
  let Q := ({r : Fin t × Fin t // (l r : ℕ) < u} × {y : Fin (Fintype.card F + 1) ×
    Fin (Fintype.card F + 1) // y ≠ (0, 0)}) ⊕ (Fin u × Fin u)
  let B₀ : Q → Fin k → (Fin t × F) ⊕ Fin u := fun q i => match q with
    | .inl (r, y) => cell (B.entry r.1 i.castSucc) ⟨l r.1, r.2⟩ (D' y.1 i)
    | .inr z => .inr (E.entry z i)
  have hlast : ∀ i : Fin k, i.castSucc ≠ Fin.last k := fun i => (Fin.castSucc_lt_last i).ne
  have cell_inj : ∀ {s s' : Fin t} {w w' : Fin u} {o o' : Option F}, cell s w o = cell s' w' o' →
      o = o' ∧ (o ≠ none → s = s') ∧ (o = none → w = w') := by
    intro s s' w w' o o' h
    rcases o with _ | f <;> rcases o' with _ | f' <;> simp_all [cell]
  have hnone : ∀ {i j : Fin k}, i ≠ j → ∀ {y}, y ≠ (0, 0) → D' y i = none → D' y j ≠ none := by
    intro i j hij y hy h1 h2
    exact hy ((hD' i j hij).1 (Prod.ext (h1.trans (hD0 i).symm) (h2.trans (hD0 j).symm)))
  refine exists_parityVector (F := F) (Q := Q) (ι := ι) (S := (Fin t × F) ⊕ Fin u) hF hk2 hk
    (by simp [mul_comm]) ?_ B₀ (fun r i f => .inl (B.entry r.1 i.castSucc, f)) ?_ v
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
    exact ht.trans this
  · intro a i j hij
    have hcij : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective k).ne hij
    constructor
    · rintro ((⟨⟨r, hr⟩, ⟨y, hy⟩⟩ | z) | ⟨⟨r, hr⟩, x⟩) ((⟨⟨r', hr'⟩, ⟨y', hy'⟩⟩ | z') | ⟨⟨r', hr'⟩, x'⟩) h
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
        rw [lin_inj ((a _).injective.ne hij) h1.2 h2.2]
    · -- pairs with exactly one extra symbol
      have mixed : ∀ i j : Fin k, i ≠ j → ∀ (s : Fin t) (f : F) (w : Fin u), ∃ q : Q,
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
        · obtain ⟨x, hx1, hx2⟩ := lin_surj ((a ⟨r, hlr⟩).injective.ne hij) f f'
          exact ⟨.inr (⟨r, hlr⟩, x), by simp [siteArray, hx1, hx2, hr.1, hr.2]⟩
      · obtain ⟨q, h1, h2⟩ := mixed i j hij s f w'
        exact ⟨.inl q, by simp [siteArray, h1, h2]⟩
      · obtain ⟨q, h1, h2⟩ := mixed j i hij.symm s' f' w
        exact ⟨.inl q, by simp [siteArray, h1, h2]⟩
      · obtain ⟨z, hz⟩ := (E.isOA i j hij).2 (w, w')
        simp only [Prod.mk.injEq] at hz
        exact ⟨.inl (.inr z), by simp [siteArray, B₀, hz.1, hz.2]⟩

end wilson

end MolsParity
