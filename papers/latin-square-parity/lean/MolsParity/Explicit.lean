import MolsParity.Sites

/-!
# Theorem 1.2: every parity vector occurs at the explicit orders `q * m`
-/

namespace MolsParity

/-! ### Small facts -/

theorem exists_field {q : ℕ} (hq : IsPrimePow q) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q := by
  obtain ⟨p, n, hp, hn, rfl⟩ := hq
  have : Fact p.Prime := ⟨hp.nat_prime⟩
  let : Fintype (GaloisField p n) := Fintype.ofFinite _
  exact ⟨GaloisField p n, inferInstance, inferInstance, by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']⟩

theorem ringChar_ne_two {F : Type*} [Field F] [Fintype F] (h : Odd (Fintype.card F)) :
    ringChar F ≠ 2 := fun h2 => by
  have := FiniteField.even_card_iff_char_two.1 h2
  have := Nat.odd_iff.1 h
  omega

theorem card_pairs_le {k : ℕ} (hk : 2 ≤ k) : Fintype.card (Pairs k) ≤ (k - 1) * (k - 1) := by
  have := Fintype.card_le_of_injective
    (fun p : Pairs k => ((⟨p.1.1, by have := p.2; have := p.1.2.isLt; omega⟩,
      ⟨p.1.2 - 1, by have := p.1.2.isLt; omega⟩) : Fin (k - 1) × Fin (k - 1))) (by
        rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', j'⟩, h'⟩ he
        simp only [Prod.mk.injEq, Fin.mk.injEq] at he
        have h1 : i < j := h
        have h2 : i' < j' := h'
        have : i = i' ∧ j = j' := ⟨Fin.ext he.1, Fin.ext (by omega)⟩
        simp [this.1, this.2])
  simpa using this

section linear
variable {F : Type*} [Field F]

theorem lin_inj {a b : F} (hab : a ≠ b) {x y : Fin 2 → F}
    (h1 : x 0 + a * x 1 = y 0 + a * y 1) (h2 : x 0 + b * x 1 = y 0 + b * y 1) : x = y := by
  have h3 : (a - b) * (x 1 - y 1) = 0 := by linear_combination h1 - h2
  have h4 : x 1 = y 1 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hab))
  have h5 : x 0 = y 0 := by rw [h4] at h1; exact add_right_cancel h1
  ext i; fin_cases i
  · exact h5
  · exact h4

theorem lin_surj {a b : F} (hab : a ≠ b) (u v : F) :
    ∃ x : Fin 2 → F, x 0 + a * x 1 = u ∧ x 0 + b * x 1 = v := by
  have h : a - b ≠ 0 := sub_ne_zero.2 hab
  refine ⟨![u - a * ((u - v) / (a - b)), (u - v) / (a - b)], ?_, ?_⟩
  · simp
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

/-- The columns of the full linear array: the slopes in `F`, and one more column. -/
def linCol : Option F → (Fin 2 → F) → F
  | none, x => x 1
  | some a, x => x 0 + a * x 1

theorem linCol_inj {c d : Option F} (hcd : c ≠ d) {x y : Fin 2 → F}
    (h1 : linCol c x = linCol c y) (h2 : linCol d x = linCol d y) : x = y := by
  have key : ∀ b : F, x 1 = y 1 → x 0 + b * x 1 = y 0 + b * y 1 → x = y := by
    intro b h h'
    rw [h] at h'
    ext i; fin_cases i
    · exact add_right_cancel h'
    · exact h
  rcases c with _ | a <;> rcases d with _ | b
  · exact absurd rfl hcd
  · exact key b h1 h2
  · exact key a h2 h1
  · exact lin_inj (fun h => hcd (by rw [h])) h1 h2

end linear

/-- There is an `OA(k, m)` for every prime power `m ≥ k - 1`. -/
theorem exists_OA_primePow {k m : ℕ} (hm : IsPrimePow m) (hk : k ≤ m + 1) : Nonempty (OA k m) := by
  classical
  obtain ⟨F, _, _, hF⟩ := exists_field hm
  obtain ⟨c⟩ : Nonempty (Fin k ↪ Option F) :=
    Function.Embedding.nonempty_of_card_le (by simpa [hF] using hk)
  have hcard : Fintype.card (F × F) = Fintype.card (Fin 2 → F) := by simp [sq]
  have hA : IsOA fun (x : Fin 2 → F) (i : Fin k) => linCol (c i) x := fun i j hij => by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, hcard.symm⟩
    simp only [Prod.mk.injEq] at h
    exact linCol_inj (c.injective.ne hij) h.1 h.2
  exact ⟨(exists_OA_of_array hF _ hA (Fintype.equivOfCardEq hcard)).choose⟩

/-- **Theorem 1.2.** Let `k ≥ 2`, let `q ≥ k + 2` be an odd prime power and let `m ≥ k - 1` be a
prime power. Then every vector is the parity vector of some `OA(k, q * m)`. -/
theorem exists_OA_parityVector {k q m : ℕ} (hk : 2 ≤ k) (hq : IsPrimePow q) (hq2 : Odd q)
    (hqk : k + 2 ≤ q) (hm : IsPrimePow m) (hmk : k ≤ m + 1) (v : Pairs k → ZMod 2) :
    ∃ A : OA k (q * m), A.parityVector = v := by
  classical
  obtain ⟨F, _, _, rfl⟩ := exists_field hq
  obtain ⟨T⟩ := exists_OA_primePow hm hmk
  refine exists_parityVector (F := F) (Q := Empty) (ι := Fin m × Fin m) (S := F × Fin m)
    (ringChar_ne_two hq2) hk hqk (by simp) ?_ (fun e => e.elim)
    (fun t i f => (f, T.entry t i)) ?_ v
  · refine (card_pairs_le hk).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul (by omega) (by omega)
  · intro a i j hij
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro (e | ⟨t, x⟩) (e' | ⟨t', x'⟩) h
      · exact e.elim
      · exact e.elim
      · exact e'.elim
      · simp only [siteArray, Prod.mk.injEq] at h
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
        have ht : t = t' := (T.isOA i j hij).1 (Prod.ext h2 h4)
        subst ht
        rw [lin_inj ((a t).injective.ne hij) h1 h3]
    · simp; ring

end MolsParity
