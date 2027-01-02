import MetricDimension.Polarity

/-! Order 4. The plane is the cyclic one: points `0, ..., 20` and lines the translates of the
difference set `{7, 9, 14, 15, 18}`. Two polarities are treated: `x + y ∈ D`, with 5 absolute points,
and `x + 8 y ∈ D`, with 9. Their graphs have metric dimension 5 and 6. -/

open Finset

namespace MetricDimension.Four

/-- The difference set, as the binary digits of a number. -/
def D : ℕ := 2 ^ 7 + 2 ^ 9 + 2 ^ 14 + 2 ^ 15 + 2 ^ 18

def sym (x y : Fin 21) : Prop := D.testBit ((x.val + y.val) % 21) = true
def herm (x y : Fin 21) : Prop := D.testBit ((x.val + 8 * y.val) % 21) = true

instance : DecidableRel sym := fun _ _ => inferInstanceAs (Decidable (_ = true))
instance : DecidableRel herm := fun _ _ => inferInstanceAs (Decidable (_ = true))

theorem sym_polar : Polar sym 4 where
  symm := by decide +kernel
  deg := by decide +kernel
  meet := by decide +kernel
  card := by decide

theorem herm_polar : Polar herm 4 where
  symm := by decide +kernel
  deg := by decide +kernel
  meet := by decide +kernel
  card := by decide

theorem sym_absolute : (univ.filter fun x => sym x x).card = 5 := by decide +kernel
theorem herm_absolute : (univ.filter fun x => herm x x).card = 9 := by decide +kernel

/-- **Order 4, five absolute points.** The metric dimension is 5. -/
theorem sym_dimension : IsLeast (resolvingSizes (relGraph sym sym_polar.symm)) 5 := by
  constructor
  · refine ⟨{0, 1, 2, 3, 10}, by decide, (sym_polar.resolves_iff _).mpr ?_⟩
    unfold Sep; decide +kernel
  · rintro s ⟨S, rfl, hS⟩
    have := (sym_polar.lower_all ((sym_polar.resolves_iff S).mp hS)).1
    omega

/-- The line of `v` in the second polarity, as binary digits. -/
def row (v : ℕ) : ℕ :=
  (List.range 21).foldl (fun t y => if D.testBit ((v + 8 * y) % 21) then t + 2 ^ y else t) 0

def rows : List ℕ := (List.range 21).map row

/-- Two lines of points outside `m` meet `m` in the same set. -/
def dup (m : ℕ) : List ℕ → ℕ → List ℕ → Bool
  | [], _, _ => false
  | t :: l, v, seen =>
    if m.testBit v then dup m l (v + 1) seen
    else if seen.contains (Nat.land t m) then true
    else dup m l (v + 1) (Nat.land t m :: seen)

/-- Every way to add `k` points, all at least `i`, to `m` gives a repeated set. -/
def allBad (L : List ℕ) : ℕ → ℕ → ℕ → Bool
  | _, 0, m => dup m L 0 []
  | 0, _ + 1, _ => true
  | n + 1, k + 1, m => allBad L n (k + 1) m && allBad L n k (m + 2 ^ (20 - n))

set_option maxRecDepth 100000 in
theorem search : allBad rows 21 5 0 = true := by decide +kernel

/-- The binary digits of a set of numbers. -/
def mask (S : Finset ℕ) : ℕ := ∑ s ∈ S, 2 ^ s

lemma testBit_mask (S : Finset ℕ) (i : ℕ) : (mask S).testBit i = true ↔ i ∈ S := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, mask, Finset.toFinset_bitIndices_sum_two_pow]

lemma dup_spec (m : ℕ) : ∀ (l : List ℕ) (v : ℕ) (seen : List ℕ), dup m l v seen = true →
    (∃ i, ∃ t, l[i]? = some t ∧ m.testBit (v + i) = false ∧ Nat.land t m ∈ seen) ∨
    ∃ i j t u, i < j ∧ l[i]? = some t ∧ l[j]? = some u ∧ m.testBit (v + i) = false ∧
      m.testBit (v + j) = false ∧ Nat.land t m = Nat.land u m
  | [], v, seen, h => by simp [dup] at h
  | t :: l, v, seen, h => by
    unfold dup at h
    by_cases hb : m.testBit v = true
    · rw [ite_eq_left hb] at h
      rcases dup_spec m l (v + 1) seen h with ⟨i, t', h1, h2, h3⟩ | ⟨i, j, t', u, h0, h1, h2, h3, h4, h5⟩
      · exact .inl ⟨i + 1, t', by simpa using h1, by rw [← h2]; congr 1; omega, h3⟩
      · exact .inr ⟨i + 1, j + 1, t', u, by omega, by simpa using h1, by simpa using h2,
          by rw [← h3]; congr 1; omega, by rw [← h4]; congr 1; omega, h5⟩
    · rw [ite_eq_right hb] at h
      have hb : m.testBit v = false := by simpa using hb
      by_cases hc : seen.contains (Nat.land t m) = true
      · exact .inl ⟨0, t, by simp, by simpa using hb, by simpa using hc⟩
      · rw [ite_eq_right hc] at h
        rcases dup_spec m l (v + 1) _ h with ⟨i, t', h1, h2, h3⟩ | ⟨i, j, t', u, h0, h1, h2, h3, h4, h5⟩
        · rcases List.mem_cons.mp h3 with h3 | h3
          · exact .inr ⟨0, i + 1, t, t', by omega, by simp, by simpa using h1, by simpa using hb,
              by rw [← h2]; congr 1; omega, h3.symm⟩
          · exact .inl ⟨i + 1, t', by simpa using h1, by rw [← h2]; congr 1; omega, h3⟩
        · exact .inr ⟨i + 1, j + 1, t', u, by omega, by simpa using h1, by simpa using h2,
            by rw [← h3]; congr 1; omega, by rw [← h4]; congr 1; omega, h5⟩

lemma allBad_spec (L : List ℕ) : ∀ (n k : ℕ) (m : ℕ), n ≤ 21 → allBad L n k m = true →
    ∀ T : Finset ℕ, T.card = k → (∀ i ∈ T, 21 - n ≤ i ∧ i < 21) → dup (m + mask T) L 0 [] = true
  | n, 0, m, _, h, T, hT, _ => by
    rw [Finset.card_eq_zero.mp hT]
    have : allBad L n 0 m = dup m L 0 [] := by cases n <;> rfl
    rw [this] at h; simpa [mask] using h
  | 0, k + 1, m, _, _, T, hT, hr => by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have := hr i hi; omega
  | n + 1, k + 1, m, hn, h, T, hT, hr => by
    rw [allBad, Bool.and_eq_true] at h
    by_cases hm : 20 - n ∈ T
    · have e := allBad_spec L n k _ (by omega) h.2 (T.erase (20 - n))
        (by rw [Finset.card_erase_of_mem hm, hT]; rfl) fun i hi => by
          have h1 := Finset.ne_of_mem_erase hi
          have := hr i (Finset.mem_of_mem_erase hi); omega
      have s : mask T = 2 ^ (20 - n) + mask (T.erase (20 - n)) :=
        (Finset.add_sum_erase _ _ hm).symm
      rw [s, ← add_assoc]; exact e
    · exact allBad_spec L n (k + 1) m (by omega) h.1 T hT fun i hi => by
        have := hr i hi
        have : i ≠ 20 - n := fun e => hm (e ▸ hi)
        omega

lemma rows_get : ∀ i : Fin 21, rows[i.val]? = some (row i.val) := by decide +kernel

lemma row_bit : ∀ v s : Fin 21, (row v.val).testBit s.val = true ↔ herm v s := by decide +kernel

/-- **Order 4, nine absolute points.** The metric dimension is 6. -/
theorem herm_dimension : IsLeast (resolvingSizes (relGraph herm herm_polar.symm)) 6 := by
  constructor
  · refine ⟨{0, 1, 2, 3, 5, 8}, by decide, (herm_polar.resolves_iff _).mpr ?_⟩
    unfold Sep; decide +kernel
  · rintro s ⟨S, rfl, hS⟩
    have hS := (herm_polar.resolves_iff S).mp hS
    have five := (herm_polar.lower_all hS).1
    by_contra hlt
    have c5 : (S.map Fin.valEmbedding).card = 5 := by rw [Finset.card_map]; omega
    have d := allBad_spec rows 21 5 0 le_rfl search _ c5 (by simp)
    rw [zero_add] at d
    have len : ∀ i t, rows[i]? = some t → i < 21 := fun i t k => by
      have := (List.getElem?_eq_some_iff.mp k).1
      simpa [rows] using this
    rcases dup_spec _ _ _ _ d with ⟨_, _, _, _, k⟩ | ⟨i, j, t, u, h0, h1, h2, h3, h4, h5⟩
    · simp at k
    · have li := len i t h1
      have lj := len j u h2
      have r1 := rows_get ⟨i, li⟩
      have r2 := rows_get ⟨j, lj⟩
      simp only at r1 r2
      rw [h1] at r1; rw [h2] at r2
      have out : ∀ v (lv : v < 21), (mask (S.map Fin.valEmbedding)).testBit (0 + v) = false →
          (⟨v, lv⟩ : Fin 21) ∉ S := fun v lv k kS => by
        have := (testBit_mask (S.map Fin.valEmbedding) v).mpr
          (Finset.mem_map.mpr ⟨⟨v, lv⟩, kS, rfl⟩)
        rw [zero_add, this] at k; exact Bool.noConfusion k
      have := hS ⟨i, li⟩ (out i li h3) ⟨j, lj⟩ (out j lj h4) (by
        ext s
        simp only [pcode, mem_filter]
        refine and_congr_right fun sS => ?_
        have sb : (mask (S.map Fin.valEmbedding)).testBit s.val = true :=
          (testBit_mask _ _).mpr (Finset.mem_map.mpr ⟨s, sS, rfl⟩)
        have e := congrArg (fun x => x.testBit s.val) h5
        change (t &&& _).testBit _ = (u &&& _).testBit _ at e
        rw [Nat.testBit_and, Nat.testBit_and, sb, Bool.and_true, Bool.and_true,
          Option.some.inj r1, Option.some.inj r2] at e
        rw [← row_bit, ← row_bit]
        simp only [e])
      have := congrArg Fin.val this
      simp only at this
      omega

end MetricDimension.Four
