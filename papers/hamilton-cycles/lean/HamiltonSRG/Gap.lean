import HamiltonSRG.Cert

/-! # Weights on gaps, sizes and spans

Used only for the parameters (162,21,0,3) with `b = 21` or `22`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HamSRG
open Finset

/-- total weight of a list of places, largest first: `C` for each, `f` of each difference -/
def W (f : ℕ → ℤ) (C : ℤ) : List ℕ → ℤ
  | [] => 0
  | x :: xs => W f C xs + C + (xs.map fun y => f (x - y)).sum

theorem ok_spec {f : ℕ → ℤ} {C Q w : ℤ} {b : ℕ} (pre : List ℕ) : ∀ (n h : ℕ) (xs : List ℕ),
    ok f C Q w b n h (h :: xs) (W f C (h :: xs)) = true → pre.length ≤ n → pre ≠ [] →
    (pre ++ h :: xs).Pairwise (· > ·) → (∀ x ∈ pre, x < b) →
    W f C (pre ++ h :: xs) ≤ Q + w * (pre ++ h :: xs).head (by simp) := by
  induction pre using List.reverseRecOn with
  | nil => intro n h xs _ _ h; exact absurd rfl h
  | append_singleton ys x ih =>
    intro n h xs hok hl _ hp hb
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hl; omega⟩
    have hx : h < x := by
      rw [List.append_assoc] at hp
      have := (List.pairwise_append.1 hp).2.1
      simp at this; exact this.1.1
    simp only [ok, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    have := (hok x (List.mem_range.2 (hb x (by simp)))).resolve_left
      (by rw [Nat.ble_eq]; omega)
    obtain ⟨h1, h2⟩ := this
    rcases eq_or_ne ys [] with rfl | hy
    · simpa [W] using h1
    · have := ih n x (h :: xs) (by rw [W]; exact h2) (by simp at hl; omega) hy
        (by simpa using hp) (fun z hz => hb z (by simp [hz]))
      simpa using this

theorem W_le {f : ℕ → ℤ} {C Q w F : ℤ} {b n : ℕ} (w0 : 0 ≤ w) (h0 : C ≤ Q)
    (hok : ok f C Q w b n 0 [0] C = true) (hf : ∀ d, 0 < d → d < b → f d ≤ F)
    (F0 : F ≤ 0) (big : C + (n + 1) * F ≤ 0) : ∀ l : List ℕ, (hl : l ≠ []) →
    l.Pairwise (· > ·) → (∀ x ∈ l, x < b) → l.getLast hl = 0 → W f C l ≤ Q + w * l.head hl := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro hl hp hb last
    rcases eq_or_ne xs [] with rfl | hx
    · simp at last; subst last; simpa [W] using h0
    · by_cases len : xs.length ≤ n
      · have e : x :: xs = (x :: xs).dropLast ++ 0 :: [] := by
          conv_lhs => rw [← List.dropLast_append_getLast hl, last]
        have ne : (x :: xs).dropLast ≠ [] := by
          rw [Ne, List.dropLast_eq_nil_iff]; simp; exact hx
        have := ok_spec (x :: xs).dropLast n 0 [] (by simpa [W] using hok)
          (by simpa using len) ne (by rw [← e]; exact hp)
          (fun z hz => hb z (List.mem_of_mem_dropLast hz))
        simpa only [← e] using this
      · rw [List.getLast_cons hx] at last
        have h1 := ih hx (List.pairwise_cons.1 hp).2 (fun z hz => hb z (by simp [hz])) last
        have h2 : (xs.map fun y => f (x - y)).sum ≤ xs.length * F := by
          have : ∀ ys : List ℕ, (∀ y ∈ ys, y < x) → (ys.map fun y => f (x - y)).sum ≤
              ys.length * F := by
            intro ys
            induction ys with
            | nil => intro _; simp
            | cons y ys ih =>
              intro h
              have a := ih fun z hz => h z (by simp [hz])
              have b' := h y (by simp)
              have c := hf (x - y) (by omega) (by have := hb x (by simp); omega)
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              push_cast; linarith
          exact this xs fun y hy => (List.pairwise_cons.1 hp).1 y hy
        have h3 : (xs.length : ℤ) * F ≤ (n + 1) * F :=
          mul_le_mul_of_nonpos_right (by omega) F0
        have h4 : xs.head hx < x := (List.pairwise_cons.1 hp).1 _ (List.head_mem hx)
        have h5 : w * (xs.head hx : ℤ) ≤ w * x := mul_le_mul_of_nonneg_left (by omega) w0
        rw [W, List.head_cons]; linarith

/-- the distance of two places -/
def dst (i j : ℕ) : ℕ := (i - j) + (j - i)

/-- the same weight for a finite set, with every pair counted twice -/
def WS (f : ℕ → ℤ) (C : ℤ) (B : Finset ℕ) : ℤ :=
  (∑ i ∈ B, ∑ j ∈ B, if i = j then 0 else f (dst i j)) + 2 * C * #B

theorem WS_eq (f : ℕ → ℤ) (C : ℤ) : ∀ l : List ℕ, l.Pairwise (· > ·) →
    WS f C l.toFinset = 2 * W f C l := by
  intro l
  induction l with
  | nil => intro _; simp [WS, W]
  | cons x xs ih =>
    intro hp
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
    have nx : x ∉ xs.toFinset := fun h => lt_irrefl _ (h1 x (List.mem_toFinset.1 h))
    have nd : xs.Nodup := h2.imp fun h => (ne_of_gt h)
    have s : ∑ y ∈ xs.toFinset, f (x - y) = (xs.map fun y => f (x - y)).sum :=
      List.sum_toFinset _ nd
    have e1 : ∑ j ∈ xs.toFinset, (if x = j then 0 else f (dst x j)) =
        ∑ y ∈ xs.toFinset, f (x - y) := sum_congr rfl fun y hy => by
      have := h1 y (List.mem_toFinset.1 hy)
      rw [ite_eq_right (by omega), dst, show y - x = 0 by omega, add_zero]
    have e2 : ∑ i ∈ xs.toFinset, (if i = x then 0 else f (dst i x)) =
        ∑ y ∈ xs.toFinset, f (x - y) := sum_congr rfl fun y hy => by
      have := h1 y (List.mem_toFinset.1 hy)
      rw [ite_eq_right (by omega), dst, show y - x = 0 by omega, zero_add]
    have := ih h2
    rw [WS] at this
    rw [WS, List.toFinset_cons, sum_insert nx, sum_insert nx, ite_eq_left rfl, e1]
    simp only [sum_insert nx, sum_add_distrib]
    rw [e2, card_insert_of_notMem nx, W, ← s]
    push_cast
    linarith

theorem WS_le {f : ℕ → ℤ} {C Q w F : ℤ} {b n : ℕ} (w0 : 0 ≤ w) (h0 : C ≤ Q)
    (hok : ok f C Q w b n 0 [0] C = true) (hf : ∀ d, 0 < d → d < b → f d ≤ F)
    (F0 : F ≤ 0) (big : C + (n + 1) * F ≤ 0) (B : Finset ℕ) (z : 0 ∈ B) (hb : ∀ x ∈ B, x < b) :
    WS f C B ≤ 2 * (Q + w * (B.max' ⟨0, z⟩ : ℕ)) := by
  have ne : B.sort (· ≥ ·) ≠ [] := by
    intro e; have := congrArg List.length e; simp at this; rw [this] at z; simp at z
  have p : (B.sort (· ≥ ·)).Pairwise (· > ·) := B.sortedGT_sort.pairwise
  have last : (B.sort (· ≥ ·)).getLast ne = 0 := by
    have h := List.getLast_mem ne
    have h0 : 0 ∈ B.sort (· ≥ ·) := by simpa using z
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem h0
    rw [List.getLast_eq_getElem]
    have := (List.pairwise_iff_getElem.1 p) i ((B.sort (· ≥ ·)).length - 1) hi (by omega)
    by_contra hne
    by_cases q : i < (B.sort (· ≥ ·)).length - 1
    · have := this q; omega
    · have : i = (B.sort (· ≥ ·)).length - 1 := by omega
      subst this; exact hne e
  have h := W_le w0 h0 hok hf F0 big _ ne p (by simpa using hb) last
  have e := WS_eq f C _ p
  rw [Finset.sort_toFinset] at e
  have m : (B.sort (· ≥ ·)).head ne ≤ B.max' ⟨0, z⟩ :=
    B.le_max' _ ((Finset.mem_sort _).1 (List.head_mem ne))
  have : w * ((B.sort (· ≥ ·)).head ne : ℤ) ≤ w * (B.max' ⟨0, z⟩ : ℕ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast m) w0
  rw [e]; linarith

end HamSRG
