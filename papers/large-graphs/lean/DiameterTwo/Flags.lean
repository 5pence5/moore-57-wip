import Mathlib
/-! Partial flags on the even or on the odd ranks, and the walk between them. The walk is a linear
algebra form of odd-even transposition sort. -/
open Module
open scoped Classical
namespace Flags

variable {K U : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- A chain of subspaces, one of each rank `j ≤ dim U` with the parity of `ε`. Other entries are `⊥`. -/
structure IsPart (ε : ℕ) (F : ℕ → Submodule K U) : Prop where
  rank : ∀ j, j % 2 = ε % 2 → j ≤ finrank K U → finrank K (F j) = j
  step : ∀ j, j % 2 = ε % 2 → j + 2 ≤ finrank K U → F j ≤ F (j + 2)
  rest : ∀ j, ¬ (j % 2 = ε % 2 ∧ j ≤ finrank K U) → F j = ⊥

/-- Two parts of different parity come from one complete flag. -/
def Compat (E O : ℕ → Submodule K U) : Prop :=
  ∀ j, j + 1 ≤ finrank K U → E j ≤ O (j + 1) ∧ O j ≤ E (j + 1)

theorem Compat.symm {E O : ℕ → Submodule K U} (h : Compat E O) : Compat O E :=
  fun j hj => ⟨(h j hj).2, (h j hj).1⟩

theorem IsPart.mono {ε : ℕ} {F : ℕ → Submodule K U} (h : IsPart ε F) (i j : ℕ) (hi : i % 2 = ε % 2)
    (hj : j % 2 = ε % 2) (ij : i ≤ j) (jt : j ≤ finrank K U) : F i ≤ F j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 2 * k := ⟨(j - i) / 2, by omega⟩
  clear ij
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (by omega) (by omega)).trans (h.step _ (by omega) (by omega))

theorem exists_mid (A B : Submodule K U) (h : A ≤ B) (a : ℕ) (hA : finrank K A = a)
    (hB : finrank K B = a + 2) (I : ℕ → Prop) (Y : ℕ → Submodule K U)
    (hY : ∀ i j, I i → I j → i ≤ j → Y i ≤ Y j) :
    ∃ W, A ≤ W ∧ W ≤ B ∧ finrank K W = a + 1 ∧ ∀ m, I m →
      min (finrank K (A ⊓ Y m : Submodule K U) + 1) (finrank K (B ⊓ Y m : Submodule K U))
        ≤ finrank K (W ⊓ Y m : Submodule K U) := by
  have add : ∀ (C : Submodule K U) (v : U), v ∉ C → finrank K (C ⊔ K ∙ v : Submodule K U) = finrank K C + 1 := by
    intro C v hv
    have v0 : v ≠ 0 := fun h0 => hv (h0 ▸ C.zero_mem)
    have d : C ⊓ K ∙ v = ⊥ := by
      rw [← disjoint_iff]
      exact (Submodule.disjoint_span_singleton' v0).2 hv
    have := Submodule.finrank_sup_add_finrank_inf_eq C (K ∙ v)
    rw [d, finrank_bot, finrank_span_singleton v0] at this
    omega
  by_cases c : ∃ m, I m ∧ ∃ v ∈ B ⊓ Y m, v ∉ A
  · obtain ⟨⟨i0, v, hv, hvA⟩, hmin⟩ := And.intro (Nat.find_spec c) (fun m => Nat.find_min c (m := m))
    refine ⟨A ⊔ K ∙ v, le_sup_left, sup_le h ((Submodule.span_singleton_le_iff_mem _ _).2 hv.1), by
      rw [add A v hvA, hA], fun m hm => ?_⟩
    by_cases lt : m < Nat.find c
    · have : B ⊓ Y m ≤ A := fun w hw => by
        by_contra hwA
        exact hmin m lt ⟨hm, w, hw, hwA⟩
      exact (min_le_right _ _).trans (Submodule.finrank_mono (le_inf (this.trans le_sup_left) inf_le_right))
    · have vm : v ∈ Y m := hY _ _ i0 hm (not_lt.1 lt) hv.2
      refine (min_le_left _ _).trans ?_
      rw [← add (A ⊓ Y m) v (fun h => hvA h.1)]
      exact Submodule.finrank_mono (le_inf (sup_le_sup_right inf_le_left _)
        (sup_le inf_le_right ((Submodule.span_singleton_le_iff_mem _ _).2 vm)))
  · have all : ∀ m, I m → B ⊓ Y m ≤ A := fun m hm w hw => by
      by_contra hwA; exact c ⟨m, hm, w, hw, hwA⟩
    obtain ⟨v, hv, hvA⟩ : ∃ v ∈ B, v ∉ A := by
      by_contra hc; push Not at hc
      have := Submodule.finrank_mono (show B ≤ A from hc); omega
    exact ⟨A ⊔ K ∙ v, le_sup_left, sup_le h ((Submodule.span_singleton_le_iff_mem _ _).2 hv), by
      rw [add A v hvA, hA], fun m hm => (min_le_right _ _).trans
        (Submodule.finrank_mono (le_inf ((all m hm).trans le_sup_left) inf_le_right))⟩

/-- One round of the sort. -/
theorem round {ε δ : ℕ} {x y : ℕ → Submodule K U} (hx : IsPart ε x) (hy : IsPart δ y) :
    ∃ x', IsPart (ε + 1) x' ∧ Compat x x' ∧ ∀ j, (j + 1) % 2 = (ε + 1) % 2 → j + 2 ≤ finrank K U →
      ∀ m, m % 2 = δ % 2 → m ≤ finrank K U →
      min (finrank K (x j ⊓ y m : Submodule K U) + 1) (finrank K (x (j + 2) ⊓ y m : Submodule K U))
        ≤ finrank K (x' (j + 1) ⊓ y m : Submodule K U) := by
  have ex : ∀ j, ∃ W, (j % 2 = ε % 2 ∧ j + 2 ≤ finrank K U) → x j ≤ W ∧ W ≤ x (j + 2) ∧
      finrank K W = j + 1 ∧ ∀ m, (m % 2 = δ % 2 ∧ m ≤ finrank K U) →
      min (finrank K (x j ⊓ y m : Submodule K U) + 1) (finrank K (x (j + 2) ⊓ y m : Submodule K U))
        ≤ finrank K (W ⊓ y m : Submodule K U) := by
    intro j
    by_cases h : j % 2 = ε % 2 ∧ j + 2 ≤ finrank K U
    · obtain ⟨W, hW⟩ := exists_mid (x j) (x (j + 2)) (hx.step j h.1 h.2) j (hx.rank j h.1 (by omega))
        (hx.rank _ (by omega) h.2) (fun m => m % 2 = δ % 2 ∧ m ≤ finrank K U) y
        (fun a b ha hb ab => hy.mono a b ha.1 hb.1 ab hb.2)
      exact ⟨W, fun _ => hW⟩
    · exact ⟨⊥, fun h' => absurd h' h⟩
  choose W hW using ex
  let x' : ℕ → Submodule K U := fun j =>
    if j % 2 = (ε + 1) % 2 ∧ j ≤ finrank K U then
      (if j = 0 then ⊥ else if j = finrank K U then ⊤ else W (j - 1)) else ⊥
  have top : ∀ j, j % 2 = (ε + 1) % 2 → j = finrank K U → j ≠ 0 → x' j = ⊤ := fun j h1 h2 h3 => by
    simp only [x']; rw [if_pos ⟨h1, h2.le⟩, if_neg h3, if_pos h2]
  have mid : ∀ j, (j + 1) % 2 = (ε + 1) % 2 → j + 2 ≤ finrank K U → x' (j + 1) = W j := fun j h1 h2 => by
    simp only [x']; rw [if_pos ⟨h1, by omega⟩, if_neg (by omega), if_neg (by omega)]; rfl
  have zero : x' 0 = ⊥ := by simp only [x']; split_ifs <;> rfl
  have bot : ∀ j, ¬ (j % 2 = (ε + 1) % 2 ∧ j ≤ finrank K U) → x' j = ⊥ := fun j h => by
    simp only [x']; rw [if_neg h]
  have co : Compat x x' := by
    intro j hj
    by_cases p : j % 2 = ε % 2
    · refine ⟨?_, by rw [bot j (by omega)]; exact bot_le⟩
      by_cases e : j + 1 = finrank K U
      · rw [top _ (by omega) e (by omega)]; exact le_top
      · rw [mid j (by omega) (by omega)]; exact (hW j ⟨p, by omega⟩).1
    · refine ⟨by rw [hx.rest j (by omega)]; exact bot_le, ?_⟩
      rcases j with _ | j
      · rw [zero]; exact bot_le
      · rw [mid j (by omega) (by omega)]; exact (hW j ⟨by omega, by omega⟩).2.1
  refine ⟨x', ⟨?_, ?_, bot⟩, co, ?_⟩
  · intro j h1 h2
    rcases j with _ | j
    · rw [zero]; exact finrank_bot K U
    · by_cases e : j + 1 = finrank K U
      · rw [top _ h1 e (by omega), finrank_top, e]
      · rw [mid j h1 (by omega)]; exact (hW j ⟨by omega, by omega⟩).2.2.1
  · intro j h1 h2
    exact (co j (by omega)).2.trans (co (j + 1) (by omega)).1
  · intro j h1 h2 m m1 m2
    rw [mid j h1 h2]; exact (hW j ⟨by omega, h2⟩).2.2.2 m ⟨m1, m2⟩

/-- Sequences of `n` compatible parts that start at `E`. -/
def Chain (ε : ℕ) (E : ℕ → Submodule K U) : ℕ → (ℕ → Submodule K U) → Prop
  | 0, F => F = E
  | n + 1, F => ∃ G, Chain ε E n G ∧ IsPart (ε + n) G ∧ Compat G F ∧ IsPart (ε + n + 1) F

/-- From any part one reaches any other part of the right parity in exactly `dim U - 1` rounds. -/
theorem chain {ε n : ℕ} (hn : n + 1 = finrank K U) {E F : ℕ → Submodule K U} (hE : IsPart ε E)
    (hF : IsPart (ε + n) F) : Chain ε E n F := by
  have key : ∀ i, ∃ G, Chain ε E i G ∧ IsPart (ε + i) G ∧ ∀ j, j % 2 = (ε + i) % 2 → j ≤ finrank K U →
      ∀ m, m % 2 = (ε + n) % 2 → m ≤ finrank K U → ∀ k, k ≤ j → k ≤ m →
      2 * k + finrank K U ≤ i + j + m + 1 → k ≤ finrank K (G j ⊓ F m : Submodule K U) := by
    intro i
    induction i with
    | zero =>
      refine ⟨E, rfl, hE, fun j h1 h2 m m1 m2 k _ _ h3 => ?_⟩
      have a := Submodule.finrank_sup_add_finrank_inf_eq (E j) (F m)
      have b := Submodule.finrank_le (E j ⊔ F m)
      rw [hE.rank j h1 h2, hF.rank m m1 m2] at a
      omega
    | succ i ih =>
      obtain ⟨G, c, p, h⟩ := ih
      obtain ⟨G', p', co, r⟩ := round p hF
      refine ⟨G', ⟨G, c, p, co, p'⟩, p', fun j h1 h2 m m1 m2 k k1 k2 h3 => ?_⟩
      rcases j with _ | j
      · omega
      · by_cases e : j + 1 = finrank K U
        · have : G' (j + 1) = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [p'.rank _ h1 h2, e])
          rw [this, top_inf_eq, hF.rank m m1 m2]; exact k2
        · refine le_trans (le_min ?_ ?_) (r j h1 (by omega) m m1 m2)
          · rcases k with _ | k
            · omega
            · have := h j (by omega) (by omega) m m1 m2 k (by omega) (by omega) (by omega)
              omega
          · exact h (j + 2) (by omega) (by omega) m m1 m2 k (by omega) k2 (by omega)
  obtain ⟨G, c, p, h⟩ := key n
  have : G = F := by
    funext j
    by_cases hj : j % 2 = (ε + n) % 2 ∧ j ≤ finrank K U
    · have := h j hj.1 hj.2 j hj.1 hj.2 j le_rfl le_rfl (by omega)
      have e1 : G j ⊓ F j = G j := Submodule.eq_of_le_of_finrank_le inf_le_left (by rwa [p.rank j hj.1 hj.2])
      have e2 : G j ⊓ F j = F j := Submodule.eq_of_le_of_finrank_le inf_le_right (by rwa [hF.rank j hj.1 hj.2])
      exact e1.symm.trans e2
    · rw [p.rest j hj, hF.rest j hj]
  exact this ▸ c

end Flags
