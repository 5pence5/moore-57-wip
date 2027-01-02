import MetricDimension.Types

/-! What is known about the target in terms of finitely many classes of lines, and how a round changes it. -/

open Finset Filter

set_option linter.unusedSectionVars false

namespace MetricDimension

/-- Some line of the target has a class in `K`, or is a named line, with a class in `N`. -/
structure Know (C : Type) where
  K : Fin 3 → C → Bool
  N : Fin 3 → C → Bool

section
variable {I C : Type} [Fintype I] [DecidableEq I] {L : I → I → I}

/-- The set `Y` of places fits the knowledge `s`. -/
def Fits (L : I → I → I) (c : Fin 3 → I → C) (s : Know C) (Y : Finset (I × I)) : Prop :=
  ∃ l : Fin 3 → Finset I, (∀ d, (l d).card ≤ 1) ∧ (∀ d, ∀ i ∈ l d, s.N d (c d i)) ∧
    ∀ x ∈ Y, ∃ d, s.K d (c d (lab L d x)) ∨ lab L d x ∈ l d

def WinK (L : I → I → I) (m : ℕ) (c : Fin 3 → I → C) (s : Know C) : Prop :=
  ∀ Y, Fits L c s Y → Win (latinGraph L) m Y

/-- **One round on the classes.** `ok` holds for the types of all cells. After each answer the new
knowledge is one from which the game is won. -/
theorem WinK.step (h : IsLatin L) {m : ℕ} {c : Fin 3 → I → C} {U : Fin 3 → Set C} {S : Set (Fin 3 → C)}
    (R : Round L m c U S) (six : ∀ K : Finset (I × I), K.card ≤ 6 → Win (latinGraph L) m (cl (latinGraph L) K))
    {ok : (Fin 3 → C) → Prop} (hok : ∀ x, ok fun d => c d (lab L d x)) (s : Know C)
    (A0 : ∃ s', WinK L m c s' ∧ ∀ t, ok t → (∀ d, t d ∈ U d) → (∃ d, s.K d (t d)) → ∀ d, s'.K d (t d))
    (A1 : ∀ d r, ∃ s', WinK L m c s' ∧ ∀ t, ok t → t d = r → (∀ e, e ≠ d → t e ∈ U e) →
      (s.N d r ∨ ∃ e, s.K e (t e)) → s'.N d r ∧ ∀ e, e ≠ d → s'.K e (t e))
    (A2 : ∀ r ∈ S, ∃ s', WinK L m c s' ∧ ∀ d t, ok t → t d = r d → (∀ e, e ≠ d → t e ∈ U e) →
      (∃ e, s.K e (t e)) → s'.N d (r d) ∧ ∀ e, e ≠ d → s'.K e (t e)) : WinK L m c s := by
  rintro Y ⟨l, l1, l2, hY⟩
  have move : ∀ {Z : Finset (I × I)} {x}, x ∈ cl (latinGraph L) Z → ∃ z ∈ Z, ∃ d, lab L d x = lab L d z := cl_line
  refine round_win h R six Y l l1 (fun Z ZY a => ?_) (fun Z ZY d i a => ?_) fun Z ZY p pS a => ?_
  · obtain ⟨s', w, q⟩ := A0
    refine w _ ⟨fun _ => ∅, by simp, by simp, fun x hx => ?_⟩
    obtain ⟨z, hz, d, e⟩ := move hx
    refine ⟨d, .inl ?_⟩
    rw [e]
    refine q _ (hok z) (fun d => (a z hz d).1) ?_ d
    obtain ⟨f, k | k⟩ := hY z (ZY hz)
    · exact ⟨f, k⟩
    · exact absurd k (a z hz f).2
  · obtain ⟨s', w, q⟩ := A1 d (c d i)
    by_cases em : Z.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp em]
      exact win_empty fun x hx => absurd hx (notMem_empty x)
    have key : ∀ z ∈ Z, s'.N d (c d i) ∧ ∀ e, e ≠ d → s'.K e (c e (lab L e z)) := fun z hz => by
      refine q _ (hok z) (by show c d (lab L d z) = _; rw [(a z hz).1]) (fun e ed => ((a z hz).2 e ed).1) ?_
      obtain ⟨f, k | k⟩ := hY z (ZY hz)
      · exact .inr ⟨f, k⟩
      · by_cases fd : f = d
        · subst fd; left; rw [(a z hz).1] at k; exact l2 f i k
        · exact absurd k ((a z hz).2 f fd).2
    obtain ⟨z0, hz0⟩ := em
    refine w _ ⟨fun e => if e = d then {i} else ∅, fun e => by beta_reduce; split_ifs <;> simp, fun e j hj => ?_, fun x hx => ?_⟩
    · beta_reduce at hj; split_ifs at hj with ed
      · rw [mem_singleton.mp hj, ed]; exact (key z0 hz0).1
      · exact absurd hj (notMem_empty j)
    · obtain ⟨z, hz, e, he⟩ := move hx
      refine ⟨e, ?_⟩
      by_cases ed : e = d
      · right; beta_reduce; rw [ite_eq_left ed, mem_singleton, he]; subst ed; exact (a z hz).1
      · left; rw [he]; exact (key z hz).2 e ed
  · obtain ⟨s', w, q⟩ := A2 _ pS
    have key : ∀ z ∈ Z, ∃ d, lab L d z = lab L d p ∧ s'.N d (c d (lab L d p)) ∧ ∀ e, e ≠ d → s'.K e (c e (lab L e z)) := fun z hz => by
      obtain ⟨d, a1, a2, a3⟩ := a z hz
      refine ⟨d, a1, q d _ (hok z) (by show c d (lab L d z) = _; rw [a1]) (fun e ed => (a3 e ed).1) ?_⟩
      obtain ⟨f, k | k⟩ := hY z (ZY hz)
      · exact ⟨f, k⟩
      · by_cases fd : f = d
        · subst fd; rw [a1] at k; exact absurd k a2
        · exact absurd k (a3 f fd).2
    classical
    refine w _ ⟨fun e => if s'.N e (c e (lab L e p)) then {lab L e p} else ∅, fun e => by beta_reduce; split_ifs <;> simp, fun e j hj => ?_, fun x hx => ?_⟩
    · beta_reduce at hj; split_ifs at hj with ed
      · rw [mem_singleton.mp hj]; exact ed
      · exact absurd hj (notMem_empty j)
    · obtain ⟨z, hz, e, he⟩ := move hx
      obtain ⟨d, b1, b2, b3⟩ := key z hz
      refine ⟨e, ?_⟩
      by_cases ed : e = d
      · right; subst ed; beta_reduce; rw [ite_eq_left b2, mem_singleton, he]; exact b1
      · left; rw [he]; exact b3 e ed

/-- A round for finer classes is a round for coarser classes. -/
lemma Round.map {D : Type} {m : ℕ} {c : Fin 3 → I → C} {U : Fin 3 → Set C} {S : Set (Fin 3 → C)} (R : Round L m c U S)
    (f : Fin 3 → C → D) (U' : Fin 3 → Set D) (S' : Set (Fin 3 → D)) (hU : ∀ d r, r ∈ U d → f d r ∈ U' d)
    (hS : ∀ t ∈ S, (fun d => f d (t d)) ∈ S') : Round L m (fun d i => f d (c d i)) U' S' := fun N cN => by
  obtain ⟨P, H, a1, a2, a3, a4, a5, a6⟩ := R N cN
  exact ⟨P, H, a1, a2, a3, a4, fun d i hi x hx e => hS _ (a5 d i hi x hx e), fun d i hi hu => a6 d i hi fun g => hu (hU d _ g)⟩

end

/-- A partial transversal in a quotient with about two thirds of the classes gives a round. -/
theorem round_set {ε : ℝ} (hε : 0 < ε) (q0 : ℕ) : ∃ n0 : ℕ, ∀ (G Q : Type) [AddCommGroup G] [Fintype G]
    [DecidableEq G] [AddCommGroup Q] [Fintype Q] [DecidableEq Q], n0 ≤ Fintype.card G → Fintype.card Q ≤ q0 →
    ∀ π : G →+ Q, Function.Surjective π → ∀ B : Finset (Fin 3 → Q), (∀ t ∈ B, t 0 + t 1 + t 2 = 0) →
      (∀ d, ∀ t ∈ B, ∀ t' ∈ B, t d = t' d → t = t') → (B.card : ℝ) ≤ (2 / 3 + ε) * Fintype.card Q →
      Round (table G) ⌊(2 / 3 + 2 * ε) * (Fintype.card G : ℝ)⌋₊ (clas π) (fun d => {r | ∀ t ∈ B, t d ≠ r}) B := by
  obtain ⟨n0, h⟩ := round_types hε q0
  refine ⟨n0, fun G Q _ _ _ _ _ _ hn hq π hπ B B0 B1 B2 => ?_⟩
  let w : (Fin 3 → Q) → ℝ := fun t => if t ∈ B then 1 else 0
  have cw : ∀ d r, cload w d r = (B.filter fun t => t d = r).card := fun d r => by
    unfold cload
    simp only [w]
    rw [sum_boole]
    congr 1
    refine card_bij (fun a _ => tri d r a) (fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).2, by simp [tri]⟩)
      (fun a _ b _ e => by have := congrFun e (d + 1); simpa [tri, three_one d] using this) fun t ht => ?_
    obtain ⟨t1, t2⟩ := mem_filter.mp ht
    have e : t = tri d r (t (d + 1)) := by
      rw [← t2]
      refine tri_eq ?_
      have := B0 t t1
      have s : t d + (t (d + 1) + t (d + 2)) = 0 := by
        rw [← this]; clear * -; fin_cases d <;> simp <;> abel
      exact eq_neg_of_add_eq_zero_right s
    exact ⟨t (d + 1), mem_filter.mpr ⟨mem_univ _, e ▸ t1⟩, e.symm⟩
  have le1 : ∀ d r, (B.filter fun t => t d = r).card ≤ 1 := fun d r => card_le_one.mpr fun a ha b hb =>
    B1 d a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have r := h G Q hn hq π hπ w (fun t => by simp only [w]; split_ifs <;> norm_num)
    (fun d r => by rw [cw]; exact_mod_cast le1 d r)
    (by
      rw [sum_congr rfl fun r _ => cw 0 r, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun _ _ => mem_coe.mpr (mem_univ _)]
      exact B2)
  refine r.map (fun _ r => r) _ _ (fun d r hr t ht e => ?_) fun t ht => ?_
  · have : (B.filter fun t => t d = r).Nonempty := ⟨t, mem_filter.mpr ⟨ht, e⟩⟩
    have a : cload w d r < 1 := hr
    rw [cw] at a
    have b : 1 ≤ (B.filter fun t => t d = r).card := card_pos.mpr this
    have : (1 : ℝ) ≤ (B.filter fun t => t d = r).card := by exact_mod_cast b
    linarith
  · have a : 0 < w t := ht
    simp only [w] at a
    by_contra q
    rw [ite_eq_right (by exact_mod_cast q)] at a
    exact lt_irrefl _ a

end MetricDimension
