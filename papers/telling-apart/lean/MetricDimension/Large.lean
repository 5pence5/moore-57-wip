import MetricDimension.Board
import MetricDimension.Thirds

/-! Groups with a large cyclic quotient: the three colours, with rounds from weights. -/

open Finset

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000

namespace MetricDimension

section
variable {I : Type} [Fintype I] [DecidableEq I] {L : I → I → I}

/-- **The strategy for three colours**, when every pattern of colours can be left out. -/
theorem colour_rounds (h : IsLatin L) {m : ℕ} (c : Fin 3 → I → Fin 4) (hc : ∀ x, okType fun d => c d (lab L d x))
    (R : ∀ W : Fin 3 → Fin 4, (∀ d, W d ≠ 3) → Round L m c (fun d => {W d}) {t | okType t})
    (six : ∀ K : Finset (I × I), K.card ≤ 6 → Win (latinGraph L) m (cl (latinGraph L) K)) : m ∈ probeNumbers (latinGraph L) := by
  have bot : WinK L m c ⟨fun _ _ => false, fun _ _ => false⟩ := by
    rintro Y ⟨l, -, l2, hY⟩
    have : Y = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨d, k | k⟩ := hY x hx
      · exact absurd k (by simp)
      · exact absurd (l2 d _ k) (by simp)
    rw [this]
    exact (win_empty (L := L) (m := m) (Z := ∅) (by simp)).mono _ (empty_subset _)
  -- third round
  have third : ∀ o a b, Two a b → ∀ e r, (e = o → r = 1) → (e ≠ o → r ≠ a ∧ r ≠ 1) →
      WinK L m c ⟨fun d r' => decide (d ≠ e) && decide (r' = pat o a b d), fun d r' => decide (d = e) && decide (r' = r)⟩ := by
    intro o a b ab e r r1 r2
    have no : ∀ t : Fin 3 → Fin 4, okType t → ((t e = r) ∨ ∃ f, f ≠ e ∧ t f = pat o a b f) → ¬ ∃ d, ∀ f, f ≠ d → t f = pat3 o e a b f :=
      fun t ht k => type_third t ht o a b ab e (k.imp (fun k => by rw [k]; exact ⟨r1, r2⟩) id)
    have kn : ∀ t : Fin 3 → Fin 4, (∃ d, (decide (d ≠ e) && decide (t d = pat o a b d)) = true) → ∃ f, f ≠ e ∧ t f = pat o a b f :=
      fun t ⟨d, k⟩ => ⟨d, by simpa using k⟩
    refine WinK.step h (R (pat3 o e a b) (pat3_ok o e a b ab)) six (ok := fun t => okType t) hc _
      ⟨_, bot, fun t ht hU k => absurd ⟨0, fun f _ => hU f⟩ (no t ht (.inr (kn t k)))⟩
      (fun d r' => ⟨_, bot, fun t ht e1 hU k => absurd ⟨d, hU⟩ (no t ht ?_)⟩)
      fun r' _ => ⟨_, bot, fun d t ht e1 hU k => absurd ⟨d, hU⟩ (no t ht (.inr (kn t k)))⟩
    rcases k with k | k
    · left; have k : d = e ∧ r' = r := by simpa using k
      rw [← k.1, e1, k.2]
    · exact .inr (kn t k)
  -- second round
  have second : ∀ τ : Fin 3 → Fin 4, okType τ → WinK L m c ⟨fun _ r => decide (r = 1), fun d r => decide (r = τ d)⟩ := by
    intro τ hτ
    obtain ⟨o, a, b, ab, hp⟩ := type_second τ hτ
    have p1 := pat_one o a b ab
    have W3 : ∀ d, pat o a b d ≠ 3 := fun d => (p1 d).2
    have kn : ∀ (t : Fin 3 → Fin 4) d, (∀ e, e ≠ d → t e = pat o a b e) → (∃ e, decide (t e = 1) = true) → t d = 1 := fun t d hU ⟨e, k⟩ => by
      have k : t e = 1 := by simpa using k
      by_cases ed : e = d
      · rw [← ed, k]
      · exact absurd ((hU e ed).symm.trans k) (p1 e).1
    refine WinK.step h (R (pat o a b) W3) six (ok := fun t => okType t) hc _
      ⟨_, bot, fun t ht hU k => absurd ((hU 0).symm.trans (kn t 0 (fun e _ => hU e) k)) (p1 0).1⟩ (fun d r => ?_) fun r _ => ?_
    · by_cases q : (d = o → r = 1) ∧ (d ≠ o → r ≠ a ∧ r ≠ 1)
      · exact ⟨_, third o a b ab d r q.1 q.2, fun t ht e1 hU k => ⟨by simp, fun e ed => by have := hU e ed; simpa [ed] using this⟩⟩
      · refine ⟨_, bot, fun t ht e1 hU k => absurd ?_ q⟩
        have hU : ∀ e, e ≠ d → t e = pat o a b e := hU
        have k : t d = τ d ∨ t d = 1 := by
          rcases k with k | k
          · left; rw [e1]; simpa using k
          · exact .inr (kn t d hU k)
        rw [← e1]
        refine ⟨fun e => ?_, fun e => ?_⟩
        · subst e
          rcases k with k | k
          · exact type_odd t ht d a b ab (by rw [k]; simpa [pat] using hp d) hU
          · exact k
        · have n := type_pair t ht o a b ab d e hU
          refine ⟨?_, n⟩
          rw [k.resolve_right n]; simpa [pat, e] using hp d
    · refine ⟨_, third o a b ab o 1 (fun _ => rfl) (fun e => absurd rfl e), fun d t ht e1 hU k => ?_⟩
      have hU : ∀ e, e ≠ d → t e = pat o a b e := hU
      have k := kn t d hU k
      have od : d = o := by by_contra e; exact type_pair t ht o a b ab d e hU k
      subst od
      exact ⟨by simp [← e1, k], fun e ed => by have := hU e ed; simpa [ed] using this⟩
  -- first round
  refine WinK.step h (R (fun _ => 1) (by decide)) six (ok := fun t => okType t) hc ⟨fun _ _ => true, fun _ _ => false⟩
    ⟨_, bot, fun t ht hU k => absurd hU (type_one t ht)⟩ (fun d r => ?_) (fun r hr => ⟨_, second r hr, fun d t ht e1 hU k =>
      ⟨by simp, fun e ed => by have := hU e ed; simpa using this⟩⟩) _ ⟨fun _ => ∅, by simp, by simp, fun x _ => ⟨0, .inl rfl⟩⟩
  by_cases q : ∃ t : Fin 3 → Fin 4, okType t ∧ t d = r
  · obtain ⟨t, ht, e⟩ := q
    exact ⟨_, second t ht, fun t' ht' e1 hU k => ⟨by simp [e], fun e ed => by have := hU e ed; simpa using this⟩⟩
  · exact ⟨_, bot, fun t ht e1 hU k => absurd ⟨t, ht, e1⟩ q⟩

end

end MetricDimension
