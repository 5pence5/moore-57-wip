import MetricDimension.Probe

/-! The localization number of a Latin square graph. A Latin square of order `n` is given by
`L : I → I → I` with every `L r` and every `fun r => L r c` a bijection. -/

open Finset

set_option linter.unusedSectionVars false

namespace MetricDimension

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Rows and columns of the table `L` contain every symbol exactly once. -/
structure IsLatin (L : I → I → I) : Prop where
  row : ∀ r, Function.Bijective (L r)
  col : ∀ c, Function.Bijective fun r => L r c

/-- The Latin square graph: different cells are joined if they share a row, a column or a symbol. -/
def latinGraph (L : I → I → I) : SimpleGraph (I × I) where
  Adj x y := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨ L x.1 x.2 = L y.1 y.2)
  symm := ⟨fun x y h => ⟨h.1.symm, by rcases h.2 with h | h | h <;> simp [h]⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance (L : I → I → I) : DecidableRel (latinGraph L).Adj := fun x y => by
  unfold latinGraph; infer_instance

/-- The line with label `i` in direction `0` (rows), `1` (columns) or `2` (symbols). -/
def lab (L : I → I → I) (d : Fin 3) (x : I × I) : I := ![x.1, x.2, L x.1 x.2] d

lemma latin_adj {L : I → I → I} {x y : I × I} :
    (latinGraph L).Adj x y ↔ x ≠ y ∧ ∃ d, lab L d x = lab L d y := by
  simp [latinGraph, lab, Fin.exists_fin_succ]

/-- Two different cells share at most one line. -/
lemma IsLatin.lab_inj {L : I → I → I} (h : IsLatin L) {d e : Fin 3} (de : d ≠ e) {x y : I × I}
    (h1 : lab L d x = lab L d y) (h2 : lab L e x = lab L e y) : x = y := by
  obtain ⟨r, c⟩ := x; obtain ⟨r', c'⟩ := y
  have a : r = r' → L r c = L r' c' → c = c' := fun e1 e2 => by
    subst e1; exact (h.row r).1 e2
  have b : c = c' → L r c = L r' c' → r = r' := fun e1 e2 => by
    subst e1; exact (h.col c).1 e2
  fin_cases d <;> fin_cases e <;> simp_all [lab]

/-- Lines in different directions meet. -/
lemma IsLatin.meet {L : I → I → I} (h : IsLatin L) {d e : Fin 3} (de : d ≠ e) (i j : I) :
    ∃ x, lab L d x = i ∧ lab L e x = j := by
  fin_cases d <;> fin_cases e <;> simp only [lab] at * <;> first | exact absurd rfl de | skip
  · exact ⟨(i, j), rfl, rfl⟩
  · obtain ⟨c, hc⟩ := (h.row i).2 j; exact ⟨(i, c), rfl, hc⟩
  · exact ⟨(j, i), rfl, rfl⟩
  · obtain ⟨r, hr⟩ := (h.col i).2 j; exact ⟨(r, i), rfl, hr⟩
  · obtain ⟨c, hc⟩ := (h.row j).2 i; exact ⟨(j, c), hc, rfl⟩
  · obtain ⟨r, hr⟩ := (h.col j).2 i; exact ⟨(r, j), hr, rfl⟩

lemma IsLatin.diamTwo {L : I → I → I} (h : IsLatin L) : DiamTwo (latinGraph L) := by
  intro x y xy nadj
  have nl : ∀ d, lab L d x ≠ lab L d y := fun d e => nadj (latin_adj.mpr ⟨xy, d, e⟩)
  obtain ⟨z, z1, z2⟩ := h.meet (by decide : (0 : Fin 3) ≠ 1) (lab L 0 x) (lab L 1 y)
  refine ⟨z, latin_adj.mpr ⟨fun e => nl 1 (by rw [e, z2]), 0, z1.symm⟩,
    latin_adj.mpr ⟨fun e => nl 0 (by rw [e, z1]), 1, z2.symm⟩⟩

/-- The cells whose three lines have labels in `R`, `C` and `S`. -/
def box (L : I → I → I) (U : Fin 3 → Finset I) : Finset (I × I) :=
  univ.filter fun x => ∀ d, lab L d x ∈ U d

/-- **The condition.** A box with one side of `a` labels and two sides of at least `t` labels has more
than `a (a - 1)` cells. -/
def Mixing (L : I → I → I) (a t : ℕ) : Prop :=
  ∀ (d : Fin 3) (U : Fin 3 → Finset I), (U d).card = a → (∀ e, e ≠ d → t ≤ (U e).card) →
    a * (a - 1) < (box L U).card

lemma latin_evade {L : I → I → I} (h : IsLatin L) {a t m : ℕ} (a2 : 2 ≤ a) (mix : Mixing L a t)
    (mt : m + t ≤ Fintype.card I) {Y : Finset (I × I)} (hw : Win (latinGraph L) m Y) :
    ∀ (d : Fin 3) (J : Finset I), J.card = a → (∀ x, lab L d x ∈ J → x ∈ Y) → False := by
  induction hw with
  | probe Y P hP _ ih =>
    intro d J cJ hJ
    -- the labels not seen by any probe
    let F : Fin 3 → Finset I := fun e => univ \ P.image (lab L e)
    have cF : ∀ e, t ≤ (F e).card := fun e => by
      have h1 : (P.image (lab L e)).card ≤ m := Finset.card_image_le.trans hP
      have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (P.image (lab L e)))
      rw [Finset.card_univ] at h2
      change t ≤ (univ \ P.image (lab L e)).card
      omega
    let U : Fin 3 → Finset I := Function.update F d J
    have Ud : U d = J := by simp [U]
    have Ue : ∀ e, e ≠ d → U e = F e := fun e he => by simp [U, he]
    have big := mix d U (by rw [Ud, cJ]) fun e he => by rw [Ue e he]; exact cF e
    -- some line of `J` has `a` cells of the box
    obtain ⟨j, hj, hB⟩ : ∃ j ∈ J, a - 1 < ((box L U).filter fun x => lab L d x = j).card := by
      refine Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun x hx => ?_)
        (by rw [cJ]; exact big)
      have := (mem_filter.mp hx).2 d
      rwa [Ud] at this
    obtain ⟨B, hB, cB⟩ := Finset.exists_subset_card_eq
      (show a ≤ ((box L U).filter fun x => lab L d x = j).card by omega)
    have inB : ∀ x ∈ B, lab L d x = j ∧ ∀ e, e ≠ d → ∀ p ∈ P, lab L e x ≠ lab L e p := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.mp (hB hx)
      refine ⟨h2, fun e he p hp eq => ?_⟩
      have := (mem_filter.mp h1).2 e
      rw [Ue e he] at this
      exact (mem_sdiff.mp this).2 (mem_image.mpr ⟨p, hp, eq.symm⟩)
    obtain ⟨e, he⟩ : ∃ e : Fin 3, e ≠ d := ⟨d + 1, by fin_cases d <;> decide⟩
    have np : ∀ x ∈ B, ∀ p ∈ P, x ≠ p := fun x hx p hp eq => (inB x hx).2 e he p hp (by rw [eq])
    have val : ∀ x ∈ B, ∀ p ∈ P, (latinGraph L).dist x p = if j = lab L d p then 1 else 2 :=
      fun x hx p hp => by
        split_ifs with c
        · exact SimpleGraph.dist_eq_one_iff_adj.mpr
            (latin_adj.mpr ⟨np x hx p hp, d, by rw [(inB x hx).1, c]⟩)
        · refine dist_eq_two h.diamTwo (np x hx p hp) fun adj => ?_
          obtain ⟨_, e', he'⟩ := latin_adj.mp adj
          by_cases q : e' = d
          · subst q; exact c (by rw [← (inB x hx).1, he'])
          · exact (inB x hx).2 e' q p hp he'
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have inY : ∀ x ∈ B, x ∈ Y := fun x hx => hJ x (by rw [(inB x hx).1]; exact hj)
    have sub : B ⊆ cls (latinGraph L) Y P v := fun z hz =>
      mem_filter.mpr ⟨inY z hz, fun p hp => by rw [val z hz p hp, val v hv p hp]⟩
    have inj : Set.InjOn (lab L e) B := fun x hx y hy exy =>
      h.lab_inj he exy ((inB x hx).1.trans (inB y hy).1.symm)
    refine ih v (inY v hv) (lt_of_lt_of_le (by omega) (Finset.card_le_card sub)) e (B.image (lab L e))
      (by rw [Finset.card_image_of_injOn inj, cB]) fun z hz => ?_
    obtain ⟨x, hx, zx⟩ := mem_image.mp hz
    refine mem_cl.mpr ⟨x, sub hx, ?_⟩
    by_cases q : z = x
    · exact .inl q
    · exact .inr (latin_adj.mpr ⟨q, e, zx.symm⟩)

/-- **Theorem.** If `L` is a Latin square of order `n` with the mixing condition, then more than
`n - t` probes are needed in every round. -/
theorem latin_lower {L : I → I → I} (h : IsLatin L) {a t m : ℕ} (a2 : 2 ≤ a)
    (an : a ≤ Fintype.card I) (mix : Mixing L a t) (hw : m ∈ probeNumbers (latinGraph L)) :
    Fintype.card I < m + t := by
  by_contra hcon
  obtain ⟨J, _, cJ⟩ := Finset.exists_subset_card_eq (s := (univ : Finset I)) (by simpa using an)
  exact latin_evade h a2 mix (not_lt.mp hcon) hw 0 J cJ fun x _ => mem_univ _

end MetricDimension
