import Mathlib

/-!
# Two projective planes with the same labels: counting lemmas

`A` and `B` are incidence relations between the same points and the same lines.
-/

namespace ClosePlanes

open Finset

/-- A projective plane of order `n`, as a relation between points and lines. -/
structure IsPlane {P L : Type*} [Fintype P] [Fintype L] (n : ℕ) (A : P → L → Prop) : Prop where
  lines : ∀ p, Nat.card {l // A p l} = n + 1
  points : ∀ l, Nat.card {p // A p l} = n + 1
  join : ∀ p q, p ≠ q → ∃! l, A p l ∧ A q l
  meet : ∀ l m, l ≠ m → ∃! p, A p l ∧ A p m

section

open Classical

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {A B : P → L → Prop}

/-- The same plane with points and lines exchanged. -/
abbrev dual (A : P → L → Prop) : L → P → Prop := fun l p => A p l

theorem IsPlane.dual (h : IsPlane n A) : IsPlane n (dual A) :=
  ⟨h.points, h.lines, h.meet, h.join⟩

/-- the lines through `p` -/
noncomputable def nb (A : P → L → Prop) (p : P) : Finset L := univ.filter (A p)

theorem mem_nb {p : P} {l : L} : l ∈ nb A p ↔ A p l := by simp [nb]

theorem IsPlane.card_nb (h : IsPlane n A) (p : P) : (nb A p).card = n + 1 := by
  rw [← h.lines p, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl

/-- The number of lines that `p` loses: on `p` in `A` and not in `B`. -/
noncomputable def lost (A B : P → L → Prop) (p : P) : ℕ := (univ.filter fun l => A p l ∧ ¬ B p l).card

/-- The number of incidences of `A` that are missing from `B`. -/
noncomputable def dist (A B : P → L → Prop) : ℕ := ∑ p, lost A B p

/-- The number of lines on `p` in `A` and on `q` in `B`. -/
noncomputable def common (A B : P → L → Prop) (p q : P) : ℕ := (univ.filter fun l => A p l ∧ B q l).card

theorem dist_dual : dist (dual A) (dual B) = dist A B := by
  simp only [dist, lost, card_filter]; exact sum_comm

theorem common_add_lost (hA : IsPlane n A) (p : P) : common A B p p + lost A B p = n + 1 := by
  rw [← hA.card_nb p, common, lost, ← card_filter_add_card_filter_not (s := nb A p) (B p), nb,
    filter_filter, filter_filter]

theorem lost_symm (hA : IsPlane n A) (hB : IsPlane n B) (p : P) : lost B A p = lost A B p := by
  have h1 := common_add_lost (B := B) hA p
  have h2 := common_add_lost (B := A) hB p
  have h3 : common A B p p = common B A p p := by simp only [common, and_comm]
  omega

theorem lost_le (hA : IsPlane n A) (p : P) : lost A B p ≤ n + 1 := by
  have := common_add_lost (B := B) hA p; omega

/-- Two points have at most one common line. -/
theorem IsPlane.line_eq (h : IsPlane n A) {p q : P} {l m : L} (hpq : p ≠ q) (h1 : A p l) (h2 : A q l)
    (h3 : A p m) (h4 : A q m) : l = m := (h.join p q hpq).unique ⟨h1, h2⟩ ⟨h3, h4⟩

theorem IsPlane.point_eq (h : IsPlane n A) {p q : P} {l m : L} (hlm : l ≠ m) (h1 : A p l) (h2 : A p m)
    (h3 : A q l) (h4 : A q m) : p = q := (h.meet l m hlm).unique ⟨h1, h2⟩ ⟨h3, h4⟩

/-- the number of lines of `S` on `q` in `B` -/
noncomputable def t (B : P → L → Prop) (S : Finset L) (q : P) : ℕ := (S.filter (B q)).card

/-- **Cost.** Lines through `x` in `A` lose at least as much as their clusters in `B` force. -/
theorem cost (hA : IsPlane n A) (hB : IsPlane n B) {x : P} {S : Finset L} (hS : ∀ l ∈ S, A x l) :
    ∑ q ∈ univ.erase x, (t B S q - 1) ≤ ∑ l ∈ S, lost (dual A) (dual B) l := by
  have h1 : ∀ l, lost (dual A) (dual B) l = ∑ q, if B q l ∧ ¬ A q l then 1 else 0 := fun l => by
    rw [← lost_symm hA.dual hB.dual l, lost, card_filter]
  rw [sum_congr rfl fun l _ => h1 l, sum_comm]
  refine le_trans (sum_le_sum fun q hq => ?_) (sum_le_sum_of_subset (erase_subset x univ))
  rw [← card_filter, t, ← card_filter_add_card_filter_not (s := S.filter (B q)) (A q), filter_filter,
    filter_filter]
  have h2 : (S.filter fun l => B q l ∧ A q l).card ≤ 1 := card_le_one.2 fun l hl m hm => by
    rw [mem_filter] at hl hm
    exact hA.line_eq (ne_of_mem_erase hq).symm (hS l hl.1) hl.2.2 (hS m hm.1) hm.2.2
  omega

/-- Two lines of `S` meet in one point of `B`. -/
theorem pairs (hB : IsPlane n B) (S : Finset L) :
    ∑ q, t B S q * (t B S q - 1) = S.card * (S.card - 1) := by
  have h1 : ∀ q, t B S q * (t B S q - 1) = ∑ z ∈ S.offDiag, if B q z.1 ∧ B q z.2 then 1 else 0 :=
    fun q => by
      rw [← card_filter, t, Nat.mul_sub_one, ← offDiag_card]
      congr 1; ext z; simp only [mem_offDiag, mem_filter]; tauto
  rw [sum_congr rfl fun q _ => h1 q, sum_comm, Nat.mul_sub_one, ← offDiag_card, card_eq_sum_ones]
  refine sum_congr rfl fun z hz => ?_
  rw [mem_offDiag] at hz
  obtain ⟨p, hp, hu⟩ := hB.meet z.1 z.2 hz.2.2
  rw [← card_filter, card_eq_one]
  exact ⟨p, by ext q; simp only [mem_filter, mem_univ, true_and, mem_singleton]
               exact ⟨fun h => hu q h, fun h => h ▸ hp⟩⟩

/-- The clusters that meet the cluster of `q`. -/
theorem through (hB : IsPlane n B) (S : Finset L) {x q : P} (hq : q ≠ x) :
    t B S q * (S.card - t B S q) ≤ ∑ p ∈ univ.erase x, (t B S p - 1) + t B S x := by
  have hc : (S.filter fun l => ¬ B q l).card = S.card - t B S q := by
    have := card_filter_add_card_filter_not (s := S) (B q); rw [t]; omega
  rw [← hc, t, ← card_product]
  have h1 : ((S.filter (B q)) ×ˢ (S.filter fun l => ¬ B q l)).card =
      ∑ p, ∑ z ∈ (S.filter (B q)) ×ˢ (S.filter fun l => ¬ B q l),
        if B p z.1 ∧ B p z.2 then 1 else 0 := by
    rw [sum_comm, card_eq_sum_ones]
    refine sum_congr rfl fun z hz => ?_
    rw [mem_product, mem_filter, mem_filter] at hz
    obtain ⟨p, hp, hu⟩ := hB.meet z.1 z.2 fun h => hz.2.2 (h ▸ hz.1.2)
    rw [← card_filter, eq_comm, card_eq_one]
    exact ⟨p, by ext q; simp only [mem_filter, mem_univ, true_and, mem_singleton]
                 exact ⟨fun h => hu q h, fun h => h ▸ hp⟩⟩
  have h2 : ∀ p, (∑ z ∈ (S.filter (B q)) ×ˢ (S.filter fun l => ¬ B q l),
      if B p z.1 ∧ B p z.2 then 1 else 0) ≤ t B S p - 1 := fun p => by
    rw [← card_filter]
    by_cases hp : p = q
    · subst hp
      rw [filter_eq_empty_iff.2]
      · simp
      · rintro z hz h; rw [mem_product, mem_filter, mem_filter] at hz; exact hz.2.2 h.2
    · by_cases he : ∃ l ∈ S, B q l ∧ B p l
      · obtain ⟨l, hl, h3, h4⟩ := he
        have h5 : t B S p - 1 = ((S.filter (B p)).erase l).card := by
          rw [card_erase_of_mem (mem_filter.2 ⟨hl, h4⟩), t]
        rw [h5]
        refine card_le_card_of_injOn Prod.snd ?_ ?_
        · intro z hz
          simp only [coe_filter, mem_product, mem_filter, Set.mem_ofPred_eq] at hz
          simp only [coe_erase, coe_filter, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨⟨hz.1.2.1, hz.2.2⟩, fun h => hz.1.2.2 (h ▸ h3)⟩
        · intro z hz w hw h
          simp only [coe_filter, mem_product, mem_filter, Set.mem_ofPred_eq] at hz hw
          exact Prod.ext (hB.line_eq hp hz.2.1 hz.1.1.2 hw.2.1 hw.1.1.2) h
      · rw [filter_eq_empty_iff.2]
        · simp
        · rintro z hz h
          rw [mem_product, mem_filter, mem_filter] at hz
          exact he ⟨z.1, hz.1.1, hz.1.2, h.1⟩
  rw [h1, ← sum_erase_add _ _ (mem_univ x)]
  exact add_le_add (sum_le_sum fun p _ => h2 p) ((h2 x).trans (Nat.sub_le _ _))

/-- **Flow.** -/
theorem flow (hA : IsPlane n A) (hB : IsPlane n B) (x : P) :
    lost A B x * (n + 1 - lost A B x) ≤ ∑ l ∈ nb A x, lost (dual A) (dual B) l := by
  set r := lost A B x with hr
  let G : Finset L := univ.filter fun l => B x l ∧ ¬ A x l
  let D : Finset L := univ.filter fun l => A x l ∧ ¬ B x l
  have hG : G.card = r := lost_symm hA hB x
  have hD : D.card = r := rfl
  -- pairs (gained line, other point of it in B)
  let Z : Finset (L × P) := (G ×ˢ univ).filter fun z => B z.2 z.1 ∧ z.2 ≠ x
  have hZ : Z.card = r * n := by
    rw [card_filter, sum_product, ← hG, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun l hl => ?_
    rw [← card_filter]
    have h1 : (univ.filter fun p => B p l ∧ p ≠ x) = (nb (dual B) l).erase x := by
      ext p; simp [mem_nb, and_comm]
    rw [h1, card_erase_of_mem (mem_nb.2 (mem_filter.1 hl).2.1 : x ∈ nb (dual B) l), hB.dual.card_nb]; rfl
  have hex : ∀ w : P, ∃ m : L, w ≠ x → A x m ∧ A w m := fun w => by
    by_cases h : w = x
    · obtain ⟨m⟩ : Nonempty L := by
        have h1 := hA.card_nb x
        exact ⟨(card_pos.1 (by omega : 0 < (nb A x).card)).choose⟩
      exact ⟨m, fun h' => absurd h h'⟩
    · obtain ⟨m, hm, -⟩ := hA.join x w (Ne.symm h); exact ⟨m, fun _ => hm⟩
  choose j hj using hex
  have hsplit := card_filter_add_card_filter_not (s := Z) fun z => B z.2 (j z.2)
  -- the kept ones
  have h1 : (Z.filter fun z => B z.2 (j z.2)).card ≤ r * r := by
    have : r * r = (G ×ˢ D).card := by rw [card_product, hG, hD]
    rw [this]
    refine card_le_card_of_injOn (fun z => (z.1, j z.2)) ?_ ?_
    · intro z hz
      simp only [Z, G, coe_filter, mem_filter, mem_product, mem_univ, true_and, and_true, Set.mem_ofPred_eq] at hz
      obtain ⟨⟨hz1, hz2, hz3⟩, hz4⟩ := hz
      have h2 := hj z.2 hz3
      refine mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hz1⟩, mem_filter.2 ⟨mem_univ _, h2.1, fun h => ?_⟩⟩)
      exact hz1.2 (hB.line_eq (Ne.symm hz3) hz1.1 hz2 h hz4 ▸ h2.1)
    · intro z hz w hw h
      simp only [Z, G, coe_filter, mem_filter, mem_product, mem_univ, true_and, and_true, Set.mem_ofPred_eq] at hz hw
      simp only [Prod.mk.injEq] at h
      have h2 := hj z.2 hz.1.2.2
      refine Prod.ext h.1 (hB.point_eq (l := z.1) (m := j z.2) ?_ hz.1.2.1 hz.2 (h.1 ▸ hw.1.2.1) (h.2 ▸ hw.2))
      intro h3; exact hz.1.1.2 (h3 ▸ h2.1)
  -- the others are losses
  have h2 : (Z.filter fun z => ¬ B z.2 (j z.2)).card + r ≤ ∑ l ∈ nb A x, lost (dual A) (dual B) l := by
    have h3 : ∑ l ∈ nb A x, lost (dual A) (dual B) l =
        ((nb A x) ×ˢ (univ : Finset P) |>.filter fun z => A z.2 z.1 ∧ ¬ B z.2 z.1).card := by
      rw [card_filter, sum_product]; refine sum_congr rfl fun l _ => ?_
      rw [lost, card_filter]
    rw [h3, ← card_filter_add_card_filter_not (s := (nb A x) ×ˢ (univ : Finset P) |>.filter fun z => A z.2 z.1 ∧ ¬ B z.2 z.1)
      (fun z => z.2 ≠ x)]
    refine add_le_add ?_ ?_
    · refine card_le_card_of_injOn (fun z => (j z.2, z.2)) ?_ ?_
      · intro z hz
        simp only [Z, G, coe_filter, mem_filter, mem_product, mem_univ, true_and, and_true, Set.mem_ofPred_eq] at hz ⊢
        have h4 := hj z.2 hz.1.2.2
        exact ⟨⟨mem_nb.2 h4.1, h4.2, hz.2⟩, hz.1.2.2⟩
      · intro z hz w hw h
        simp only [Z, G, coe_filter, mem_filter, mem_product, mem_univ, true_and, and_true, Set.mem_ofPred_eq] at hz hw
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (hB.line_eq hz.1.2.2 hz.1.2.1 hz.1.1.1 (h.2 ▸ hw.1.2.1) hw.1.1.1) h.2
    · rw [← hD]
      refine card_le_card_of_injOn (fun l => (l, x)) ?_ ?_
      · intro l hl
        have hl := (mem_filter.1 (mem_coe.1 hl)).2
        simp only [coe_filter, mem_filter, mem_product, mem_univ, and_true, Set.mem_ofPred_eq, not_true, ne_eq, not_false_eq_true]
        exact ⟨mem_nb.2 hl.1, hl⟩
      · intro l _ m _ h; exact congrArg Prod.fst h
  have h3 : r ≤ n + 1 := lost_le hA x
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h3
  have h4 : n + 1 - r = d := by omega
  rw [h4]
  have h5 : r * n + r = r * r + r * d := by rw [← mul_add, ← hd]; ring
  omega

/-- **Two steps from a point.** -/
theorem two_steps (hA : IsPlane n A) (f : P → ℕ) (x : P) :
    ∑ l ∈ nb A x, ∑ p ∈ nb (dual A) l, f p = ∑ p, f p + n * f x := by
  have h1 : ∀ l, ∑ p ∈ nb (dual A) l, f p = ∑ p, if A p l then f p else 0 := fun l => by
    rw [nb, sum_filter]
  rw [sum_congr rfl fun l _ => h1 l, sum_comm, ← sum_erase_add _ _ (mem_univ x),
    ← sum_erase_add univ f (mem_univ x), add_assoc]
  have h2 : ∀ p, (∑ l ∈ nb A x, if A p l then f p else 0) = ((nb A x).filter (A p)).card * f p :=
    fun p => by rw [← sum_filter, sum_const, smul_eq_mul]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    rw [h2, show ((nb A x).filter (A p)).card = 1 from ?_, one_mul]
    obtain ⟨m, hm, hu⟩ := hA.join x p (ne_of_mem_erase hp).symm
    rw [card_eq_one]
    exact ⟨m, by ext l; simp only [mem_filter, mem_nb, mem_singleton]
                 exact ⟨fun h => hu l h, fun h => h ▸ hm⟩⟩
  · rw [h2, filter_true_of_mem fun l hl => mem_nb.1 hl, hA.card_nb]; ring

end

end ClosePlanes
