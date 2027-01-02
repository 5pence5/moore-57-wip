import Trim

/-!
# A partial matching of points gives one of lines

If most lines of `I` have most of their points sent to one line of `I'`, then the lines can be matched too.
-/

open Finset Classical

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

variable {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
  {I : P → L → Prop} {I' : P' → L' → Prop} {n s : ℕ} {M : P → P' → Prop}

/-- points of `m` that are not sent to points of `m'` -/
def ms (I : P → L → Prop) (I' : P' → L' → Prop) (M : P → P' → Prop) (m : L) (m' : L') : Finset P :=
  {x | I x m ∧ ¬ ∃ q, M x q ∧ I' q m'}

/-- most points of `m` go to `m'` -/
def NN (I : P → L → Prop) (I' : P' → L' → Prop) (M : P → P' → Prop) (n : ℕ) (m : L) (m' : L') : Prop :=
  3 * #(ms I I' M m m') < n + 1

/-- pairs of matched points on `m` and `m'` -/
def gd (I : P → L → Prop) (I' : P' → L' → Prop) (M : P → P' → Prop) (m : L) (m' : L') : Finset (P × P') :=
  {p | M p.1 p.2 ∧ I p.1 m ∧ I' p.2 m'}

lemma card_gd (hI : Pl I n) (hM : PM M) (m : L) (m' : L') : #(gd I I' M m m') + #(ms I I' M m m') = n + 1 := by
  rw [← hI.on m, ← card_filter_add_card_filter_not (s := ({x | I x m} : Finset P)) (fun x => ∃ q, M x q ∧ I' q m'),
    filter_filter, filter_filter]
  congr 1
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨mem_univ _, h2, p.2, h1, h3⟩
  · intro p hp q hq e
    have h1 := (mem_filter.1 hp).2.1
    have h2 := (mem_filter.1 hq).2.1
    exact Prod.ext e (hM.r h1 (e ▸ h2))
  · intro x hx
    obtain ⟨-, h1, q, h2, h3⟩ := mem_filter.1 hx
    exact ⟨(x, q), mem_filter.2 ⟨mem_univ _, h2, h1, h3⟩, rfl⟩

/-- two pairs on the same lines -/
lemma two_common {X : Type*} {A B : Finset X} {T : Finset X} (hA : A ⊆ T) (hB : B ⊆ T) (h : #T + 1 < #A + #B) :
    ∃ x y, x ≠ y ∧ x ∈ A ∧ y ∈ A ∧ x ∈ B ∧ y ∈ B := by
  have h1 := card_union_add_card_inter A B
  have h2 := card_le_card (union_subset hA hB)
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.1 (show 1 < #(A ∩ B) by omega)
  rw [mem_inter] at hx hy
  exact ⟨x, y, hne, hx.1, hy.1, hx.2, hy.2⟩

theorem match_lines (hI : Pl I n) (hI' : Pl I' s) (hM : PM M) (hn : 100 ≤ n) (hs : 10 * s ≤ 11 * n)
    (ex : L → L') {B : ℕ} (hB : ∑ m, #(ms I I' M m (ex m)) ≤ B) :
    ∃ N : L → L' → Prop, PM N ∧ (n + 1) * #(UU N) ≤ 3 * B ∧ SS I I' M N ≤ 6 * B ∧
      SS I' I (flip M) (flip N) ≤ 6 * B + (n ^ 2 + n + 1) * (s - n) ∧
      SS (flip I) (flip I') N M ≤ 3 * B ∧
      SS (flip I') (flip I) (flip N) (flip M) ≤ 3 * B + (n ^ 2 + n + 1) * (s - n) := by
  set N := NN I I' M n with hN
  have hr : ∀ {m q q'}, N m q → N m q' → q = q' := by
    intro m q q' h1 h2
    have h1 : 3 * #(ms I I' M m q) < n + 1 := h1
    have h2 : 3 * #(ms I I' M m q') < n + 1 := h2
    have g1 := card_gd hI hM m q (I' := I')
    have g2 := card_gd hI hM m q' (I' := I')
    have hT : #({p | M p.1 p.2 ∧ I p.1 m} : Finset (P × P')) ≤ n + 1 := by
      rw [← hI.on m]
      refine card_le_card_of_injOn Prod.fst (fun p hp => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩)) ?_
      intro p hp r hr e
      have h1 := (mem_filter.1 hp).2.1
      have h2 := (mem_filter.1 hr).2.1
      exact Prod.ext e (hM.r h1 (e ▸ h2))
    obtain ⟨x, y, hne, a1, a2, a3, a4⟩ := two_common (A := gd I I' M m q) (B := gd I I' M m q')
      (T := ({p | M p.1 p.2 ∧ I p.1 m} : Finset (P × P')))
      (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1, (mem_filter.1 hp).2.2.1⟩)
      (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1, (mem_filter.1 hp).2.2.1⟩) (by omega)
    have a1 := (mem_filter.1 a1).2
    have a2 := (mem_filter.1 a2).2
    have a3 := (mem_filter.1 a3).2
    have a4 := (mem_filter.1 a4).2
    refine (hI'.uq a1.2.2 a2.2.2 a3.2.2 a4.2.2).resolve_left fun e => hne (Prod.ext ?_ e)
    exact hM.l a1.1 (e ▸ a2.1)
  have hl : ∀ {m m' q}, N m q → N m' q → m = m' := by
    intro m m' q h1 h2
    have h1 : 3 * #(ms I I' M m q) < n + 1 := h1
    have h2 : 3 * #(ms I I' M m' q) < n + 1 := h2
    have g1 := card_gd hI hM m q (I' := I')
    have g2 := card_gd hI hM m' q (I' := I')
    have hT : #({p | M p.1 p.2 ∧ I' p.2 q} : Finset (P × P')) ≤ s + 1 := by
      rw [← hI'.on q]
      refine card_le_card_of_injOn Prod.snd (fun p hp => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩)) ?_
      intro p hp r hr e
      have h1 := (mem_filter.1 hp).2.1
      have h2 := (mem_filter.1 hr).2.1
      exact Prod.ext (hM.l h1 (e ▸ h2)) e
    obtain ⟨x, y, hne, a1, a2, a3, a4⟩ := two_common (A := gd I I' M m q) (B := gd I I' M m' q)
      (T := ({p | M p.1 p.2 ∧ I' p.2 q} : Finset (P × P')))
      (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1, (mem_filter.1 hp).2.2.2⟩)
      (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1, (mem_filter.1 hp).2.2.2⟩) (by omega)
    have a1 := (mem_filter.1 a1).2
    have a2 := (mem_filter.1 a2).2
    have a3 := (mem_filter.1 a3).2
    have a4 := (mem_filter.1 a4).2
    refine (hI.uq a1.2.1 a2.2.1 a3.2.1 a4.2.1).resolve_left fun e => hne (Prod.ext e ?_)
    exact hM.r a1.1 (e ▸ a2.1)
  have pN : PM N := ⟨fun a b => hr a b, fun a b => hl a b⟩
  set b : L → ℕ := fun m => #(ms I I' M m (ex m)) with hb
  have cU : (n + 1) * #(UU N) ≤ 3 * B := by
    rw [mul_comm, ← smul_eq_mul]
    refine (card_nsmul_le_sum _ (fun m => 3 * b m) _ fun m hm => ?_).trans ?_
    · by_contra h
      exact mem_UU.1 hm (ex m) (not_le.1 h)
    · rw [← mul_sum]
      exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans hB)
  have msb : ∀ {m m'}, N m m' → #(ms I I' M m m') ≤ 3 * b m := by
    intro m m' h
    by_cases h1 : N m (ex m)
    · rw [hr h h1]; change b m ≤ _; omega
    · have h1 : ¬ 3 * b m < n + 1 := h1
      have := card_gd hI hM m m' (I' := I')
      omega
  have sumN : ∀ f : L → ℕ, ∑ p ∈ ({p : L × L' | N p.1 p.2} : Finset _), f p.1 ≤ ∑ m, f m := by
    intro f
    have h1 : Set.InjOn Prod.fst (({p : L × L' | N p.1 p.2} : Finset (L × L')) : Set (L × L')) := by
      intro p hp q hq e
      have h1 := (mem_filter.1 hp).2
      have h2 := (mem_filter.1 hq).2
      exact Prod.ext e (hr h1 (e ▸ h2))
    rw [← sum_image (f := f) h1]
    exact sum_le_sum_of_subset (subset_univ _)
  have cN : #({p : L × L' | N p.1 p.2} : Finset _) ≤ n ^ 2 + n + 1 := by
    have := sumN fun _ => 1
    rw [sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, card_univ, hI.cL] at this
    exact this
  have cM : #({p : P × P' | M p.1 p.2} : Finset _) ≤ n ^ 2 + n + 1 := by
    rw [← hI.cP, ← card_univ]
    refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    intro p hp q hq e
    have h1 := (mem_filter.1 hp).2
    have h2 := (mem_filter.1 hq).2
    exact Prod.ext e (hM.r h1 (e ▸ h2))
  have e3 : ∀ m m', DD (flip I) (flip I') M m m' = ms I I' M m m' := fun m m' => by
    ext x; simp [DD, ms, flip]
  have s3 : SS (flip I) (flip I') N M ≤ 3 * B := by
    unfold SS
    refine (sum_le_sum fun p hp => by rw [e3]; exact msb (mem_filter.1 hp).2).trans ((sumN fun m => 3 * b m).trans ?_)
    rw [← mul_sum]; exact Nat.mul_le_mul_left _ hB
  have s4 : SS (flip I') (flip I) (flip N) (flip M) ≤ 3 * B + (n ^ 2 + n + 1) * (s - n) := by
    unfold SS
    have h1 : ∀ p ∈ ({p : L' × L | flip N p.1 p.2} : Finset _), #(DD (flip I') (flip I) (flip M) p.1 p.2) ≤
        3 * b p.2 + (s - n) := by
      intro p hp
      have hp := msb (mem_filter.1 hp).2
      have h2 : ({q | I' q p.1} : Finset P') ⊆ (gd I I' M p.2 p.1).image Prod.snd ∪ DD (flip I') (flip I) (flip M) p.1 p.2 := by
        intro q hq
        have hq := (mem_filter.1 hq).2
        by_cases h : ∃ x, M x q ∧ I x p.2
        · obtain ⟨x, h3, h4⟩ := h
          exact mem_union_left _ (mem_image.2 ⟨(x, q), mem_filter.2 ⟨mem_univ _, h3, h4, hq⟩, rfl⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hq, h⟩)
      have h3 : #(DD (flip I') (flip I) (flip M) p.1 p.2) + #((gd I I' M p.2 p.1).image Prod.snd) ≤ s + 1 := by
        rw [← hI'.on p.1, ← card_union_of_disjoint]
        · refine card_le_card fun q hq => ?_
          rcases mem_union.1 hq with h | h
          · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.1⟩
          · obtain ⟨r, hr, rfl⟩ := mem_image.1 h
            exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hr).2.2.2⟩
        · rw [disjoint_left]
          intro q h h'
          obtain ⟨r, hr, rfl⟩ := mem_image.1 h'
          exact (mem_filter.1 h).2.2 ⟨r.1, (mem_filter.1 hr).2.1, (mem_filter.1 hr).2.2.1⟩
      have h4 : #((gd I I' M p.2 p.1).image Prod.snd) = #(gd I I' M p.2 p.1) := card_image_of_injOn fun r hr r' hr' e =>
        Prod.ext (hM.l (mem_filter.1 hr).2.1 (e ▸ (mem_filter.1 hr').2.1)) e
      have h5 := card_gd hI hM p.2 p.1 (I' := I')
      omega
    refine (sum_le_sum h1).trans ?_
    have h2 : ∑ p ∈ ({p : L' × L | flip N p.1 p.2} : Finset _), (3 * b p.2 + (s - n)) =
        ∑ p ∈ ({p : L × L' | N p.1 p.2} : Finset _), (3 * b p.1 + (s - n)) := by
      refine sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩) (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    rw [h2, sum_add_distrib, sum_const, smul_eq_mul]
    refine Nat.add_le_add ((sumN fun m => 3 * b m).trans ?_) (Nat.mul_le_mul_right _ cN)
    rw [← mul_sum]; exact Nat.mul_le_mul_left _ hB
  have s1 : SS I I' M N ≤ 6 * B := by
    have h1 : SS I I' M N ≤ (n + 1) * #(UU N) + SS (flip I) (flip I') N M := by
      unfold SS
      rw [← card_sigma, ← card_sigma]
      set Z := ({p : P × P' | M p.1 p.2} : Finset _).sigma fun p => DD I I' N p.1 p.2 with hZ
      have mZ : ∀ t ∈ Z, M t.1.1 t.1.2 ∧ I t.1.1 t.2 ∧ ¬ ∃ m', N t.2 m' ∧ I' t.1.2 m' := fun t ht =>
        ⟨(mem_filter.1 (mem_sigma.1 ht).1).2, (mem_filter.1 (mem_sigma.1 ht).2).2⟩
      rw [← card_filter_add_card_filter_not (s := Z) (fun t => t.2 ∈ UU N)]
      refine Nat.add_le_add ?_ ?_
      · have h2 : #((UU N).sigma fun m => ({x | I x m} : Finset P)) = (n + 1) * #(UU N) := by
          rw [card_sigma, sum_congr rfl fun m _ => hI.on m, sum_const, smul_eq_mul, mul_comm]
        rw [← h2]
        refine card_le_card_of_injOn (fun t => ⟨t.2, t.1.1⟩) (fun t ht => ?_) ?_
        · obtain ⟨h3, h4⟩ := mem_filter.1 ht
          exact mem_coe.2 (mem_sigma.2 ⟨h4, mem_filter.2 ⟨mem_univ _, (mZ t h3).2.1⟩⟩)
        · rintro ⟨⟨x, q⟩, m⟩ ht ⟨⟨x', q'⟩, m'⟩ ht' e
          obtain ⟨rfl, e2⟩ := Sigma.mk.inj e
          obtain rfl := eq_of_heq e2
          have := hM.r (mZ _ (mem_filter.1 ht).1).1 (mZ _ (mem_filter.1 ht').1).1
          simp only at this
          rw [this]
      · have hex : ∀ t ∈ ({t ∈ Z | ¬ t.2 ∈ UU N} : Finset _), ∃ m', N t.2 m' := by
          intro t ht
          have := (mem_filter.1 ht).2
          rw [mem_UU] at this
          push Not at this
          exact this
        have : Nonempty L' := by rw [← Fintype.card_pos_iff, hI'.cL]; omega
        choose! f hf using hex
        refine card_le_card_of_injOn (fun t => ⟨(t.2, f t), t.1.1⟩) (fun t ht => ?_) ?_
        · have h3 := mZ t (mem_filter.1 ht).1
          refine mem_coe.2 (mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hf t ht⟩, mem_filter.2 ⟨mem_univ _, h3.2.1, ?_⟩⟩)
          rintro ⟨q, h4, h5⟩
          exact h3.2.2 ⟨f t, hf t ht, hM.r h3.1 h4 ▸ h5⟩
        · rintro ⟨⟨x, q⟩, m⟩ ht ⟨⟨x', q'⟩, m'⟩ ht' e
          obtain ⟨e1, e2⟩ := Sigma.mk.inj e
          obtain rfl := eq_of_heq e2
          obtain rfl := (Prod.mk.inj e1).1
          have := hM.r (mZ _ (mem_filter.1 ht).1).1 (mZ _ (mem_filter.1 ht').1).1
          simp only at this
          rw [this]
    omega
  have s2 : SS I' I (flip M) (flip N) ≤ 6 * B + (n ^ 2 + n + 1) * (s - n) := by
    have h1 : ∀ p ∈ ({p : P' × P | flip M p.1 p.2} : Finset _), #(DD I' I (flip N) p.1 p.2) ≤
        #(DD I I' N p.2 p.1) + (s - n) := by
      intro p hp
      set V : Finset (L × L') := {r | N r.1 r.2 ∧ I p.2 r.1 ∧ I' p.1 r.2} with hV
      have h2 : ({m | I p.2 m} : Finset L) ⊆ V.image Prod.fst ∪ DD I I' N p.2 p.1 := by
        intro q hq
        have hq := (mem_filter.1 hq).2
        by_cases h : ∃ x, N q x ∧ I' p.1 x
        · obtain ⟨x, h3, h4⟩ := h
          exact mem_union_left _ (mem_image.2 ⟨(q, x), mem_filter.2 ⟨mem_univ _, h3, hq, h4⟩, rfl⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hq, h⟩)
      have h2 := (card_le_card h2).trans (card_union_le _ _)
      rw [hI.th] at h2
      have h2' : #(V.image Prod.fst) ≤ #V := card_image_le
      have h3 : #(DD I' I (flip N) p.1 p.2) + #(V.image Prod.snd) ≤ s + 1 := by
        rw [← hI'.th p.1, ← card_union_of_disjoint]
        · refine card_le_card fun q hq => ?_
          rcases mem_union.1 hq with h | h
          · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.1⟩
          · obtain ⟨r, hr, rfl⟩ := mem_image.1 h
            exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hr).2.2.2⟩
        · rw [disjoint_left]
          intro q h h'
          obtain ⟨r, hr, rfl⟩ := mem_image.1 h'
          exact (mem_filter.1 h).2.2 ⟨r.1, (mem_filter.1 hr).2.1, (mem_filter.1 hr).2.2.1⟩
      have h4 : #(V.image Prod.snd) = #V := card_image_of_injOn fun r hr r' hr' e =>
        Prod.ext (hl (mem_filter.1 hr).2.1 (e ▸ (mem_filter.1 hr').2.1)) e
      omega
    have h0 : SS I' I (flip M) (flip N) ≤ SS I I' M N + (n ^ 2 + n + 1) * (s - n) := by
      unfold SS
      refine (sum_le_sum h1).trans ?_
      have h2 : ∑ p ∈ ({p : P' × P | flip M p.1 p.2} : Finset _), (#(DD I I' N p.2 p.1) + (s - n)) =
          ∑ p ∈ ({p : P × P' | M p.1 p.2} : Finset _), (#(DD I I' N p.1 p.2) + (s - n)) := by
        refine sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩) (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      rw [h2, sum_add_distrib, sum_const, smul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ cM) _
    omega
  exact ⟨N, pN, cU, s1, s2, s3, s4⟩

end

end DesarguesGap
