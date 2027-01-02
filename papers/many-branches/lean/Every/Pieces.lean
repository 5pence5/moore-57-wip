/-
The four kinds of pieces, and the joining lemma.
-/
import Every.Glue

open Finset

namespace Every

/-- A bijection with one prescribed value. -/
theorem equiv_at {α β : Type*} [DecidableEq β] (e : α ≃ β) (a : α) (b : β) : ∃ f : α ≃ β, f a = b :=
  ⟨e.trans (Equiv.swap (e a) b), by simp⟩

theorem ofOA {t m : ℕ} (h : HasOA (t + 1) m) {fl big : Prop} (hf : ¬fl) (hb : ¬big) :
    ∃ R, Nonempty (Piece t m fl big R) := by
  obtain ⟨R, A, hA⟩ := h
  have lt : ∀ i : Fin t, i.castSucc ≠ Fin.last t := fun i => (Fin.castSucc_lt_last i).ne
  have v : ∀ {x : Option (Fin m)}, Val big x → ∃ a, x = some a := fun {x} hx => by
    rcases x with _ | a
    · exact absurd (hx rfl) hb
    · exact ⟨a, rfl⟩
  refine ⟨R, ⟨⟨fun i r => some (A r i.castSucc), fun r => some (A r (Fin.last t)), fun _ _ x => x,
    ?_, fun h => absurd h hf, fun i r => by simp [Val], fun r => by simp [Val], by simp, by simp,
    fun h => absurd h hf, fun h => absurd h hf, fun h => absurd h hf, ?_⟩⟩⟩
  · intro i c x hx hc _ _
    obtain ⟨x, rfl⟩ := v hx
    obtain ⟨c, rfl⟩ := v hc
    obtain ⟨r, hr, hu⟩ := (hA _ _ (lt i)).existsUnique (x, c)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hr
    exact ⟨r, ⟨congrArg _ h2, congrArg _ h1⟩, fun r' h => hu r' (Prod.ext (Option.some.inj h.2) (Option.some.inj h.1))⟩
  · intro i j hij x y hx hy _
    obtain ⟨x, rfl⟩ := v hx
    obtain ⟨y, rfl⟩ := v hy
    obtain ⟨r, hr, hu⟩ := (hA _ _ (fun h => hij.ne (Fin.castSucc_injective _ h) : i.castSucc ≠ j.castSucc)).existsUnique (x, y)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hr
    refine ⟨.inl r, ⟨congrArg _ h1, congrArg _ h2⟩, ?_⟩
    rintro (r' | k) h
    · rw [hu r' (Prod.ext (Option.some.inj h.1) (Option.some.inj h.2))]
    · exact absurd h.1 hf

theorem ofOA_big {t m : ℕ} (h : HasOA (t + 1) (m + 1)) (ht : 0 < t) {fl big : Prop} (hf : ¬fl) (hb : big) :
    ∃ R, Nonempty (Piece t m fl big R) := by
  classical
  obtain ⟨R, A, hA⟩ := h
  have lt : ∀ i : Fin t, i.castSucc ≠ Fin.last t := fun i => (Fin.castSucc_lt_last i).ne
  have cc : ∀ {i j : Fin t}, i ≠ j → i.castSucc ≠ j.castSucc := fun h h' => h (Fin.castSucc_injective _ h')
  obtain ⟨r0, -⟩ := (hA _ _ (lt ⟨0, ht⟩)).2 (0, 0)
  choose f hf0 using fun i => equiv_at (finSuccEquiv m) (A r0 i) none
  let B : R → Fin (t + 1) → Option (Fin m) := fun r i => f i (A r i)
  have hB : ∀ i j, i ≠ j → ∀ x y, ∃ r, (B r i = x ∧ B r j = y) ∧ ∀ r', B r' i = x → B r' j = y → r' = r := by
    intro i j hij x y
    obtain ⟨r, hr, hu⟩ := (hA _ _ hij).existsUnique ((f i).symm x, (f j).symm y)
    obtain ⟨h1, h2⟩ := Prod.mk.inj hr
    exact ⟨r, ⟨by simp [B, h1], by simp [B, h2]⟩, fun r' h3 h4 => hu r' (Prod.ext
      ((Equiv.eq_symm_apply _).2 h3) ((Equiv.eq_symm_apply _).2 h4))⟩
  have hole : ∀ i j, i ≠ j → ∀ r : {r // r ≠ r0}, ¬(B r i = none ∧ B r j = none) := by
    rintro i j hij r ⟨h1, h2⟩
    obtain ⟨r1, -, hu⟩ := hB i j hij none none
    exact r.2 ((hu _ h1 h2).trans (hu _ (hf0 i) (hf0 j)).symm)
  have val : ∀ x : Option (Fin m), Val big x := fun _ _ => hb
  refine ⟨{r // r ≠ r0}, ⟨⟨fun i r => B r i.castSucc, fun r => B r (Fin.last t), fun _ _ x => x,
    ?_, fun h => absurd h hf, fun i r => val _, fun r => val _, fun i r => hole _ _ (lt i) r,
    fun i j hij r => hole _ _ (cc hij) r,
    fun h => absurd h hf, fun h => absurd h hf, fun h => absurd h hf, ?_⟩⟩⟩
  · intro i c x _ _ hn _
    obtain ⟨r, ⟨h1, h2⟩, hu⟩ := hB _ _ (lt i) x c
    refine ⟨⟨r, fun h => hn ?_⟩, ⟨h2, h1⟩, fun r' h => Subtype.ext (hu _ h.2 h.1)⟩
    subst h; exact ⟨h1.symm.trans (hf0 _), h2.symm.trans (hf0 _)⟩
  · intro i j hij x y _ _ hn
    obtain ⟨r, ⟨h1, h2⟩, hu⟩ := hB _ _ (cc hij.ne) x y
    refine ⟨.inl ⟨r, fun h => hn ?_⟩, ⟨h1, h2⟩, ?_⟩
    · subst h; exact ⟨h1.symm.trans (hf0 _), h2.symm.trans (hf0 _)⟩
    · rintro (r' | k) h
      · rw [show r' = ⟨r, _⟩ from Subtype.ext (hu _ h.1 h.2)]
      · exact absurd h.1 hf

theorem ofWin {t m : ℕ} (h : HasWin t m) (ht : 0 < t) {fl big : Prop} (hf : fl) (hb : ¬big) :
    ∃ R, Nonempty (Piece t m fl big R) := by
  classical
  obtain ⟨V, C, R, _, _, hV, hC, ⟨W⟩⟩ := h
  have v : ∀ {x : Option (Fin m)}, Val big x → ∃ a, x = some a := fun {x} hx => by
    rcases x with _ | a
    · exact absurd (hx rfl) hb
    · exact ⟨a, rfl⟩
  let f : V ≃ Fin m := Fintype.equivFinOfCardEq hV
  let c : C ≃ {d : Fin m // d.val + t < m + 1} := Fintype.equivOfCardEq (by rw [card_low ht] <;> omega)
  have inj : ∀ {a b : V}, some (f a) = some (f b) ↔ a = b := by simp
  refine ⟨R, ⟨⟨fun i r => some (f (W.Y i r)), fun r => some (c (W.cl r)).1,
    fun i j => Option.map fun x => f (W.g i j (f.symm x)),
    ?_, ?_, fun i r => by simp [Val], fun r => by simp [Val], by simp, by simp,
    ?_, ?_, fun _ _ _ _ _ _ => .inr hb, ?_⟩⟩⟩
  · intro i d x hx hd _ h
    obtain ⟨x, rfl⟩ := v hx
    obtain ⟨d, rfl⟩ := v hd
    obtain ⟨r, ⟨h1, h2⟩, hu⟩ := W.one i (c.symm ⟨d, h hf d rfl⟩) (f.symm x)
    refine ⟨r, ⟨by simp [h1], by simp [h2]⟩, fun r' h' => hu r' ⟨?_, ?_⟩⟩
    · rw [Equiv.eq_symm_apply]; exact Subtype.ext (Option.some.inj h'.1)
    · rw [Equiv.eq_symm_apply]; exact Option.some.inj h'.2
  · intro _ r d h
    rw [← Option.some.inj h]; exact (c (W.cl r)).2
  · intro _ i j x hx
    obtain ⟨x, rfl⟩ := v hx
    simp [Val]
  · intro _ i j x hx
    obtain ⟨x, rfl⟩ := v hx
    simp [W.gg]
  · intro i j hij x y hx hy _
    obtain ⟨x, rfl⟩ := v hx
    obtain ⟨y, rfl⟩ := v hy
    obtain ⟨x, rfl⟩ := f.surjective x
    obtain ⟨y, rfl⟩ := f.surjective y
    refine (existsUnique_congr fun a => ?_).1 (W.cov i j hij x y)
    rcases a with r | k
    · simp only [Sum.elim_inl, inj]
    · simp only [Sum.elim_inr, hf, true_and, Option.map_some, Equiv.symm_apply_apply, inj]

theorem ofWin_big {t m : ℕ} (h : HasWin t (m + 1)) (ht : 0 < t) (htm : t ≤ m + 1) {fl big : Prop}
    (hf : fl) (hb : big) : ∃ R, Nonempty (Piece t m fl big R) := by
  classical
  obtain ⟨V, C, R, _, _, hV, hC, ⟨W⟩⟩ := h
  let D := {d : Option (Fin m) // ∀ e, d = some e → e.val + t < m + 1}
  have cD : Fintype.card D = m + 2 - t := by
    have e : Option {d : Fin m // d.val + t < m + 1} ≃ D :=
      { toFun := fun o => ⟨o.map Subtype.val, by
          rcases o with _ | d
          · simp
          · intro e h; rw [← Option.some.inj h]; exact d.2⟩
        invFun := fun d => match d with
          | ⟨none, _⟩ => none
          | ⟨some e, h⟩ => some ⟨e, h e rfl⟩
        left_inv := by rintro (_ | d) <;> rfl
        right_inv := by rintro ⟨_ | d, h⟩ <;> rfl }
    rw [← Fintype.card_congr e, Fintype.card_option, card_low ht htm]; omega
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty C := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨r0, -⟩ := W.one ⟨0, ht⟩ (Classical.arbitrary C) (Classical.arbitrary V)
  choose f f0 using fun i => equiv_at (Fintype.equivOfCardEq (by simp [hV]) : V ≃ Option (Fin m)) (W.Y i r0) none
  obtain ⟨c, c0⟩ := equiv_at (Fintype.equivOfCardEq (by rw [cD]; omega) : C ≃ D) (W.cl r0) ⟨none, by simp⟩
  have val : ∀ x : Option (Fin m), Val big x := fun _ _ => hb
  have u1 : ∀ i r, f i (W.Y i r) = none → (c (W.cl r)).1 = none → r = r0 := by
    intro i r h1 h2
    refine (W.one i (W.cl r0) (W.Y i r0)).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
    · exact c.injective (Subtype.ext (h2.trans (congrArg Subtype.val c0).symm))
    · exact (f i).injective (h1.trans (f0 i).symm)
  have u2 : ∀ i j, i < j → ∀ a, Sum.elim (fun r => W.Y i r = W.Y i r0 ∧ W.Y j r = W.Y j r0)
      (fun k : {k : Fin t // k ≠ i} => if k.1 = j then W.g i j (W.Y i r0) = W.Y j r0 else
        W.g k.1 j (W.g i k.1 (W.Y i r0)) = W.Y j r0) a → a = .inl r0 :=
    fun i j hij a ha => (W.cov i j hij (W.Y i r0) (W.Y j r0)).unique ha ⟨rfl, rfl⟩
  have f0' : ∀ i, (f i).symm none = W.Y i r0 := fun i => by rw [← f0 i, Equiv.symm_apply_apply]
  refine ⟨{r // r ≠ r0}, ⟨⟨fun i r => f i (W.Y i r), fun r => (c (W.cl r)).1,
    fun i j x => f j (W.g i j ((f i).symm x)),
    ?_, fun _ r d h => (c (W.cl r)).2 d h, fun i r => val _, fun r => val _,
    fun i r h => r.2 (u1 i r h.1 h.2), ?_, fun _ _ _ _ _ => val _, ?_, ?_, ?_⟩⟩⟩
  · intro i d x _ _ hn h
    obtain ⟨r, ⟨h1, h2⟩, hu⟩ := W.one i (c.symm ⟨d, h hf⟩) ((f i).symm x)
    refine ⟨⟨r, fun h => hn ?_⟩, ⟨by simp [h1], by simp [h2]⟩, fun r' h' => Subtype.ext (hu r' ⟨?_, ?_⟩)⟩
    · subst h
      rw [Equiv.eq_symm_apply] at h1 h2
      exact ⟨h2.symm.trans (f0 i), (congrArg Subtype.val h1).symm.trans (congrArg Subtype.val c0)⟩
    · rw [Equiv.eq_symm_apply]; exact Subtype.ext h'.1
    · rw [Equiv.eq_symm_apply]; exact h'.2
  · rintro i j hij r ⟨h1, h2⟩
    have h1 := (f i).injective (h1.trans (f0 i).symm)
    have h2 := (f j).injective (h2.trans (f0 j).symm)
    rcases lt_or_gt_of_ne hij with h | h
    · exact r.2 (Sum.inl.inj (u2 i j h (.inl r) ⟨h1, h2⟩))
    · exact r.2 (Sum.inl.inj (u2 j i h (.inl r) ⟨h2, h1⟩))
  · intro _ i j x _
    simp [W.gg]
  · intro _ i j hij k hk
    refine .inl fun h => ?_
    have := u2 i j hij (.inr ⟨k, hk⟩) (by
      simp only [Sum.elim_inr]
      split at h
      · next e => rw [ite_eq_left e]; rw [f0'] at h; exact (f j).injective (h.trans (f0 j).symm)
      · next e =>
        rw [ite_eq_right e]; rw [f0', Equiv.symm_apply_apply] at h
        exact (f j).injective (h.trans (f0 j).symm))
    simp at this
  · intro i j hij x y _ _ hn
    obtain ⟨x, rfl⟩ := (f i).surjective x
    obtain ⟨y, rfl⟩ := (f j).surjective y
    obtain ⟨a, ha, hu⟩ := W.cov i j hij x y
    rcases a with r | k
    · refine ⟨.inl ⟨r, fun h => hn ?_⟩, ⟨congrArg _ ha.1, congrArg _ ha.2⟩, ?_⟩
      · subst h; rw [← ha.1, ← ha.2]; exact ⟨f0 i, f0 j⟩
      · rintro (r' | k) h
        · have := Sum.inl.inj (hu (.inl r') ⟨(f i).injective h.1, (f j).injective h.2⟩)
          rw [show r' = ⟨r, _⟩ from Subtype.ext this]
        · have := hu (.inr k) (by
            have h := h.2
            simpa only [Equiv.symm_apply_apply, (f j).injective.eq_iff, Sum.elim_inr] using h)
          simp at this
    · refine ⟨.inr k, ⟨hf, by simpa only [Equiv.symm_apply_apply, (f j).injective.eq_iff, Sum.elim_inr] using ha⟩, ?_⟩
      rintro (r' | k') h
      · have := hu (.inl r') ⟨(f i).injective h.1, (f j).injective h.2⟩
        simp at this
      · have := Sum.inr.inj (hu (.inr k') (by
            have h := h.2
            simpa only [Equiv.symm_apply_apply, (f j).injective.eq_iff, Sum.elim_inr] using h))
        rw [this]

/-- **The joining lemma.** -/
theorem join {t u M w : ℕ} (ht : 0 < t) (hu : 0 < u) (h1 : HasWin t u) (h2 : HasWin t (u + 1))
    (hM : 0 < M) (hw : w ≤ M) (oM : HasOA (t + 2) M) (ou : HasOA (t + 1) u) (ou' : HasOA (t + 1) (u + 1))
    (ow : HasOA (t + 1) w) : HasWin t (M * u + w) := by
  have : NeZero u := ⟨hu.ne'⟩
  obtain ⟨Bl, A, hA⟩ := oM
  have htu : t ≤ u + 1 := by obtain ⟨V, C, R, _, _, hV, hC, -⟩ := h1; omega
  refine glue hA ⟨0, hM⟩ hw htu ht (fun b => ?_) ow
  by_cases hf : A b (Fin.last t).castSucc = ⟨0, hM⟩ <;> by_cases hb : big A w b
  · exact ofWin_big h2 ht htu hf hb
  · exact ofWin h1 ht hf hb
  · exact ofOA_big ou' ht hf hb
  · exact ofOA ou hf hb

/-- The case `w = 0` needs one window only. -/
theorem mul {t u M : ℕ} (ht : 0 < t) (hu : 0 < u) (h1 : HasWin t u) (hM : 0 < M)
    (oM : HasOA (t + 2) M) (ou : HasOA (t + 1) u) : HasWin t (M * u) := by
  have : NeZero u := ⟨hu.ne'⟩
  obtain ⟨Bl, A, hA⟩ := oM
  have htu : t ≤ u + 1 := by obtain ⟨V, C, R, _, _, hV, hC, -⟩ := h1; omega
  refine glue (w := 0) hA ⟨0, hM⟩ (Nat.zero_le _) htu ht (fun b => ?_)
    ⟨Empty, fun e => e.elim, fun i j _ => ⟨fun e => e.elim, fun p => p.1.elim0⟩⟩
  have hb : ¬big A 0 b := Nat.not_lt_zero _
  by_cases hf : A b (Fin.last t).castSucc = ⟨0, hM⟩
  · exact ofWin h1 ht hf hb
  · exact ofOA ou hf hb

end Every
