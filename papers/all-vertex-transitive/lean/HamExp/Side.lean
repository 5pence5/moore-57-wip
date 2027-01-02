import HamExp.Skeleton2
import HamExp.Strands

/-! One side of the layers: cores made of good parts, and extras which use up all other vertices. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M N1 N2 J sp T0 : ℕ} {X Y : Finset V} {β δ η : ℝ} {e : ℕ}
  {P Q : Role M N1 N2 J sp T0 → Finset V}

abbrev rG (g : Fin T0) (i : Fin M) : Role M N1 N2 J sp T0 := .inr (.inr (.inr (.inr (.inr (g, i)))))

lemma mul_add_inj {M b b' i i' : ℕ} (hi : i < M) (hi' : i' < M) (h : b * M + i = b' * M + i') :
    b = b' ∧ i = i' := by
  have h1 : b = b' := by
    have e1 : (b * M + i) / M = b := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi]; rfl
    have e2 : (b' * M + i') / M = b' := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi']; rfl
    rw [← e1, ← e2, h]
  subst h1; exact ⟨rfl, by omega⟩

/-- remnants: everything which is not an end part and not in a group -/
abbrev Rem (M N1 N2 J sp : ℕ) := Fin (3*M+1) ⊕ (Fin J × Fin N1) ⊕ (Fin J × Fin N2) ⊕ Fin sp

/-- colours of parts: even for remnants, odd for unused groups -/
noncomputable def colr (T : ℕ) : Role M N1 N2 J sp T0 → ℕ
  | .inl _ => 0
  | .inr (.inl i) => 2 * (Fintype.equivFin (Rem M N1 N2 J sp) (.inl i)).1
  | .inr (.inr (.inl p)) => 2 * (Fintype.equivFin (Rem M N1 N2 J sp) (.inr (.inl p))).1
  | .inr (.inr (.inr (.inl p))) => 2 * (Fintype.equivFin (Rem M N1 N2 J sp) (.inr (.inr (.inl p)))).1
  | .inr (.inr (.inr (.inr (.inl p)))) => 2 * (Fintype.equivFin (Rem M N1 N2 J sp) (.inr (.inr (.inr p)))).1
  | .inr (.inr (.inr (.inr (.inr (g, i))))) => 2 * ((g.1 - T) * M + i.1) + 1

/-- parts which are coloured -/
def okr (T : ℕ) : Role M N1 N2 J sp T0 → Prop
  | .inl _ => False
  | .inr (.inr (.inr (.inr (.inr (g, _))))) => T ≤ g.1
  | _ => True

lemma colr_cases {T : ℕ} (ρ : Role M N1 N2 J sp T0) (h : okr T ρ) :
    (∃ p : Rem M N1 N2 J sp, colr T ρ = 2 * (Fintype.equivFin _ p).1 ∧
      ρ = Sum.elim (fun i => rU i) (Sum.elim (fun p => .inr (.inr (.inl p)))
        (Sum.elim (fun p => .inr (.inr (.inr (.inl p)))) (fun p => .inr (.inr (.inr (.inr (.inl p))))))) p)
    ∨ ∃ g i, T ≤ g.1 ∧ ρ = rG g i ∧ colr T ρ = 2 * ((g.1 - T) * M + i.1) + 1 := by
  rcases ρ with i | i | p | p | p | ⟨g, i⟩
  · exact h.elim
  · exact Or.inl ⟨.inl i, rfl, rfl⟩
  · exact Or.inl ⟨.inr (.inl p), rfl, rfl⟩
  · exact Or.inl ⟨.inr (.inr (.inl p)), rfl, rfl⟩
  · exact Or.inl ⟨.inr (.inr (.inr p)), rfl, rfl⟩
  · exact Or.inr ⟨g, i, h, rfl, rfl⟩

lemma colr_inj {T : ℕ} {ρ ρ' : Role M N1 N2 J sp T0} (h : okr T ρ) (h' : okr T ρ')
    (hc : colr T ρ = colr T ρ') : ρ = ρ' := by
  rcases colr_cases ρ h with ⟨p, h1, h2⟩ | ⟨g, i, h1, h2, h3⟩ <;>
    rcases colr_cases ρ' h' with ⟨p', h1', h2'⟩ | ⟨g', i', h1', h2', h3'⟩
  · have : p = p' := (Fintype.equivFin _).injective (Fin.ext (by omega))
    rw [h2, h2', this]
  · omega
  · omega
  · obtain ⟨e1, e2⟩ := mul_add_inj i.2 i'.2 (by omega : (g.1 - T) * M + i.1 = (g'.1 - T) * M + i'.1)
    rw [h2, h2', Fin.ext (by omega : g.1 = g'.1), Fin.ext e2]

lemma cut3 (L : Finset V) (w : Fin 3 → ℕ) (h : ∑ b, w b = L.card) :
    ∃ A : Fin 3 → Finset V, (∀ b, (A b).card = w b) ∧ (∀ b b', b ≠ b' → Disjoint (A b) (A b')) ∧
      univ.biUnion A = L := by
  rw [Fin.sum_univ_three] at h
  obtain ⟨A0, h0, c0⟩ := exists_subset_card_eq (show w 0 ≤ L.card by omega)
  have e1 : (L \ A0).card = L.card - w 0 := by rw [card_sdiff_of_subset h0, c0]
  obtain ⟨A1, h1, c1⟩ := exists_subset_card_eq (show w 1 ≤ (L \ A0).card by omega)
  have e2 : ((L \ A0) \ A1).card = w 2 := by rw [card_sdiff_of_subset h1, c1, e1]; omega
  have d01 : Disjoint A0 A1 := disjoint_of_subset_right h1 disjoint_sdiff
  have d02 : Disjoint A0 ((L \ A0) \ A1) := disjoint_of_subset_right sdiff_subset disjoint_sdiff
  have d12 : Disjoint A1 ((L \ A0) \ A1) := disjoint_sdiff
  refine ⟨![A0, A1, (L \ A0) \ A1], ?_, ?_, ?_⟩
  · intro b; fin_cases b
    · exact c0
    · exact c1
    · exact e2
  · intro b b' hb
    fin_cases b <;> fin_cases b' <;> try exact absurd rfl hb
    · exact d01
    · exact d02
    · exact d01.symm
    · exact d12
    · exact d02.symm
    · exact d12.symm
  · ext v
    simp only [mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    change v ∈ A0 ∨ v ∈ A1 ∨ v ∈ (L \ A0) \ A1 ↔ _
    have := @h0 v; have h1 := @h1 v
    simp only [mem_sdiff] at *
    tauto

/-- the good parts which form the core of a layer -/
def gg {t : Fin 3 → ℕ} {T : ℕ} (hT : T ≤ T0) (eq : (Σ b : Fin 3, Fin (t b)) ≃ Fin T) :
    Nd t → Fin M → Role M N1 N2 J sp T0
  | .inl b, i => rE ⟨b.1 * M + i.1, by
      have := b.2; have := i.2
      have : b.1 * M ≤ 2 * M := Nat.mul_le_mul_right _ (by omega)
      omega⟩
  | .inr q, i => rG (Fin.castLE hT (eq q)) i

lemma gg_inj {t : Fin 3 → ℕ} {T : ℕ} (hT : T ≤ T0) (eq : (Σ b : Fin 3, Fin (t b)) ≃ Fin T)
    {q q' : Nd t} {i i' : Fin M}
    (h : (gg hT eq q i : Role M N1 N2 J sp T0) = gg hT eq q' i') : q = q' ∧ i = i' := by
  rcases q with b | q <;> rcases q' with b' | q' <;> simp only [gg] at h
  · have h := Fin.mk.inj (Sum.inl_injective h)
    obtain ⟨h1, h2⟩ := mul_add_inj i.2 i'.2 h
    exact ⟨by rw [Fin.ext h1], Fin.ext h2⟩
  · simp at h
  · simp at h
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    have := Fin.castLE_injective hT h.1
    exact ⟨by rw [eq.injective this], h.2⟩

set_option maxHeartbeats 1000000 in
theorem side (S : Sys G X Y β δ η e M N1 N2 J sp T0 P Q) {x0 : V} {Used : Finset V}
    (hx0' : ∀ ρ, x0 ∉ P ρ) (hL : ((X.filter fun v => ∀ ρ, v ∉ P ρ).card : ℝ) ≤ β * e)
    (hU2 : ∀ g i, ∀ v ∈ P (rG g i), v ∉ Used)
    {t w : Fin 3 → ℕ} (hw : ∑ b, w b = e) {T : ℕ} (hTt : ∑ b, t b = T) (hT : T ≤ T0)
    (hF : Fintype.card (Rem M N1 N2 J sp) ≤ (T0 - T) * M)
    (hN : (X.filter fun v => v ∉ Used ∧ v ≠ x0 ∧ ∀ i, v ∉ P (rE i)).card = ∑ b, t b * (M * e + w b)) 
    (eq : (Σ b : Fin 3, Fin (t b)) ≃ Fin T) :
    ∃ E : Nd t → Finset V,
      (∀ q, E q ⊆ X) ∧ (∀ q, (E q).card = w (bun q)) ∧
      (∀ q q' i, Disjoint (P (gg hT eq q i)) (E q')) ∧
      (∀ q q', q ≠ q' → Disjoint (E q) (E q')) ∧
      (∀ v ∈ Y, ∀ q, (dg G v (E q) : ℝ) ≤ 15 / 4 * (β * e)) ∧
      (∀ v, (∃ b, (∃ i, v ∈ P (gg hT eq (.inl b) i)) ∨ v ∈ E (.inl b)) ↔ ∃ i, v ∈ P (rE i)) ∧
      (∀ v, (∃ q, (∃ i, v ∈ P (gg hT eq (.inr q) i)) ∨ v ∈ E (.inr q)) ↔
        v ∈ X ∧ v ∉ Used ∧ v ≠ x0 ∧ ∀ i, v ∉ P (rE i)) := by
  classical
  have hM := S.hM
  have he' : (0:ℝ) < e := by exact_mod_cast S.he
  have hD0 : 0 < β * e := mul_pos S.hβ he'
  have cP : ∀ ρ, (P ρ).card = e := fun ρ => (S.good ρ ρ).cP
  have one : ∀ {v ρ ρ'}, v ∈ P ρ → v ∈ P ρ' → ρ = ρ' := by
    intro v ρ ρ' h h'; by_contra hne; exact Finset.disjoint_left.1 (S.dP _ _ hne) h h'
  set RX := X.filter fun v => v ∉ Used ∧ v ≠ x0 ∧ ∀ i, v ∉ P (rE i) with hRX
  let core : Finset V := univ.biUnion fun p : Fin T × Fin M => P (rG (Fin.castLE hT p.1) p.2)
  have memcore : ∀ v, v ∈ core ↔ ∃ g : Fin T, ∃ i, v ∈ P (rG (Fin.castLE hT g) i) := by
    intro v; simp [core]
  have coreR : core ⊆ RX := by
    intro v hv
    obtain ⟨g, i, h⟩ := (memcore v).1 hv
    refine mem_filter.2 ⟨S.hP _ h, hU2 _ _ v h, fun h' => hx0' _ (h' ▸ h), fun j h' => ?_⟩
    have := one h h'; simp at this
  have ccore : core.card = T * M * e := by
    rw [card_biUnion]
    · simp [cP]
    · intro p _ p' _ hne
      refine S.dP _ _ fun h => hne ?_
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact Prod.ext (Fin.castLE_injective hT h.1) h.2
  let QX := RX \ core
  have cQX : QX.card = ∑ b, t b * w b := by
    rw [card_sdiff_of_subset coreR, hN, ccore, ← hTt]
    have : ∑ b, t b * (M * e + w b) = (∑ b, t b) * M * e + ∑ b, t b * w b := by
      rw [mul_assoc, sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun b _ => by ring
    omega
  have hQX : ∀ v, v ∈ QX ↔ (v ∈ X ∧ v ∉ Used ∧ v ≠ x0 ∧ ∀ i, v ∉ P (rE i)) ∧ v ∉ core := by
    intro v; rw [mem_sdiff, hRX, mem_filter]
  set F := (T0 - T) * M with hFd
  set cR := Fintype.card (Rem M N1 N2 J sp) with hcR
  let col : V → ℕ := fun v => if h : ∃ ρ, v ∈ P ρ then colr T h.choose else 2 * cR
  have colP : ∀ {v ρ}, v ∈ P ρ → col v = colr T ρ := by
    intro v ρ h
    have h' : ∃ ρ, v ∈ P ρ := ⟨ρ, h⟩
    simp only [col]; rw [dite_eq_left h', one h'.choose_spec h]
  have colL : ∀ {v}, (∀ ρ, v ∉ P ρ) → col v = 2 * cR := by
    intro v h
    have h' : ¬ ∃ ρ, v ∈ P ρ := fun ⟨ρ, h2⟩ => h ρ h2
    simp only [col]; rw [dite_eq_right h']
  have okQ : ∀ {v ρ}, v ∈ QX → v ∈ P ρ → okr T ρ := by
    intro v ρ hv h
    obtain ⟨⟨_, _, _, h1⟩, h2⟩ := (hQX v).1 hv
    rcases ρ with i | i | p | p | p | ⟨g, i⟩ <;> try trivial
    · exact h1 i h
    · by_contra hlt
      have hlt : ¬ T ≤ g.1 := hlt
      exact h2 ((memcore v).2 ⟨⟨g.1, by omega⟩, i, h⟩)
  have colne : ∀ ρ : Role M N1 N2 J sp T0, okr T ρ → colr T ρ ≠ 2 * cR := by
    intro ρ h hh
    rcases colr_cases ρ h with ⟨p, h1, _⟩ | ⟨g, i, _, _, h3⟩
    · have := (Fintype.equivFin (Rem M N1 N2 J sp) p).2; omega
    · omega
  obtain ⟨E0, hE1, hE2, hE3, hE4⟩ := bins QX col e F
    (by
      intro v hv
      by_cases h : ∃ ρ, v ∈ P ρ
      · obtain ⟨ρ, h⟩ := h
        rw [colP h]
        rcases colr_cases ρ (okQ hv h) with ⟨p, h1, _⟩ | ⟨g, i, h1, _, h3⟩
        · have := (Fintype.equivFin (Rem M N1 N2 J sp) p).2; omega
        · rw [h3]
          have h4 : (g.1 - T + 1) * M ≤ F := Nat.mul_le_mul_right _ (by have := g.2; omega)
          have := i.2
          rw [add_mul] at h4; omega
      · rw [colL fun ρ h' => h ⟨ρ, h'⟩]; omega)
    (by
      intro j hj
      have h1 : j / M < T0 - T := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)
      have h2 : j % M < M := Nat.mod_lt _ hM
      let g : Fin T0 := ⟨T + j / M, by omega⟩
      rw [← cP (rG g ⟨j % M, h2⟩)]
      refine card_le_card fun v hv => ?_
      rw [mem_filter, colP hv, hQX, memcore]
      refine ⟨⟨⟨S.hP _ hv, hU2 _ _ v hv, fun h' => hx0' _ (h' ▸ hv), fun j h' => ?_⟩, ?_⟩, ?_⟩
      · have := one hv h'; simp at this
      · rintro ⟨g', i', h'⟩
        have := one hv h'
        simp only [Sum.inr.injEq, Prod.mk.injEq] at this
        have := congrArg Fin.val this.1
        simp only [g, Fin.val_castLE] at this
        have h5 := g'.2
        exact absurd h5 (by rw [← this]; exact Nat.not_lt.2 (Nat.le_add_right _ _))
      · simp only [colr, g]
        have := Nat.div_add_mod' j M
        rw [Nat.add_sub_cancel_left]; omega)
    (fun i => w (eq.symm i).1)
    (fun i => by rw [← hw]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _))
    (by
      rw [cQX, Equiv.sum_comp eq.symm (fun q => w q.1), Fintype.sum_sigma]
      simp)
  obtain ⟨A, hA1, hA2, hA3⟩ := cut3 (P (rE (Fin.last (3*M)))) w (by rw [cP, hw])
  have hAs : ∀ b, A b ⊆ P (rE (Fin.last (3*M))) := fun b => by
    rw [← hA3]; exact subset_biUnion_of_mem A (mem_univ b)
  have hEs : ∀ i, E0 i ⊆ QX := fun b => by
    rw [← hE3]; exact subset_biUnion_of_mem E0 (mem_univ b)
  refine ⟨Sum.elim A (fun q => E0 (eq q)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (b | q)
    · exact (hAs b).trans (S.hP _)
    · intro v hv; exact ((hQX v).1 (hEs _ hv)).1.1
  · rintro (b | q)
    · exact hA1 b
    · change (E0 (eq q)).card = _; rw [hE1, Equiv.symm_apply_apply]; rfl
  · intro q q' i
    rw [Finset.disjoint_left]; intro v hv hv'
    rcases q' with b' | q'
    · have := one hv (hAs b' hv')
      rcases q with b | q <;> simp only [gg] at this
      · have := congrArg Fin.val (Sum.inl_injective this)
        have h1 := b.2; have h2 := i.2
        have h3 : b.1 * M ≤ 2 * M := Nat.mul_le_mul_right _ (by omega)
        simp only [Fin.val_last] at this; omega
      · simp at this
    · obtain ⟨⟨_, _, _, h1⟩, h2⟩ := (hQX v).1 (hEs _ hv')
      rcases q with b | q
      · exact h1 _ hv
      · exact h2 ((memcore v).2 ⟨_, _, hv⟩)
  · intro q q' hne
    rcases q with b | q <;> rcases q' with b' | q'
    · exact hA2 _ _ fun h => hne (by rw [h])
    · rw [Finset.disjoint_left]; intro v hv hv'
      exact ((hQX v).1 (hEs _ hv')).1.2.2.2 _ (hAs b hv)
    · rw [Finset.disjoint_left]; intro v hv' hv
      exact ((hQX v).1 (hEs _ hv')).1.2.2.2 _ (hAs b' hv)
    · exact hE2 _ _ fun h => hne (by rw [eq.injective h])
  · intro v hv q
    have part : ∀ ρ, (dg G v (P ρ) : ℝ) ≤ 5 / 4 * (β * e) := fun ρ => S.symm.dg_le hv ρ
    rcases q with b | q
    · have h1 : (dg G v (A b) : ℝ) ≤ dg G v (P (rE (Fin.last (3*M)))) := by
        exact_mod_cast dg_mono G (hAs b)
      have := part (rE (Fin.last (3*M)))
      change (dg G v (A b) : ℝ) ≤ _
      linarith
    · change (dg G v (E0 (eq q)) : ℝ) ≤ _
      obtain ⟨a, ha⟩ := hE4 (eq q)
      have cls : ∀ c, (dg G v ((E0 (eq q)).filter fun u => col u = c) : ℝ) ≤ 5 / 4 * (β * e) := by
        intro c
        by_cases h : ∃ u ∈ E0 (eq q), col u = c ∧ ∃ ρ, u ∈ P ρ
        · obtain ⟨u, hu, hc, ρ, hρ⟩ := h
          refine le_trans ?_ (part ρ)
          have hok := okQ (hEs _ hu) hρ
          refine Nat.cast_le.2 (dg_mono G fun u' hu' => ?_)
          obtain ⟨hu1, hc1⟩ := mem_filter.1 hu'
          by_cases h' : ∃ ρ', u' ∈ P ρ'
          · obtain ⟨ρ', h'⟩ := h'
            have := colr_inj (okQ (hEs _ hu1) h') hok (by rw [← colP h', ← colP hρ, hc, hc1])
            exact this ▸ h'
          · exfalso
            have := colL fun ρ h2 => h' ⟨ρ, h2⟩
            exact colne ρ hok (by rw [← colP hρ, hc, ← hc1, this])
        · have h1 : dg G v ((E0 (eq q)).filter fun u => col u = c) ≤
              (X.filter fun v => ∀ ρ, v ∉ P ρ).card := by
            refine (card_le_card (filter_subset _ _)).trans (card_le_card fun u hu => ?_)
            obtain ⟨hu1, hc1⟩ := mem_filter.1 hu
            exact mem_filter.2 ⟨((hQX u).1 (hEs _ hu1)).1.1, fun ρ hρ => h ⟨u, hu1, hc1, ρ, hρ⟩⟩
          have h2 : (dg G v ((E0 (eq q)).filter fun u => col u = c) : ℝ) ≤
              (X.filter fun v => ∀ ρ, v ∉ P ρ).card := by exact_mod_cast h1
          linarith
      have hsub : E0 (eq q) ⊆ ((E0 (eq q)).filter fun u => col u = a) ∪
          (((E0 (eq q)).filter fun u => col u = a + 1) ∪ ((E0 (eq q)).filter fun u => col u = a + 2)) := by
        intro u hu
        have := ha u hu
        simp only [mem_union, mem_filter]
        have : col u = a ∨ col u = a + 1 ∨ col u = a + 2 := by omega
        tauto
      have h1 := dg_mono G (x := v) hsub
      have h2 := dg_union_le G v ((E0 (eq q)).filter fun u => col u = a)
        (((E0 (eq q)).filter fun u => col u = a + 1) ∪ ((E0 (eq q)).filter fun u => col u = a + 2))
      have h3 := dg_union_le G v ((E0 (eq q)).filter fun u => col u = a + 1) ((E0 (eq q)).filter fun u => col u = a + 2)
      have h4 : (dg G v (E0 (eq q)) : ℝ) ≤ dg G v ((E0 (eq q)).filter fun u => col u = a) +
          (dg G v ((E0 (eq q)).filter fun u => col u = a + 1) + dg G v ((E0 (eq q)).filter fun u => col u = a + 2)) := by
        exact_mod_cast h1.trans (h2.trans (by omega))
      have := cls a; have := cls (a+1); have := cls (a+2); linarith
  · intro v
    constructor
    · rintro ⟨b, ⟨i, h⟩ | h⟩
      · exact ⟨_, h⟩
      · exact ⟨_, hAs b h⟩
    · rintro ⟨⟨i, hi⟩, h⟩
      by_cases hi' : i < 3 * M
      · refine ⟨⟨i / M, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi')⟩, Or.inl ⟨⟨i % M, Nat.mod_lt _ hM⟩, ?_⟩⟩
        simp only [gg]
        have := Nat.div_add_mod' i M
        simpa only [this] using h
      · have hi2 : i = 3 * M := by omega
        subst hi2
        have h : v ∈ univ.biUnion A := by rw [hA3]; exact h
        obtain ⟨b, _, hb⟩ := mem_biUnion.1 h
        exact ⟨b, Or.inr hb⟩
  · intro v
    constructor
    · rintro ⟨q, ⟨i, h⟩ | h⟩
      · have := coreR ((memcore v).2 ⟨_, _, h⟩)
        exact mem_filter.1 this
      · exact ((hQX v).1 (hEs _ h)).1
    · intro h
      by_cases hc : v ∈ core
      · obtain ⟨g, i, h⟩ := (memcore v).1 hc
        refine ⟨eq.symm g, Or.inl ⟨i, ?_⟩⟩
        simp only [gg, Equiv.apply_symm_apply]; exact h
      · have : v ∈ univ.biUnion E0 := by rw [hE3]; exact (hQX v).2 ⟨h, hc⟩
        obtain ⟨g, _, hg⟩ := mem_biUnion.1 this
        refine ⟨eq.symm g, Or.inr ?_⟩
        change v ∈ E0 (eq (eq.symm g)); rw [Equiv.apply_symm_apply]; exact hg

end HamExp
