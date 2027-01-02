import HamExp.Skeleton

open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M N1 N2 J sp T0 : ℕ} {X Y : Finset V} {β δ η : ℝ} {e : ℕ}
  {P Q : Role M N1 N2 J sp T0 → Finset V}

/-- unions of small parts are good -/
lemma Sys.fam (S : Sys G X Y β δ η e M N1 N2 J sp T0 P Q) {N : ℕ} (hN : 0 < N)
    {φ ψ : Fin N → Role M N1 N2 J sp T0} (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    Good G β δ η (N * e) (univ.biUnion fun i => P (φ i)) (univ.biUnion fun i => Q (ψ i)) := by
  have h1 : (univ.biUnion fun i => P (φ i)) ⊆ X := biUnion_subset.2 fun i _ => S.hP _
  have h2 : (univ.biUnion fun i => Q (ψ i)) ⊆ Y := biUnion_subset.2 fun i _ => S.hQ _
  exact good_union univ univ _ _ (by simp) (by simp) (fun i _ j _ h => S.dP _ _ (hφ.ne h))
    (fun i _ j _ h => S.dQ _ _ (hψ.ne h))
    (disjoint_of_subset_left h1 (disjoint_of_subset_right h2 S.hXY))
    (fun x hx y hy => S.iX x (h1 hx) y (h1 hy)) (fun x hx y hy => S.iY x (h2 hx) y (h2 hy))
    S.hβ.le S.hδ (fun i _ j _ => S.good _ _) hN

lemma Sys.symm (S : Sys G X Y β δ η e M N1 N2 J sp T0 P Q) : Sys G Y X β δ η e M N1 N2 J sp T0 Q P where
  hXY := S.hXY.symm
  iX := S.iY
  iY := S.iX
  hP := S.hQ
  hQ := S.hP
  dP := S.dQ
  dQ := S.dP
  good ρ ρ' := (S.good ρ' ρ).symm
  degX := S.degY
  degY := S.degX
  hβ := S.hβ
  hδ0 := S.hδ0
  hδ := S.hδ
  hη0 := S.hη0
  hη := S.hη
  he := S.he
  hM := S.hM
  hJ := S.hJ

lemma Sys.dg_le (S : Sys G X Y β δ η e M N1 N2 J sp T0 P Q) {v : V} (hv : v ∈ X) (ρ) :
    (dg G v (Q ρ) : ℝ) ≤ 5 / 4 * (β * e) := by
  have := (abs_le.1 (S.degX v hv ρ)).2; linarith

lemma Sys.le_dg (S : Sys G X Y β δ η e M N1 N2 J sp T0 P Q) {v : V} (hv : v ∈ X) (ρ) :
    3 / 4 * (β * e) ≤ dg G v (Q ρ) := by
  have := (abs_le.1 (S.degX v hv ρ)).1; linarith

lemma even_card_of_sum_zero {s : Finset V} (σ : V → ℤ) (h1 : ∀ v ∈ s, σ v = 1 ∨ σ v = -1)
    (h0 : ∑ v ∈ s, σ v = 0) : Even s.card := by
  have h2 : Even (∑ v ∈ s, (σ v + 1)) := by
    refine Finset.even_sum _ fun v hv => ?_
    rcases h1 v hv with h | h <;> rw [h] <;> decide
  rw [sum_add_distrib, h0, zero_add, sum_const, nsmul_eq_mul, mul_one] at h2
  exact_mod_cast h2

theorem skeleton (S : Sys G X Y β δ η e M N1 N2 J sp T0 P Q) {n : ℕ}
    (hn3 : (Fintype.card V : ℝ) < 2 * (1 + δ / 32) ^ n) (hN1 : 0 < N1) (hN2 : 0 < N2)
    (q1 : 33 / δ * (2 * n + 3) * (3 * M + 1) * 8 ≤ N1)
    (q2 : 33 / δ * (2 * n + 3) * (6 * M + 3 + J * N1) * 8 ≤ N2) (hD : 1 ≤ β * e)
    {x0 y0 : V} (hx0 : x0 ∈ X) (hy0 : y0 ∈ Y) (hx0' : ∀ ρ, x0 ∉ P ρ) (hy0' : ∀ ρ, y0 ∉ Q ρ) :
    ∃ (r : Fin ((3*M+1)*e) → ℕ) (c : Fin ((3*M+1)*e) → ℕ → V)
      (a b : Ωt ((3*M+1)*e) r → V) (s : Ωt ((3*M+1)*e) r → Finset V) (Used : Finset V),
      (∀ i, 2 ≤ r i) ∧
      (∀ i j a b, a < 2 * r i → b < 2 * r j → c i a = c j b → i = j ∧ a = b) ∧
      (∀ i, ∀ a < 2 * r i, ∀ b < 2 * r i, (b = a + 1 ∨ (a = 2 * r i - 1 ∧ b = 0)) → G.Adj (c i a) (c i b)) ∧
      (∀ ω, Jn G a b ω (s ω)) ∧ (∀ ω ω', ω ≠ ω' → Disjoint (s ω) (s ω')) ∧
      (∀ ω ω', a ω = a ω' → ω = ω') ∧ (∀ ω ω', b ω = b ω' → ω = ω') ∧ (∀ ω ω', a ω ≠ b ω') ∧
      (∀ ω ω', a ω ∉ s ω') ∧ (∀ ω ω', b ω ∉ s ω') ∧
      (∀ i, ∀ x < 2 * r i, ∃ ω, c i x = a ω ∨ c i x = b ω) ∧
      (∀ ω, ∃ i, ∃ x < 2 * r i, a ω = c i x) ∧
      (∀ i x y, chord (r i) x y → ∃ ω, (a ω = c i x ∧ b ω = c i y) ∨ (a ω = c i y ∧ b ω = c i x)) ∧
      (∀ i j : Fin ((3*M+1)*e), j.1 = i.1 + 1 →
        ∃ x < 2 * r i, ∃ y < 2 * r j, ∃ ω, a ω = c i x ∧ b ω = c j y) ∧
      (∀ v, v ∈ Used ↔ (∃ i, ∃ x < 2 * r i, v = c i x) ∨ ∃ ω, v ∈ s ω) ∧
      (∀ ω, b ω ∈ Used ∨ (∃ i, b ω ∈ P (rE i)) ∨ (∃ i, b ω ∈ Q (rE i)) ∨ b ω = x0 ∨ b ω = y0) ∧
      (∀ v, (∃ i, v ∈ P (rE i)) ∨ (∃ i, v ∈ Q (rE i)) ∨ v = x0 ∨ v = y0 → ∃ ω, v = b ω) ∧
      (∀ v ∈ Used, (∃ i, v ∈ P (rU i) ∨ v ∈ Q (rU i)) ∨ (∃ j i, v ∈ P (r1 j i) ∨ v ∈ Q (r1 j i)) ∨
        ∃ j i, v ∈ P (r2 j i) ∨ v ∈ Q (r2 j i)) ∧
      ∑ v ∈ Used, (if v ∈ X then (1:ℤ) else -1) = 0 := by
  classical
  set k := (3*M+1)*e with hk
  have he := S.he
  have hk0 : 0 < k := by positivity
  have hβ := S.hβ; have hδ0 := S.hδ0; have hδ := S.hδ; have hη0 := S.hη0; have hη := S.hη
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hD0 : 0 < β * e := by positivity
  have hc0 : 0 < 33 / δ * (2 * (n:ℝ) + 3) := by positivity
  have ST := S.symm
  have iE : Function.Injective (rE : Fin (3*M+1) → Role M N1 N2 J sp T0) := Sum.inl_injective
  have iU : Function.Injective (rU : Fin (3*M+1) → Role M N1 N2 J sp T0) :=
    Sum.inr_injective.comp Sum.inl_injective
  have i1 : ∀ j i j' i', (r1 j i : Role M N1 N2 J sp T0) = r1 j' i' → (j, i) = (j', i') := by
    intro j i j' i' h; simpa using h
  have i2 : ∀ j i j' i', (r2 j i : Role M N1 N2 J sp T0) = r2 j' i' → (j, i) = (j', i') := by
    intro j i j' i' h; simpa using h
  -- starting edges
  have gU := S.fam (by omega : 0 < 3*M+1) iU iU
  obtain ⟨fU, fU1, fU2⟩ := gU.matching hβ hδ0.le hδ hη0 (by positivity) (α := δ/4 - 4*η) rfl (by linarith)
    (by linarith) (X := ∅) (Y := ∅) (by simp) (by simp) rfl (by simp) (by simp)
    (by intro v _; simp only [dg, filter_empty, card_empty, Nat.cast_zero]
        have : 0 < δ/4 - 4*η := by linarith
        positivity)
    (by intro v _; simp only [dg, filter_empty, card_empty, Nat.cast_zero]
        have : 0 < δ/4 - 4*η := by linarith
        positivity)
  rw [union_empty] at fU1 fU2
  simp only [union_empty] at fU2
  let eU := (Finset.equivFinOfCardEq gU.cP).symm
  let u : Fin k → V := fun i => (eU i).1
  let w : Fin k → V := fun i => fU (u i)
  have hu : ∀ i, ∃ j, u i ∈ P (rU j) := fun i => by
    obtain ⟨j, _, h⟩ := mem_biUnion.1 (eU i).2; exact ⟨j, h⟩
  have hw : ∀ i, ∃ j, w i ∈ Q (rU j) := fun i => by simpa using (fU2 _ (eU i).2).1
  have huw : ∀ i, G.Adj (u i) (w i) := fun i => (fU2 _ (eU i).2).2
  have hui : Function.Injective u := fun i j h => eU.injective (Subtype.ext h)
  have hwi : Function.Injective w := fun i j h => hui (fU1 (eU i).2 (eU j).2 h)
  have huX : ∀ i, u i ∈ X := fun i => by obtain ⟨j, h⟩ := hu i; exact S.hP _ h
  have hwY : ∀ i, w i ∈ Y := fun i => by obtain ⟨j, h⟩ := hw i; exact S.hQ _ h
  have nXY : ∀ v, v ∈ X → v ∈ Y → False := fun v h h' => Finset.disjoint_left.1 S.hXY h h'
  have hkV : k < 2 ^ J := by
    have := Fintype.card_le_of_injective u hui
    rw [Fintype.card_fin] at this; exact lt_of_le_of_lt this S.hJ
  have hkr : (k:ℝ) = (3 * M + 1) * e := by rw [hk]; push_cast; ring
  -- first stage: close the starting edges to even cycles
  obtain ⟨s1, hs1, hs1d⟩ := stage (G := G) hβ hδ0 hδ hη0 (by linarith) he hN1 S.hXY S.iX S.iY
    (fun j i => P (r1 j i)) (fun j i => Q (r1 j i)) (fun _ _ => S.hP _) (fun _ _ => S.hQ _)
    (fun j i j' i' h => S.dP _ _ fun h' => h (i1 _ _ _ _ h')) (fun j i j' i' h => S.dQ _ _ fun h' => h (i1 _ _ _ _ h'))
    (fun _ _ _ => S.good _ _) (fun v hv _ _ => S.le_dg hv _) (fun v hv _ _ => ST.le_dg hv _)
    u w (fun i => mem_union_left _ (huX i)) (fun i => mem_union_right _ (hwY i))
    (τ := (3*M+1) * (5/4 * (β * e))) (by positivity)
    (by
      intro v hv
      rcases mem_union.1 hv with h | h
      · refine (ends_count u w hui hwi (fun i j h => nXY _ (huX i) (h ▸ hwY j)) v
          (T := univ.biUnion fun i => Q (rU i)) (fun i => ⟨fun h' => absurd h' (S.iX v h _ (huX i)),
            fun _ => by simpa using hw i⟩)).trans ?_
        refine (dg_biUnion_le v univ _ fun i _ => S.dg_le h _).trans ?_
        simp
      · refine (ends_count u w hui hwi (fun i j h => nXY _ (huX i) (h ▸ hwY j)) v
          (T := univ.biUnion fun i => P (rU i)) (fun i => ⟨fun _ => by simpa using hu i,
            fun h' => absurd h' (S.iY v h _ (hwY i))⟩)).trans ?_
        refine (dg_biUnion_le v univ _ fun i _ => ST.dg_le h _).trans ?_
        simp)
    (by
      have e1 := mul_le_mul_of_nonneg_right q1 hD0.le
      have e2 : 0 < 33 / δ * (2 * (n:ℝ) + 3) * (3 * M + 1) * (β * e) := by positivity
      nlinarith)
    (by
      rw [Fintype.card_fin, hkr]
      have e1 := mul_le_mul_of_nonneg_right q1 he'.le
      have e2 : 0 < 33 / δ * (2 * (n:ℝ) + 3) * (3 * M + 1) * e := by positivity
      nlinarith) hn3 (by rwa [Fintype.card_fin])
  have hs1m : ∀ i, ∀ v ∈ s1 i, ∃ j l, v ∈ P (r1 j l) ∨ v ∈ Q (r1 j l) := by
    intro i v hv
    have := (hs1 i).1 hv
    simp only [mem_union, mem_biUnion, mem_univ, true_and] at this
    rcases this with ⟨j, l, h⟩ | ⟨j, l, h⟩
    · exact ⟨j, l, Or.inl h⟩
    · exact ⟨j, l, Or.inr h⟩
  -- signs
  let σ : V → ℤ := fun v => if v ∈ X then 1 else -1
  have σX : ∀ v ∈ X, σ v = 1 := fun v h => by simp [σ, h]
  have σY : ∀ v ∈ Y, σ v = -1 := fun v h => by
    have : v ∉ X := fun h' => nXY v h' h
    simp [σ, this]
  have σadj : ∀ x y, x ∈ X ∪ Y → y ∈ X ∪ Y → G.Adj x y → σ x = - σ y := by
    intro x y hx hy hxy
    rcases mem_union.1 hx with h | h <;> rcases mem_union.1 hy with h' | h'
    · exact absurd hxy (S.iX x h y h')
    · rw [σX x h, σY y h']; norm_num
    · rw [σY x h, σX y h']
    · exact absurd hxy (S.iY x h y h')
  have PX : ∀ {v ρ}, v ∈ P ρ → v ∈ X ∪ Y := fun h => mem_union_left _ (S.hP _ h)
  have QY : ∀ {v ρ}, v ∈ Q ρ → v ∈ X ∪ Y := fun h => mem_union_right _ (S.hQ _ h)
  have s1XY : ∀ i, ∀ v ∈ s1 i, v ∈ X ∪ Y := by
    intro i v hv; obtain ⟨j, l, h | h⟩ := hs1m i v hv
    · exact PX h
    · exact QY h
  have bal1 : ∀ i, ∑ v ∈ s1 i, σ v = 0 := by
    intro i
    have := Jn_balance (hs1 i).2.2 σ (by
      intro x y hx hy
      refine σadj x y ?_ ?_
      · rcases hx with h | h | h
        · exact s1XY i x h
        · rw [h]; exact mem_union_left _ (huX i)
        · rw [h]; exact mem_union_right _ (hwY i)
      · rcases hy with h | h | h
        · exact s1XY i y h
        · rw [h]; exact mem_union_left _ (huX i)
        · rw [h]; exact mem_union_right _ (hwY i))
    rw [σX _ (huX i), σY _ (hwY i)] at this; linarith
  have ev1 : ∀ i, ∃ r, 2 ≤ r ∧ (s1 i).card + 2 = 2 * r := by
    intro i
    have h1 : Even (s1 i).card := even_card_of_sum_zero σ (fun v _ => by
      simp only [σ]; split_ifs <;> simp) (bal1 i)
    obtain ⟨t, ht⟩ := h1
    have h2 : 0 < (s1 i).card := by
      obtain ⟨x, y, _, _, p, _, hp⟩ := (hs1 i).2.2
      rw [← hp]; exact card_pos.2 ⟨x, by simp⟩
    exact ⟨t + 1, by omega, by omega⟩
  -- a vertex lies in one role only
  have oneP : ∀ {v ρ ρ'}, v ∈ P ρ → v ∈ P ρ' → ρ = ρ' := by
    intro v ρ ρ' h h'; by_contra hne; exact Finset.disjoint_left.1 (S.dP _ _ hne) h h'
  have oneQ : ∀ {v ρ ρ'}, v ∈ Q ρ → v ∈ Q ρ' → ρ = ρ' := by
    intro v ρ ρ' h h'; by_contra hne; exact Finset.disjoint_left.1 (S.dQ _ _ hne) h h'
  have noPQ : ∀ {v ρ ρ'}, v ∈ P ρ → v ∈ Q ρ' → False := fun h h' => nXY _ (S.hP _ h) (S.hQ _ h')
  have one : ∀ {v ρ ρ'}, (v ∈ P ρ ∨ v ∈ Q ρ) → (v ∈ P ρ' ∨ v ∈ Q ρ') → ρ = ρ' := by
    intro v ρ ρ' h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact oneP h h'
    · exact (noPQ h h').elim
    · exact (noPQ h' h).elim
    · exact oneQ h h'
  have us1 : ∀ i i', u i ∉ s1 i' := by
    intro i i' h
    obtain ⟨j, hj⟩ := hu i; obtain ⟨j', l, h'⟩ := hs1m i' _ h
    have := one (Or.inl hj) h'; simp at this
  have ws1 : ∀ i i', w i ∉ s1 i' := by
    intro i i' h
    obtain ⟨j, hj⟩ := hw i; obtain ⟨j', l, h'⟩ := hs1m i' _ h
    have := one (Or.inr hj) h'; simp at this
  choose r hr2 hrc using ev1
  have hcyc := fun i => exists_cycle_index (hs1 i).2.2 (huw i).symm (us1 i i) (ws1 i i) (hrc i)
  choose c hc1 hc2 hc3 using hcyc
  have hcinj : ∀ i j a b, a < 2 * r i → b < 2 * r j → c i a = c j b → i = j ∧ a = b := by
    intro i j a b ha hb h
    have : i = j := by
      have h1 := (hc3 i (c i a)).1 ⟨a, ha, rfl⟩
      have h2 := (hc3 j (c i a)).1 ⟨b, hb, h⟩
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact hui (h1.symm.trans h2)
      · exact (nXY _ (huX i) (h1 ▸ h2 ▸ hwY j)).elim
      · exact (us1 i j (h1 ▸ h2)).elim
      · exact (nXY _ (huX j) (h2 ▸ h1 ▸ hwY i)).elim
      · exact hwi (h1.symm.trans h2)
      · exact (ws1 i j (h1 ▸ h2)).elim
      · exact (us1 j i (h2 ▸ h1)).elim
      · exact (ws1 j i (h2 ▸ h1)).elim
      · by_contra hne; exact Finset.disjoint_left.1 (hs1d i j hne) h1 h2
    subst this
    exact ⟨rfl, hc1 i a ha b hb h⟩
  have cmem : ∀ i, ∀ x < 2 * r i, (∃ j, c i x ∈ P (rU j) ∨ c i x ∈ Q (rU j)) ∨
      ∃ j l, c i x ∈ P (r1 j l) ∨ c i x ∈ Q (r1 j l) := by
    intro i x hx
    rcases (hc3 i (c i x)).1 ⟨x, hx, rfl⟩ with h | h | h
    · obtain ⟨j, hj⟩ := hu i; exact Or.inl ⟨j, Or.inl (h ▸ hj)⟩
    · obtain ⟨j, hj⟩ := hw i; exact Or.inl ⟨j, Or.inr (h ▸ hj)⟩
    · exact Or.inr (hs1m i _ h)
  have cemb : ∀ i, ∀ x < 2 * r i, ∃ q, c i x ∈ P (emb3 q) ∨ c i x ∈ Q (emb3 q) := by
    intro i x hx
    rcases cmem i x hx with ⟨j, h⟩ | ⟨j, l, h⟩
    · exact ⟨.inr (.inl j), h⟩
    · exact ⟨.inr (.inr (j, l)), h⟩
  -- ends
  have gE := S.fam (by omega : 0 < 3*M+1) iE iE
  let eP := (Finset.equivFinOfCardEq gE.cP).symm
  let eQ := (Finset.equivFinOfCardEq gE.cQ).symm
  let a : Ωt k r → V := fun ω => c (pa hk0 r ω).1 (pa hk0 r ω).2
  let b : Ωt k r → V := fun ω => match ω with
    | .inl q => c (pb r (.inl q)).1 (pb r (.inl q)).2
    | .inr (.inl q) => c (pb r (.inr q)).1 (pb r (.inr q)).2
    | .inr (.inr (.inl (i, true))) => (eQ i).1
    | .inr (.inr (.inl (i, false))) => (eP i).1
    | .inr (.inr (.inr true)) => x0
    | .inr (.inr (.inr false)) => y0
  have heP : ∀ i, ∃ j, (eP i).1 ∈ P (rE j) := fun i => by
    obtain ⟨j, _, h⟩ := mem_biUnion.1 (eP i).2; exact ⟨j, h⟩
  have heQ : ∀ i, ∃ j, (eQ i).1 ∈ Q (rE j) := fun i => by
    obtain ⟨j, _, h⟩ := mem_biUnion.1 (eQ i).2; exact ⟨j, h⟩
  have hai : ∀ ω ω', a ω = a ω' → ω = ω' := by
    intro ω ω' h
    obtain ⟨h1, h2⟩ := hcinj _ _ _ _ (pa_lt hk0 hr2 ω) (pa_lt hk0 hr2 ω') h
    exact pa_inj hk0 hr2 (Prod.ext h1 h2)
  have bcase : ∀ ω, (∃ q, b ω = c (pb r q).1 (pb r q).2 ∧ (ω = Sum.elim Sum.inl (fun j => .inr (.inl j)) q)) ∨
      ((∃ i, b ω ∈ P (rE i)) ∨ (∃ i, b ω ∈ Q (rE i)) ∨ b ω = x0 ∨ b ω = y0) := by
    rintro (q | q | ⟨i, _ | _⟩ | _ | _)
    · exact Or.inl ⟨.inl q, rfl, rfl⟩
    · exact Or.inl ⟨.inr q, rfl, rfl⟩
    · exact Or.inr (Or.inl (heP i))
    · exact Or.inr (Or.inr (Or.inl (heQ i)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have endno : ∀ v, ((∃ i, v ∈ P (rE i)) ∨ (∃ i, v ∈ Q (rE i)) ∨ v = x0 ∨ v = y0) →
      ∀ ρ : Role M N1 N2 J sp T0, (∀ i, ρ ≠ rE i) → ¬ (v ∈ P ρ ∨ v ∈ Q ρ) := by
    intro v hv ρ hρ h
    rcases hv with ⟨i, h'⟩ | ⟨i, h'⟩ | rfl | rfl
    · exact hρ i (one h (Or.inl h'))
    · exact hρ i (one h (Or.inr h'))
    · rcases h with h | h
      · exact hx0' _ h
      · exact nXY _ hx0 (S.hQ _ h)
    · rcases h with h | h
      · exact nXY _ (S.hP _ h) hy0
      · exact hy0' _ h
  have endc : ∀ v, ((∃ i, v ∈ P (rE i)) ∨ (∃ i, v ∈ Q (rE i)) ∨ v = x0 ∨ v = y0) →
      ∀ i, ∀ x < 2 * r i, v ≠ c i x := by
    rintro v hv i x hx rfl
    rcases cmem i x hx with ⟨j, h⟩ | ⟨j, l, h⟩
    · exact endno _ hv _ (by intro i; simp) h
    · exact endno _ hv _ (by intro i; simp) h
  have hab : ∀ ω ω', a ω ≠ b ω' := by
    intro ω ω' h
    rcases bcase ω' with ⟨q, hq, _⟩ | hq
    · rw [hq] at h
      obtain ⟨h1, h2⟩ := hcinj _ _ _ _ (pa_lt hk0 hr2 ω) (pb_lt hr2 q) h
      exact pa_pb hk0 hr2 _ _ (Prod.ext h1 h2)
    · exact endc _ hq _ _ (pa_lt hk0 hr2 ω) h.symm
  have hbi : ∀ ω ω', b ω = b ω' → ω = ω' := by
    intro ω ω' h
    rcases bcase ω with ⟨q, hq, hq'⟩ | hq
    · rcases bcase ω' with ⟨q2, hq2, hq2'⟩ | hq2
      · rw [hq, hq2] at h
        obtain ⟨h1, h2⟩ := hcinj _ _ _ _ (pb_lt hr2 q) (pb_lt hr2 q2) h
        rw [hq', hq2', pb_inj (Prod.ext h1 h2)]
      · exact absurd (h ▸ hq) (endc _ hq2 _ _ (pb_lt hr2 q))
    · rcases bcase ω' with ⟨q2, hq2, _⟩ | hq2
      · exact absurd (h ▸ hq2) (endc _ hq _ _ (pb_lt hr2 q2))
      · rcases ω with q | q | ⟨i, _ | _⟩ | _ | _
        · exact absurd rfl (endc _ hq _ _ (pb_lt hr2 (.inl q)))
        · exact absurd rfl (endc _ hq _ _ (pb_lt hr2 (.inr q)))
        all_goals rcases ω' with q' | q' | ⟨i', _ | _⟩ | _ | _
        all_goals first
          | exact absurd rfl (endc _ hq2 _ _ (pb_lt hr2 (.inl q')))
          | exact absurd rfl (endc _ hq2 _ _ (pb_lt hr2 (.inr q')))
          | rfl
          | skip
        · have : i = i' := eP.injective (Subtype.ext h)
          rw [this]
        · obtain ⟨j, hj⟩ := heP i; obtain ⟨j', hj'⟩ := heQ i'
          have h : (eP i).1 = (eQ i').1 := h
          exact (noPQ (h ▸ hj) hj').elim
        · obtain ⟨j, hj⟩ := heP i
          have h : (eP i).1 = y0 := h
          exact (nXY _ (S.hP _ (h ▸ hj)) hy0).elim
        · obtain ⟨j, hj⟩ := heP i
          have h : (eP i).1 = x0 := h
          exact (hx0' _ (h ▸ hj)).elim
        · obtain ⟨j, hj⟩ := heP i'; obtain ⟨j', hj'⟩ := heQ i
          have h : (eQ i).1 = (eP i').1 := h
          exact (noPQ hj (h ▸ hj')).elim
        · have : i = i' := eQ.injective (Subtype.ext h)
          rw [this]
        · obtain ⟨j, hj⟩ := heQ i
          have h : (eQ i).1 = y0 := h
          exact (hy0' _ (h ▸ hj)).elim
        · obtain ⟨j, hj⟩ := heQ i
          have h : (eQ i).1 = x0 := h
          exact (nXY _ hx0 (S.hQ _ (h ▸ hj))).elim
        · obtain ⟨j, hj⟩ := heP i'
          have h : y0 = (eP i').1 := h
          exact (nXY _ (S.hP _ (h ▸ hj)) hy0).elim
        · obtain ⟨j, hj⟩ := heQ i'
          have h : y0 = (eQ i').1 := h
          exact (hy0' _ (h ▸ hj)).elim
        · have h : y0 = x0 := h
          exact (nXY _ hx0 (h ▸ hy0)).elim
        · obtain ⟨j, hj⟩ := heP i'
          have h : x0 = (eP i').1 := h
          exact (hx0' _ (h ▸ hj)).elim
        · obtain ⟨j, hj⟩ := heQ i'
          have h : x0 = (eQ i').1 := h
          exact (nXY _ hx0 (S.hQ _ (h ▸ hj))).elim
        · have h : x0 = y0 := h
          exact (nXY _ hx0 (h ▸ hy0)).elim
  -- every end lies in few parts
  have aloc : ∀ ω, (∃ q, a ω ∈ P (emb3 q)) ∨ (∃ q, a ω ∈ Q (emb3 q)) := by
    intro ω
    obtain ⟨q, h | h⟩ := cemb _ _ (pa_lt hk0 hr2 ω)
    · exact Or.inl ⟨q, h⟩
    · exact Or.inr ⟨q, h⟩
  have bloc : ∀ ω, (∃ q, b ω ∈ P (emb3 q)) ∨ (∃ q, b ω ∈ Q (emb3 q)) ∨ b ω = x0 ∨ b ω = y0 := by
    intro ω
    rcases bcase ω with ⟨q, hq, _⟩ | ⟨i, h⟩ | ⟨i, h⟩ | h | h
    · obtain ⟨q', h | h⟩ := cemb _ _ (pb_lt hr2 q)
      · exact Or.inl ⟨q', hq ▸ h⟩
      · exact Or.inr (Or.inl ⟨q', hq ▸ h⟩)
    · exact Or.inl ⟨.inl i, h⟩
    · exact Or.inr (Or.inl ⟨.inl i, h⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have aXY : ∀ ω, a ω ∈ X ∪ Y := fun ω => by
    rcases aloc ω with ⟨q, h⟩ | ⟨q, h⟩
    · exact PX h
    · exact QY h
  have bXY : ∀ ω, b ω ∈ X ∪ Y := fun ω => by
    rcases bloc ω with ⟨q, h⟩ | ⟨q, h⟩ | h | h
    · exact PX h
    · exact QY h
    · rw [h]; exact mem_union_left _ hx0
    · rw [h]; exact mem_union_right _ hy0
  have cI3 : (Fintype.card (Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1)) : ℝ) = 6 * M + 2 + J * N1 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]; push_cast; ring
  have hΩa : Fintype.card (Ωt k r) ≤ 2 * ((6 * M + 2 + J * N1) * e) := by
    have h1 : univ.image a ⊆ (univ.biUnion fun q : Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) => P (emb3 q))
        ∪ univ.biUnion fun q : Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) => Q (emb3 q) := by
      intro v hv
      obtain ⟨ω, _, rfl⟩ := mem_image.1 hv
      rcases aloc ω with ⟨q, h⟩ | ⟨q, h⟩
      · exact mem_union_left _ (mem_biUnion.2 ⟨q, mem_univ _, h⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨q, mem_univ _, h⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_image_of_injective _ (fun x y h => hai x y h), card_univ] at h2
    have cd : Fintype.card (Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1)) = 6 * M + 2 + J * N1 := by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]; ring
    have h3 := card_biUnion_le_card_mul univ
      (fun q : Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) => P (emb3 q)) e
      (fun q _ => (S.good (emb3 q) (rE ⟨0, by omega⟩)).cP.le)
    have h4 := card_biUnion_le_card_mul univ
      (fun q : Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) => Q (emb3 q)) e
      (fun q _ => (S.good (rE ⟨0, by omega⟩) (emb3 q)).cQ.le)
    rw [card_univ, cd] at h3 h4
    omega
  have hΩJ : Fintype.card (Ωt k r) < 2 ^ J :=
    lt_of_le_of_lt (Fintype.card_le_of_injective a fun x y h => hai x y h) S.hJ
  have cntT : ∀ (Q : Role M N1 N2 J sp T0 → Finset V) (y0 v : V), (∀ ρ, (dg G v (Q ρ) : ℝ) ≤ 5/4 * (β * e)) →
      (dg G v ((univ.biUnion fun q : Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) => Q (emb3 q)) ∪ {y0}) : ℝ)
        ≤ (6 * M + 3 + J * N1) * (5/4 * (β * e)) := by
    intro Q y0 v h
    have h1 := dg_union_le G v (univ.biUnion fun q : Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) => Q (emb3 q)) {y0}
    have h2 := dg_biUnion_le (G := G) v univ
      (fun q : Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) => Q (emb3 q)) fun q _ => h (emb3 q)
    rw [card_univ, cI3] at h2
    have h3 : dg G v {y0} ≤ 1 := (card_le_card (filter_subset _ _)).trans (by simp)
    have h1' : (dg G v ((univ.biUnion fun q : Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) => Q (emb3 q)) ∪ {y0}) : ℝ)
      ≤ dg G v (univ.biUnion fun q : Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) => Q (emb3 q)) + dg G v {y0} := by
      exact_mod_cast h1
    have h3' : (dg G v {y0} : ℝ) ≤ 1 := by exact_mod_cast h3
    nlinarith
  obtain ⟨s2, hs2, hs2d⟩ := stage (G := G) hβ hδ0 hδ hη0 (by linarith) he hN2 S.hXY S.iX S.iY
    (fun j i => P (r2 j i)) (fun j i => Q (r2 j i)) (fun _ _ => S.hP _) (fun _ _ => S.hQ _)
    (fun j i j' i' h => S.dP _ _ fun h' => h (i2 _ _ _ _ h')) (fun j i j' i' h => S.dQ _ _ fun h' => h (i2 _ _ _ _ h'))
    (fun _ _ _ => S.good _ _) (fun v hv _ _ => S.le_dg hv _) (fun v hv _ _ => ST.le_dg hv _)
    a b aXY bXY (τ := (6 * M + 3 + J * N1) * (5/4 * (β * e))) (by positivity)
    (by
      intro v hv
      rcases mem_union.1 hv with h | h
      · refine (ends_count a b (fun x y h => hai x y h) (fun x y h => hbi x y h) hab v
          (T := (univ.biUnion fun q : Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) => Q (emb3 q)) ∪ {y0})
          (fun ω => ⟨fun h' => ?_, fun h' => ?_⟩)).trans (cntT Q y0 v fun ρ => S.dg_le h ρ)
        · rcases aloc ω with ⟨q, h2⟩ | ⟨q, h2⟩
          · exact absurd h' (S.iX v h _ (S.hP _ h2))
          · exact mem_union_left _ (mem_biUnion.2 ⟨q, mem_univ _, h2⟩)
        · rcases bloc ω with ⟨q, h2⟩ | ⟨q, h2⟩ | h2 | h2
          · exact absurd h' (S.iX v h _ (S.hP _ h2))
          · exact mem_union_left _ (mem_biUnion.2 ⟨q, mem_univ _, h2⟩)
          · exact absurd h' (S.iX v h _ (h2 ▸ hx0))
          · exact mem_union_right _ (mem_singleton.2 h2)
      · refine (ends_count a b (fun x y h => hai x y h) (fun x y h => hbi x y h) hab v
          (T := (univ.biUnion fun q : Fin (3*M+1) ⊕ Fin (3*M+1) ⊕ (Fin J × Fin N1) => P (emb3 q)) ∪ {x0})
          (fun ω => ⟨fun h' => ?_, fun h' => ?_⟩)).trans (cntT P x0 v fun ρ => ST.dg_le h ρ)
        · rcases aloc ω with ⟨q, h2⟩ | ⟨q, h2⟩
          · exact mem_union_left _ (mem_biUnion.2 ⟨q, mem_univ _, h2⟩)
          · exact absurd h' (S.iY v h _ (S.hQ _ h2))
        · rcases bloc ω with ⟨q, h2⟩ | ⟨q, h2⟩ | h2 | h2
          · exact mem_union_left _ (mem_biUnion.2 ⟨q, mem_univ _, h2⟩)
          · exact absurd h' (S.iY v h _ (S.hQ _ h2))
          · exact mem_union_right _ (mem_singleton.2 h2)
          · exact absurd h' (S.iY v h _ (h2 ▸ hy0)))
    (by
      have e1 := mul_le_mul_of_nonneg_right q2 hD0.le
      have e2 : 0 < 33 / δ * (2 * (n:ℝ) + 3) * (6 * M + 3 + J * N1) * (β * e) := by positivity
      nlinarith)
    (by
      have h1 : (Fintype.card (Ωt k r) : ℝ) ≤ 2 * ((6 * M + 2 + J * N1) * e) := by exact_mod_cast hΩa
      have e1 := mul_le_mul_of_nonneg_right q2 he'.le
      calc 33 / δ * (2 * (n:ℝ) + 3) * Fintype.card (Ωt k r)
          ≤ 33 / δ * (2 * (n:ℝ) + 3) * (2 * ((6 * M + 2 + J * N1) * e)) := by gcongr
        _ ≤ 33 / δ * (2 * (n:ℝ) + 3) * (2 * ((6 * M + 3 + J * N1) * e)) := by gcongr; norm_num
        _ ≤ N2 * e / 4 := by nlinarith) hn3 hΩJ
  have hs2m : ∀ ω, ∀ v ∈ s2 ω, ∃ j l, v ∈ P (r2 j l) ∨ v ∈ Q (r2 j l) := by
    intro i v hv
    have := (hs2 i).1 hv
    simp only [mem_union, mem_biUnion, mem_univ, true_and] at this
    rcases this with ⟨j, l, h⟩ | ⟨j, l, h⟩
    · exact ⟨j, l, Or.inl h⟩
    · exact ⟨j, l, Or.inr h⟩
  have cs2 : ∀ i, ∀ x < 2 * r i, ∀ ω, c i x ∉ s2 ω := by
    intro i x hx ω h
    obtain ⟨j', l', h'⟩ := hs2m ω _ h
    rcases cmem i x hx with ⟨j, h2⟩ | ⟨j, l, h2⟩
    · have := one h2 h'; simp at this
    · have := one h2 h'; simp at this
  have as2 : ∀ ω ω', a ω ∉ s2 ω' := fun ω ω' => cs2 _ _ (pa_lt hk0 hr2 ω) ω'
  have bs2 : ∀ ω ω', b ω ∉ s2 ω' := by
    intro ω ω' h
    rcases bcase ω with ⟨q, hq, _⟩ | hq
    · exact cs2 _ _ (pb_lt hr2 q) ω' (hq ▸ h)
    · obtain ⟨j', l', h'⟩ := hs2m ω' _ h
      exact endno _ hq _ (by intro i; simp) h'
  let C : Finset V := univ.biUnion fun i => (range (2 * r i)).image (c i)
  have memC : ∀ v, v ∈ C ↔ ∃ i, ∃ x < 2 * r i, v = c i x := by
    intro v; simp only [C, mem_biUnion, mem_univ, true_and, mem_image, mem_range]
    constructor
    · rintro ⟨i, x, hx, rfl⟩; exact ⟨i, x, hx, rfl⟩
    · rintro ⟨i, x, hx, rfl⟩; exact ⟨i, x, hx, rfl⟩
  have memS : ∀ v, v ∈ univ.biUnion s2 ↔ ∃ ω, v ∈ s2 ω := by intro v; simp
  have place : ∀ i, ∀ x < 2 * r i, (∃ ω, c i x = a ω) ∨ ∃ q, c i x = c (pb r q).1 (pb r q).2 := by
    intro i x hx
    rcases place_used hk0 hr2 i hx with ⟨ω, h⟩ | ⟨ω, h⟩
    · left; exact ⟨ω, by simp only [a]; rw [h]⟩
    · right; exact ⟨ω, by rw [h]⟩
  have bq : ∀ q, b (Sum.elim Sum.inl (fun j => .inr (.inl j)) q) = c (pb r q).1 (pb r q).2 := by
    rintro (q | q) <;> rfl
  -- balance
  have σC : ∑ v ∈ C, σ v = 0 := by
    rw [sum_biUnion]
    · refine sum_eq_zero fun i _ => ?_
      have : (range (2 * r i)).image (c i) = insert (u i) (insert (w i) (s1 i)) := by
        ext v
        rw [mem_insert, mem_insert, ← hc3 i v]
        simp only [mem_image, mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      rw [this, sum_insert, sum_insert (ws1 i i), bal1, σX _ (huX i), σY _ (hwY i)]
      · norm_num
      · rw [mem_insert, not_or]
        exact ⟨fun h => nXY _ (huX i) (h ▸ hwY i), us1 i i⟩
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      obtain ⟨y, hy, h⟩ := mem_image.1 hv'
      exact hij (hcinj i j x y (mem_range.1 hx) (mem_range.1 hy) h.symm).1
  have σab : ∑ ω, (σ (a ω) + σ (b ω)) = 0 := by
    have h1 : ∑ ω, σ (a ω) + ∑ q, σ (c (pb r q).1 (pb r q).2) = 0 := by
      rw [← σC]
      have hCe : C = univ.image a ∪ univ.image fun q => c (pb r q).1 (pb r q).2 := by
        ext v; rw [memC, mem_union]
        constructor
        · rintro ⟨i, x, hx, rfl⟩
          rcases place i x hx with ⟨ω, h⟩ | ⟨q, h⟩
          · exact Or.inl (mem_image.2 ⟨ω, mem_univ _, h.symm⟩)
          · exact Or.inr (mem_image.2 ⟨q, mem_univ _, h.symm⟩)
        · rintro (h | h) <;> obtain ⟨ω, _, rfl⟩ := mem_image.1 h
          · exact ⟨_, _, pa_lt hk0 hr2 ω, rfl⟩
          · exact ⟨_, _, pb_lt hr2 ω, rfl⟩
      rw [hCe, sum_union, sum_image, sum_image]
      · intro q _ q' _ h
        obtain ⟨h1, h2⟩ := hcinj _ _ _ _ (pb_lt hr2 q) (pb_lt hr2 q') h
        exact pb_inj (Prod.ext h1 h2)
      · intro x _ y _ h; exact hai x y h
      · rw [Finset.disjoint_left]; intro v hv hv'
        obtain ⟨ω, _, rfl⟩ := mem_image.1 hv
        obtain ⟨q, _, h⟩ := mem_image.1 hv'
        have h : c (pb r q).1 (pb r q).2 = a ω := h
        rw [← bq q] at h
        exact hab ω _ h.symm
    have h2 : ∑ ω, σ (b ω) = ∑ q, σ (c (pb r q).1 (pb r q).2) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have e1 : ∑ x : Fin k × Bool, σ (b (.inr (.inr (.inl x)))) = 0 := by
        rw [Fintype.sum_prod_type]
        refine sum_eq_zero fun i _ => ?_
        rw [Fintype.sum_bool]
        obtain ⟨j, hj⟩ := heP i; obtain ⟨j', hj'⟩ := heQ i
        have p1 : σ (b (.inr (.inr (.inl (i, true))))) = -1 := σY _ (S.hQ _ hj')
        have p2 : σ (b (.inr (.inr (.inl (i, false))))) = 1 := σX _ (S.hP _ hj)
        rw [p1, p2]; norm_num
      have e2 : ∑ x : Bool, σ (b (.inr (.inr (.inr x)))) = 0 := by
        rw [Fintype.sum_bool]
        have p1 : σ (b (.inr (.inr (.inr true)))) = 1 := σX _ hx0
        have p2 : σ (b (.inr (.inr (.inr false)))) = -1 := σY _ hy0
        rw [p1, p2]; norm_num
      rw [e1, e2, add_zero, add_zero]
    rw [sum_add_distrib, h2]; exact h1
  have σS : ∑ v ∈ univ.biUnion s2, σ v = 0 := by
    rw [sum_biUnion fun i _ j _ h => hs2d i j h]
    have : 2 * ∑ ω, ∑ v ∈ s2 ω, σ v = - ∑ ω, (σ (a ω) + σ (b ω)) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun ω _ => ?_
      have sXY : ∀ v ∈ s2 ω, v ∈ X ∪ Y := by
        intro v hv; obtain ⟨j, l, h | h⟩ := hs2m ω v hv
        · exact PX h
        · exact QY h
      refine Jn_balance (hs2 ω).2.2 σ fun x y hx hy => σadj x y ?_ ?_
      · rcases hx with h | h | h
        · exact sXY x h
        · rw [h]; exact aXY ω
        · rw [h]; exact bXY ω
      · rcases hy with h | h | h
        · exact sXY y h
        · rw [h]; exact aXY ω
        · rw [h]; exact bXY ω
    rw [σab] at this; linarith
  refine ⟨r, c, a, b, s2, C ∪ univ.biUnion s2, hr2, hcinj, hc2, fun ω => (hs2 ω).2.2, hs2d, hai, hbi, hab,
    as2, bs2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    rcases place i x hx with ⟨ω, h⟩ | ⟨q, h⟩
    · exact ⟨ω, Or.inl h⟩
    · exact ⟨_, Or.inr (h.trans (bq q).symm)⟩
  · intro ω; exact ⟨_, _, pa_lt hk0 hr2 ω, rfl⟩
  · intro i x y h
    obtain ⟨q, h1, h2⟩ := chord_used hk0 i h
    refine ⟨.inl q, Or.inl ⟨?_, ?_⟩⟩
    · simp only [a]; rw [h1]
    · change c (pb r (.inl q)).1 (pb r (.inl q)).2 = _; rw [h2]
  · intro i j hij
    refine ⟨1, by have := hr2 i; omega, 0, by have := hr2 j; omega, .inr (.inl ⟨i.1, by omega⟩), ?_, ?_⟩
    · rfl
    · change c ⟨i.1 + 1, _⟩ 0 = c j 0
      congr 1; exact Fin.ext hij.symm
  · intro v; rw [mem_union, memC, memS]
  · intro ω
    rcases bcase ω with ⟨q, hq, _⟩ | h
    · left; rw [mem_union, memC]; exact Or.inl ⟨_, _, pb_lt hr2 q, hq⟩
    · exact Or.inr h
  · rintro v (⟨i, h⟩ | ⟨i, h⟩ | rfl | rfl)
    · have hv : v ∈ univ.biUnion fun i => P (rE i) := mem_biUnion.2 ⟨i, mem_univ _, h⟩
      refine ⟨.inr (.inr (.inl (eP.symm ⟨v, hv⟩, false))), ?_⟩
      change v = (eP (eP.symm ⟨v, hv⟩)).1; rw [Equiv.apply_symm_apply]
    · have hv : v ∈ univ.biUnion fun i => Q (rE i) := mem_biUnion.2 ⟨i, mem_univ _, h⟩
      refine ⟨.inr (.inr (.inl (eQ.symm ⟨v, hv⟩, true))), ?_⟩
      change v = (eQ (eQ.symm ⟨v, hv⟩)).1; rw [Equiv.apply_symm_apply]
    · exact ⟨.inr (.inr (.inr true)), rfl⟩
    · exact ⟨.inr (.inr (.inr false)), rfl⟩
  · intro v hv
    rw [mem_union, memC, memS] at hv
    rcases hv with ⟨i, x, hx, rfl⟩ | ⟨ω, h⟩
    · rcases cmem i x hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hs2m ω v h))
  · rw [sum_union, σC, σS, add_zero]
    rw [Finset.disjoint_left]; intro v hv hv'
    rw [memC] at hv; rw [memS] at hv'
    obtain ⟨i, x, hx, rfl⟩ := hv
    obtain ⟨ω, h⟩ := hv'
    exact cs2 i x hx ω h

end HamExp
