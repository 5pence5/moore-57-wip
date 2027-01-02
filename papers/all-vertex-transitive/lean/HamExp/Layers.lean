import HamExp.Side
import HamExp.Wires

/-! Filling all layers exactly, and the Hamilton cycle from a system of good parts. -/
open Finset
namespace HamExp
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M N1 N2 J sp T0 : ℕ} {X Y : Finset V} {β δ η : ℝ} {e : ℕ}
  {P Q : Role M N1 N2 J sp T0 → Finset V}

/-- the exact numbers of layers and their sizes -/
lemma layer_sizes {N M e c T0 : ℕ} (hM : 0 < M) (hMe : 16 * M ≤ e) (h1 : T0 * M * e ≤ N)
    (h2 : N ≤ T0 * M * e + (c + 2) * e) (h3 : 7 * c + 8 * M + 20 ≤ T0) :
    ∃ t w : Fin 3 → ℕ, ∑ b, w b = e ∧ ∑ b, t b ≤ T0 ∧ c ≤ (T0 - ∑ b, t b) * M ∧
      N = ∑ b, t b * (M * e + w b) := by
  have he : 0 < e := by omega
  have hMe0 : 0 < M * e := Nat.mul_pos hM he
  have h4 : M * e * (8 * M + 1) ≤ N := by
    refine le_trans ?_ h1
    have := Nat.mul_le_mul_right (M * e) (show 8 * M + 1 ≤ T0 by omega)
    calc M * e * (8 * M + 1) = (8 * M + 1) * (M * e) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  obtain ⟨N2, rfl⟩ := Nat.exists_eq_add_of_le h4
  set k := (3 * M + 1) * e with hk
  have hk0 : 0 < k := by positivity
  set t := N2 / k with ht
  set rem := N2 % k with hrem
  have d1 : t * k + rem = N2 := Nat.div_add_mod' N2 k
  have d2 : rem < k := Nat.mod_lt _ hk0
  set e2 := rem / (8 * M) with he2
  set e3 := rem % (8 * M) with he3
  have d3 : e2 * (8 * M) + e3 = rem := Nat.div_add_mod' rem (8 * M)
  have d4 : e3 < 8 * M := Nat.mod_lt _ (by omega)
  have d5 : 2 * e2 < e := by
    by_contra h
    have h : e ≤ 2 * e2 := by omega
    have : e * (4 * M) ≤ 2 * e2 * (4 * M) := Nat.mul_le_mul_right _ h
    nlinarith
  have hee : e - e2 - e3 + e2 + e3 = e := by omega
  clear_value t rem e2 e3
  obtain ⟨e1, he1⟩ : ∃ e1, e1 = e - e2 - e3 := ⟨_, rfl⟩
  rw [← he1] at hee
  have key : M * e * (8 * M + 1) + N2 = t * (M * e + e1) + (t + 8 * M) * (M * e + e2) + (t + 1) * (M * e + e3) := by
    rw [← d1, ← d3, hk, ← hee]; ring
  have hT : 3 * t + 8 * M + 1 ≤ T0 ∧ c ≤ (T0 - (3 * t + 8 * M + 1)) * M := by
    have h5 : M * e * (3 * t + 8 * M + 1) + t * e ≤ M * e * (8 * M + 1) + N2 := by
      rw [← d1, hk]; nlinarith
    have h6 : M * (3 * t + 8 * M + 1) + t ≤ T0 * M + (c + 2) := by
      have := h5.trans h2
      have : (M * (3 * t + 8 * M + 1) + t) * e ≤ (T0 * M + (c + 2)) * e := by nlinarith
      exact Nat.le_of_mul_le_mul_right this he
    have h7 : (3 * t + 8 * M + 1) * M + c ≤ T0 * M := by
      by_contra h
      have h : T0 * M < (3 * t + 8 * M + 1) * M + c := by omega
      have h8 : t ≤ 2 * c + 2 := by
        have : M * (3 * t + 8 * M + 1) = (3 * t + 8 * M + 1) * M := mul_comm _ _
        omega
      have h9 : (3 * t + 8 * M + 1 + c) ≤ T0 := by omega
      have := Nat.mul_le_mul_right M h9
      have : c * 1 ≤ c * M := Nat.mul_le_mul_left _ hM
      nlinarith
    have h8 : 3 * t + 8 * M + 1 ≤ T0 := Nat.le_of_mul_le_mul_right (by omega) hM
    refine ⟨h8, ?_⟩
    rw [Nat.sub_mul]; omega
  refine ⟨![t, t + 8 * M, t + 1], ![e1, e2, e3], ?_, ?_, ?_, ?_⟩
  · simpa [Fin.sum_univ_three] using hee
  · have : ∑ b, (![t, t + 8 * M, t + 1] : Fin 3 → ℕ) b = 3 * t + 8 * M + 1 := by
      simp [Fin.sum_univ_three]; ring
    rw [this]; exact hT.1
  · have : ∑ b, (![t, t + 8 * M, t + 1] : Fin 3 → ℕ) b = 3 * t + 8 * M + 1 := by
      simp [Fin.sum_univ_three]; ring
    rw [this]; exact hT.2
  · rw [key]; simp [Fin.sum_univ_three]

lemma dg_biUnion_ge {ι : Type*} [DecidableEq ι] (v : V) (I : Finset ι) (A : ι → Finset V) {c : ℝ}
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) (h : ∀ i ∈ I, c ≤ dg G v (A i)) :
    I.card * c ≤ dg G v (I.biUnion A) := by
  rw [dg_biUnion _ _ _ hd]
  rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ h

/-- perfect matchings between two layers -/
lemma layer_match (S : Sys G X Y β δ η e M N1 N2 J sp T0 P Q) (hMδ : 400 ≤ M * δ)
    {φ ψ : Fin M → Role M N1 N2 J sp T0} (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    {A B : Finset V} (hA : A ⊆ X) (hB : B ⊆ Y) (hAB : A.card = B.card)
    (dA : ∀ i, Disjoint (P (φ i)) A) (dB : ∀ i, Disjoint (Q (ψ i)) B)
    (gA : ∀ v ∈ Y, (dg G v A : ℝ) ≤ 15 / 4 * (β * e)) (gB : ∀ v ∈ X, (dg G v B : ℝ) ≤ 15 / 4 * (β * e)) :
    ∃ f : V → V, Set.InjOn f ((univ.biUnion fun i => P (φ i)) ∪ A : Finset V) ∧
      ∀ x ∈ (univ.biUnion fun i => P (φ i)) ∪ A, f x ∈ (univ.biUnion fun i => Q (ψ i)) ∪ B ∧ G.Adj x (f x) := by
  have hβ := S.hβ; have hδ0 := S.hδ0; have hη := S.hη; have hη0 := S.hη0
  have he' : (0:ℝ) < e := by exact_mod_cast S.he
  have hM' : (0:ℝ) < M := by exact_mod_cast S.hM
  have hD0 : 0 < β * e := mul_pos hβ he'
  have hsmall : 15 / 4 * (β * e) ≤ (δ / 4 - 4 * η) / 20 * (β * (M * e : ℕ)) := by
    push_cast
    have h1 : 3 * δ / 16 ≤ δ / 4 - 4 * η := by linarith
    have h2 : 15 / 4 ≤ (δ / 4 - 4 * η) / 20 * M := by nlinarith
    nlinarith
  refine (S.fam S.hM hφ hψ).matching hβ hδ0.le S.hδ hη0 (Nat.mul_pos S.hM S.he) rfl (by linarith) (by linarith)
    ?_ ?_ hAB ?_ ?_ ?_ ?_
  · rw [Finset.disjoint_biUnion_left]; exact fun i _ => dA i
  · rw [Finset.disjoint_biUnion_left]; exact fun i _ => dB i
  · intro x hx
    refine le_trans ?_ (dg_biUnion_ge x univ _ (fun i _ j _ h => S.dQ _ _ (hψ.ne h)) fun i _ => S.le_dg (hA hx) _)
    rw [card_univ, Fintype.card_fin]; push_cast; nlinarith
  · intro x hx
    refine le_trans ?_ (dg_biUnion_ge x univ _ (fun i _ j _ h => S.dP _ _ (hφ.ne h)) fun i _ => S.symm.le_dg (hB hx) _)
    rw [card_univ, Fintype.card_fin]; push_cast; nlinarith
  · intro v hv
    exact (gA v (by obtain ⟨i, _, h⟩ := mem_biUnion.1 hv; exact S.hQ _ h)).trans hsmall
  · intro v hv
    exact (gB v (by obtain ⟨i, _, h⟩ := mem_biUnion.1 hv; exact S.hP _ h)).trans hsmall

/-- counting what is left on one side -/
lemma rest_count (S : Sys G X Y β δ η e M N1 N2 J sp T0 P Q) {x0 : V} {Used : Finset V} (hx0 : x0 ∈ X)
    (hx0' : ∀ ρ, x0 ∉ P ρ) (hL : ((X.filter fun v => ∀ ρ, v ∉ P ρ).card : ℝ) ≤ 2 * e)
    (hU0 : x0 ∉ Used)
    (hU1 : ∀ i, ∀ v ∈ P (rE i), v ∉ Used) (hU2 : ∀ g i, ∀ v ∈ P (rG g i), v ∉ Used) :
    let R := (X.filter fun v => v ∉ Used ∧ v ≠ x0 ∧ ∀ i, v ∉ P (rE i)).card
    R + (X.filter fun v => v ∈ Used).card + (3*M+1)*e + 1 = X.card ∧ T0 * M * e ≤ R ∧
      R ≤ T0 * M * e + (Fintype.card (Rem M N1 N2 J sp) + 2) * e := by
  classical
  intro R
  have cP : ∀ ρ, (P ρ).card = e := fun ρ => (S.good ρ ρ).cP
  have one : ∀ {v ρ ρ'}, v ∈ P ρ → v ∈ P ρ' → ρ = ρ' := by
    intro v ρ ρ' h h'; by_contra hne; exact Finset.disjoint_left.1 (S.dP _ _ hne) h h'
  have cE : (univ.biUnion fun i : Fin (3*M+1) => P (rE i)).card = (3*M+1)*e := by
    rw [card_biUnion fun i _ j _ h => S.dP _ _ (Sum.inl_injective.ne h)]; simp [cP]
  have cG : (univ.biUnion fun p : Fin T0 × Fin M => P (rG p.1 p.2)).card = T0 * M * e := by
    rw [card_biUnion]
    · simp [cP]
    · intro p _ p' _ h; refine S.dP _ _ fun h' => h ?_
      simpa [Prod.ext_iff] using h'
  refine ⟨?_, ?_, ?_⟩
  · have e1 : X = (((X.filter fun v => v ∉ Used ∧ v ≠ x0 ∧ ∀ i, v ∉ P (rE i)) ∪ (X.filter fun v => v ∈ Used)) ∪
        (univ.biUnion fun i : Fin (3*M+1) => P (rE i))) ∪ {x0} := by
      ext v
      simp only [mem_union, mem_filter, mem_biUnion, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        by_cases h1 : v ∈ Used
        · tauto
        by_cases h2 : v = x0
        · tauto
        by_cases h3 : ∃ i, v ∈ P (rE i)
        · tauto
        · push Not at h3; tauto
      · rintro (((h | h) | ⟨i, h⟩) | rfl)
        · exact h.1
        · exact h.1
        · exact S.hP _ h
        · exact hx0
    conv_rhs => rw [e1]
    rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, cE, card_singleton]
    · rw [Finset.disjoint_left]; intro v h h'
      exact (mem_filter.1 h).2.1 (mem_filter.1 h').2
    · rw [Finset.disjoint_left]; intro v h h'
      obtain ⟨i, _, hi⟩ := mem_biUnion.1 h'
      rcases mem_union.1 h with h | h
      · exact (mem_filter.1 h).2.2.2 i hi
      · exact hU1 i v hi (mem_filter.1 h).2
    · rw [Finset.disjoint_singleton_right]
      simp only [mem_union, mem_filter, mem_biUnion, mem_univ, true_and, ne_eq, not_true_eq_false, false_and,
        and_false, false_or, hU0]
      rintro ⟨i, hi⟩; exact hx0' _ hi
  · rw [← cG]
    refine card_le_card fun v hv => ?_
    obtain ⟨p, _, hp⟩ := mem_biUnion.1 hv
    refine mem_filter.2 ⟨S.hP _ hp, hU2 _ _ v hp, fun h => hx0' _ (h ▸ hp), fun i hi => ?_⟩
    have := one hp hi; simp at this
  · let τ : Rem M N1 N2 J sp → Role M N1 N2 J sp T0 :=
      Sum.elim (fun i => rU i) (Sum.elim (fun p => .inr (.inr (.inl p)))
        (Sum.elim (fun p => .inr (.inr (.inr (.inl p)))) (fun p => .inr (.inr (.inr (.inr (.inl p)))))))
    have h1 : (X.filter fun v => v ∉ Used ∧ v ≠ x0 ∧ ∀ i, v ∉ P (rE i)) ⊆
        ((univ.biUnion fun p : Fin T0 × Fin M => P (rG p.1 p.2)) ∪ (univ.biUnion fun p => P (τ p))) ∪
          (X.filter fun v => ∀ ρ, v ∉ P ρ) := by
      intro v hv
      obtain ⟨hX, _, _, hE⟩ := mem_filter.1 hv
      by_cases h : ∃ ρ, v ∈ P ρ
      · obtain ⟨ρ, h⟩ := h
        refine mem_union_left _ ?_
        rcases ρ with i | i | p | p | p | p
        · exact absurd h (hE i)
        · exact mem_union_right _ (mem_biUnion.2 ⟨.inl i, mem_univ _, h⟩)
        · exact mem_union_right _ (mem_biUnion.2 ⟨.inr (.inl p), mem_univ _, h⟩)
        · exact mem_union_right _ (mem_biUnion.2 ⟨.inr (.inr (.inl p)), mem_univ _, h⟩)
        · exact mem_union_right _ (mem_biUnion.2 ⟨.inr (.inr (.inr p)), mem_univ _, h⟩)
        · exact mem_union_left _ (mem_biUnion.2 ⟨p, mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hX, fun ρ hρ => h ⟨ρ, hρ⟩⟩)
    have h2 := ((card_le_card h1).trans (card_union_le _ _))
    have h3 := card_union_le (univ.biUnion fun p : Fin T0 × Fin M => P (rG p.1 p.2)) (univ.biUnion fun p => P (τ p))
    have h4 := card_biUnion_le_card_mul univ (fun p => P (τ p)) e fun p _ => (cP _).le
    rw [card_univ] at h4
    have h5 : (X.filter fun v => ∀ ρ, v ∉ P ρ).card ≤ 2 * e := by exact_mod_cast hL
    rw [cG] at h3
    change (X.filter fun v => v ∉ Used ∧ v ≠ x0 ∧ ∀ i, v ∉ P (rE i)).card ≤ _
    rw [add_mul]; omega

/-- **A system of good parts gives a Hamilton cycle.** -/
theorem ham_of_sys (S : Sys G X Y β δ η e M N1 N2 J sp T0 P Q) {n : ℕ}
    (hn3 : (Fintype.card V : ℝ) < 2 * (1 + δ / 32) ^ n) (hN1 : 0 < N1) (hN2 : 0 < N2)
    (q1 : 33 / δ * (2 * n + 3) * (3 * M + 1) * 8 ≤ N1)
    (q2 : 33 / δ * (2 * n + 3) * (6 * M + 3 + J * N1) * 8 ≤ N2) (hD : 1 ≤ β * e)
    (hMδ : 400 ≤ M * δ) (hMe : 16 * M ≤ e)
    (hT0 : 7 * Fintype.card (Rem M N1 N2 J sp) + 8 * M + 20 ≤ T0)
    (hLX : ((X.filter fun v => ∀ ρ, v ∉ P ρ).card : ℝ) ≤ β * e)
    (hLY : ((Y.filter fun v => ∀ ρ, v ∉ Q ρ).card : ℝ) ≤ β * e)
    (hXYc : X.card = Y.card) {x0 y0 : V} (hx0 : x0 ∈ X) (hy0 : y0 ∈ Y) (hx0' : ∀ ρ, x0 ∉ P ρ)
    (hy0' : ∀ ρ, y0 ∉ Q ρ) {Z : Finset V} (hV : ∀ v, v ∈ X ∨ v ∈ Y ∨ v ∈ Z) (hZ : ∀ z ∈ Z, z ∉ X ∧ z ∉ Y)
    (hsp : (G.Adj x0 y0 ∧ Z = ∅) ∨ ∃ z, Z = {z} ∧ G.Adj x0 z ∧ G.Adj z y0) : G.IsHamiltonian := by
  classical
  obtain ⟨r, c, a, b, s, Used, hr, hinj, hG, hw, hsd, he1, he2, he3, hes1, hes2, hΓe, hgw, hch, hlink,
    hUsed, hb1, hb2, hU, hbal⟩ := skeleton S hn3 hN1 hN2 q1 q2 hD hx0 hy0 hx0' hy0'
  have ST := S.symm
  have he := S.he
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have nXY : ∀ v, v ∈ X → v ∈ Y → False := fun v h h' => Finset.disjoint_left.1 S.hXY h h'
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
  have hUρ : ∀ v ∈ Used, ∃ ρ : Role M N1 N2 J sp T0, (v ∈ P ρ ∨ v ∈ Q ρ) ∧ (∀ i, ρ ≠ rE i) ∧ ∀ g i, ρ ≠ rG g i := by
    intro v hv
    rcases hU v hv with ⟨i, h⟩ | ⟨j, i, h⟩ | ⟨j, i, h⟩
    · exact ⟨_, h, by intro i; simp, by intro g i; simp⟩
    · exact ⟨_, h, by intro i; simp, by intro g i; simp⟩
    · exact ⟨_, h, by intro i; simp, by intro g i; simp⟩
  have UE : ∀ i v, (v ∈ P (rE i) ∨ v ∈ Q (rE i)) → v ∉ Used := by
    intro i v h h'
    obtain ⟨ρ, h1, h2, _⟩ := hUρ v h'
    exact h2 i (one h1 h)
  have UG : ∀ g i v, (v ∈ P (rG g i) ∨ v ∈ Q (rG g i)) → v ∉ Used := by
    intro g i v h h'
    obtain ⟨ρ, h1, _, h2⟩ := hUρ v h'
    exact h2 g i (one h1 h)
  have UXY : ∀ v ∈ Used, v ∈ X ∨ v ∈ Y := by
    intro v hv; obtain ⟨ρ, h | h, _⟩ := hUρ v hv
    · exact Or.inl (S.hP _ h)
    · exact Or.inr (S.hQ _ h)
  have Ux0 : x0 ∉ Used := by
    intro h; obtain ⟨ρ, h | h, _⟩ := hUρ _ h
    · exact hx0' _ h
    · exact nXY _ hx0 (S.hQ _ h)
  have Uy0 : y0 ∉ Used := by
    intro h; obtain ⟨ρ, h | h, _⟩ := hUρ _ h
    · exact nXY _ (S.hP _ h) hy0
    · exact hy0' _ h
  -- balance
  have hUc : (X.filter fun v => v ∈ Used).card = (Y.filter fun v => v ∈ Used).card := by
    have e1 : Used = (X.filter fun v => v ∈ Used) ∪ (Y.filter fun v => v ∈ Used) := by
      ext v; simp only [mem_union, mem_filter]
      have := UXY v; tauto
    rw [e1, sum_union] at hbal
    · have h1 : ∑ v ∈ X.filter (fun v => v ∈ Used), (if v ∈ X then (1:ℤ) else -1) =
          (X.filter fun v => v ∈ Used).card := by
        rw [sum_congr rfl fun v hv => ite_eq_left (mem_filter.1 hv).1]; simp
      have h2 : ∑ v ∈ Y.filter (fun v => v ∈ Used), (if v ∈ X then (1:ℤ) else -1) =
          -(Y.filter fun v => v ∈ Used).card := by
        rw [sum_congr rfl fun v hv => ite_eq_right fun h => nXY v h (mem_filter.1 hv).1]; simp
      rw [h1, h2] at hbal
      have : ((X.filter fun v => v ∈ Used).card : ℤ) = (Y.filter fun v => v ∈ Used).card := by linarith
      exact_mod_cast this
    · rw [Finset.disjoint_left]; intro v h h'
      exact nXY v (mem_filter.1 h).1 (mem_filter.1 h').1
  have hβ2 : β * e ≤ 2 * e := by
    have h1 := S.le_dg hx0 (rE ⟨0, by omega⟩)
    have h2 : (dg G x0 (Q (rE ⟨0, by omega⟩)) : ℝ) ≤ e := by
      have := (card_le_card (filter_subset (fun y => G.Adj x0 y) (Q (rE ⟨0, by omega⟩))))
      rw [(S.good (rE ⟨0, by omega⟩) (rE ⟨0, by omega⟩)).cQ] at this
      exact_mod_cast this
    linarith
  obtain ⟨rX1, rX2, rX3⟩ := rest_count S hx0 hx0' (hLX.trans hβ2) Ux0 (fun i v h => UE i v (Or.inl h))
    (fun g i v h => UG g i v (Or.inl h))
  obtain ⟨rY1, rY2, rY3⟩ := rest_count ST hy0 hy0' (hLY.trans hβ2) Uy0 (fun i v h => UE i v (Or.inr h))
    (fun g i v h => UG g i v (Or.inr h))
  obtain ⟨t, w, hw1, hT, hF, hN⟩ := layer_sizes S.hM hMe rX2 rX3 hT0
  have hNY : (Y.filter fun v => v ∉ Used ∧ v ≠ y0 ∧ ∀ i, v ∉ Q (rE i)).card = ∑ b, t b * (M * e + w b) := by
    rw [← hN]; omega
  let eq : (Σ b : Fin 3, Fin (t b)) ≃ Fin (∑ b, t b) := finSigmaFinEquiv
  obtain ⟨EX, x1, x2, x3, x4, x5, x6, x7⟩ := side S hx0' hLX (fun g i v h => UG g i v (Or.inl h)) hw1 rfl hT hF hN eq
  obtain ⟨EY, y1, y2, y3, y4, y5, y6, y7⟩ := side ST hy0' hLY (fun g i v h => UG g i v (Or.inr h)) hw1 rfl hT hF hNY eq
  have ginj : ∀ q : Nd t, Function.Injective (gg hT eq q : Fin M → Role M N1 N2 J sp T0) :=
    fun q i i' h => (gg_inj hT eq h).2
  let SX : Nd t → Finset V := fun q => (univ.biUnion fun i => P (gg hT eq q i)) ∪ EX q
  let SY : Nd t → Finset V := fun q => (univ.biUnion fun i => Q (gg hT eq q i)) ∪ EY q
  have mX : ∀ v q, v ∈ SX q ↔ (∃ i, v ∈ P (gg hT eq q i)) ∨ v ∈ EX q := by intro v q; simp [SX]
  have mY : ∀ v q, v ∈ SY q ↔ (∃ i, v ∈ Q (gg hT eq q i)) ∨ v ∈ EY q := by intro v q; simp [SY]
  have sX : ∀ v q, v ∈ SX q → v ∈ X := by
    intro v q h; rcases (mX v q).1 h with ⟨i, h⟩ | h
    · exact S.hP _ h
    · exact x1 q h
  have sY : ∀ v q, v ∈ SY q → v ∈ Y := by
    intro v q h; rcases (mY v q).1 h with ⟨i, h⟩ | h
    · exact S.hQ _ h
    · exact y1 q h
  have X6 : ∀ v, (∃ b, v ∈ SX (.inl b)) ↔ ∃ i, v ∈ P (rE i) := by
    intro v; rw [← x6]; exact exists_congr fun b => mX v _
  have X7 : ∀ v, (∃ q, v ∈ SX (.inr q)) ↔ v ∈ X ∧ v ∉ Used ∧ v ≠ x0 ∧ ∀ i, v ∉ P (rE i) := by
    intro v; rw [← x7]; exact exists_congr fun b => mX v _
  have Y6 : ∀ v, (∃ b, v ∈ SY (.inl b)) ↔ ∃ i, v ∈ Q (rE i) := by
    intro v; rw [← y6]; exact exists_congr fun b => mY v _
  have Y7 : ∀ v, (∃ q, v ∈ SY (.inr q)) ↔ v ∈ Y ∧ v ∉ Used ∧ v ≠ y0 ∧ ∀ i, v ∉ Q (rE i) := by
    intro v; rw [← y7]; exact exists_congr fun b => mY v _
  have X0 : ∀ q, x0 ∉ SX q := by
    intro q h; rcases q with q | q
    · obtain ⟨i, h⟩ := (X6 x0).1 ⟨q, h⟩; exact hx0' _ h
    · exact ((X7 x0).1 ⟨q, h⟩).2.2.1 rfl
  have Y0 : ∀ q, y0 ∉ SY q := by
    intro q h; rcases q with q | q
    · obtain ⟨i, h⟩ := (Y6 y0).1 ⟨q, h⟩; exact hy0' _ h
    · exact ((Y7 y0).1 ⟨q, h⟩).2.2.1 rfl
  have cX : ∀ q, (SX q).card = M * e + w (bun q) := by
    intro q
    rw [card_union_of_disjoint (by rw [Finset.disjoint_biUnion_left]; exact fun i _ => x3 q q i), x2,
      (S.fam S.hM (ginj q) (ginj q)).cP]
  have cY : ∀ q, (SY q).card = M * e + w (bun q) := by
    intro q
    rw [card_union_of_disjoint (by rw [Finset.disjoint_biUnion_left]; exact fun i _ => y3 q q i), y2,
      (S.fam S.hM (ginj q) (ginj q)).cQ]
  obtain ⟨f, D, h, hf, hfi, hrk, hD1, hD2⟩ := strands (G := G) SX SY Z (x0 := x0) (y0 := y0)
    (by
      intro q q' hne; rw [Finset.disjoint_left]; intro v hv hv'
      rcases (mX v q).1 hv with ⟨i, h1⟩ | h1 <;> rcases (mX v q').1 hv' with ⟨i', h2⟩ | h2
      · exact hne (gg_inj hT eq (oneP h1 h2)).1
      · exact Finset.disjoint_left.1 (x3 q q' i) h1 h2
      · exact Finset.disjoint_left.1 (x3 q' q i') h2 h1
      · exact Finset.disjoint_left.1 (x4 q q' hne) h1 h2)
    (by
      intro q q' hne; rw [Finset.disjoint_left]; intro v hv hv'
      rcases (mY v q).1 hv with ⟨i, h1⟩ | h1 <;> rcases (mY v q').1 hv' with ⟨i', h2⟩ | h2
      · exact hne (gg_inj hT eq (oneQ h1 h2)).1
      · exact Finset.disjoint_left.1 (y3 q q' i) h1 h2
      · exact Finset.disjoint_left.1 (y3 q' q i') h2 h1
      · exact Finset.disjoint_left.1 (y4 q q' hne) h1 h2)
    (by intro q q'; rw [Finset.disjoint_left]; intro v h h'; exact nXY v (sX v q h) (sY v q' h'))
    (fun q => ⟨X0 q, fun h => nXY _ hx0 (sY _ q h)⟩) (fun q => ⟨fun h => nXY _ (sX _ q h) hy0, Y0 q⟩)
    (fun h => nXY _ hx0 (h ▸ hy0)) hsp
    (fun z hz q => ⟨fun h => (hZ z hz).1 (sX _ q h), fun h => (hZ z hz).2 (sY _ q h)⟩)
    (fun q q' h => by rw [cX, cY, h])
    (fun q q' h => layer_match S hMδ (ginj q) (ginj q') (x1 q) (y1 q') (by rw [x2, y2, h]) (x3 q q) (y3 q' q')
      (fun v hv => x5 v hv q) (fun v hv => y5 v hv q'))
    (fun q q' h => layer_match ST hMδ (ginj q) (ginj q') (y1 q) (x1 q') (by rw [x2, y2, h]) (y3 q q) (x3 q' q')
      (fun v hv => y5 v hv q) (fun v hv => x5 v hv q'))
  have hUD : ∀ v ∈ Used, v ∉ D ∧ v ∉ D.image f := by
    intro v hv
    have a1 : ∀ q, v ∉ SX q := by
      rintro (q | q) h
      · obtain ⟨i, h⟩ := (X6 v).1 ⟨q, h⟩; exact UE i v (Or.inl h) hv
      · exact ((X7 v).1 ⟨q, h⟩).2.1 hv
    have a2 : ∀ q, v ∉ SY q := by
      rintro (q | q) h
      · obtain ⟨i, h⟩ := (Y6 v).1 ⟨q, h⟩; exact UE i v (Or.inr h) hv
      · exact ((Y7 v).1 ⟨q, h⟩).2.1 hv
    have a3 : v ≠ x0 := fun h => Ux0 (h ▸ hv)
    have a4 : v ≠ y0 := fun h => Uy0 (h ▸ hv)
    have a5 : v ∉ Z := fun h => by
      rcases UXY v hv with h' | h'
      · exact (hZ v h).1 h'
      · exact (hZ v h).2 h'
    rw [hD1, hD2]
    constructor
    · rintro (⟨q, h⟩ | ⟨q, h⟩ | h | h)
      · exact a1 _ h
      · exact a2 _ h
      · exact a3 h
      · exact a5 h
    · rintro (⟨q, h⟩ | ⟨q, h⟩ | h | h)
      · exact a2 _ h
      · exact a1 _ h
      · exact a4 h
      · exact a5 h
  have hg : 0 < (3*M+1)*e := by positivity
  refine assemble hg hr hinj hG a b s hw hsd he1 he2 he3 hes1 hes2 f D h hf hfi hrk ?_ hΓe ?_ ?_ ?_ ?_ hgw hch hlink
  · intro i x hx; exact hUD _ ((hUsed _).2 (Or.inl ⟨i, x, hx, rfl⟩))
  · intro v hv
    rw [hD1, hD2] at hv
    apply hb2 v
    rcases hv with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · rcases h1 with ⟨q | q, h⟩ | ⟨q, h⟩ | h | h
      · exact Or.inl ((X6 v).1 ⟨q, h⟩)
      · exact (h2 (Or.inr (Or.inl ⟨q, h⟩))).elim
      · exact (h2 (Or.inl ⟨_, h⟩)).elim
      · exact Or.inr (Or.inr (Or.inl h))
      · exact (h2 (Or.inr (Or.inr (Or.inr h)))).elim
    · rcases h1 with ⟨q | q, h⟩ | ⟨q, h⟩ | h | h
      · exact Or.inr (Or.inl ((Y6 v).1 ⟨q, h⟩))
      · exact (h2 (Or.inr (Or.inl ⟨q, h⟩))).elim
      · exact (h2 (Or.inl ⟨_, h⟩)).elim
      · exact Or.inr (Or.inr (Or.inr h))
      · exact (h2 (Or.inr (Or.inr (Or.inr h)))).elim
  · rintro ω ⟨h1, h2⟩
    rw [hD1] at h1; rw [hD2] at h2
    have zX : b ω ∈ X → b ω ∉ Z := fun h h' => (hZ _ h').1 h
    have zY : b ω ∈ Y → b ω ∉ Z := fun h h' => (hZ _ h').2 h
    rcases hb1 ω with hb | ⟨i, hb⟩ | ⟨i, hb⟩ | hb | hb
    · exact (hUD _ hb).1 ((hD1 _).2 h1)
    · have hx := S.hP _ hb
      rcases h2 with ⟨q, h⟩ | ⟨q, h⟩ | h | h
      · exact nXY _ hx (sY _ q h)
      · exact ((X7 _).1 ⟨q, h⟩).2.2.2 i hb
      · exact nXY _ hx (h ▸ hy0)
      · exact zX hx h
    · have hx := S.hQ _ hb
      rcases h1 with ⟨q, h⟩ | ⟨q, h⟩ | h | h
      · exact nXY _ (sX _ q h) hx
      · exact ((Y7 _).1 ⟨q, h⟩).2.2.2 i hb
      · exact nXY _ (h ▸ hx0) hx
      · exact zY hx h
    · have hx : b ω ∈ X := hb ▸ hx0
      rcases h2 with ⟨q, h⟩ | ⟨q, h⟩ | h | h
      · exact nXY _ hx (sY _ q h)
      · exact ((X7 _).1 ⟨q, h⟩).2.2.1 hb
      · exact nXY _ hx (h ▸ hy0)
      · exact zX hx h
    · have hx : b ω ∈ Y := hb ▸ hy0
      rcases h1 with ⟨q, h⟩ | ⟨q, h⟩ | h | h
      · exact nXY _ (sX _ q h) hx
      · exact ((Y7 _).1 ⟨q, h⟩).2.2.1 hb
      · exact nXY _ (h ▸ hx0) hx
      · exact zY hx h
  · intro ω v hv; exact hUD _ ((hUsed _).2 (Or.inr ⟨ω, hv⟩))
  · intro v
    by_cases hu : v ∈ Used
    · rcases (hUsed v).1 hu with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    rw [hD1, hD2]
    rcases hV v with hx | hy | hz
    · right; left
      by_cases h1 : v = x0
      · exact Or.inr (Or.inr (Or.inl h1))
      by_cases h2 : ∃ i, v ∈ P (rE i)
      · obtain ⟨q, h⟩ := (X6 v).2 h2; exact Or.inl ⟨_, h⟩
      · obtain ⟨q, h⟩ := (X7 v).2 ⟨hx, hu, h1, fun i hi => h2 ⟨i, hi⟩⟩; exact Or.inl ⟨_, h⟩
    · right; right; left
      by_cases h1 : v = y0
      · exact Or.inr (Or.inr (Or.inl h1))
      by_cases h2 : ∃ i, v ∈ Q (rE i)
      · obtain ⟨q, h⟩ := (Y6 v).2 h2; exact Or.inl ⟨_, h⟩
      · obtain ⟨q, h⟩ := (Y7 v).2 ⟨hy, hu, h1, fun i hi => h2 ⟨i, hi⟩⟩; exact Or.inl ⟨_, h⟩
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hz))))

end HamExp
