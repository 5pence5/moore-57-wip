/-
Three branches of a Moore graph: joining arrays with a transversal design.
-/
import ThreeBranches.Arrays

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Three

/-- Five functions on `t ^ 2` blocks, any two of which determine the block. -/
def HasTD (t : ℕ) : Prop := ∃ L : Fin 5 → Fin t × Fin t → Fin t,
  ∀ g g', g ≠ g' → Function.Injective fun p => (L g p, L g' p)

theorem td_ring {R : Type} [CommRing R] [Fintype R] (e : Fin 4 → R)
    (he : ∀ i j, i ≠ j → IsUnit (e i - e j)) : HasTD (Fintype.card R) := by
  classical
  let f : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let M : Fin 5 → R × R → R := fun g p => Fin.cases p.1 (fun i => p.2 + e i * p.1) g
  have hM : ∀ g g', g ≠ g' → Function.Injective fun p => (M g p, M g' p) := by
    intro g g' hg
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    induction g using Fin.cases with
    | zero => induction g' using Fin.cases with
      | zero => exact absurd rfl hg
      | succ j =>
        simp only [M, Fin.cases_zero, Fin.cases_succ] at h1 h2
        subst h1; exact ⟨rfl, by simpa using h2⟩
    | succ i => induction g' using Fin.cases with
      | zero =>
        simp only [M, Fin.cases_zero, Fin.cases_succ] at h1 h2
        subst h2; exact ⟨rfl, by simpa using h1⟩
      | succ j =>
        simp only [M, Fin.cases_succ] at h1 h2
        have h3 : a = a' := (he i j fun h => hg (by rw [h])).mul_left_cancel
          (by linear_combination h1 - h2)
        subst h3; exact ⟨rfl, by simpa using h1⟩
  refine ⟨fun g p => f (M g (f.symm p.1, f.symm p.2)), fun g g' hg p q h => ?_⟩
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  have := hM g g' hg (Prod.ext h.1 h.2)
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
  exact Prod.ext this.1 this.2

theorem td_coprime (t : ℕ) (ht : 0 < t) (h6 : Nat.Coprime t 6) : HasTD t := by
  have : NeZero t := ⟨by omega⟩
  have h := td_ring (R := ZMod t) (fun i => ((i : ℕ) : ZMod t)) (by
    have u : ∀ n : ℕ, n ∣ 6 → IsUnit (n : ZMod t) := fun n hn => by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.coprime_dvd_left hn h6.symm
    have key : ∀ i j : Fin 4, (i : ℕ) < j → IsUnit (((j : ℕ) : ZMod t) - ((i : ℕ) : ZMod t)) := by
      intro i j hij
      rw [← Nat.cast_sub hij.le]
      apply u
      revert i j; decide
    intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
    · rw [← neg_sub]; exact (key i j h).neg
    · exact key j i h)
  rwa [ZMod.card] at h

theorem td_field (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) (h4 : 4 ≤ p ^ n) : HasTD (p ^ n) := by
  classical
  have : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn]
  let f : Fin 4 ↪ GaloisField p n :=
    (Fin.castLEEmb (by rw [hc]; exact h4)).trans (Fintype.equivFin _).symm.toEmbedding
  have h := td_ring (R := GaloisField p n) f fun i j hij =>
    (sub_ne_zero.2 fun h => hij (f.injective h)).isUnit
  rwa [hc] at h

/-- The quadruples placed on a block with five points (first 20) or four points (last 12). -/
def tab : Fin 32 → Fin 4 → Fin 5 := ![
  ![0, 1, 2, 3], ![0, 2, 4, 1], ![0, 3, 1, 4], ![0, 4, 3, 2],
  ![1, 2, 3, 4], ![1, 3, 0, 2], ![1, 4, 2, 0], ![1, 0, 4, 3],
  ![2, 3, 4, 0], ![2, 4, 1, 3], ![2, 0, 3, 1], ![2, 1, 0, 4],
  ![3, 4, 0, 1], ![3, 0, 2, 4], ![3, 1, 4, 2], ![3, 2, 1, 0],
  ![4, 0, 1, 2], ![4, 1, 3, 0], ![4, 2, 0, 3], ![4, 3, 2, 1],
  ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![1, 0, 3, 2],
  ![1, 3, 2, 0], ![1, 2, 0, 3], ![2, 3, 0, 1], ![2, 0, 1, 3],
  ![2, 1, 3, 0], ![3, 2, 1, 0], ![3, 1, 0, 2], ![3, 0, 2, 1]]

/-- Join arrays along the groups of a transversal design. -/
theorem recursion (t s : ℕ) (hs : s ≤ t) (hT : HasTD t) (h1 : Has t) (h2 : Has s) :
    Has (4 * t + s) := by
  classical
  obtain ⟨L, hL⟩ := hT
  -- the groups
  let Gr : Fin 5 → Type := fun g => {p : Fin t // g = 4 → (p : ℕ) < s}
  have cG : ∀ g, Fintype.card (Gr g) = if g = 4 then s else t := by
    intro g
    rw [Fintype.card_subtype]
    split_ifs with hg
    · subst hg
      have : (univ.filter fun p : Fin t => (4 : Fin 5) = 4 → (p : ℕ) < s)
          = univ.image (Fin.castLE hs) := by
        ext p
        simp only [mem_filter, mem_univ, true_and, forall_const, mem_image]
        exact ⟨fun h => ⟨⟨p, h⟩, rfl⟩, by rintro ⟨q, rfl⟩; exact q.2⟩
      rw [this, card_image_of_injective _ (Fin.castLE_injective hs), card_univ, Fintype.card_fin]
    · simp [hg]
  have hG : ∀ g, HasOn (Gr g) := by
    intro g
    by_cases hg : g = 4
    · exact h2.congr (by rw [cG, Fintype.card_fin, ite_eq_left hg])
    · exact h1.congr (by rw [cG, Fintype.card_fin, ite_eq_right hg])
  choose I fI σ c x y z k1 k2 k3 k4 k5 using hG
  let V := Σ g, Gr g
  let ι : ∀ g, Gr g ⊕ Bool → V ⊕ Bool := fun g => Sum.map (fun p => ⟨g, p⟩) id
  have ιi : ∀ g, Function.Injective (ι g) := by
    intro g
    rintro (a | a) (b | b) h <;> simp only [ι, Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, id] at h
    · rw [eq_of_heq (Sigma.mk.inj h).2]
    · rw [h]
  let τ : V ⊕ Bool → V ⊕ Bool := Sum.elim (fun v => ι v.1 (σ v.1 (.inl v.2))) fun b => .inr !b
  have hτ : ∀ g s, τ (ι g s) = ι g (σ g s) := by
    rintro g (a | b)
    · rfl
    · simp [τ, ι, k3]
  have σl : ∀ g (p : Gr g), ∃ q, σ g (.inl p) = .inl q := by
    intro g p
    rcases h : σ g (.inl p) with q | b
    · exact ⟨q, rfl⟩
    · have := k2 g (h.trans (by rw [k3, Bool.not_not] : Sum.inr b = σ g (.inr !b)))
      simp at this
  -- the triples on the blocks
  let J := {j : (Fin t × Fin t) × Fin 32 // j.2.val < 20 ↔ (L 4 j.1 : ℕ) < s}
  have tab4 : ∀ j r, tab j r = 4 → (j : ℕ) < 20 := by decide
  have tabn : ∀ j r r', r ≠ r' → tab j r ≠ tab j r' := by decide +kernel
  have tabi : ∀ r r', r ≠ r' → ∀ j j' : Fin 32, ((j : ℕ) < 20 ↔ (j' : ℕ) < 20) → tab j r = tab j' r →
      tab j r' = tab j' r' → j = j' := by decide +kernel
  let pt : Fin 4 → J → V := fun r j =>
    ⟨tab j.1.2 r, ⟨L (tab j.1.2 r) j.1.1, fun h => by
      have := j.2.1 (tab4 _ _ h)
      rw [h]; exact this⟩⟩
  have ptg : ∀ r j, (pt r j).1 = tab j.1.2 r := fun _ _ => rfl
  have ptinj : ∀ r r', r ≠ r' → Function.Injective fun j => (pt r j, pt r' j) := by
    intro r r' hr j j' h
    simp only [Prod.mk.injEq] at h
    have e1 : tab j.1.2 r = tab j'.1.2 r := congrArg Sigma.fst h.1
    have e2 : tab j.1.2 r' = tab j'.1.2 r' := congrArg Sigma.fst h.2
    have val : ∀ v w : V, v = w → (v.2.1 : Fin t) = w.2.1 := by rintro v w rfl; rfl
    have f1 : L (tab j.1.2 r) j.1.1 = L (tab j'.1.2 r) j'.1.1 := val _ _ h.1
    have f2 : L (tab j.1.2 r') j.1.1 = L (tab j'.1.2 r') j'.1.1 := val _ _ h.2
    rw [← e1] at f1
    rw [← e2] at f2
    have e3 : j.1.1 = j'.1.1 := hL _ _ (tabn _ r r' hr) (Prod.ext f1 f2)
    have e4 : j.1.2 = j'.1.2 := tabi r r' hr _ _ (j.2.trans (by rw [e3]; exact j'.2.symm)) e1 e2
    exact Subtype.ext (Prod.ext e3 e4)
  have cJ : Fintype.card J = 12 * t ^ 2 + 8 * (s * t) := by
    have e : Fintype.card J = ∑ p : Fin t × Fin t, if (L 4 p : ℕ) < s then 20 else 12 := by
      rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => ?_
      rw [← card_filter]
      split_ifs with h
      · simp only [h, iff_true]; decide
      · simp only [h, iff_false]; decide
    have e2 : #(univ.filter fun p : Fin t × Fin t => (L 4 p : ℕ) < s) = t * s := by
      have b : Function.Bijective fun p => (L 0 p, L 4 p) :=
        (Fintype.bijective_iff_injective_and_card _).2 ⟨hL 0 4 (by decide), rfl⟩
      let e := Equiv.ofBijective _ b
      have : #(univ.filter fun p : Fin t × Fin t => (L 4 p : ℕ) < s)
          = #((univ : Finset (Fin t)) ×ˢ (univ.filter fun p : Fin t => (p : ℕ) < s)) := by
        refine card_bij (fun p _ => e p) ?_ (fun p _ q _ h => e.injective h) ?_
        · intro p hp
          simp only [mem_filter, mem_univ, true_and, mem_product] at hp ⊢
          exact hp
        · intro q hq
          simp only [mem_filter, mem_univ, true_and, mem_product] at hq
          refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
          simp only [mem_filter, mem_univ, true_and]
          have : L 4 (e.symm q) = q.2 := congrArg Prod.snd (e.apply_symm_apply q)
          rw [this]; exact hq
      rw [this, card_product, card_univ, Fintype.card_fin]
      congr 1
      have := cG 4
      rw [Fintype.card_subtype] at this
      simpa using this
    have e3 : ∀ p : Fin t × Fin t, (if (L 4 p : ℕ) < s then 20 else 12)
        = 12 + 8 * if (L 4 p : ℕ) < s then 1 else 0 := by intro p; split_ifs <;> rfl
    rw [e]
    simp_rw [e3]
    rw [sum_add_distrib, ← mul_sum, ← card_filter, e2, sum_const, card_univ, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul]
    ring
  let K := J ⊕ Σ g, I g
  let cl : K → V := Sum.elim (pt 3) fun i => ⟨i.1, c i.1 i.2⟩
  let co : Fin 4 → (∀ g, I g → Gr g ⊕ Bool) → K → V ⊕ Bool := fun r f =>
    Sum.elim (fun j => .inl (pt r j)) fun i => ι i.1 (f i.1 i.2)
  have ιg : ∀ g s v, ι g s = .inl v → v.1 = g := by
    rintro g (a | b) v h
    · simp only [ι, Sum.map_inl, Sum.inl.injEq] at h; rw [← h]
    · simp [ι] at h
  -- class and coordinate
  have A : ∀ r, r ≠ 3 → ∀ f : ∀ g, I g → Gr g ⊕ Bool,
      (∀ g, Function.Injective fun i => (c g i, f g i)) →
      Function.Injective fun k => (cl k, co r f k) := by
    intro r hr f hf
    rintro (j | ⟨g, i⟩) (j' | ⟨g', i'⟩) h <;> simp only [Prod.mk.injEq] at h
    · obtain ⟨h1, h2⟩ := h
      simp only [cl, co, Sum.elim_inl, Sum.inl.injEq] at h1 h2
      rw [ptinj 3 r hr.symm (Prod.ext h1 h2)]
    · obtain ⟨h1, h2⟩ := h
      simp only [cl, co, Sum.elim_inl, Sum.elim_inr] at h1 h2
      have a1 : tab j.1.2 3 = g' := congrArg Sigma.fst h1
      have a2 := ιg _ _ _ h2.symm
      exact absurd (a2.trans a1.symm) (tabn _ _ _ hr)
    · obtain ⟨h1, h2⟩ := h
      simp only [cl, co, Sum.elim_inl, Sum.elim_inr] at h1 h2
      have a1 : g = tab j'.1.2 3 := congrArg Sigma.fst h1
      have a2 := ιg _ _ _ h2
      exact absurd (a2.trans a1) (tabn _ _ _ hr)
    · obtain ⟨h1, h2⟩ := h
      simp only [cl, co, Sum.elim_inr] at h1 h2
      have a1 : g = g' := congrArg Sigma.fst h1
      subst a1
      have a2 : c g i = c g i' := eq_of_heq (Sigma.mk.inj h1).2
      rw [hf g (Prod.ext a2 (ιi g h2))]
  -- two coordinates
  have Bv : ∀ (f f' : ∀ g, I g → Gr g ⊕ Bool),
      (∀ g i, f' g i ≠ f g i ∧ f' g i ≠ σ g (f g i)) →
      ∀ g i g' i', ι g (f g i) = ι g' (f g' i') → ι g (f' g i) = ι g' (f' g' i') → g = g' := by
    intro f f' ha g i g' i' h1 h2
    rcases e1 : f g i with a | a
    · rw [e1] at h1
      exact ιg g' _ ⟨g, a⟩ h1.symm
    rcases e2 : f' g i with b | b
    · rw [e2] at h2
      exact ιg g' _ ⟨g, b⟩ h2.symm
    · have := ha g i
      rw [e1, e2, k3] at this
      cases a <;> cases b <;> simp at this
  have Bn : ∀ r r', r ≠ r' → ∀ (f f' : ∀ g, I g → Gr g ⊕ Bool) j g i,
      co r f (.inl j) = ι g (f g i) → co r' f' (.inl j) = ι g (f' g i) → False := by
    intro r r' hr f f' j g i h1 h2
    exact tabn j.1.2 r r' hr ((ιg _ _ _ h1.symm).trans (ιg _ _ _ h2.symm).symm)
  have B : ∀ r r', r ≠ r' → ∀ f f' : ∀ g, I g → Gr g ⊕ Bool,
      (∀ g, Function.Injective fun i => (f g i, f' g i)) →
      (∀ g i, f' g i ≠ f g i ∧ f' g i ≠ σ g (f g i)) →
      (Function.Injective fun k => (co r f k, co r' f' k)) ∧
      ∀ k, co r' f' k ≠ co r f k ∧ co r' f' k ≠ τ (co r f k) := by
    intro r r' hr f f' hf ha
    constructor
    · rintro (j | ⟨g, i⟩) (j' | ⟨g', i'⟩) h <;> simp only [Prod.mk.injEq] at h
      · obtain ⟨h1, h2⟩ := h
        simp only [co, Sum.elim_inl, Sum.inl.injEq] at h1 h2
        rw [ptinj r r' hr (Prod.ext h1 h2)]
      · exact (Bn r r' hr f f' j g' i' h.1 h.2).elim
      · exact (Bn r r' hr f f' j' g i h.1.symm h.2.symm).elim
      · obtain ⟨h1, h2⟩ := h
        simp only [co, Sum.elim_inr] at h1 h2
        have a1 := Bv f f' ha g i g' i' h1 h2
        subst a1
        rw [hf g (Prod.ext (ιi g h1) (ιi g h2))]
    · rintro (j | ⟨g, i⟩)
      · simp only [co, Sum.elim_inl]
        constructor
        · intro h
          exact tabn j.1.2 r' r hr.symm (congrArg Sigma.fst (Sum.inl.inj h))
        · intro h
          have := ιg _ _ _ h.symm
          exact tabn j.1.2 r' r hr.symm this
      · simp only [co, Sum.elim_inr, hτ]
        exact ⟨fun h => (ha g i).1 (ιi g h), fun h => (ha g i).2 (ιi g h)⟩
  have cV : Fintype.card V = 4 * t + s := by
    rw [Fintype.card_sigma, Fin.sum_univ_five]
    simp only [cG]
    simp [Fin.ext_iff]; ring
  have R : HasOn V := by
    refine ⟨K, inferInstance, τ, cl, co 0 x, co 1 y, co 2 z, ?_, ?_, fun b => rfl, ?_,
      ⟨A 0 (by decide) x fun g => (k5 g).cx, A 1 (by decide) y fun g => (k5 g).cy,
       A 2 (by decide) z fun g => (k5 g).cz,
       (B 0 1 (by decide) x y (fun g => (k5 g).xy) fun g => (k5 g).axy).1,
       (B 1 2 (by decide) y z (fun g => (k5 g).yz) fun g => (k5 g).ayz).1,
       (B 0 2 (by decide) x z (fun g => (k5 g).xz) fun g => (k5 g).axz).1,
       (B 0 1 (by decide) x y (fun g => (k5 g).xy) fun g => (k5 g).axy).2,
       (B 1 2 (by decide) y z (fun g => (k5 g).yz) fun g => (k5 g).ayz).2,
       (B 0 2 (by decide) x z (fun g => (k5 g).xz) fun g => (k5 g).axz).2⟩⟩
    · rw [cV, Fintype.card_sum, cJ, Fintype.card_sigma, Fin.sum_univ_five]
      simp only [k1, cG]
      simp [Fin.ext_iff]; ring
    · rintro (⟨g, a⟩ | a) (⟨g', a'⟩ | a') h
      · obtain ⟨q, hq⟩ := σl g a
        have h : ι g (σ g (.inl a)) = ι g' (σ g' (.inl a')) := h
        have a1 : g = g' := by
          rw [hq] at h; exact ιg g' _ ⟨g, q⟩ h.symm
        subst a1
        have := k2 g (ιi g h)
        rw [Sum.inl.inj this]
      · obtain ⟨q, hq⟩ := σl g a
        have h : ι g (σ g (.inl a)) = .inr !a' := h
        rw [hq] at h; simp [ι] at h
      · obtain ⟨q, hq⟩ := σl g' a'
        have h : Sum.inr (!a) = ι g' (σ g' (.inl a')) := h
        rw [hq] at h; simp [ι] at h
      · simpa [τ] using h
    · rintro (⟨g, a⟩ | a) h
      · exact k4 g (.inl a) (ιi g h)
      · cases a <;> simp [τ] at h
  exact R.congr (by rw [cV, Fintype.card_fin])

/-- **Arrays exist on `g + 2` symbols for every `g ≥ 5`, and on 6 symbols.** -/
theorem has_all (h4 : Has 4) (g : ℕ) (hg : 4 ≤ g) : Has g := by
  by_cases e4 : g = 4
  · subst e4; exact h4
  rcases Nat.even_or_odd g with he | ho
  · exact has_even g (by obtain ⟨r, hr⟩ := he; omega) he
  by_cases h3 : g % 3 = 0
  swap
  · refine has_coprime g (by omega) ?_
    rw [show 6 = 2 * 3 by rfl]
    exact Nat.Coprime.mul_right (Nat.coprime_two_right.2 ho)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)).symm
  obtain ⟨r, hr⟩ := ho
  have cop : ∀ n, n % 6 = 1 ∨ n % 6 = 5 → Nat.Coprime n 6 := by
    intro n hn
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec]
    rcases hn with h | h <;> rw [h] <;> rfl
  by_cases e9 : g = 9
  · subst e9; exact has_9
  by_cases e15 : g = 15
  · subst e15; exact has_15
  by_cases e21 : g = 21
  · subst e21; exact has_21
  by_cases e27 : g = 27
  · subst e27; exact has_27
  by_cases e39 : g = 39
  · subst e39
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact recursion 8 7 (by norm_num) (td_field 2 3 (by norm_num) (by norm_num)) has_8
      (has_coprime 7 (by norm_num) (by decide))
  by_cases e45 : g = 45
  · subst e45
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact recursion 9 9 (by norm_num) (td_field 3 2 (by norm_num) (by norm_num)) has_9 has_9
  by_cases e69 : g = 69
  · subst e69
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact recursion 16 5 (by norm_num) (td_field 2 4 (by norm_num) (by norm_num))
      (has_even 16 (by norm_num) (by decide)) (has_coprime 5 (by norm_num) (by decide))
  -- `g = 4 t + s` with `t`, `s` prime to 6 and `5 ≤ s ≤ t`
  have key : ∃ t s, g = 4 * t + s ∧ 5 ≤ s ∧ s ≤ t ∧ (t % 6 = 1 ∨ t % 6 = 5) ∧
      (s % 6 = 1 ∨ s % 6 = 5) := by
    -- it is enough that `t` is prime to 6, and one of four consecutive numbers is
    have : ∃ t, g ≤ 5 * t ∧ 4 * t + 5 ≤ g ∧ (t % 6 = 1 ∨ t % 6 = 5) := by
      by_cases hb : 105 ≤ g
      · have : ∃ t, g ≤ 5 * t ∧ 5 * t < g + 20 ∧ (t % 6 = 1 ∨ t % 6 = 5) := by
          have h : ∀ n, ∃ d < 4, (n + d) % 6 = 1 ∨ (n + d) % 6 = 5 := fun n => by
            have : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
            by_cases a : n % 6 = 0
            · exact ⟨1, by omega, by omega⟩
            by_cases b : n % 6 = 1
            · exact ⟨0, by omega, by omega⟩
            exact ⟨5 - n % 6, by omega, by omega⟩
          obtain ⟨d, hd, h⟩ := h ((g + 4) / 5)
          exact ⟨_, by omega, by omega, h⟩
        obtain ⟨t, a, b, c⟩ := this
        exact ⟨t, a, by omega, c⟩
      · have : ∀ g < 105, (4 < g ∧ g % 2 = 1 ∧ g % 3 = 0) ∧ (g ≠ 9 ∧ g ≠ 15 ∧ g ≠ 21) ∧
            (g ≠ 27 ∧ g ≠ 39 ∧ g ≠ 45 ∧ g ≠ 69) →
            ∃ t < 30, g ≤ 5 * t ∧ 4 * t + 5 ≤ g ∧ (t % 6 = 1 ∨ t % 6 = 5) := by decide +kernel
        obtain ⟨t, -, h⟩ := this g (by omega) ⟨⟨by omega, by omega, h3⟩, ⟨e9, e15, e21⟩,
          e27, e39, e45, e69⟩
        exact ⟨t, h⟩
    obtain ⟨t, a, b, c⟩ := this
    exact ⟨t, g - 4 * t, by omega, by omega, by omega, c, by omega⟩
  obtain ⟨t, s, rfl, h1, h2, h3, h4⟩ := key
  exact recursion t s h2 (td_coprime t (by omega) (cop t h3)) (has_coprime t (by omega) (cop t h3))
    (has_coprime s (by omega) (cop s h4))

end Three
