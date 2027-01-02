import Mathlib

/-!
# An interpolation lemma

Polynomials `A a` in one variable and `B b` in another with `A a (b) * B b (a) = c a` for most pairs.
Then every `g` is a zero of few of the `A a`, or of nearly all of them.
-/

open Finset Polynomial

namespace DesarguesGap

variable {K : Type*} [Field K] [DecidableEq K]

/-- `(e, p)` solves the equations of the points in `S` -/
structure Sol (A : K → K[X]) (c : K → K) (t s : ℕ) (S : Finset K) (e p : K[X][X]) : Prop where
  ne : e ≠ 0 ∨ p ≠ 0
  de : e.natDegree ≤ s
  dp : p.natDegree ≤ t + s
  eq : ∀ a ∈ S, e.eval (C a) * C (c a) = A a * p.eval (C a)

variable {A : K → K[X]} {c : K → K} {t s : ℕ} {S S' : Finset K} {e p e' p' : K[X][X]}

/-- a polynomial over `K[X]` with many zeros in `K` is zero -/
lemma zero_of_zeros {q : K[X][X]} (T : Finset K) (h : ∀ a ∈ T, q.eval (C a) = 0)
    (hd : q.natDegree < #T) : q = 0 := by
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q (T.image C) ?_ ?_
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    exact h a ha
  · rwa [card_image_of_injective _ C_injective]

lemma Sol.e_ne (h : Sol A c t s S e p) (hA : ∀ a ∈ S, A a ≠ 0) (hS : t + s < #S) : e ≠ 0 := by
  rintro rfl
  refine h.ne.elim (fun h => h rfl) fun hp => hp ?_
  refine zero_of_zeros S (fun a ha => ?_) (h.dp.trans_lt hS)
  have := h.eq a ha
  simp only [eval_zero, zero_mul] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (hA a ha)

/-- solutions of two sets with a large common part are proportional -/
lemma Sol.cross (h : Sol A c t s S e p) (h' : Sol A c t s S' e' p') (hA : ∀ a ∈ S, A a ≠ 0)
    (hS : t + 2 * s < #(S ∩ S')) : e * p' = e' * p := by
  rw [← sub_eq_zero]
  refine zero_of_zeros (S ∩ S') (fun a ha => ?_) ?_
  · have ha := mem_inter.1 ha
    have h1 := h.eq a ha.1
    have h2 := h'.eq a ha.2
    have : A a * (e * p' - e' * p).eval (C a) = 0 := by
      simp only [eval_sub, eval_mul]
      linear_combination e'.eval (C a) * h1 - e.eval (C a) * h2
    exact (mul_eq_zero.1 this).resolve_left (hA a ha.1)
  · refine lt_of_le_of_lt (natDegree_sub_le _ _) (lt_of_le_of_lt (max_le ?_ ?_) hS)
    · have := h.de; have := h'.dp
      exact natDegree_mul_le.trans (by omega)
    · have := h'.de; have := h.dp
      exact natDegree_mul_le.trans (by omega)

/-- any two sets have proportional solutions -/
lemma cross_all {X : Finset K} (hA : ∀ a ∈ X, A a ≠ 0)
    (hex : ∀ S ⊆ X, #S = t + 2 * s + 2 → ∃ e p, Sol A c t s S e p) :
    ∀ m S S', S ⊆ X → S' ⊆ X → #S = t + 2 * s + 2 → #S' = t + 2 * s + 2 → #(S' \ S) ≤ m →
      ∀ e p e' p', Sol A c t s S e p → Sol A c t s S' e' p' → e * p' = e' * p := by
  intro m
  induction m with
  | zero =>
    intro S S' hS hS' h1 h2 h3 e p e' p' h h'
    have : S' ⊆ S := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 (Nat.le_zero.1 h3))
    refine h.cross h' (fun a ha => hA a (hS ha)) ?_
    rw [inter_eq_right.2 this]; omega
  | succ m ih =>
    intro S S' hS hS' h1 h2 h3 e p e' p' h h'
    by_cases h0 : S' \ S = ∅
    · exact ih S S' hS hS' h1 h2 (by simp [h0]) e p e' p' h h'
    obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.1 h0
    have hc : #(S \ S') = #(S' \ S) := by
      have := card_sdiff_add_card_inter S S'
      have := card_sdiff_add_card_inter S' S
      rw [inter_comm] at this; omega
    obtain ⟨b, hb⟩ : (S \ S').Nonempty := by
      rw [← card_pos, hc]; exact card_pos.2 ⟨a, ha⟩
    have ha' := mem_sdiff.1 ha
    have hb' := mem_sdiff.1 hb
    set T := insert b (S'.erase a) with hT
    have hbe : b ∉ S'.erase a := fun h => hb'.2 (mem_of_mem_erase h)
    have cT : #T = t + 2 * s + 2 := by
      rw [hT, card_insert_of_notMem hbe, card_erase_of_mem ha'.1]; omega
    have hTX : T ⊆ X := insert_subset (hS hb'.1) ((erase_subset _ _).trans hS')
    obtain ⟨f, q, hf⟩ := hex T hTX cT
    have k1 : e * q = f * p := by
      refine ih S T hS hTX h1 cT ?_ e p f q h hf
      have : T \ S ⊆ (S' \ S).erase a := by
        intro x hx
        simp only [hT, mem_sdiff, mem_insert, mem_erase] at hx ⊢
        rcases hx with ⟨rfl | h, h'⟩
        · exact absurd hb'.1 h'
        · exact ⟨h.1, h.2, h'⟩
      have := card_le_card this
      rw [card_erase_of_mem ha] at this; omega
    have k2 : f * p' = e' * q := by
      refine hf.cross h' (fun a ha => hA a (hTX ha)) ?_
      have : S'.erase a ⊆ T ∩ S' := subset_inter (subset_insert _ _) (erase_subset _ _)
      have := card_le_card this
      rw [card_erase_of_mem ha'.1] at this; omega
    have hf0 := hf.e_ne (fun a ha => hA a (hTX ha)) (by omega)
    have : f * (e * p' - e' * p) = 0 := by linear_combination e * k2 + e' * k1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hf0)

/-- one solution violates few equations of the whole set -/
lemma Sol.few {X : Finset K} (hA : ∀ a ∈ X, A a ≠ 0)
    (hex : ∀ S ⊆ X, #S = t + 2 * s + 2 → ∃ e p, Sol A c t s S e p) (hS : S ⊆ X)
    (cS : #S = t + 2 * s + 2) (h : Sol A c t s S e p) :
    #{a ∈ X | e.eval (C a) * C (c a) ≠ A a * p.eval (C a)} ≤ s := by
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hT, cT⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
  have hTX : T ⊆ X := hT.trans (filter_subset _ _)
  obtain ⟨S', h1, h2, h3⟩ := exists_subsuperset_card_eq hTX (n := t + 2 * s + 2) (by omega)
    (cS ▸ card_le_card hS)
  obtain ⟨e', p', h'⟩ := hex S' h2 h3
  have hc := cross_all hA hex _ S S' hS h2 cS h3 le_rfl e p e' p' h h'
  have he' := h'.e_ne (fun a ha => hA a (h2 ha)) (by omega)
  refine he' (zero_of_zeros T (fun a ha => ?_) (by have := h'.de; omega))
  have v := (mem_filter.1 (hT ha)).2
  have h2 := h'.eq a (h1 ha)
  have hc := congrArg (eval (C a)) hc
  simp only [eval_mul] at hc
  have : e'.eval (C a) * (e.eval (C a) * C (c a) - A a * p.eval (C a)) = 0 := by
    linear_combination e.eval (C a) * h2 + A a * hc
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 v)

/-- divide by common powers of a prime -/
lemma Sol.primitive (g : K) : ∀ n, ∀ e p : K[X][X], Sol A c t s S e p →
    (∃ j, (e.coeff j ≠ 0 ∧ (e.coeff j).natDegree ≤ n) ∨ (p.coeff j ≠ 0 ∧ (p.coeff j).natDegree ≤ n)) →
    ∃ e' p', Sol A c t s S e' p' ∧
      (e'.map (evalRingHom g) ≠ 0 ∨ p'.map (evalRingHom g) ≠ 0) := by
  intro n
  induction n with
  | zero =>
    intro e p h ⟨j, hj⟩
    refine ⟨e, p, h, ?_⟩
    rcases hj with ⟨h0, hd⟩ | ⟨h0, hd⟩
    · left; intro hz
      have := congrArg (fun q => q.coeff j) hz
      rw [eq_C_of_natDegree_le_zero hd] at h0
      simp only [coeff_map, coeff_zero] at this
      rw [eq_C_of_natDegree_le_zero hd] at this
      simp only [coe_evalRingHom, eval_C] at this
      exact h0 (by rw [this, C_0])
    · right; intro hz
      have := congrArg (fun q => q.coeff j) hz
      rw [eq_C_of_natDegree_le_zero hd] at h0
      simp only [coeff_map, coeff_zero] at this
      rw [eq_C_of_natDegree_le_zero hd] at this
      simp only [coe_evalRingHom, eval_C] at this
      exact h0 (by rw [this, C_0])
  | succ n ih =>
    intro e p h ⟨j, hj⟩
    by_cases hz : e.map (evalRingHom g) ≠ 0 ∨ p.map (evalRingHom g) ≠ 0
    · exact ⟨e, p, h, hz⟩
    push Not at hz
    have hπ : (X - C g : K[X]) ≠ 0 := X_sub_C_ne_zero g
    have key : ∀ q : K[X][X], q.map (evalRingHom g) = 0 → ∃ q', q = C (X - C g) * q' := by
      intro q hq
      rw [← dvd_def, C_dvd_iff_dvd_coeff]
      intro i
      rw [dvd_iff_isRoot, IsRoot.def]
      have := congrArg (fun q => q.coeff i) hq
      simpa [coeff_map] using this
    obtain ⟨e', rfl⟩ := key e hz.1
    obtain ⟨p', rfl⟩ := key p hz.2
    have hC : (C (X - C g) : K[X][X]) ≠ 0 := C_ne_zero.2 hπ
    have hs : Sol A c t s S e' p' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact h.ne.imp (fun h h' => h (by rw [h', mul_zero])) (fun h h' => h (by rw [h', mul_zero]))
      · have := h.de; rwa [natDegree_C_mul hπ] at this
      · have := h.dp; rwa [natDegree_C_mul hπ] at this
      · intro a ha
        have := h.eq a ha
        simp only [eval_mul, eval_C] at this
        exact mul_left_cancel₀ hπ (by linear_combination this)
    refine ih e' p' hs ⟨j, hj.imp ?_ ?_⟩ <;>
    · rintro ⟨h0, hd⟩
      rw [coeff_C_mul] at h0 hd
      have h1 := right_ne_zero_of_mul h0
      rw [natDegree_mul hπ h1, natDegree_X_sub_C] at hd
      exact ⟨h1, by omega⟩

/-- the matrix of the equations -/
noncomputable def MM (A : K → K[X]) (c : K → K) (t s : ℕ) (σ : Fin (s + 1) ⊕ Fin (t + s + 1) → K) :
    Matrix (Fin (s + 1) ⊕ Fin (t + s + 1)) (Fin (s + 1) ⊕ Fin (t + s + 1)) K[X] :=
  fun i j => Sum.elim (fun j : Fin (s + 1) => C (c (σ i) * σ i ^ (j : ℕ)))
    (fun j : Fin (t + s + 1) => - A (σ i) * C (σ i ^ (j : ℕ))) j

omit [DecidableEq K] in
lemma MM_deg (σ : Fin (s + 1) ⊕ Fin (t + s + 1) → K) (hA : ∀ i, (A (σ i)).natDegree ≤ t) :
    (MM A c t s σ).det.natDegree ≤ (t + s + 1) * t := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun τ _ => ?_
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  rw [Fintype.sum_sum_type]
  have h1 : ∀ j : Fin (s + 1), (MM A c t s σ (τ (Sum.inl j)) (Sum.inl j)).natDegree = 0 := by
    intro j; simp only [MM, Sum.elim_inl, natDegree_C]
  have h2 : ∀ j : Fin (t + s + 1), (MM A c t s σ (τ (Sum.inr j)) (Sum.inr j)).natDegree ≤ t := by
    intro j; simp only [MM, Sum.elim_inr]
    refine (natDegree_mul_C_le _ _).trans ?_
    rw [natDegree_neg]; exact hA _
  rw [sum_eq_zero fun j _ => h1 j, zero_add]
  refine (sum_le_sum fun j _ => h2 j).trans ?_
  simp

/-- a kernel vector gives a solution -/
lemma sol_of_ker (σ : Fin (s + 1) ⊕ Fin (t + s + 1) ≃ S) (h : (MM A c t s fun i => σ i).det = 0) :
    ∃ e p, Sol A c t s S e p := by
  obtain ⟨v, hv, hM⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨∑ j : Fin (s + 1), C (v (Sum.inl j)) * X ^ (j : ℕ),
    ∑ j : Fin (t + s + 1), C (v (Sum.inr j)) * X ^ (j : ℕ), ?_, ?_, ?_, ?_⟩
  · by_contra hz
    push Not at hz
    refine hv (funext fun i => ?_)
    rcases i with i | i
    · have := congrArg (fun q => q.coeff (i : ℕ)) hz.1
      simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this
    · have := congrArg (fun q => q.coeff (i : ℕ)) hz.2
      simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := j.2; omega
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := j.2; omega
  · intro a ha
    have h := congrFun hM (σ.symm ⟨a, ha⟩)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, MM, Sum.elim_inl, Sum.elim_inr,
      Equiv.apply_symm_apply, Pi.zero_apply] at h
    rw [eval_finsetSum, eval_finsetSum, sum_mul, mul_sum, ← sub_eq_zero, ← h, sub_eq_add_neg,
      ← sum_neg_distrib]
    congr 1 <;> refine sum_congr rfl fun j _ => ?_ <;>
      simp only [eval_mul, eval_C, eval_pow, eval_X, C_mul, C_pow] <;> ring

/-- with few failures at `b` the determinant vanishes at `b` -/
lemma det_zero (σ : Fin (s + 1) ⊕ Fin (t + s + 1) ≃ S) {b : K} {B : K[X]} (hB : B.natDegree ≤ t)
    (hf : #{a ∈ S | (A a).eval b * B.eval a ≠ c a} ≤ s) :
    (MM A c t s fun i => σ i).det.eval b = 0 := by
  rw [← coe_evalRingHom, RingHom.map_det]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ?_
  set T := S.filter fun a => (A a).eval b * B.eval a ≠ c a
  set e : K[X] := ∏ a ∈ T, (X - C a) with he
  have hm : e.Monic := monic_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hd : e.natDegree ≤ s := by
    rw [he, natDegree_prod_of_monic _ _ fun a _ => monic_X_sub_C a]; simpa using hf
  have hd' : (e * B).natDegree ≤ t + s := natDegree_mul_le.trans (by omega)
  refine ⟨Sum.elim (fun j => e.coeff j) (fun j => (e * B).coeff j), ?_, ?_⟩
  · intro h0
    have := congrFun h0 (Sum.inl ⟨e.natDegree, by omega⟩)
    simp only [Sum.elim_inl, Pi.zero_apply] at this
    exact one_ne_zero (hm.symm.trans this)
  · funext i
    have k1 : ∑ j : Fin (s + 1), e.coeff j * (σ i : K) ^ (j : ℕ) = e.eval (σ i : K) := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_range]
    have k2 : ∑ j : Fin (t + s + 1), (e * B).coeff j * (σ i : K) ^ (j : ℕ) = (e * B).eval (σ i : K) := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd'), Finset.sum_range]
    have k3 : c (σ i) * e.eval (σ i : K) = (A (σ i)).eval b * (e * B).eval (σ i : K) := by
      by_cases hT : (σ i : K) ∈ T
      · have : e.eval (σ i : K) = 0 := by
          rw [he, eval_prod]; exact prod_eq_zero hT (by simp)
        rw [eval_mul, this]; ring
      · have : (A (σ i)).eval b * B.eval (σ i : K) = c (σ i) := by
          by_contra hh; exact hT (mem_filter.2 ⟨(σ i).2, hh⟩)
        rw [eval_mul, ← this]; ring
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, RingHom.mapMatrix_apply,
      Matrix.map_apply, MM, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, coe_evalRingHom, eval_C,
      eval_mul, eval_neg]
    have k1' := congrArg (fun z => c (σ i) * z) k1
    have k2' := congrArg (fun z => (A (σ i)).eval b * z) k2
    simp only [mul_sum] at k1' k2'
    have : ∀ x y z w : K, x = z → y = -w → z = w → x + y = 0 := by rintro x y z w rfl rfl rfl; ring
    refine this _ _ _ _ ?_ ?_ k3
    · rw [← k1']; exact sum_congr rfl fun j _ => by ring
    · rw [← k2', ← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring

/-- **The interpolation lemma.** -/
theorem interp {X Y : Finset K} {B : K → K[X]} {f : ℕ}
    (hA : ∀ a ∈ X, A a ≠ 0) (dA : ∀ a ∈ X, (A a).natDegree ≤ t) (dB : ∀ b ∈ Y, (B b).natDegree ≤ t)
    (hf : ∀ a ∈ X, #{b ∈ Y | (A a).eval b * (B b).eval a ≠ c a} ≤ f)
    (hX : t + 2 * s + 2 ≤ #X)
    (hY : (t + 2 * s + 2) * f + (s + 1) * ((t + s + 1) * t) < (s + 1) * #Y) (g : K)
    (hc : ∀ a ∈ X, c a ≠ 0) :
    #{a ∈ X | (A a).eval g = 0} ≤ 2 * s ∨ #X ≤ #{a ∈ X | (A a).eval g = 0} + (t + 2 * s) := by
  have hex : ∀ S ⊆ X, #S = t + 2 * s + 2 → ∃ e p, Sol A c t s S e p := by
    intro S hS cS
    have σ : Fin (s + 1) ⊕ Fin (t + s + 1) ≃ S :=
      Fintype.equivOfCardEq (by simp [cS]; omega)
    refine sol_of_ker σ ?_
    set Z := Y.filter fun b => #{a ∈ S | (A a).eval b * (B b).eval a ≠ c a} ≤ s with hZ
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Z
      (fun b hb => det_zero σ (dB b (mem_filter.1 hb).1) (mem_filter.1 hb).2) ?_
    refine lt_of_le_of_lt (MM_deg _ fun i => dA _ (hS (σ i).2)) ?_
    have h1 : ∑ b ∈ Y, #{a ∈ S | (A a).eval b * (B b).eval a ≠ c a} ≤ (t + 2 * s + 2) * f := by
      simp_rw [card_filter]
      rw [sum_comm, ← cS]
      simp_rw [← card_filter]
      refine (sum_le_sum fun a ha => hf a (hS ha)).trans ?_
      simp
    have h2 : (s + 1) * #(Y \ Z) ≤ ∑ b ∈ Y, #{a ∈ S | (A a).eval b * (B b).eval a ≠ c a} := by
      refine le_trans ?_ (sum_le_sum_of_subset (sdiff_subset (s := Y) (t := Z)))
      rw [mul_comm, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun b hb => ?_
      have hb := mem_sdiff.1 hb
      by_contra hh
      exact hb.2 (mem_filter.2 ⟨hb.1, by omega⟩)
    have h3 : #(Y \ Z) + #Z = #Y := card_sdiff_add_card_eq_card (filter_subset _ _)
    by_contra hh
    push Not at hh
    have := Nat.mul_le_mul_left (s + 1) hh
    nlinarith
  obtain ⟨S, hS, cS⟩ := exists_subset_card_eq hX
  obtain ⟨e₀, p₀, h₀⟩ := hex S hS cS
  have hcf : ∃ j, e₀.coeff j ≠ 0 :=
    ⟨e₀.natDegree, fun hh => h₀.e_ne (fun a ha => hA a (hS ha)) (by omega)
      (leadingCoeff_eq_zero.1 hh)⟩
  obtain ⟨j, hj⟩ := hcf
  obtain ⟨e, p, h, hne⟩ := Sol.primitive g _ e₀ p₀ h₀ ⟨j, Or.inl ⟨hj, le_rfl⟩⟩
  have few := h.few hA hex hS cS
  set V := X.filter fun a => e.eval (C a) * C (c a) ≠ A a * p.eval (C a)
  have key : ∀ a ∈ X, a ∉ V → (e.map (evalRingHom g)).eval a * c a =
      (A a).eval g * (p.map (evalRingHom g)).eval a := by
    intro a ha hV
    have h1 : e.eval (C a) * C (c a) = A a * p.eval (C a) := by
      by_contra hh; exact hV (mem_filter.2 ⟨ha, hh⟩)
    have h2 := congrArg (eval g) h1
    have h3 : ∀ q : K[X][X], (q.map (evalRingHom g)).eval a = (q.eval (C a)).eval g := by
      intro q
      have := Polynomial.eval_map_apply (f := evalRingHom g) (p := q) (C a)
      simpa using this
    rw [h3, h3]; simpa using h2
  have roots : ∀ (q : K[X]) (d : ℕ), q ≠ 0 → q.natDegree ≤ d → #{a ∈ X | q.eval a = 0} ≤ d := by
    intro q d h0 hd
    by_contra hh
    push Not at hh
    exact h0 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q _
      (fun a ha => (mem_filter.1 ha).2) (lt_of_le_of_lt hd hh))
  by_cases he : e.map (evalRingHom g) = 0
  · right
    have hp := hne.resolve_left (fun h => h he)
    have r := roots _ (t + s) hp (natDegree_map_le.trans h.dp)
    have : X ⊆ ({a ∈ X | (A a).eval g = 0} ∪ V) ∪ {a ∈ X | (p.map (evalRingHom g)).eval a = 0} := by
      intro a ha
      by_cases hV : a ∈ V
      · exact mem_union_left _ (mem_union_right _ hV)
      have := key a ha hV
      rw [he, eval_zero, zero_mul] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨ha, h⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨ha, h⟩)
    have := (card_le_card this).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  · left
    have r := roots _ s he (natDegree_map_le.trans h.de)
    have : ({a ∈ X | (A a).eval g = 0} : Finset K) ⊆ V ∪ {a ∈ X | (e.map (evalRingHom g)).eval a = 0} := by
      intro a ha
      have ha := mem_filter.1 ha
      by_cases hV : a ∈ V
      · exact mem_union_left _ hV
      have := key a ha.1 hV
      rw [ha.2, zero_mul] at this
      exact mem_union_right _ (mem_filter.2 ⟨ha.1, (mul_eq_zero.1 this).resolve_right (hc a ha.1)⟩)
    have := (card_le_card this).trans (card_union_le _ _)
    omega

end DesarguesGap
