import Homology

/-!
# A gap in Desargues' theorem

If a single Desargues configuration (with the centre off the axis) fails to close in a finite
projective plane of order `n`, then at least `n² (n - 1)⁶ (n + 1) / 8` of them fail, out of
`n³ (n² + n + 1) (n + 1) (n - 1)⁵`.
-/

set_option linter.unusedSectionVars false

open Finset Classical Configuration Configuration.ProjectivePlane

namespace DesarguesGap

/-- a set of points off `l` that is closed under lines and has more than `n` points is everything
off `l` -/
lemma closed_all {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]
    (T : P → Prop) (l : L) (hT : ∀ p, T p → p ∉ l)
    (hc : ∀ p q r, T p → T q → p ≠ q → r ∈ jn L p q → r ∉ l → T r)
    (hn : order P L < #{p : P | T p}) (h3 : 3 ≤ order P L) : ∀ q, q ∉ l → T q := by
  have h1 : 1 < #{p : P | T p} := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h1
  have ha : T a := by simpa using ha
  have hb : T b := by simpa using hb
  set c := jn L a b with hcd
  have hcl : c ≠ l := nel (jl hab) (hT a ha)
  have hcT : ∀ p ∈ c, p ∉ l → T p := fun p hp hl => hc a b p ha hb hab hp hl
  obtain ⟨p, hp, hpc⟩ : ∃ p, T p ∧ p ∉ c := by
    by_contra h
    push Not at h
    have h2 : #{p : P | T p} ≤ #{p : P | p ∈ c ∧ p ∉ l} := card_le_card fun p hp => by
      have hp : T p := by simpa using hp
      simpa using ⟨h p hp, hT p hp⟩
    rw [card_off hcl] at h2; omega
  have hpa : p ≠ a := fun e => hpc (e ▸ jl hab)
  have hk : jn L p a ≠ l := nel (jl hpa) (hT p hp)
  obtain ⟨p2, h2, h2p, h2a⟩ : ∃ r, r ∈ ({r : P | r ∈ jn L p a ∧ r ∉ l} : Finset P) ∧ r ≠ p ∧ r ≠ a := by
    have h4 := card_off (P := P) hk
    by_contra h
    push Not at h
    have h5 : ({r : P | r ∈ jn L p a ∧ r ∉ l} : Finset P) ⊆ {p, a} := fun r hr => by
      by_cases e : r = p
      · simp [e]
      · simp [h r hr e]
    have h6 := card_le_card h5
    have h7 := card_le_two (a := p) (b := a)
    omega
  have h2 : p2 ∈ jn L p a ∧ p2 ∉ l := by simpa using h2
  have hp2 : T p2 := hc p a p2 hp ha hpa h2.1 h2.2
  have hp2c : p2 ∉ c := fun h =>
    hpc (leq h2a h2.1 (jr hpa) h (jl hab) ▸ jl hpa)
  intro q hq
  by_cases hqc : q ∈ c
  · exact hcT q hqc hq
  have key : ∀ r, T r → r ∉ c → r = q ∨ T q ∨ (r ≠ q ∧ mt P c l ∈ jn L r q) := by
    intro r hr hrc
    by_cases e : r = q
    · exact Or.inl e
    have n1 : c ≠ jn L r q := (nel (jl e) hrc).symm
    have s1 := ml (P := P) n1
    have s2 := mr (P := P) n1
    by_cases h : mt P c (jn L r q) ∈ l
    · exact Or.inr (Or.inr ⟨e, by rw [meq hcl s1 h]; exact s2⟩)
    · have s3 : r ≠ mt P c (jn L r q) := fun h' => hrc (h' ▸ s1)
      refine Or.inr (Or.inl (hc r _ q hr (hcT _ s1 h) s3 ?_ hq))
      rw [jeq s3 (jl e) s2]; exact jr e
  rcases key p hp hpc with h | h | ⟨h, h'⟩
  · exact h ▸ hp
  · exact h
  rcases key p2 hp2 hp2c with k | k | ⟨k, k'⟩
  · exact k ▸ hp2
  · exact k
  exfalso
  have n2 : q ≠ mt P c l := fun e => hq (e ▸ mr hcl)
  have e1 : jn L p q = jn L p2 q := leq n2 (jr h) h' (jr k) k'
  have e2 : jn L p q = jn L p a := leq h2p.symm (jl h) (e1 ▸ jl k) (jl hpa) h2.1
  have n3 : a ≠ mt P c l := fun e => hT a ha (e ▸ mr hcl)
  have e3 : jn L p a = c := leq n3 (jr hpa) (e2 ▸ h') (jl hab) (ml hcl)
  exact hpc (e3 ▸ jl hpa)

variable {P L : Type*} [Membership P L] [ProjectivePlane P L] [Fintype P] [Fintype L]

/-- every homology with centre `C` and axis `l` that could exist does -/
def Tr (C : P) (l : L) : Prop := ∀ A A', Val C l A A' → ∃ φ, Hm C l φ ∧ φ A = A'

/-- collineations move such pairs around -/
lemma Tr.map {C C2 : P} {l l2 : L} {φ : Equiv.Perm P} (h : Tr C2 l2) (hφ : Col L φ)
    (hl : ∀ p, p ∈ l2 ↔ φ p ∈ l) (hC : φ C2 = C) : Tr C l := by
  intro A A' v
  have i1 : φ⁻¹ C = C2 := by rw [← hC]; simp
  have hv : Val C2 l2 (φ⁻¹ A) (φ⁻¹ A') := by
    have n1 : C2 ≠ φ⁻¹ A := fun e => v.AC (by rw [← hC, e]; simp)
    refine ⟨fun h => v.nC (hC ▸ (hl _).1 h), fun h => v.nA (by simpa using (hl _).1 h),
      fun h => v.nA' (by simpa using (hl _).1 h), n1,
      fun e => v.AC' (by rw [← hC, e]; simp), ?_⟩
    obtain ⟨k, hk⟩ := hφ.iff (jn L C2 (φ⁻¹ A))
    have k1 : C ∈ k := hC ▸ (hk _).1 (jl n1)
    have k2 : A ∈ k := by simpa using (hk _).1 (jr n1)
    have k3 : jn L C A = k := jeq v.AC k1 k2
    exact (hk _).2 (by rw [← k3]; simpa using v.col)
  obtain ⟨ψ, hψ, e⟩ := h _ _ hv
  refine ⟨φ * ψ * φ⁻¹, ⟨(hφ.mul hψ.col).mul hφ.inv, fun p hp => ?_, fun m hm p hp => ?_⟩, ?_⟩
  · have : φ⁻¹ p ∈ l2 := (hl _).2 (by simpa using hp)
    simp only [Equiv.Perm.mul_apply]
    rw [hψ.ax _ this]; simp
  · obtain ⟨k, hk⟩ := hφ.inv.iff m
    have k1 := hψ.ce k (i1 ▸ (hk _).1 hm) _ ((hk _).1 hp)
    rw [hk]
    simpa using k1
  · simp only [Equiv.Perm.mul_apply]
    rw [e]; simp

lemma Tr.points {C C1 C2 : P} {l : L} (h1 : Tr C1 l) (h2 : Tr C2 l) (n1 : C1 ∉ l) (n2 : C2 ∉ l)
    (h : C1 ≠ C2) (hC : C ∈ jn L C1 C2) (hl : C ∉ l) : Tr C l := by
  by_cases e : C1 = C
  · exact e ▸ h1
  obtain ⟨φ, hφ, e⟩ := h1 C2 C ⟨n1, n2, hl, h, e, hC⟩
  exact h2.map hφ.col hφ.ax' e

lemma Tr.lines {C : P} {l l1 l2 : L} (h1 : Tr C l1) (h2 : Tr C l2) (n1 : C ∉ l1) (n2 : C ∉ l2)
    (h : l1 ≠ l2) (hC : mt P l1 l2 ∈ l) (hl : C ∉ l) : Tr C l := by
  by_cases e : l = l1
  · exact e ▸ h1
  set z := mt P l1 l2 with hz
  have z1 : z ∈ l1 := ml h
  have z2 : z ∈ l2 := mr h
  obtain ⟨A, hA, hAz⟩ := exists_two l2 z
  have hCA : C ≠ A := (nep hA n2).symm
  have n3 : jn L C A ≠ l := nel (jl hCA) hl
  have a1 := ml (P := P) n3
  have a2 := mr (P := P) n3
  set A' := mt P (jn L C A) l
  have hz' : z ∉ jn L C A := fun hc => n2 (leq hAz hA z2 (jr hCA) hc ▸ jl hCA)
  have v : Val C l1 A A' := ⟨n1, fun hc => hAz (peq h hc hA z1 z2),
    fun hc => hz' (peq e a2 hc hC z1 ▸ a1), hCA, (nep a2 hl).symm, a1⟩
  obtain ⟨φ, hφ, e1⟩ := h1 A A' v
  obtain ⟨k, hk⟩ := hφ.col.iff l2
  have k1 : z ∈ k := by
    have := (hk z).1 z2
    rwa [hφ.ax z z1] at this
  have k2 : A' ∈ k := e1 ▸ (hk A).1 hA
  have e2 : k = l := leq (fun e => hz' (by rw [e]; exact a1)) k1 k2 hC a2
  exact h2.map hφ.col (e2 ▸ hk) (hφ.cen n1)

/-! ### Counting -/

lemma card_val {C A : P} {l : L} (hC : C ∉ l) (hA : A ∉ l) (hCA : C ≠ A) :
    #{A' : P | Val C l A A'} = order P L - 1 := by
  have h1 : ({A' : P | Val C l A A'} : Finset P) =
      ({p : P | p ∈ jn L C A ∧ p ∉ l} : Finset P).erase C := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    exact ⟨fun h => ⟨h.AC'.symm, h.col, h.nA'⟩, fun h => ⟨hC, hA, h.2.2, hCA, h.1.symm, h.2.1⟩⟩
  rw [h1, card_erase_of_mem (by simpa using ⟨jl hCA, hC⟩), card_off (nel (jl hCA) hC)]

/-- one missing homology gives many failures -/
lemma card_fail_of_not_Tr {C : P} {l : L} (hC : C ∉ l) (h : ¬ Tr C l) :
    (order P L ^ 2 - 1) * (order P L - 1) ^ 3 ≤
      8 * #{t : P × P × P × P | Fail C l t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  set n := order P L with hn
  let H : Finset (Equiv.Perm P) := {φ | Hm C l φ}
  have hH : ∀ φ, φ ∈ H ↔ Hm C l φ := fun φ => by simp [H]
  have horb : ∀ A, A ∉ l → C ≠ A → #(H.image fun φ => φ A) = #H := fun A h1 h2 =>
    card_image_of_injOn fun φ hφ ψ hψ e => ((hH _).1 hφ).ext ((hH _).1 hψ) hC h1 h2 e
  have hsub : ∀ A, A ∉ l → C ≠ A →
      (H.image fun φ => φ A) ⊆ ({A' : P | Val C l A A'} : Finset P) := fun A h1 h2 p hp => by
    obtain ⟨φ, hφ, rfl⟩ := mem_image.1 hp
    exact mem_filter.2 ⟨mem_univ _, ((hH _).1 hφ).val hC h1 h2⟩
  have hHn : 2 * #H ≤ n - 1 := by
    unfold Tr at h
    push Not at h
    obtain ⟨A, A', v, hno⟩ := h
    have hd : Disjoint (H.image fun φ => φ A) (H.image fun φ => φ A') := by
      rw [disjoint_left]
      intro p h1 h2
      obtain ⟨φ, hφ, e1⟩ := mem_image.1 h1
      obtain ⟨ψ, hψ, e2⟩ := mem_image.1 h2
      refine hno (ψ⁻¹ * φ) (((hH _).1 hψ).inv.mul ((hH _).1 hφ)) ?_
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]; exact e1.trans e2.symm
    have h1 : (H.image fun φ => φ A) ∪ (H.image fun φ => φ A') ⊆
        ({p : P | Val C l A p} : Finset P) := by
      refine union_subset (hsub A v.nA v.AC) fun p hp => ?_
      have h2 := (mem_filter.1 (hsub A' v.nA' v.AC' hp)).2
      exact mem_filter.2 ⟨mem_univ _, v.nC, v.nA, h2.nA', v.AC, h2.AC', v.eq ▸ h2.col⟩
    have h2 := card_le_card h1
    rw [card_union_of_disjoint hd, horb A v.nA v.AC, horb A' v.nA' v.AC',
      card_val v.nC v.nA v.AC] at h2
    omega
  -- pairs `A`, `A'` without a homology
  let N : Finset (P × P) := {p | Val C l p.1 p.2 ∧ ¬ ∃ φ, Hm C l φ ∧ φ p.1 = p.2}
  have hS : #{A : P | A ∉ l ∧ C ≠ A} = n ^ 2 - 1 := by
    have h1 : ({A : P | A ∉ l ∧ C ≠ A} : Finset P) = (({p : P | p ∈ l} : Finset P)ᶜ).erase C := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_erase, mem_compl]
      exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
    rw [h1, card_erase_of_mem (by simpa using hC), card_compl, card_on, card_points P L, ← hn]
    omega
  have hN : (n ^ 2 - 1) * (n - 1) ≤ 2 * #N := by
    have h1 : #N = ∑ A : P, #{A' : P | (A, A') ∈ N} := by
      rw [← card_sigma]
      refine card_bij' (fun p _ => ⟨p.1, p.2⟩) (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp; simpa using hp
      · intro p hp; simpa using hp
      · intro p _; rfl
      · intro p _; rfl
    have h2 : ∀ A ∈ ({A : P | A ∉ l ∧ C ≠ A} : Finset P), n - 1 ≤ 2 * #{A' : P | (A, A') ∈ N} := by
      intro A hA
      obtain ⟨a1, a2⟩ := (mem_filter.1 hA).2
      have h3 : ({A' : P | Val C l A A'} : Finset P) \ (H.image fun φ => φ A) ⊆
          ({A' : P | (A, A') ∈ N} : Finset P) := by
        intro p hp
        obtain ⟨p1, p2⟩ := mem_sdiff.1 hp
        refine mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 p1).2, ?_⟩⟩
        rintro ⟨φ, hφ, e⟩
        exact p2 (mem_image.2 ⟨φ, (hH _).2 hφ, e⟩)
      have h4 := card_le_card h3
      rw [card_sdiff_of_subset (hsub A a1 a2), horb A a1 a2, card_val hC a1 a2] at h4
      omega
    have h3 := sum_le_sum h2
    rw [sum_const, smul_eq_mul, hS, ← mul_sum] at h3
    rw [h1]
    exact h3.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))
  have hF : (n - 1) ^ 2 * #N ≤ 4 * #{t : P × P × P × P | Fail C l t.1 t.2.1 t.2.2.1 t.2.2.2} := by
    have h1 : ∀ p ∈ N, (n - 1) ^ 2 ≤ 4 * #{q : P × P | Fail C l p.1 p.2 q.1 q.2} := by
      intro p hp
      obtain ⟨v, hno⟩ := (mem_filter.1 hp).2
      refine gap_one ?_
      by_contra hc
      push Not at hc
      exact hno (exists_homology v hc)
    have h2 := sum_le_sum h1
    rw [sum_const, smul_eq_mul, ← mul_sum, ← card_sigma, mul_comm] at h2
    refine h2.trans (Nat.mul_le_mul_left _ ?_)
    refine card_le_card_of_injOn (fun t => (t.1.1, t.1.2, t.2.1, t.2.2)) (fun t ht => ?_) ?_
    · have := (mem_filter.1 (mem_sigma.1 ht).2).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this⟩)
    · rintro ⟨⟨a, b⟩, c, d⟩ _ ⟨⟨a', b'⟩, c', d'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
  calc (n ^ 2 - 1) * (n - 1) ^ 3 = (n - 1) ^ 2 * ((n ^ 2 - 1) * (n - 1)) := by ring
    _ ≤ (n - 1) ^ 2 * (2 * #N) := Nat.mul_le_mul_left _ hN
    _ = 2 * ((n - 1) ^ 2 * #N) := by ring
    _ ≤ 2 * (4 * _) := Nat.mul_le_mul_left _ hF
    _ = _ := by ring

/-- **A gap in Desargues' theorem.** In a finite projective plane of order `n`, either every
Desargues configuration with centre off the axis closes, or at least
`n² (n - 1)⁶ (n + 1) / 8` of them fail. -/
theorem desargues_gap (h : ∃ (C : P) (l : L) (A A' X Y : P), Fail C l A A' X Y) :
    order P L ^ 2 * (order P L - 1) ^ 6 * (order P L + 1) ≤
      8 * #{t : (P × L) × P × P × P × P | Fail t.1.1 t.1.2 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2} := by
  obtain ⟨C0, l0, A0, A0', X0, Y0, hF⟩ := h
  have v := hF.1
  have hnT : ¬ Tr C0 l0 := fun h => by
    obtain ⟨φ, hφ, e⟩ := h _ _ v
    exact hφ.not_fail e hF
  set n := order P L with hn
  have hn1 : 1 < n := one_lt_order P L
  have hn3 : 3 ≤ n := by
    by_contra hc
    refine hnT fun A A' v' => ⟨1, ⟨fun m => ⟨m, fun p hp => hp⟩, fun _ _ => rfl, fun _ _ _ hp => hp⟩, ?_⟩
    have h1 := card_val v'.nC v'.nA v'.AC
    have h2 : #{p : P | Val C0 l0 A p} ≤ 1 := by omega
    exact card_le_one.1 h2 A (mem_filter.2 ⟨mem_univ _, v'.nC, v'.nA, v'.nA, v'.AC, v'.AC, jr v'.AC⟩)
      A' (mem_filter.2 ⟨mem_univ _, v'⟩)
  -- axes with few centres
  let good : L → Prop := fun l => ∀ C, C ∉ l → Tr C l
  have hgood : ∀ l, ¬ good l → #{C : P | C ∉ l ∧ Tr C l} ≤ n := by
    intro l hl
    by_contra hc
    refine hl (closed_all (fun C => C ∉ l ∧ Tr C l) l (fun _ h => h.1) ?_
      (lt_of_lt_of_le (not_le.1 hc) (le_of_eq (by congr))) hn3 · · |>.2)
    intro p q r hp hq hpq hr hrl
    exact ⟨hrl, hp.2.points hq.2 hp.1 hq.1 hpq hr hrl⟩
  have hpl : ∀ l : L, #{C : P | C ∉ l} = n ^ 2 := by
    intro l
    have : ({C : P | C ∉ l} : Finset P) = ({p : P | p ∈ l} : Finset P)ᶜ := by ext p; simp
    rw [this, card_compl, card_on, card_points P L, ← hn]; omega
  have hbad : n ^ 2 - n ≤ #{l : L | ¬ good l} := by
    by_contra hc
    have h1 : #{l : L | C0 ∉ l} = n ^ 2 := by
      have h2 : ({l : L | C0 ∉ l} : Finset L) = ({l : L | C0 ∈ l} : Finset L)ᶜ := by ext p; simp
      have h3 : #{l : L | C0 ∈ l} = n + 1 := by
        rw [hn, ← lineCount_eq (L := L) C0, lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [h2, card_compl, h3, card_lines P L, ← hn]; omega
    have h2 : n < #{l : L | C0 ∉ l ∧ Tr C0 l} := by
      have h3 : ({l : L | C0 ∉ l} : Finset L) ⊆ ({l : L | C0 ∉ l ∧ Tr C0 l} : Finset L) ∪
          ({l : L | ¬ good l} : Finset L) := by
        intro l hl
        have hl : C0 ∉ l := by simpa using hl
        by_cases hg : good l
        · exact mem_union_left _ (by simpa using ⟨hl, hg C0 hl⟩)
        · exact mem_union_right _ (by simpa using hg)
      have h4 := (card_le_card h3).trans (card_union_le _ _)
      have h5 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
      omega
    have key := closed_all (P := Dual L) (L := Dual P) (show L → Prop from fun l => C0 ∉ l ∧ Tr C0 l) C0
      (fun _ h => h.1) ?_ (by rw [Dual.order]; exact lt_of_lt_of_le h2 (le_of_eq (by congr))) (by rw [Dual.order]; exact hn3) l0 v.nC
    · exact hnT key.2
    · have h6 : ∀ p q r : L, (C0 ∉ p ∧ Tr C0 p) → (C0 ∉ q ∧ Tr C0 q) → p ≠ q → mt P p q ∈ r →
          C0 ∉ r → C0 ∉ r ∧ Tr C0 r := fun p q r hp hq hpq hr hrl =>
        ⟨hrl, hp.2.lines hq.2 hp.1 hq.1 hpq hr hrl⟩
      intro p q r hp hq hpq hr hrl
      refine h6 p q r hp hq hpq ?_ hrl
      have h7 := meq (P := P) (L := L) (l := p) (m := q) (p := jn (P := Dual L) (Dual P) p q) hpq
        (jl (P := Dual L) (L := Dual P) hpq) (jr (P := Dual L) (L := Dual P) hpq)
      rw [h7]; exact hr
  let T : Finset (P × L) := {p | p.1 ∉ p.2 ∧ ¬ Tr p.1 p.2}
  have hT : (n ^ 2 - n) * (n ^ 2 - n) ≤ #T := by
    have h1 : ∀ l ∈ ({l : L | ¬ good l} : Finset L), n ^ 2 - n ≤ #{C : P | C ∉ l ∧ ¬ Tr C l} := by
      intro l hl
      have h2 := hgood l (by simpa using hl)
      have h3 := hpl l
      have h4 := card_filter_add_card_filter_not (s := ({C : P | C ∉ l} : Finset P)) (fun C => Tr C l)
      rw [filter_filter, filter_filter] at h4
      omega
    have h2 := sum_le_sum h1
    rw [sum_const, smul_eq_mul, ← card_sigma] at h2
    refine (Nat.mul_le_mul_right _ hbad).trans (h2.trans ?_)
    refine card_le_card_of_injOn (fun t => (t.2, t.1)) (fun t ht => ?_) ?_
    · have := (mem_filter.1 (mem_sigma.1 ht).2).2
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this⟩)
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
  have h1 : ∀ p ∈ T, (n ^ 2 - 1) * (n - 1) ^ 3 ≤
      8 * #{t : P × P × P × P | Fail p.1 p.2 t.1 t.2.1 t.2.2.1 t.2.2.2} := fun p hp =>
    card_fail_of_not_Tr (mem_filter.1 hp).2.1 (mem_filter.1 hp).2.2
  have h2 := sum_le_sum h1
  rw [sum_const, smul_eq_mul, ← mul_sum, ← card_sigma] at h2
  have h3 : ∀ n : ℕ, 1 < n → n ^ 2 * (n - 1) ^ 6 * (n + 1) = (n ^ 2 - n) * (n ^ 2 - n) * ((n ^ 2 - 1) * (n - 1) ^ 3) := by
    intro n hn1
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e1 : (k + 1) ^ 2 - (k + 1) = (k + 1) * k := by
      rw [Nat.sub_eq_iff_eq_add (Nat.le_self_pow (by norm_num) _)]; ring
    have e2 : (k + 1) ^ 2 - 1 = k * (k + 2) := by
      rw [Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring
    rw [e1, e2, Nat.add_sub_cancel]; ring
  rw [h3 n hn1]
  refine (Nat.mul_le_mul_right _ hT).trans (h2.trans (Nat.mul_le_mul_left _ ?_))
  refine card_le_card_of_injOn (fun t => (t.1, t.2)) (fun t ht => ?_) ?_
  · have := (mem_filter.1 (mem_sigma.1 ht).2).2
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this⟩)
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

end DesarguesGap
