import NearGroup99

/-!
# A partial addition that is nearly always associative comes from an abelian group
-/

open Finset

universe u

namespace NearProjective

variable {L : Type u} [Fintype L] [DecidableEq L]

/-- a partial commutative addition `R a b c`, read `a + b = c` -/
structure PAdd (R : L → L → L → Prop) (e : L) : Prop where
  zero : ∀ b, R e b b
  func : ∀ {a b c c'}, R a b c → R a b c' → c = c'
  canc : ∀ {a b b' c}, R a b c → R a b' c → b = b'
  comm : ∀ {a b c}, R a b c → R b a c

/-- the triple is defined and associates -/
def Ok (R : L → L → L → Prop) (a b c : L) : Prop := ∃ s t r, R a b s ∧ R s c r ∧ R b c t ∧ R a t r

open Classical in
/-- number of triples that are undefined or do not associate -/
noncomputable def WW (R : L → L → L → Prop) : ℕ := #{t : L × L × L | ¬ Ok R t.1 t.2.1 t.2.2}

variable {R : L → L → L → Prop} {e : L}

open Classical in
lemma exists_perm (P : PAdd R e) (a : L) : ∃ p : Equiv.Perm L, ∀ b c, R a b c → p b = c := by
  let s : Finset L := {b | ∃ c, R a b c}
  let g : L → L := fun b => if h : ∃ c, R a b c then h.choose else b
  have hg : ∀ {b c}, R a b c → g b = c := fun {b c} h => by
    have hex : ∃ c, R a b c := ⟨c, h⟩
    have : g b = hex.choose := dif_pos hex
    rw [this]; exact P.func hex.choose_spec h
  have hi : Set.InjOn g s := by
    intro b hb b' hb' h
    obtain ⟨c, hc⟩ := (mem_filter.1 hb).2
    obtain ⟨c', hc'⟩ := (mem_filter.1 hb').2
    rw [hg hc, hg hc'] at h
    subst h
    exact P.canc hc hc'
  obtain ⟨p, hp⟩ := Finset.exists_equiv_extend_of_card_eq (α := L) (β := L) (t := univ)
    (by rw [card_univ]) (s := s) (f := g) (subset_univ _) hi
  let u : {x : L // x ∈ (univ : Finset L)} ≃ L := ⟨fun x => x.1, fun x => ⟨x, mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨p.trans u, fun b c h => ?_⟩
  have := hp b (mem_filter.2 ⟨mem_univ _, c, h⟩)
  rw [hg h] at this
  exact this

/-- **From a partial addition to a group.** -/
theorem partial_group (P : PAdd R e) (hW : 100000 * WW R ≤ Fintype.card L ^ 3) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Fintype Q) (φ : L → Q) (U : Finset L),
      Set.InjOn φ U ∧ e ∈ U ∧ φ e = 0 ∧
      Fintype.card L ^ 2 * #Uᶜ ≤ 400 * WW R ∧
      (∃ k, Fintype.card Q ≤ Fintype.card L + k ∧ Fintype.card L ^ 2 * k ≤ 5 * WW R) ∧
      ∃ N : Finset (L × L), Fintype.card L * #N ≤ 402 * WW R ∧
        ∀ a b c, a ∈ U → b ∈ U → (a, b) ∉ N → R a b c → c ∈ U ∧ φ c = φ a + φ b := by
  classical
  set m := Fintype.card L with hm
  have hm0 : 0 < m := Fintype.card_pos_iff.2 ⟨e⟩
  choose p hp using exists_perm P
  let f : L → Equiv.Perm L := fun a => if a = e then 1 else p a
  have hf : ∀ {a b c}, R a b c → f a b = c := fun {a b c} h => by
    by_cases ha : a = e
    · subst ha; simp only [f, if_true]; exact P.func (P.zero b) h
    · simp only [f, if_neg ha]; exact hp a b c h
  have fe : f e = 1 := if_pos rfl
  have hee : ∀ x y, ee f x y ≤ #{z | ¬ Ok R x y z} := by
    intro x y
    refine card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, ?_⟩
    rintro ⟨s, t, r, h1, h2, h3, h4⟩
    apply (mem_filter.1 hz).2
    rw [Equiv.Perm.mul_apply, hf h3, hf h4, hf h1, hf h2]
  let w1 : L → ℕ := fun x => ∑ y, #{z | ¬ Ok R x y z}
  let w2 : L → ℕ := fun x => ∑ y, #{z | ¬ Ok R y x z}
  have s1 : ∑ x, w1 x = WW R := by
    simp only [w1, WW, card_filter]; rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
  have s2 : ∑ x, w2 x = WW R := by rw [← s1]; exact sum_comm
  have hS : ∑ x, ∑ y, ee f x y ≤ WW R := by
    rw [← s1]; exact sum_le_sum fun x _ => sum_le_sum fun y _ => hee x y
  -- undefined
  let un : L → ℕ := fun x => #{y | ¬ ∃ c, R x y c}
  have hun : ∀ x, m * un x ≤ w1 x := by
    intro x
    simp only [un, w1]
    rw [card_filter, mul_sum]
    refine sum_le_sum fun y _ => ?_
    split_ifs with h
    · simp
    · rw [mul_one, hm, ← card_univ]
      refine card_le_card fun z _ => mem_filter.2 ⟨mem_univ _, ?_⟩
      rintro ⟨s, t, r, h1, -⟩; exact h ⟨s, h1⟩
  have sun : m * ∑ x, un x ≤ WW R := by
    rw [mul_sum, ← s1]; exact sum_le_sum fun x _ => hun x
  let Gd : L → Prop := fun x => 200 * w1 x ≤ m ^ 2 ∧ 200 * w2 x ≤ m ^ 2
  have gu : ∀ x, Gd x → 200 * un x ≤ m := by
    intro x hx
    have h1 := hun x
    have h2 := hx.1
    have : (200 * un x) * m ≤ m * m := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hm0
  have hbad : m ^ 2 * #{x | ¬ Gd x} ≤ 400 * WW R := by
    have h1 : ∑ x, (200 * w1 x + 200 * w2 x) = 400 * WW R := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, s1, s2]; ring
    rw [← h1, card_filter, mul_sum]
    refine sum_le_sum fun x _ => ?_
    split_ifs with h
    · simp
    · simp only [Gd, not_and_or, not_le] at h
      rw [mul_one]; rcases h with h | h <;> omega
  have hU : 200 * ∑ x, un x ≤ m ^ 2 := by
    have : (200 * ∑ x, un x) * m ≤ m ^ 2 * m := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hm0
  have okl : ∀ b c, (∃ t, R b c t) → Ok R e b c := fun b c ⟨t, h⟩ =>
    ⟨b, t, t, P.zero b, h, h, P.zero t⟩
  have okr : ∀ a c, (∃ t, R a c t) → Ok R a e c := fun a c ⟨t, h⟩ =>
    ⟨a, c, t, P.comm (P.zero a), h, P.zero c, h⟩
  have hge : Gd e := by
    constructor
    · refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun y _ => ?_)) hU
      exact card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, fun h =>
        (mem_filter.1 hz).2 (okl y z h)⟩
    · refine le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun y _ => ?_)) hU
      exact card_le_card fun z hz => mem_filter.2 ⟨mem_univ _, fun h =>
        (mem_filter.1 hz).2 (okr y z h)⟩
  have NF : NearFam f e Gd :=
    { ge := hge
      fe := fe
      left := fun x hx => by
        have h1 : ∑ z, ee f x z ≤ w1 x := sum_le_sum fun y _ => hee x y
        have := hx.1
        rw [← hm]; omega
      right := fun x hx => by
        have h1 : ∑ z, ee f z x ≤ w2 x := sum_le_sum fun y _ => hee y x
        have := hx.2
        rw [← hm]; omega
      sep := fun x y hx hy hxy => by
        have h1 : D (f x) (f y) + #{z | ¬ (f x z ≠ f y z)} = m := by
          rw [hm, ← card_univ]; exact card_filter_add_card_filter_not _
        have h2 : #{z | ¬ (f x z ≠ f y z)} ≤ un x + un y := by
          refine (card_le_card (t := ({z | ¬ ∃ c, R x z c} : Finset L) ∪
            ({z | ¬ ∃ c, R y z c} : Finset L)) fun z hz => ?_).trans (card_union_le _ _)
          simp only [mem_union, mem_filter, mem_univ, true_and, not_not] at hz ⊢
          by_contra hc; push Not at hc
          obtain ⟨⟨c, h1⟩, c', h2⟩ := hc
          rw [hf h1, hf h2] at hz
          subst hz
          exact hxy (P.canc (P.comm h1) (P.comm h2))
        have := gu x hx; have := gu y hy
        rw [← hm]; omega
      few := by
        have : (100 * #{x | ¬ Gd x}) * m ^ 2 ≤ m * m ^ 2 := by nlinarith
        exact Nat.le_of_mul_le_mul_right this (by positivity)
      comm := fun x hx => by
        have h1 : #{y | f x y ≠ f y x} ≤ un x := by
          refine card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, ?_⟩
          rintro ⟨c, h⟩
          exact (mem_filter.1 hy).2 (by rw [hf h, hf (P.comm h)])
        have := gu x hx
        rw [← hm]; omega }
  obtain ⟨Q, iG, iF, φ, hφ, hres, k, hk1, hk2⟩ := near_group NF
  let ψ : L → Additive Q := fun x => if h : Gd x then Additive.ofMul (φ ⟨x, h⟩) else 0
  have hψ : ∀ x (h : Gd x), ψ x = Additive.ofMul (φ ⟨x, h⟩) := fun x h => dif_pos h
  have he : φ ⟨e, hge⟩ = 1 := by
    have h1 : f e e = e := by rw [fe]; rfl
    have h2 : ee f e e = 0 := by
      unfold ee; rw [h1, fe, mul_one, D_self]
    have h3 := hres ⟨e, hge⟩ ⟨e, hge⟩ (by rw [h1]; exact hge) (by rw [h2]; omega)
    have h4 : φ ⟨f e e, by rw [h1]; exact hge⟩ = φ ⟨e, hge⟩ := congrArg φ (Subtype.ext h1)
    rw [h4] at h3
    simpa using h3
  let N : Finset (L × L) := ({p | ¬ Gd (f p.1 p.2)} : Finset _) ∪
    ({p | m ≤ 2 * ee f p.1 p.2} : Finset _)
  refine ⟨Additive Q, inferInstance, (iF : Fintype Q), ψ, ({x | Gd x} : Finset L), ?_, ?_, ?_, ?_,
    ⟨k, hk1, hk2.trans (Nat.mul_le_mul_left _ hS)⟩, N, ?_, ?_⟩
  · intro x hx y hy h
    have hx' := (mem_filter.1 hx).2; have hy' := (mem_filter.1 hy).2
    rw [hψ x hx', hψ y hy'] at h
    exact congrArg Subtype.val (hφ (Additive.ofMul.injective h))
  · exact mem_filter.2 ⟨mem_univ _, hge⟩
  · rw [hψ e hge, he]; rfl
  · have : (({x | Gd x} : Finset L))ᶜ = ({x | ¬ Gd x} : Finset L) := by ext; simp
    rw [this]; exact hbad
  · have h1 : #({p | ¬ Gd (f p.1 p.2)} : Finset (L × L)) ≤ m * #{x | ¬ Gd x} := by
      have e1 : #((univ : Finset L) ×ˢ ({x | ¬ Gd x} : Finset L)) = m * #{x | ¬ Gd x} := by
        rw [card_product, card_univ]
      rw [← e1]
      refine card_le_card_of_injOn (fun p => (p.1, f p.1 p.2)) (fun p hp =>
        mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩⟩) ?_
      intro p _ r _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h1] at h2
      exact Prod.ext h1 ((f r.1).injective h2)
    have h2 : m * #({p | m ≤ 2 * ee f p.1 p.2} : Finset (L × L)) ≤ 2 * WW R := by
      have h3 : ∑ p : L × L, 2 * ee f p.1 p.2 ≤ 2 * WW R := by
        rw [← mul_sum, Fintype.sum_prod_type]; exact Nat.mul_le_mul_left _ hS
      refine le_trans ?_ h3
      rw [card_filter, mul_sum]
      refine sum_le_sum fun p _ => ?_
      split_ifs with h
      · rw [mul_one]; exact h
      · simp
    have h3 := card_union_le ({p | ¬ Gd (f p.1 p.2)} : Finset (L × L))
      ({p | m ≤ 2 * ee f p.1 p.2} : Finset (L × L))
    have h4 := Nat.mul_le_mul_left m h1
    have h5 := Nat.mul_le_mul_left m h3
    change m * #(_ ∪ _) ≤ _
    nlinarith
  · intro a b c ha hb hN hR
    have ha' := (mem_filter.1 ha).2; have hb' := (mem_filter.1 hb).2
    simp only [N, mem_union, mem_filter, mem_univ, true_and, not_or, not_not, not_le] at hN
    have hc := hf hR
    have h1 := hres ⟨a, ha'⟩ ⟨b, hb'⟩ hN.1 hN.2
    have hc' : Gd c := hc ▸ hN.1
    refine ⟨mem_filter.2 ⟨mem_univ _, hc'⟩, ?_⟩
    rw [hψ c hc', hψ a ha', hψ b hb', ← ofMul_mul, ← h1]
    exact congrArg (fun x => Additive.ofMul (φ x)) (Subtype.ext hc.symm)

end NearProjective
