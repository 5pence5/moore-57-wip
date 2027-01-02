import Pln

/-!
# Partial matchings of two planes

`M` matches points and `N` matches lines of two planes `I` and `I'`. Both are relations, so exchanging
the planes is `flip M`, `flip N`, and duality is `flip I`, `flip I'` with `M` and `N` exchanged.
-/

open Finset Classical

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

variable {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
variable {I : P → L → Prop} {I' : P' → L' → Prop} {M : P → P' → Prop} {N : L → L' → Prop}
variable {n s : ℕ}

/-- a partial matching -/
structure PM {α β : Type*} (M : α → β → Prop) : Prop where
  r : ∀ {x q q'}, M x q → M x q' → q = q'
  l : ∀ {x x' q}, M x q → M x' q → x = x'

lemma PM.flip {α β : Type*} {M : α → β → Prop} (h : PM M) : PM (flip M) := ⟨fun a b => h.l a b, fun a b => h.r a b⟩

/-- unmatched elements -/
def UU {α β : Type*} [Fintype α] (M : α → β → Prop) : Finset α := {x | ∀ q, ¬ M x q}

lemma mem_UU {α β : Type*} [Fintype α] {M : α → β → Prop} {x : α} : x ∈ UU M ↔ ∀ q, ¬ M x q := by
  rw [UU, mem_filter]; simp

/-- lines through `x` that are not matched with a line through `q` -/
def DD (I : P → L → Prop) (I' : P' → L' → Prop) (N : L → L' → Prop) (x : P) (q : P') : Finset L :=
  {m | I x m ∧ ¬ ∃ m', N m m' ∧ I' q m'}

/-- the sum of the sizes of `DD` -/
def SS (I : P → L → Prop) (I' : P' → L' → Prop) (M : P → P' → Prop) (N : L → L' → Prop) : ℕ :=
  ∑ p ∈ ({p : P × P' | M p.1 p.2} : Finset _), #(DD I I' N p.1 p.2)

/-- each matched element changes in at most `c` places, and altogether there are few changes -/
structure Half (I : P → L → Prop) (I' : P' → L' → Prop) (M : P → P' → Prop) (N : L → L' → Prop)
    (c S : ℕ) : Prop where
  pM : PM M
  d1 : ∀ x q, M x q → #(DD I I' N x q) ≤ c
  d2 : ∀ x q, M x q → #(DD I' I (flip N) q x) ≤ c
  s1 : SS I I' M N + c * (#(UU M) + #(UU (flip M))) ≤ S
  s2 : SS I' I (flip M) (flip N) + c * (#(UU M) + #(UU (flip M))) ≤ S

lemma Half.swap {c S : ℕ} (h : Half I I' M N c S) : Half I' I (flip M) (flip N) c S where
  pM := h.pM.flip
  d1 := fun q x hm => h.d2 x q hm
  d2 := fun q x hm => h.d1 x q hm
  s1 := by rw [add_comm #(UU (flip M))]; exact h.s2
  s2 := by rw [add_comm #(UU (flip M))]; exact h.s1

/-- both halves -/
structure Inv (I : P → L → Prop) (I' : P' → L' → Prop) (M : P → P' → Prop) (N : L → L' → Prop)
    (c S : ℕ) : Prop where
  p : Half I I' M N c S
  l : Half (flip I) (flip I') N M c S

lemma Inv.swap {c S : ℕ} (h : Inv I I' M N c S) : Inv I' I (flip M) (flip N) c S := ⟨h.p.swap, h.l.swap⟩
lemma Inv.dual {c S : ℕ} (h : Inv I I' M N c S) : Inv (flip I) (flip I') N M c S := ⟨h.l, h.p⟩

/-- points on `m` only count changes at the points on both lines -/
lemma tau (hI : Pl I n) (hI' : Pl I' s) {c S : ℕ} (h : Inv I I' M N c S) (hn : 5 * c ≤ n) {m : L} {m' : L'}
    (hm : N m m') : 3 * c * #{p : P × P' | M p.1 p.2 ∧ I p.1 m ∧ ¬ I' p.2 m'} ≤
      ∑ p ∈ ({p : P × P' | M p.1 p.2 ∧ I p.1 m ∧ I' p.2 m'} : Finset _), #(DD I' I (flip N) p.2 p.1) := by
  set T : Finset (P × P') := {p : P × P' | M p.1 p.2 ∧ I p.1 m ∧ ¬ I' p.2 m'} with hT
  set Z : Finset (P × P') := {p : P × P' | M p.1 p.2 ∧ I p.1 m ∧ I' p.2 m'} with hZ
  have cZ : n + 1 ≤ #Z + c := by
    have h1 := h.l.d1 m m' hm
    have h2 : ({x | I x m} : Finset P) ⊆ Z.image Prod.fst ∪ DD (flip I) (flip I') M m m' := by
      intro x hx
      have hx : I x m := by simpa using hx
      by_cases hq : ∃ q, M x q ∧ I' q m'
      · obtain ⟨q, h3, h4⟩ := hq
        exact mem_union_left _ (mem_image.2 ⟨(x, q), mem_filter.2 ⟨mem_univ _, h3, hx, h4⟩, rfl⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hx, hq⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    rw [hI.on] at h3
    have := card_image_le (s := Z) (f := Prod.fst)
    omega
  let G : (P × P') → Finset ((P × P') × L') := fun a =>
    {t | t.1 ∈ Z ∧ I' a.2 t.2 ∧ I' t.1.2 t.2 ∧ ∃ k, N k t.2 ∧ I a.1 k}
  have hG : ∀ a ∈ T, 3 * c ≤ #(G a) := by
    intro a ha
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    have h1 := h.p.d2 a.1 a.2 a1
    have h2 : #(Z.filter fun z => ∃ k' ∈ DD I' I (flip N) a.2 a.1, I' z.2 k') ≤ c := by
      refine (card_le_mul _ _ (fun (z : P × P') k' => I' z.2 k') 1 (fun z hz => (mem_filter.1 hz).2) ?_).trans
        (by rw [mul_one]; exact h1)
      intro k' hk'
      refine card_le_one.2 fun z hz w hw => ?_
      obtain ⟨hz, z1⟩ := mem_filter.1 hz
      obtain ⟨hw, w1⟩ := mem_filter.1 hw
      obtain ⟨-, z2, -, z3⟩ := mem_filter.1 (mem_filter.1 hz).1
      obtain ⟨-, w2, -, w3⟩ := mem_filter.1 (mem_filter.1 hw).1
      have hne : k' ≠ m' := fun e => a3 (e ▸ (mem_filter.1 hk').2.1)
      have e : z.2 = w.2 := (hI'.uq z1 w1 z3 w3).resolve_right hne
      exact Prod.ext (h.p.pM.l z2 (e ▸ w2)) e
    have h3 : #(Z.filter fun z => ¬ ∃ k' ∈ DD I' I (flip N) a.2 a.1, I' z.2 k') ≤ #(G a) := by
      have hj : ∀ z ∈ Z, ∃ k', I' a.2 k' ∧ I' z.2 k' := fun z hz =>
        hI'.jn _ _ fun e => a3 (e ▸ (mem_filter.1 hz).2.2.2)
      have : Nonempty L' := ⟨m'⟩
      choose! j hj1 hj2 using hj
      refine card_le_card_of_injOn (fun z => (z, j z)) (fun z hz => ?_) fun _ _ _ _ e => (Prod.mk.inj e).1
      obtain ⟨hz, h4⟩ := mem_filter.1 hz
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, hz, hj1 z hz, hj2 z hz, ?_⟩)
      by_contra hh
      exact h4 ⟨j z, mem_filter.2 ⟨mem_univ _, hj1 z hz, hh⟩, hj2 z hz⟩
    have h4 := card_filter_add_card_filter_not (s := Z) (fun z => ∃ k' ∈ DD I' I (flip N) a.2 a.1, I' z.2 k')
    omega
  have h1 := sum_le_sum hG
  rw [sum_const, smul_eq_mul, mul_comm] at h1
  refine h1.trans ?_
  rw [← card_sigma, ← card_sigma]
  refine card_le_card_of_injOn (fun t => ⟨t.2.1, t.2.2⟩) ?_ ?_
  · rintro ⟨a, z, k'⟩ ht
    obtain ⟨ha, hz⟩ := mem_sigma.1 (mem_coe.1 ht)
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, z1, z2, z3, k, hk, hk'⟩ := mem_filter.1 hz
    refine mem_coe.2 (mem_sigma.2 ⟨z1, mem_filter.2 ⟨mem_univ _, z3, ?_⟩⟩)
    rintro ⟨k₂, hk₂, z4⟩
    have z1 := (mem_filter.1 z1).2
    obtain rfl : k₂ = k := h.l.pM.l hk₂ hk
    have hne : k₂ ≠ m := fun e => a3 (by
      have e2 : m' = k' := h.l.pM.r hm (e ▸ hk)
      rw [e2]; exact z2)
    have e : a.1 = z.1 := (hI.uq hk' z4 a2 z1.2.1).resolve_right hne
    exact a3 (h.p.pM.r a1 (e ▸ z1.1) ▸ z1.2.2)
  · rintro ⟨a, z, k'⟩ ht ⟨b, w, k₂⟩ ht' e
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨ha, hz⟩ := mem_sigma.1 (mem_coe.1 ht)
    obtain ⟨hb, hw⟩ := mem_sigma.1 (mem_coe.1 ht')
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, b1, b2, b3⟩ := mem_filter.1 hb
    obtain ⟨-, z1, z2, z3, k, hk, hk'⟩ := mem_filter.1 hz
    obtain ⟨-, w1, w2, w3, l, hl, hl'⟩ := mem_filter.1 hw
    obtain rfl : k = l := h.l.pM.l hk hl
    have hne : k ≠ m := fun e => a3 (by
      have e2 : m' = k' := h.l.pM.r hm (e ▸ hk)
      rw [e2]; exact z2)
    have e : a.1 = b.1 := (hI.uq hk' hl' a2 b2).resolve_right hne
    have : a = b := Prod.ext e (h.p.pM.r a1 (e ▸ b1))
    subst this; rfl

/-- pairs of points of `A` on lines -/
lemma sq_count (hI : Pl I n) (A : Finset P) : ∑ m, #{x ∈ A | I x m} ^ 2 ≤ #A * (n + #A) := by
  have h1 : ∀ m, #{x ∈ A | I x m} ^ 2 = #{p ∈ A ×ˢ A | I p.1 m ∧ I p.2 m} := by
    intro m
    rw [sq, ← card_product]
    congr 1; ext p; simp only [mem_product, mem_filter]; tauto
  simp_rw [h1]
  rw [show ∑ m, #{p ∈ A ×ˢ A | I p.1 m ∧ I p.2 m} = ∑ p ∈ A ×ˢ A, #{m | I p.1 m ∧ I p.2 m} by
    simp_rw [card_filter]; exact sum_comm]
  have h2 : ∀ p ∈ A ×ˢ A, #{m | I p.1 m ∧ I p.2 m} ≤ 1 + if p.1 = p.2 then n else 0 := by
    intro p _
    split_ifs with h
    · rw [h, add_comm, ← hI.th p.2]; exact card_le_card fun m hm => by simpa using hm
    · refine card_le_one.2 fun m hm k hk => ?_
      have hm := (mem_filter.1 hm).2
      have hk := (mem_filter.1 hk).2
      exact (hI.uq hm.1 hm.2 hk.1 hk.2).resolve_left h
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, sum_const, card_product, ← sum_filter, sum_const]
  have : #{p ∈ A ×ˢ A | p.1 = p.2} ≤ #A :=
    card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1) (by
      rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' e
      have h1 := (mem_filter.1 hp).2
      have h2 := (mem_filter.1 hp').2
      simp only at h1 h2 e
      subst h1; subst h2; subst e; rfl)
  simp only [smul_eq_mul, mul_one]
  nlinarith

/-- points on many lines of a set are few -/
lemma rich (hI : Pl I n) (A : Finset P) (B : Finset L) (d : ℕ) (h : ∀ x ∈ A, d ≤ #{m ∈ B | I x m}) :
    #A * d ^ 2 ≤ #B * (n + #A) := by
  have h1 : #A * d ≤ ∑ m ∈ B, #{x ∈ A | I x m} := by
    rw [show ∑ m ∈ B, #{x ∈ A | I x m} = ∑ x ∈ A, #{m ∈ B | I x m} by
      simp_rw [card_filter]; exact sum_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ h
  have h2 : (#A * d) ^ 2 ≤ #B * (#A * (n + #A)) := by
    refine (Nat.pow_le_pow_left h1 2).trans ((sq_sum_le_card_mul_sum_sq).trans ?_)
    exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans (sq_count hI A))
  rcases Nat.eq_zero_or_pos #A with h0 | h0
  · rw [h0]; simp
  · refine Nat.le_of_mul_le_mul_left (c := #A) ?_ h0
    calc _ = (#A * d) ^ 2 := by ring
      _ ≤ _ := h2
      _ = _ := by ring

/-- lines that do not nearly all pass through one point meet often -/
lemma spread (hI : Pl I n) (Λ : Finset L) (d k : ℕ)
    (h : ∀ q, d ≤ #{m ∈ Λ | ¬ I q m}) (hk : d * k * k ≤ #Λ * (#Λ - 1)) :
    d * k ≤ ∑ q, (#{m ∈ Λ | I q m} - 1) := by
  by_cases hK : ∃ q, k ≤ #{m ∈ Λ | I q m}
  · obtain ⟨q₀, hq⟩ := hK
    refine (Nat.mul_le_mul (h q₀) hq).trans ?_
    rw [← card_product]
    have hmt : ∀ p ∈ ({m ∈ Λ | ¬ I q₀ m} : Finset L) ×ˢ ({m ∈ Λ | I q₀ m} : Finset L),
        ∃ q, I q p.1 ∧ I q p.2 := fun p hp => hI.mt _ _ fun e =>
      (mem_filter.1 (mem_product.1 hp).1).2 (e ▸ (mem_filter.1 (mem_product.1 hp).2).2)
    have : Nonempty P := ⟨q₀⟩
    choose! f hf1 hf2 using hmt
    rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => by simp)]
    refine sum_le_sum fun q _ => ?_
    by_cases hc : ∃ m ∈ Λ, I q₀ m ∧ I q m ∧ q ≠ q₀
    · obtain ⟨m, hm, m1, m2, m3⟩ := hc
      rw [← card_erase_of_mem (s := ({m ∈ Λ | I q m} : Finset L)) (a := m) (mem_filter.2 ⟨hm, m2⟩)]
      refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) ?_
      · obtain ⟨hp', e⟩ := mem_filter.1 (mem_coe.1 hp)
        have h1 := mem_filter.1 (mem_product.1 hp').1
        exact mem_coe.2 (mem_erase.2 ⟨fun e => h1.2 (e ▸ m1), mem_filter.2 ⟨h1.1, e ▸ hf1 p hp'⟩⟩)
      · intro p hp p' hp' e
        have key : ∀ p ∈ ((({m ∈ Λ | ¬ I q₀ m} : Finset L) ×ˢ ({m ∈ Λ | I q₀ m} : Finset L)).filter
            fun p => f p = q), p.2 = m := by
          intro p hp
          obtain ⟨hp, e⟩ := mem_filter.1 hp
          have h1 := mem_filter.1 (mem_product.1 hp).2
          exact (hI.uq (e ▸ hf2 p hp) h1.2 m2 m1).resolve_left m3
        exact Prod.ext e ((key p hp).trans (key p' hp').symm)
    · rw [card_eq_zero.2 ?_]; · exact Nat.zero_le _
      refine filter_eq_empty_iff.2 fun {p} hp e => hc ?_
      have h1 := mem_filter.1 (mem_product.1 hp).1
      have h2 := mem_filter.1 (mem_product.1 hp).2
      exact ⟨p.2, h2.1, h2.2, e ▸ hf2 p hp, fun e' => h1.2 (e' ▸ e ▸ hf1 p hp)⟩
  · push Not at hK
    have h1 : #Λ * (#Λ - 1) ≤ ∑ q, #{m ∈ Λ | I q m} * (#{m ∈ Λ | I q m} - 1) := by
      have e1 : #Λ * (#Λ - 1) = #Λ.offDiag := by rw [offDiag_card, Nat.mul_sub, mul_one]
      have e2 : ∀ q, #{m ∈ Λ | I q m} * (#{m ∈ Λ | I q m} - 1) = #({m ∈ Λ | I q m} : Finset L).offDiag :=
        fun q => by rw [offDiag_card, Nat.mul_sub, mul_one]
      rw [e1, sum_congr rfl fun q _ => e2 q]
      refine le_trans (card_le_card ?_) card_biUnion_le
      rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb, hne⟩ := mem_offDiag.1 hab
      obtain ⟨q, q1, q2⟩ := hI.mt a b hne
      exact mem_biUnion.2 ⟨q, mem_univ _, mem_offDiag.2 ⟨mem_filter.2 ⟨ha, q1⟩, mem_filter.2 ⟨hb, q2⟩, hne⟩⟩
    have h2 : ∑ q, #{m ∈ Λ | I q m} * (#{m ∈ Λ | I q m} - 1) ≤ k * ∑ q, (#{m ∈ Λ | I q m} - 1) := by
      rw [mul_sum]; exact sum_le_sum fun q _ => Nat.mul_le_mul_right _ (hK q).le
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0]; simp
    · refine Nat.le_of_mul_le_mul_left (c := k) ?_ h0
      calc k * (d * k) = d * k * k := by ring
        _ ≤ _ := hk.trans (h1.trans h2)

end

end DesarguesGap
