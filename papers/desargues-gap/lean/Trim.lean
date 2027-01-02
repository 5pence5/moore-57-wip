import Close

/-!
# Trimming a matching

A matching with few changes altogether becomes one with few changes at each place after two rounds of
removing bad pairs.
-/

open Finset Classical

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

variable {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
variable {I : P → L → Prop} {I' : P' → L' → Prop}
variable {n s d : ℕ}

/-- elements whose pair was removed -/
def BB {α β : Type*} [Fintype α] (M M' : α → β → Prop) : Finset α := {x | ∃ q, M x q ∧ ¬ M' x q}

lemma mem_BB {α β : Type*} [Fintype α] {M M' : α → β → Prop} {x : α} :
    x ∈ BB M M' ↔ ∃ q, M x q ∧ ¬ M' x q := by rw [BB, mem_filter]; simp

lemma UU_BB {α β : Type*} [Fintype α] {M M' : α → β → Prop} : #(UU M') ≤ #(UU M) + #(BB M M') := by
  refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
  by_cases h : ∃ q, M x q
  · obtain ⟨q, hq⟩ := h
    exact mem_union_right _ (mem_BB.2 ⟨q, hq, mem_UU.1 hx q⟩)
  · push Not at h; exact mem_union_left _ (mem_UU.2 h)

lemma few1 (M : P → P' → Prop) (N : L → L' → Prop) :
    d * #{x | ∃ q, M x q ∧ d < #(DD I I' N x q)} ≤ SS I I' M N := by
  have h1 : #{x | ∃ q, M x q ∧ d < #(DD I I' N x q)} ≤
      #{p ∈ ({p : P × P' | M p.1 p.2} : Finset _) | d < #(DD I I' N p.1 p.2)} := by
    refine card_le_card_of_surjOn Prod.fst fun x hx => ?_
    obtain ⟨q, h1, h2⟩ := (mem_filter.1 (mem_coe.1 hx)).2
    exact ⟨(x, q), mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩), rfl⟩
  rw [mul_comm, ← smul_eq_mul]
  refine (Nat.mul_le_mul_right _ h1).trans ?_
  rw [← smul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ fun p hp => (mem_filter.1 hp).2.le).trans
    (sum_le_sum_of_subset (filter_subset _ _))

lemma few1' {M : P → P' → Prop} (hM : PM M) (N : L → L' → Prop) :
    d * #{x | ∃ q, M x q ∧ d < #(DD I' I (flip N) q x)} ≤ SS I' I (flip M) (flip N) := by
  refine (Nat.mul_le_mul_left _ ?_).trans (few1 (flip M) (flip N))
  have h : ∀ x ∈ ({x | ∃ q, M x q ∧ d < #(DD I' I (flip N) q x)} : Finset P),
      ∃ q, M x q ∧ d < #(DD I' I (flip N) q x) := fun x hx => (mem_filter.1 hx).2
  by_cases h0 : ({x | ∃ q, M x q ∧ d < #(DD I' I (flip N) q x)} : Finset P).Nonempty
  · obtain ⟨x, hx⟩ := h0
    obtain ⟨q, -⟩ := h x hx
    have : Nonempty P' := ⟨q⟩
    choose! f hf using h
    refine card_le_card_of_injOn f (fun x hx => mem_coe.2 (mem_filter.2 ⟨mem_univ _, x, hf x hx⟩)) ?_
    intro a ha b hb e
    exact hM.l (hf a ha).1 (e ▸ (hf b hb).1)
  · rw [not_nonempty_iff_eq_empty.1 h0]; simp

/-- first round -/
lemma round1 {M M₁ : P → P' → Prop} {N : L → L' → Prop} (hM : PM M)
    (h : ∀ x q, M x q → ¬ M₁ x q → d < #(DD I I' N x q) ∨ d < #(DD I' I (flip N) q x)) :
    d * #(BB M M₁) ≤ SS I I' M N + SS I' I (flip M) (flip N) := by
  have h1 : BB M M₁ ⊆ ({x | ∃ q, M x q ∧ d < #(DD I I' N x q)} : Finset P) ∪
      ({x | ∃ q, M x q ∧ d < #(DD I' I (flip N) q x)} : Finset P) := by
    intro x hx
    obtain ⟨q, h1, h2⟩ := mem_BB.1 hx
    rcases h x q h1 h2 with h3 | h3
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, q, h1, h3⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, q, h1, h3⟩)
  refine (Nat.mul_le_mul_left _ ((card_le_card h1).trans (card_union_le _ _))).trans ?_
  rw [mul_add]
  exact Nat.add_le_add (few1 M N) (few1' hM N)

lemma few2 (hI : Pl I n) (hn : n ≤ 25 * d) (A : Finset L) (hA : 50 * #A ≤ d * d) (hd : 1 ≤ d) :
    d * #{x | d < #{m ∈ A | I x m}} ≤ 26 * #A := by
  have h1 := rich hI ({x | d < #{m ∈ A | I x m}} : Finset P) A d fun x hx => (mem_filter.1 hx).2.le
  set X := #({x | d < #{m ∈ A | I x m}} : Finset P)
  refine Nat.le_of_mul_le_mul_left (c := 49 * d) ?_ (by omega)
  have h2 : 50 * #A * X ≤ d * d * X := Nat.mul_le_mul_right _ hA
  have h3 : #A * n ≤ #A * (25 * d) := Nat.mul_le_mul_left _ hn
  have h4 : 0 ≤ #A * d := Nat.zero_le _
  nlinarith

/-- second round -/
lemma round2 (hI : Pl I n) (hI' : Pl I' s) (hn : n ≤ 25 * d) (hs : s ≤ 25 * d) (hd : 1 ≤ d)
    {M₁ M₂ : P → P' → Prop} (hM : PM M₁) (A : Finset L) (A' : Finset L')
    (hA : 50 * #A ≤ d * d) (hA' : 50 * #A' ≤ d * d)
    (h : ∀ x q, M₁ x q → ¬ M₂ x q → d < #{m ∈ A | I x m} ∨ d < #{m ∈ A' | I' q m}) :
    d * #(BB M₁ M₂) ≤ 26 * (#A + #A') := by
  have h1 : BB M₁ M₂ ⊆ ({x | d < #{m ∈ A | I x m}} : Finset P) ∪
      ({x | ∃ q, M₁ x q ∧ d < #{m ∈ A' | I' q m}} : Finset P) := by
    intro x hx
    obtain ⟨q, h1, h2⟩ := mem_BB.1 hx
    rcases h x q h1 h2 with h3 | h3
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h3⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, q, h1, h3⟩)
  have h2 : #({x | ∃ q, M₁ x q ∧ d < #{m ∈ A' | I' q m}} : Finset P) ≤ #{q | d < #{m ∈ A' | I' q m}} := by
    refine (card_le_mul _ _ (fun x q => M₁ x q) 1 (fun x hx => ?_) fun q _ => ?_).trans (by rw [mul_one])
    · obtain ⟨q, h1, h2⟩ := (mem_filter.1 hx).2
      exact ⟨q, mem_filter.2 ⟨mem_univ _, h2⟩, h1⟩
    · exact card_le_one.2 fun a ha b hb => hM.l (mem_filter.1 ha).2 (mem_filter.1 hb).2
  have h3 := (card_le_card h1).trans (card_union_le _ _)
  have h4 := few2 hI hn A hA hd
  have h5 := few2 hI' hs A' hA' hd
  nlinarith

/-- what the two rounds leave, for one of the four symmetric versions -/
lemma core (hI : Pl I n) (hn : n ≤ 25 * d) (hd : 104 ≤ d) {S₀ : ℕ} (hS : 100 * S₀ ≤ d * d * d)
    {M M₂ : P → P' → Prop} {N N₁ N₂ : L → L' → Prop} (hM : PM M)
    (h1 : ∀ x q, M₂ x q → M x q ∧ #(DD I I' N x q) ≤ d ∧ #{m ∈ BB N N₁ | I x m} ≤ d)
    (h2 : d * #(BB N N₁) ≤ 2 * S₀) (h3 : d * d * #(BB N₁ N₂) ≤ 104 * S₀) (h4 : SS I I' M N ≤ S₀) :
    (∀ x q, M₂ x q → #(DD I I' N₂ x q) ≤ 4 * d) ∧ SS I I' M₂ N₂ ≤ 79 * S₀ := by
  have k1 : ∀ x q, DD I I' N₂ x q ⊆ DD I I' N x q ∪ (({m ∈ BB N N₁ | I x m} : Finset L) ∪
      ({m ∈ BB N₁ N₂ | I x m} : Finset L)) := by
    intro x q m hm
    obtain ⟨-, a1, a2⟩ := mem_filter.1 hm
    by_cases hc : ∃ m', N m m' ∧ I' q m'
    · obtain ⟨m', a3, a4⟩ := hc
      by_cases h5 : N₁ m m'
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_BB.2 ⟨m', h5, fun h => a2 ⟨m', h, a4⟩⟩, a1⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨mem_BB.2 ⟨m', a3, h5⟩, a1⟩))
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, a1, hc⟩)
  have k2 : ∀ x q, #(DD I I' N₂ x q) ≤ #(DD I I' N x q) + (#{m ∈ BB N N₁ | I x m} + #{m ∈ BB N₁ N₂ | I x m}) :=
    fun x q => (card_le_card (k1 x q)).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  have k3 : #(BB N₁ N₂) ≤ 2 * d := by
    have : d * d * #(BB N₁ N₂) ≤ d * d * (2 * d) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  constructor
  · intro x q hx
    obtain ⟨-, a1, a2⟩ := h1 x q hx
    have := k2 x q
    have := card_filter_le (BB N₁ N₂) (fun m => I x m)
    omega
  · have k4 : ∀ A : Finset L, ∑ p ∈ ({p : P × P' | M p.1 p.2} : Finset _), #{m ∈ A | I p.1 m} ≤ #A * (n + 1) := by
      intro A
      have e1 : ∑ p ∈ ({p : P × P' | M p.1 p.2} : Finset _), #{m ∈ A | I p.1 m} ≤ ∑ x, #{m ∈ A | I x m} := by
        rw [← sum_image (s := ({p : P × P' | M p.1 p.2} : Finset _)) (g := Prod.fst)
          (f := fun x => #{m ∈ A | I x m})]
        · exact sum_le_sum_of_subset (subset_univ _)
        · intro a ha b hb e
          exact Prod.ext e (hM.r (mem_filter.1 (mem_coe.1 ha)).2 (e ▸ (mem_filter.1 (mem_coe.1 hb)).2))
      refine e1.trans ?_
      rw [show ∑ x, #{m ∈ A | I x m} = ∑ m ∈ A, #{x | I x m} by
        simp_rw [card_filter]; exact sum_comm, sum_congr rfl fun m _ => hI.on m]
      simp
    have k5 : SS I I' M₂ N₂ ≤ ∑ p ∈ ({p : P × P' | M p.1 p.2} : Finset _),
        (#(DD I I' N p.1 p.2) + (#{m ∈ BB N N₁ | I p.1 m} + #{m ∈ BB N₁ N₂ | I p.1 m})) := by
      refine (sum_le_sum fun p _ => k2 p.1 p.2).trans (sum_le_sum_of_subset fun p hp => ?_)
      exact mem_filter.2 ⟨mem_univ _, (h1 _ _ (mem_filter.1 hp).2).1⟩
    refine k5.trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    have a1 := k4 (BB N N₁)
    have a2 := k4 (BB N₁ N₂)
    have a3 : d * #(BB N₁ N₂) ≤ S₀ := by
      have : d * (d * #(BB N₁ N₂)) ≤ d * S₀ := by nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have a4 : (#(BB N N₁) + #(BB N₁ N₂)) * (n + 1) ≤ 78 * S₀ := by
      calc _ ≤ (#(BB N N₁) + #(BB N₁ N₂)) * (26 * d) := Nat.mul_le_mul_left _ (by omega)
        _ = 26 * (d * #(BB N N₁) + d * #(BB N₁ N₂)) := by ring
        _ ≤ 26 * (2 * S₀ + S₀) := by gcongr
        _ = _ := by ring
    have h4' : ∑ p ∈ ({p : P × P' | M p.1 p.2} : Finset _), #(DD I I' N p.1 p.2) ≤ S₀ := h4
    nlinarith

set_option maxHeartbeats 1000000 in
/-- **Trimming.** -/
theorem trim (hI : Pl I n) (hI' : Pl I' s) (hn : n ≤ 25 * d) (hs : s ≤ 25 * d) (hd : 104 ≤ d)
    {S₀ u : ℕ} (hS : 100 * S₀ ≤ d * d * d) {M : P → P' → Prop} {N : L → L' → Prop} (hM : PM M) (hN : PM N)
    (s1 : SS I I' M N ≤ S₀) (s2 : SS I' I (flip M) (flip N) ≤ S₀)
    (s3 : SS (flip I) (flip I') N M ≤ S₀) (s4 : SS (flip I') (flip I) (flip N) (flip M) ≤ S₀)
    (u1 : #(UU M) ≤ u) (u2 : #(UU (flip M)) ≤ u) (u3 : #(UU N) ≤ u) (u4 : #(UU (flip N)) ≤ u) :
    ∃ M' N', Inv I I' M' N' (4 * d) (103 * S₀ + 8 * (d * u)) := by
  let M₁ : P → P' → Prop := fun x q => M x q ∧ #(DD I I' N x q) ≤ d ∧ #(DD I' I (flip N) q x) ≤ d
  let N₁ : L → L' → Prop := fun x q => N x q ∧ #(DD (flip I) (flip I') M x q) ≤ d ∧
    #(DD (flip I') (flip I) (flip M) q x) ≤ d
  let M₂ : P → P' → Prop := fun x q => M₁ x q ∧ #{m ∈ BB N N₁ | I x m} ≤ d ∧
    #{m ∈ BB (flip N) (flip N₁) | I' q m} ≤ d
  let N₂ : L → L' → Prop := fun x q => N₁ x q ∧ #{m ∈ BB M M₁ | I m x} ≤ d ∧
    #{m ∈ BB (flip M) (flip M₁) | I' m q} ≤ d
  have neg : ∀ {a : Prop} {b c : ℕ}, a → ¬ (a ∧ b ≤ d ∧ c ≤ d) → d < b ∨ d < c := by
    intro a b c ha h; by_contra hh; push Not at hh; exact h ⟨ha, hh⟩
  have r1 : d * #(BB M M₁) ≤ 2 * S₀ := by
    have := round1 (d := d) (I := I) (I' := I') (N := N) (M₁ := M₁) hM fun x q a b => neg a b
    omega
  have r2 : d * #(BB (flip M) (flip M₁)) ≤ 2 * S₀ := by
    have := round1 (d := d) (I := I') (I' := I) (N := flip N) (M₁ := flip M₁) hM.flip
      fun x q a b => (neg a b).symm
    change d * _ ≤ _ + SS I I' M N at this
    omega
  have r3 : d * #(BB N N₁) ≤ 2 * S₀ := by
    have := round1 (d := d) (I := flip I) (I' := flip I') (N := M) (M₁ := N₁) hN fun x q a b => neg a b
    omega
  have r4 : d * #(BB (flip N) (flip N₁)) ≤ 2 * S₀ := by
    have := round1 (d := d) (I := flip I') (I' := flip I) (N := flip M) (M₁ := flip N₁) hN.flip
      fun x q a b => (neg a b).symm
    change d * _ ≤ _ + SS (flip I) (flip I') N M at this
    omega
  have sm : ∀ {b : ℕ}, d * b ≤ 2 * S₀ → 50 * b ≤ d * d := by
    intro b hb
    have : d * (50 * b) ≤ d * (d * d) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have pM₁ : PM M₁ := ⟨fun a b => hM.r a.1 b.1, fun a b => hM.l a.1 b.1⟩
  have pN₁ : PM N₁ := ⟨fun a b => hN.r a.1 b.1, fun a b => hN.l a.1 b.1⟩
  have c : ∀ {a b e : ℕ}, d * e ≤ 26 * (a + b) → d * a ≤ 2 * S₀ → d * b ≤ 2 * S₀ → d * d * e ≤ 104 * S₀ := by
    intro a b e h1 h2 h3; nlinarith
  have t1 : d * d * #(BB M₁ M₂) ≤ 104 * S₀ := c (round2 hI hI' hn hs (by omega) pM₁ _ _ (sm r3) (sm r4)
    fun x q a b => neg a b) r3 r4
  have t2 : d * d * #(BB (flip M₁) (flip M₂)) ≤ 104 * S₀ := c (round2 hI' hI hs hn (by omega) pM₁.flip _ _
    (sm r4) (sm r3) fun x q a b => (neg a b).symm) r4 r3
  have t3 : d * d * #(BB N₁ N₂) ≤ 104 * S₀ := c (round2 hI.dual hI'.dual hn hs (by omega) pN₁ _ _ (sm r1) (sm r2)
    fun x q a b => neg a b) r1 r2
  have t4 : d * d * #(BB (flip N₁) (flip N₂)) ≤ 104 * S₀ := c (round2 hI'.dual hI.dual hs hn (by omega) pN₁.flip _ _
    (sm r2) (sm r1) fun x q a b => (neg a b).symm) r2 r1
  have c1 := core (I := I) (I' := I') (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) hI hn hd hS hM
    (fun x q h => ⟨h.1.1, h.1.2.1, h.2.1⟩) r3 t3 s1
  have c2 := core (I := I') (I' := I) (M₂ := flip M₂) (N₁ := flip N₁) (N₂ := flip N₂) hI' hs hd hS hM.flip
    (fun q x h => ⟨h.1.1, h.1.2.2, h.2.2⟩) r4 t4 s2
  have c3 := core (I := flip I) (I' := flip I') (M₂ := N₂) (N₁ := M₁) (N₂ := M₂) hI.dual hn hd hS hN
    (fun x q h => ⟨h.1.1, h.1.2.1, h.2.1⟩) r1 t1 s3
  have c4 := core (I := flip I') (I' := flip I) (M₂ := flip N₂) (N₁ := flip M₁) (N₂ := flip M₂) hI'.dual hs hd hS hN.flip
    (fun q x h => ⟨h.1.1, h.1.2.2, h.2.2⟩) r2 t2 s4
  have w : ∀ {a b e : ℕ}, d * a ≤ 2 * S₀ → d * d * b ≤ 104 * S₀ → e ≤ u + a + b → d * e ≤ d * u + 3 * S₀ := by
    intro a b e h1 h2 h3
    have h4 : d * b ≤ S₀ := by
      have : d * (d * b) ≤ d * S₀ := by nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have := Nat.mul_le_mul_left d h3
    nlinarith
  have w1 := w r1 t1 (e := #(UU M₂)) (by have := UU_BB (M := M) (M' := M₁); have := UU_BB (M := M₁) (M' := M₂); omega)
  have w2 := w r2 t2 (e := #(UU (flip M₂))) (by
    have := UU_BB (M := flip M) (M' := flip M₁); have := UU_BB (M := flip M₁) (M' := flip M₂); omega)
  have w3 := w r3 t3 (e := #(UU N₂)) (by have := UU_BB (M := N) (M' := N₁); have := UU_BB (M := N₁) (M' := N₂); omega)
  have w4 := w r4 t4 (e := #(UU (flip N₂))) (by
    have := UU_BB (M := flip N) (M' := flip N₁); have := UU_BB (M := flip N₁) (M' := flip N₂); omega)
  exact ⟨M₂, N₂, ⟨⟨fun a b => pM₁.r a.1 b.1, fun a b => pM₁.l a.1 b.1⟩, c1.1, fun x q h => c2.1 q x h,
      by have := c1.2; nlinarith, by have := c2.2; nlinarith⟩,
    ⟨⟨fun a b => pN₁.r a.1 b.1, fun a b => pN₁.l a.1 b.1⟩, c3.1, fun x q h => c4.1 q x h,
      by have := c3.2; nlinarith, by have := c4.2; nlinarith⟩⟩

end

end DesarguesGap
