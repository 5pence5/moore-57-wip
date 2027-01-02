import Match

/-!
# A good partial matching extends to a full one
-/

open Finset Classical

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

variable {P L P' L' : Type*} [Fintype P] [Fintype L] [Fintype P'] [Fintype L']
variable {I : P → L → Prop} {I' : P' → L' → Prop} {M : P → P' → Prop} {N : L → L' → Prop}
variable {n s : ℕ}

/-- add a pair -/
def addp {α β : Type*} (M : α → β → Prop) (x : α) (q : β) : α → β → Prop :=
  fun a b => M a b ∨ (a = x ∧ b = q)

lemma UU_addp {α β : Type*} [Fintype α] {M : α → β → Prop} {x : α} {q : β} (hx : x ∈ UU M) :
    #(UU (addp M x q)) + 1 = #(UU M) := by
  have : UU (addp M x q) = (UU M).erase x := by
    ext a
    simp only [UU, addp, mem_filter, mem_univ, true_and, mem_erase, not_or, not_and]
    constructor
    · exact fun h => ⟨fun e => (h q).2 e rfl, fun b => (h b).1⟩
    · exact fun h b => ⟨h.2 b, fun e => absurd e h.1⟩
  rw [this, card_erase_add_one hx]

lemma flip_addp {α β : Type*} (M : α → β → Prop) (x : α) (q : β) :
    flip (addp M x q) = addp (flip M) q x := by
  funext a b; simp only [flip, addp]; rw [and_comm]

lemma DD_mono {M M' : P → P' → Prop} (h : ∀ x q, M x q → M' x q) (m : L) (m' : L') :
    DD (flip I) (flip I') M' m m' ⊆ DD (flip I) (flip I') M m m' := by
  intro x hx
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨mem_univ _, h1, fun ⟨q, h3, h4⟩ => h2 ⟨q, h _ _ h3, h4⟩⟩

lemma SS_mono {M M' : P → P' → Prop} (h : ∀ x q, M x q → M' x q) :
    SS (flip I) (flip I') N M' ≤ SS (flip I) (flip I') N M :=
  sum_le_sum fun p _ => card_le_card (DD_mono h p.1 p.2)

lemma SS_addp {x : P} {q : P'} : SS I I' (addp M x q) N ≤ SS I I' M N + #(DD I I' N x q) := by
  have : ({p : P × P' | addp M x q p.1 p.2} : Finset _) ⊆ insert (x, q) ({p : P × P' | M p.1 p.2} : Finset _) := by
    intro p hp
    rcases (mem_filter.1 hp).2 with h | ⟨h1, h2⟩
    · exact mem_insert_of_mem (by simpa using h)
    · exact mem_insert.2 (Or.inl (Prod.ext h1 h2))
  refine (sum_le_sum_of_subset this).trans ?_
  by_cases h : (x, q) ∈ ({p : P × P' | M p.1 p.2} : Finset _)
  · rw [insert_eq_of_mem h]; exact Nat.le_add_right _ _
  · rw [sum_insert h, add_comm]; exact le_rfl

lemma Inv.add {c S : ℕ} (h : Inv I I' M N c S) {x : P} {q : P'} (hx : x ∈ UU M) (hq : q ∈ UU (flip M))
    (h1 : #(DD I I' N x q) ≤ c) (h2 : #(DD I' I (flip N) q x) ≤ c) : Inv I I' (addp M x q) N c S := by
  have hx' := mem_UU.1 hx
  have hq' := mem_UU.1 hq
  have u1 := UU_addp (q := q) hx
  have u2 : #(UU (flip (addp M x q))) + 1 = #(UU (flip M)) := by rw [flip_addp]; exact UU_addp hq
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ⟨h.l.pM, ?_, ?_, ?_, ?_⟩⟩
  · rintro a b b' (e | ⟨rfl, rfl⟩) (e' | ⟨e1, rfl⟩)
    · exact h.p.pM.r e e'
    · subst e1; exact absurd e (hx' _)
    · exact absurd e' (hx' _)
    · rfl
  · rintro a a' b (e | ⟨rfl, rfl⟩) (e' | ⟨rfl, e1⟩)
    · exact h.p.pM.l e e'
    · subst e1; exact absurd e (hq' _)
    · exact absurd e' (hq' _)
    · rfl
  · rintro a b (e | ⟨rfl, rfl⟩)
    · exact h.p.d1 _ _ e
    · exact h1
  · rintro a b (e | ⟨rfl, rfl⟩)
    · exact h.p.d2 _ _ e
    · exact h2
  · have := h.p.s1
    have := SS_addp (I := I) (I' := I') (M := M) (N := N) (x := x) (q := q)
    rw [← u1, ← u2] at *
    nlinarith
  · have := h.p.s2
    have := SS_addp (I := I') (I' := I) (M := flip M) (N := flip N) (x := q) (q := x)
    rw [← flip_addp] at this
    rw [← u1, ← u2] at *
    nlinarith
  · exact fun m m' hm => (card_le_card (DD_mono (fun a b => Or.inl) m m')).trans (h.l.d1 m m' hm)
  · exact fun m m' hm => (card_le_card (DD_mono (M := flip M) (M' := flip (addp M x q))
      (fun a b => Or.inl) m' m)).trans (h.l.d2 m m' hm)
  · exact (Nat.add_le_add_right (SS_mono fun a b => Or.inl) _).trans h.l.s1
  · exact (Nat.add_le_add_right (SS_mono (M := flip M) (M' := flip (addp M x q)) (N := flip N)
      fun a b => Or.inl) _).trans h.l.s2

/-- the sizes -/
structure Par (n s d k S : ℕ) : Prop where
  n1 : 20 * d ≤ n
  n2 : n ≤ 25 * d
  s1 : 20 * d ≤ s
  s2 : s ≤ 25 * d
  ns : n ≤ s + 2 * d
  sn : s ≤ n + 2 * d
  k1 : 400 ≤ k
  k2 : k * k ≤ 4 * d
  hS : 4 * S ≤ d * d * k

lemma Par.swap {n s d k S : ℕ} (h : Par n s d k S) : Par s n d k S :=
  ⟨h.s1, h.s2, h.n1, h.n2, h.sn, h.ns, h.k1, h.k2, h.hS⟩

/-- an unmatched point whose lines are mostly matched meets many unmatched points -/
lemma far {d k S : ℕ} (hI : Pl I n) (hI' : Pl I' s) (h : Inv I I' M N (4 * d) S) (hp : Par n s d k S)
    (hmax : ∀ x ∈ UU M, ∀ q ∈ UU (flip M), ¬ (#(DD I I' N x q) ≤ 4 * d ∧ #(DD I' I (flip N) q x) ≤ 4 * d))
    {x : P} (hx : x ∈ UU M) (hW : #{m ∈ UU N | I x m} < d) :
    d * k ≤ 2 * ∑ e ∈ ({e : L × L' | N e.1 e.2 ∧ I x e.1} : Finset _), #{q ∈ UU (flip M) | I' q e.2} := by
  have hx' := mem_UU.1 hx
  have hk1 := hp.k1
  have hn1 := hp.n1
  have hsn := hp.sn
  set Nx : Finset (L × L') := {e : L × L' | N e.1 e.2 ∧ I x e.1} with hNx
  set Λ : Finset L' := Nx.image Prod.snd with hΛ
  have isnd : Set.InjOn Prod.snd (Nx : Set (L × L')) := by
    intro a ha b hb e
    have ha := (mem_filter.1 (mem_coe.1 ha)).2.1
    have hb := (mem_filter.1 (mem_coe.1 hb)).2.1
    exact Prod.ext (h.l.pM.l ha (e ▸ hb)) e
  have mΛ : ∀ m', m' ∈ Λ ↔ ∃ m, N m m' ∧ I x m := by
    intro m'
    simp only [hΛ, hNx, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨e, h1, rfl⟩; exact ⟨e.1, h1⟩
    · rintro ⟨m, h1⟩; exact ⟨(m, m'), h1, rfl⟩
  have cΛ : n + 1 < #Λ + d := by
    have h1 : ({m | I x m} : Finset L) ⊆ Nx.image Prod.fst ∪ ({m ∈ UU N | I x m} : Finset L) := by
      intro m hm
      have hm : I x m := by simpa using hm
      by_cases hc : ∃ m', N m m'
      · obtain ⟨m', hm'⟩ := hc
        exact mem_union_left _ (mem_image.2 ⟨(m, m'), mem_filter.2 ⟨mem_univ _, hm', hm⟩, rfl⟩)
      · push Not at hc
        exact mem_union_right _ (mem_filter.2 ⟨mem_UU.2 hc, hm⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [hI.th] at h2
    have h3 : #(Nx.image Prod.fst) ≤ #Λ := by rw [hΛ, card_image_of_injOn isnd]; exact card_image_le
    omega
  have hmiss : ∀ q, d ≤ #{m' ∈ Λ | ¬ I' q m'} := by
    intro q
    by_contra hlt
    push Not at hlt
    have h4 := card_filter_add_card_filter_not (s := Λ) (fun m' => I' q m')
    by_cases hq : ∃ y, M y q
    · obtain ⟨y, hy⟩ := hq
      have hxy : x ≠ y := fun e => hx' q (e ▸ hy)
      obtain ⟨m₀, m1, m2⟩ := hI.jn x y hxy
      have h5 : ({m' ∈ Λ | I' q m'} : Finset L') ⊆ DD I' I (flip N) q y ∪ ({m' | N m₀ m'} : Finset L') := by
        intro m' hm'
        obtain ⟨h6, h7⟩ := mem_filter.1 hm'
        by_cases hc : ∃ m, N m m' ∧ I y m
        · obtain ⟨m, h8, h9⟩ := hc
          obtain ⟨m₃, h10, h11⟩ := (mΛ m').1 h6
          obtain rfl : m₃ = m := h.l.pM.l h10 h8
          have : m₃ = m₀ := (hI.uq h11 h9 m1 m2).resolve_left hxy
          exact mem_union_right _ (by subst this; simpa using h10)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h7, hc⟩)
      have h6 := (card_le_card h5).trans (card_union_le _ _)
      have h7 : #({m' | N m₀ m'} : Finset L') ≤ 1 := card_le_one.2 fun a ha b hb =>
        h.l.pM.r (mem_filter.1 ha).2 (mem_filter.1 hb).2
      have h8 := h.p.d2 y q hy
      omega
    · push Not at hq
      refine hmax x hx q (mem_UU.2 hq) ⟨?_, ?_⟩
      · have h5 : DD I I' N x q ⊆ ({m ∈ UU N | I x m} : Finset L) ∪
            ({e ∈ Nx | ¬ I' q e.2} : Finset (L × L')).image Prod.fst := by
          intro m hm
          obtain ⟨-, h6, h7⟩ := mem_filter.1 hm
          by_cases hc : ∃ m', N m m'
          · obtain ⟨m', h8⟩ := hc
            exact mem_union_right _ (mem_image.2 ⟨(m, m'), mem_filter.2 ⟨mem_filter.2
              ⟨mem_univ _, h8, h6⟩, fun h9 => h7 ⟨m', h8, h9⟩⟩, rfl⟩)
          · push Not at hc
            exact mem_union_left _ (mem_filter.2 ⟨mem_UU.2 hc, h6⟩)
        have h6 := (card_le_card h5).trans (card_union_le _ _)
        have h7 : #(({e ∈ Nx | ¬ I' q e.2} : Finset (L × L')).image Prod.fst) ≤ #{m' ∈ Λ | ¬ I' q m'} := by
          refine card_image_le.trans (card_le_card_of_injOn Prod.snd (fun e he => ?_)
            (isnd.mono fun e he => (mem_filter.1 (mem_coe.1 he)).1))
          obtain ⟨h8, h9⟩ := mem_filter.1 he
          exact mem_coe.2 (mem_filter.2 ⟨mem_image_of_mem _ h8, h9⟩)
        omega
      · have h5 : DD I' I (flip N) q x ⊆ ({m' | I' q m'} : Finset L') \ ({m' ∈ Λ | I' q m'} : Finset L') := by
          intro m' hm'
          obtain ⟨-, h6, h7⟩ := mem_filter.1 hm'
          exact mem_sdiff.2 ⟨by simpa using h6, fun h8 => h7 ((mΛ m').1 (mem_filter.1 h8).1)⟩
        have h6 := card_le_card h5
        rw [card_sdiff_of_subset (filter_subset_filter _ (subset_univ _)), hI'.th] at h6
        omega
  have hsp := spread hI' Λ d k hmiss (by
    have h1 : 19 * d ≤ #Λ - 1 := by omega
    have h2 : 19 * d ≤ #Λ := by omega
    have h3 := Nat.mul_le_mul h2 h1
    have h4 := Nat.mul_le_mul_left d hp.k2
    nlinarith)
  -- the matched points
  set Tt : Finset ((L × L') × (P' × P)) := {t | (N t.1.1 t.1.2 ∧ I x t.1.1) ∧
    (flip M) t.2.1 t.2.2 ∧ I' t.2.1 t.1.2 ∧ ¬ I t.2.2 t.1.1} with hTt
  have b1 : 3 * (4 * d) * #Tt ≤ S := by
    have h1 : #Tt = ∑ e ∈ Nx, #{p : P' × P | (flip M) p.1 p.2 ∧ I' p.1 e.2 ∧ ¬ I p.2 e.1} := by
      rw [← card_sigma]
      refine card_bij (fun t _ => ⟨t.1, t.2⟩) ?_ ?_ ?_
      · intro t ht
        have ht := (mem_filter.1 ht).2
        exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, ht.1⟩, mem_filter.2 ⟨mem_univ _, ht.2⟩⟩
      · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ e
        simp only [Sigma.mk.injEq, heq_eq_eq] at e
        exact Prod.ext e.1 e.2
      · rintro ⟨a, b⟩ hb
        obtain ⟨h1, h2⟩ := mem_sigma.1 hb
        exact ⟨(a, b), mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2, (mem_filter.1 h2).2⟩, rfl⟩
    rw [h1, mul_sum]
    have h2 := sum_le_sum fun e (he : e ∈ Nx) => tau hI' hI h.swap (by have := hp.s1; omega) (m := e.2) (m' := e.1)
      (show (flip N) e.2 e.1 from (mem_filter.1 he).2.1)
    refine h2.trans (le_trans ?_ ((Nat.le_add_right _ _).trans h.p.s1))
    rw [SS]
    simp_rw [← card_sigma]
    refine card_le_card_of_injOn (fun t => ⟨(t.2.1.2, t.2.1.1), t.2.2⟩) ?_ ?_
    · rintro ⟨e, p, l⟩ ht
      obtain ⟨-, h3⟩ := mem_sigma.1 (mem_coe.1 ht)
      obtain ⟨h3, h4⟩ := mem_sigma.1 h3
      exact mem_coe.2 (mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 h3).2.1⟩, h4⟩)
    · rintro ⟨e, p, l⟩ ht ⟨e', p', l'⟩ ht' he
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at he
      obtain ⟨⟨h5, h6⟩, h7⟩ := he
      obtain rfl : p = p' := Prod.ext h6 h5
      subst h7
      obtain ⟨h3, h4⟩ := mem_sigma.1 (mem_coe.1 ht)
      obtain ⟨h3', h4'⟩ := mem_sigma.1 (mem_coe.1 ht')
      have a1 := (mem_filter.1 h3).2
      have a2 := (mem_filter.1 h3').2
      have a3 := (mem_filter.1 (mem_sigma.1 h4).1).2
      have a4 := (mem_filter.1 (mem_sigma.1 h4').1).2
      have hne : x ≠ p.2 := fun e => hx' p.1 (e ▸ a3.1)
      have e1 : e.1 = e'.1 := (hI.uq a1.2 a3.2.2 a2.2 a4.2.2).resolve_left hne
      have : e = e' := Prod.ext e1 (h.l.pM.r a1.1 (e1 ▸ a2.1))
      subst this; rfl
  have b2 : ∑ q, (#{m' ∈ Λ | I' q m'} - 1) ≤ #Tt + ∑ q ∈ UU (flip M), #{m' ∈ Λ | I' q m'} := by
    rw [card_eq_sum_card_fiberwise (f := fun t : (L × L') × (P' × P) => t.2.1) (s := Tt) (t := univ) (fun _ _ => by simp),
      ← sum_filter_add_sum_filter_not univ (fun q => q ∈ UU (flip M)), add_comm]
    refine Nat.add_le_add ?_ ?_
    · refine le_trans (sum_le_sum fun q hq => ?_) (sum_le_sum_of_subset (filter_subset _ _))
      have hq := (mem_filter.1 hq).2
      have hq : ∃ y, M y q := by
        by_contra hh; push Not at hh
        exact hq (mem_UU.2 hh)
      obtain ⟨y, hy⟩ := hq
      have hxy : x ≠ y := fun e => hx' q (e ▸ hy)
      obtain ⟨m₀, m1, m2⟩ := hI.jn x y hxy
      have h5 : ({m' ∈ Λ | I' q m'} : Finset L') ⊆
          ({t ∈ Tt | t.2.1 = q} : Finset ((L × L') × (P' × P))).image (fun t => t.1.2) ∪ ({m' | N m₀ m'} : Finset L') := by
        intro m' hm'
        obtain ⟨h6, h7⟩ := mem_filter.1 hm'
        obtain ⟨m, h10, h11⟩ := (mΛ m').1 h6
        by_cases hc : I y m
        · have : m = m₀ := (hI.uq h11 hc m1 m2).resolve_left hxy
          exact mem_union_right _ (by subst this; simpa using h10)
        · exact mem_union_left _ (mem_image.2 ⟨((m, m'), (q, y)), mem_filter.2 ⟨mem_filter.2
            ⟨mem_univ _, ⟨h10, h11⟩, hy, h7, hc⟩, rfl⟩, rfl⟩)
      have h6 := (card_le_card h5).trans (card_union_le _ _)
      have h7 : #({m' | N m₀ m'} : Finset L') ≤ 1 := card_le_one.2 fun a ha b hb =>
        h.l.pM.r (mem_filter.1 ha).2 (mem_filter.1 hb).2
      have h8 := card_image_le (s := ({t ∈ Tt | t.2.1 = q} : Finset ((L × L') × (P' × P)))) (f := fun t => t.1.2)
      omega
    · rw [filter_mem_eq_inter, univ_inter]
      exact sum_le_sum fun q _ => Nat.sub_le _ _
  have b3 : ∑ q ∈ UU (flip M), #{m' ∈ Λ | I' q m'} = ∑ e ∈ Nx, #{q ∈ UU (flip M) | I' q e.2} := by
    rw [← sum_image (s := Nx) (g := Prod.snd) (f := fun m' => #{q ∈ UU (flip M) | I' q m'}) isnd]
    simp_rw [card_filter]; exact sum_comm
  rw [b3] at b2
  have b4 := hsp.trans b2
  have b5 : 48 * #Tt ≤ d * k := by
    have h1 := hp.hS
    have h2 : d * (48 * #Tt) ≤ d * (d * k) := by nlinarith
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · omega
    · exact Nat.le_of_mul_le_mul_left h2 h0
  omega

/-- there are few unmatched points if there are few unmatched lines and points of the other plane -/
lemma half_empty {d k S B : ℕ} (hI : Pl I n) (hI' : Pl I' s) (h : Inv I I' M N (4 * d) S)
    (hp : Par n s d k S)
    (hmax : ∀ x ∈ UU M, ∀ q ∈ UU (flip M), ¬ (#(DD I I' N x q) ≤ 4 * d ∧ #(DD I' I (flip N) q x) ≤ 4 * d))
    (h1 : #(UU (flip M)) ≤ B) (h2 : #(UU N) ≤ B) : 2 * #(UU M) ≤ B := by
  have hk1 := hp.k1
  have hk2 := hp.k2
  have hd0 : 40000 ≤ d := by nlinarith
  set V₁ : Finset P := {x ∈ UU M | d ≤ #{m ∈ UU N | I x m}} with hV1
  set V₂ : Finset P := {x ∈ UU M | ¬ d ≤ #{m ∈ UU N | I x m}} with hV2
  have e0 : #V₁ + #V₂ = #(UU M) := card_filter_add_card_filter_not _
  have hkd : 100 * k ≤ d := by nlinarith
  have hdk : 400 * d ≤ d * k := by nlinarith
  have hUS : 16 * (#(UU M) + #(UU (flip M))) ≤ d * k := by
    have h3 := (Nat.le_add_left _ _).trans h.p.s1
    have h4 := hp.hS
    have : d * (16 * (#(UU M) + #(UU (flip M)))) ≤ d * (d * k) := by nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hn2 := hp.n2
  have hs2 := hp.s2
  have a1 : 16 * #V₁ ≤ B := by
    have h3 := rich hI V₁ (UU N) d fun x hx => (mem_filter.1 hx).2
    have h4 : 8 * (n + #V₁) ≤ d * k := by omega
    have h5 : 8 * (#V₁ * d ^ 2) ≤ B * (d * k) := by
      calc _ ≤ 8 * (#(UU N) * (n + #V₁)) := Nat.mul_le_mul_left _ h3
        _ = #(UU N) * (8 * (n + #V₁)) := by ring
        _ ≤ _ := Nat.mul_le_mul h2 h4
    have h6 : d * d * (16 * #V₁) ≤ d * d * B := by
      calc _ = 2 * (8 * (#V₁ * d ^ 2)) := by ring
        _ ≤ 2 * (B * (d * k)) := Nat.mul_le_mul_left _ h5
        _ = d * B * (2 * k) := by ring
        _ ≤ d * B * d := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h6 (by positivity)
  have a2 : 16 * #V₂ ≤ B := by
    have h3 : #V₂ * (d * k) ≤ 2 * ∑ e ∈ ({e : L × L' | N e.1 e.2} : Finset _),
        #{x ∈ V₂ | I x e.1} * #{q ∈ UU (flip M) | I' q e.2} := by
      have h4 := card_nsmul_le_sum V₂ _ (d * k) fun x hx =>
        far hI hI' h hp hmax (mem_filter.1 hx).1 (not_le.1 (mem_filter.1 hx).2)
      rw [smul_eq_mul, ← mul_sum] at h4
      refine h4.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
      have h5 : ∀ x, ({e : L × L' | N e.1 e.2 ∧ I x e.1} : Finset _) =
          ({e : L × L' | N e.1 e.2} : Finset _).filter fun e => I x e.1 := fun x => (filter_filter _ _ _).symm
      rw [sum_congr rfl fun x _ => by rw [h5, sum_filter], sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [card_filter _ V₂, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    have h4 : (∑ e ∈ ({e : L × L' | N e.1 e.2} : Finset _),
        #{x ∈ V₂ | I x e.1} * #{q ∈ UU (flip M) | I' q e.2}) ^ 2 ≤
        (#V₂ * (n + #V₂)) * (#(UU (flip M)) * (s + #(UU (flip M)))) := by
      refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (Nat.mul_le_mul ?_ ?_)
      · refine le_trans (le_of_eq ?_) ((sum_le_sum_of_subset (subset_univ
          ((({e : L × L' | N e.1 e.2} : Finset _)).image Prod.fst))).trans (sq_count hI V₂))
        rw [sum_image (f := fun m => #{x ∈ V₂ | I x m} ^ 2)]
        intro a ha b hb e
        have ha := (mem_filter.1 (mem_coe.1 ha)).2
        have hb := (mem_filter.1 (mem_coe.1 hb)).2
        exact Prod.ext e (h.l.pM.r ha (e ▸ hb))
      · refine le_trans (le_of_eq ?_) ((sum_le_sum_of_subset (subset_univ
          ((({e : L × L' | N e.1 e.2} : Finset _)).image Prod.snd))).trans (sq_count hI' (UU (flip M))))
        rw [sum_image (f := fun m => #{x ∈ UU (flip M) | I' x m} ^ 2)]
        intro a ha b hb e
        have ha := (mem_filter.1 (mem_coe.1 ha)).2
        have hb := (mem_filter.1 (mem_coe.1 hb)).2
        exact Prod.ext (h.l.pM.l ha (e ▸ hb)) e
    rcases Nat.eq_zero_or_pos #V₂ with h0 | h0
    · omega
    have h5 : 8 * (n + #V₂) ≤ d * k := by omega
    have h6 : 8 * (s + #(UU (flip M))) ≤ d * k := by omega
    have h7 : (#V₂ * (d * k)) ^ 2 ≤ 4 * ((#V₂ * (n + #V₂)) * (#(UU (flip M)) * (s + #(UU (flip M))))) := by
      refine (Nat.pow_le_pow_left h3 2).trans ?_
      rw [mul_pow]; exact Nat.mul_le_mul_left _ h4
    have h8 : (#V₂ * (d * k) ^ 2) * (16 * #V₂) ≤ (#V₂ * (d * k) ^ 2) * B := by
      calc _ = 16 * (#V₂ * (d * k)) ^ 2 := by ring
        _ ≤ 16 * (4 * ((#V₂ * (n + #V₂)) * (#(UU (flip M)) * (s + #(UU (flip M)))))) :=
            Nat.mul_le_mul_left _ h7
        _ = #V₂ * ((8 * (n + #V₂)) * (8 * (s + #(UU (flip M))))) * #(UU (flip M)) := by ring
        _ ≤ #V₂ * ((d * k) * (d * k)) * B := by gcongr
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h8 (by positivity)
  omega

/-- **A good partial matching extends to a full one.** -/
theorem full {d k S : ℕ} (hI : Pl I n) (hI' : Pl I' s) (hp : Par n s d k S) :
    ∀ μ, ∀ M N, Inv I I' M N (4 * d) S →
      #(UU M) + #(UU (flip M)) + (#(UU N) + #(UU (flip N))) ≤ μ →
      ∃ M' N', Inv I I' M' N' (4 * d) S ∧ UU M' = ∅ ∧ UU (flip M') = ∅ ∧ UU N' = ∅ ∧ UU (flip N') = ∅ := by
  intro μ
  induction μ with
  | zero =>
    intro M N h h0
    refine ⟨M, N, h, ?_, ?_, ?_, ?_⟩ <;> refine card_eq_zero.1 ?_ <;> omega
  | succ μ ih =>
    intro M N h hμ
    by_cases h1 : ∃ x ∈ UU M, ∃ q ∈ UU (flip M), #(DD I I' N x q) ≤ 4 * d ∧ #(DD I' I (flip N) q x) ≤ 4 * d
    · obtain ⟨x, hx, q, hq, h2, h3⟩ := h1
      refine ih _ N (h.add hx hq h2 h3) ?_
      have u1 := UU_addp (q := q) hx
      have u2 : #(UU (flip (addp M x q))) + 1 = #(UU (flip M)) := by rw [flip_addp]; exact UU_addp hq
      omega
    by_cases h1' : ∃ x ∈ UU N, ∃ q ∈ UU (flip N), #(DD (flip I) (flip I') M x q) ≤ 4 * d ∧
        #(DD (flip I') (flip I) (flip M) q x) ≤ 4 * d
    · obtain ⟨x, hx, q, hq, h2, h3⟩ := h1'
      refine ih M _ (h.dual.add hx hq h2 h3).dual ?_
      have u1 := UU_addp (q := q) hx
      have u2 : #(UU (flip (addp N x q))) + 1 = #(UU (flip N)) := by rw [flip_addp]; exact UU_addp hq
      omega
    push Not at h1 h1'
    set B := max (max #(UU M) #(UU (flip M))) (max #(UU N) #(UU (flip N))) with hB
    have g1 := half_empty (B := B) hI hI' h hp (fun x hx q hq hh => absurd hh.2 (not_le.2 (h1 x hx q hq hh.1)))
      (by omega) (by omega)
    have g2 := half_empty (B := B) hI' hI h.swap hp.swap
      (fun q hq x hx hh => absurd hh.1 (not_le.2 (h1 x hx q hq hh.2))) (by change #(UU M) ≤ B; omega) (by omega)
    have g3 := half_empty (B := B) hI.dual hI'.dual h.dual hp
      (fun x hx q hq hh => absurd hh.2 (not_le.2 (h1' x hx q hq hh.1))) (by omega) (by omega)
    have g4 := half_empty (B := B) hI'.dual hI.dual h.dual.swap hp.swap
      (fun q hq x hx hh => absurd hh.1 (not_le.2 (h1' x hx q hq hh.2))) (by change #(UU N) ≤ B; omega) (by omega)
    refine ⟨M, N, h, ?_, ?_, ?_, ?_⟩ <;> refine card_eq_zero.1 ?_ <;> omega

end

end DesarguesGap
