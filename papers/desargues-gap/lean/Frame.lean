import Pln

/-!
# Two good lines

If a plane `J` differs from `I` on some line, but little on every line and at every point, then there
are two lines on which nearly all pairs are good and the changes are in general position.
-/

open Finset Classical

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

variable {P L : Type*} [Fintype P] [Fintype L] {I J : P → L → Prop} {n R : ℕ}

lemma sum_swap {α β : Type*} [Fintype β] (S : Finset α) (p : α → β → Prop) :
    ∑ b, #{a ∈ S | p a b} = ∑ a ∈ S, #{b | p a b} := by
  simp_rw [card_filter]; exact sum_comm

lemma pick_le {α : Type*} {T : Finset α} (hT : T.Nonempty) (W : α → ℕ) (B : ℕ)
    (h : ∑ a ∈ T, W a ≤ #T * B) : ∃ a ∈ T, W a ≤ B :=
  exists_le_of_sum_le hT (by rwa [sum_const, smul_eq_mul])

/-- if one line changes, at least half of the lines change -/
lemma many_changed (hI : Pl I n) (hJ : Pl J n) (hG : ∀ x, #(GG I J x) ≤ R)
    (hO : ∀ m, #(OO I J m) ≤ R) (hE : 2000 * (R + R * R) ≤ n) {m₁ : L} (h1 : (OO I J m₁).Nonempty) :
    n ^ 2 + n + 1 ≤ 2 * #{m | (OO I J m).Nonempty} := by
  set E := R + R * R with hEd
  set S : Finset P := {x | I x m₁ ∧ x ∉ Bad I J m₁} with hS
  have cS : n + 1 ≤ #S + E := by
    have : ({x | I x m₁} : Finset P) ⊆ S ∪ Bad I J m₁ := by
      intro x hx
      by_cases hb : x ∈ Bad I J m₁
      · exact mem_union_right _ hb
      · exact mem_union_left _ (by simpa [hS] using ⟨by simpa using hx, hb⟩)
    have := (card_le_card this).trans (card_union_le _ _)
    have := card_Bad hI hJ hG hO m₁
    have := hI.on m₁
    omega
  have hG' : ∀ m, #(GG (flip I) (flip J) m) ≤ R := fun m =>
    (card_OO_swap hI hJ m).symm.le.trans (hO m)
  have hO' : ∀ x, #(OO (flip I) (flip J) x) ≤ R := fun x =>
    (card_GG_swap hI hJ x).symm.le.trans (hG x)
  let F : P → Finset L := fun x => {m | I x m ∧ m ≠ m₁ ∧ m ∉ Bad (flip I) (flip J) x}
  have cF : ∀ x ∈ S, n - E ≤ #(F x) := by
    intro x hx
    have : ({m | I x m} : Finset L) ⊆ (F x ∪ Bad (flip I) (flip J) x) ∪ {m₁} := by
      intro m hm
      by_cases h2 : m = m₁
      · exact mem_union_right _ (by simp [h2])
      by_cases hb : m ∈ Bad (flip I) (flip J) x
      · exact mem_union_left _ (mem_union_right _ hb)
      · exact mem_union_left _ (mem_union_left _ (by simpa [F] using ⟨by simpa using hm, h2, hb⟩))
    have := (card_le_card this).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    have := card_Bad hI.dual hJ.dual hG' hO' x
    have := hI.th x
    rw [card_singleton] at *
    omega
  have key : #S * (n - E) ≤ #{m | (OO I J m).Nonempty} := by
    have h2 := sum_le_sum cF
    rw [sum_const, smul_eq_mul, ← card_sigma] at h2
    refine h2.trans (card_le_card_of_injOn (fun t => t.2) ?_ ?_)
    · rintro ⟨x, m⟩ hm
      obtain ⟨hx, hm⟩ := mem_sigma.1 hm
      obtain ⟨-, hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨-, hm1, -, hm2⟩ := mem_filter.1 hm
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      obtain ⟨o, ho⟩ := h1
      have a1 : ∃ k ∈ GG I J x, I o k := by
        by_contra hh
        exact hx2 (mem_filter.2 ⟨mem_univ _, hx1, fun h => hh (h.2 o ho)⟩)
      obtain ⟨k, hk, -⟩ := a1
      have a2 : 0 < #(GG J I x) := by
        rw [← card_GG_swap hI hJ]; exact card_pos.2 ⟨k, hk⟩
      obtain ⟨k', hk'⟩ := card_pos.1 a2
      have a3 : ∃ y ∈ GG (flip I) (flip J) m, I y k' := by
        by_contra hh
        exact hm2 (mem_filter.2 ⟨mem_univ _, hm1, fun h => hh (h.2 k' hk')⟩)
      obtain ⟨y, hy, -⟩ := a3
      have a4 : 0 < #(OO J I m) := card_pos.2 ⟨y, hy⟩
      rw [← card_OO_swap hI hJ] at a4
      exact card_pos.1 a4
    · rintro ⟨x, m⟩ hm ⟨x', m'⟩ hm' e
      obtain ⟨hx, hm⟩ := mem_sigma.1 (mem_coe.1 hm)
      obtain ⟨hx', hm'⟩ := mem_sigma.1 (mem_coe.1 hm')
      have e : m = m' := e
      subst e
      have b := (mem_filter.1 hm).2
      have b' := (mem_filter.1 hm').2
      have : x = x' := (hI.uq b.1 b'.1 (mem_filter.1 hx).2.1 (mem_filter.1 hx').2.1).resolve_right b.2.1
      subst this; rfl
  obtain ⟨d, hd⟩ : ∃ d, n = d + E := ⟨n - E, by omega⟩
  have h3 : n - E = d := by omega
  rw [h3] at key
  have h4 : (d + 1) * d ≤ #S * d := Nat.mul_le_mul_right _ (by omega)
  have h5 : 1999 * E ≤ d := by omega
  have h6 : 2 ≤ n := hI.two
  have h7 : n ^ 2 + n + 1 ≤ 2 * ((d + 1) * d) := by
    rcases Nat.eq_zero_or_pos E with h0 | h0
    · rw [hd, h0]; nlinarith
    · rw [hd]; nlinarith
  omega

/-- two lines through `x` with a common point on `u` are gained by `x` -/
def Db (I J : P → L → Prop) (x : P) (u : L) : Prop :=
  ∃ k ∈ GG I J x, ∃ k' ∈ GG I J x, k ≠ k' ∧ ∃ y, I y u ∧ I y k ∧ I y k'

lemma card_Db (hI : Pl I n) (hG : ∀ x, #(GG I J x) ≤ R) (x : P) :
    #{u | Db I J x u} ≤ R * R * (n + 1) := by
  refine (card_le_mul _ (GG I J x).offDiag (fun u k => ∃ y, I y u ∧ I y k.1 ∧ I y k.2) (n + 1)
    ?_ ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro u hu
    obtain ⟨k, hk, k', hk', hne, h⟩ := (mem_filter.1 hu).2
    exact ⟨(k, k'), mem_offDiag.2 ⟨hk, hk', hne⟩, h⟩
  · rintro ⟨k, k'⟩ hk
    have hne := (mem_offDiag.1 hk).2.2
    obtain ⟨y, h1, h2⟩ := hI.mt k k' hne
    rw [← hI.th y]
    refine card_le_card fun u hu => ?_
    obtain ⟨z, a, b, c⟩ := (mem_filter.1 hu).2
    have : z = y := (hI.uq b h1 c h2).resolve_right hne
    subst this; simpa using a
  · rw [offDiag_card]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (hG x) (hG x))

/-- **Two good lines.** -/
theorem exists_frame (hI : Pl I n) (hJ : Pl J n) (hG : ∀ x, #(GG I J x) ≤ R)
    (hO : ∀ m, #(OO I J m) ≤ R) (hE : 2000 * (R + R * R) ≤ n) {m₁ : L} (h1 : (OO I J m₁).Nonempty) :
    ∃ m₀ u, (OO I J m₀).Nonempty ∧ (∀ x ∈ OO I J m₀, ¬ I x u) ∧
      #{x | I x m₀ ∧ ¬ Gd I J x m₀} ≤ 24 * (R + R * R) ∧
      #{p : P × P | I p.1 m₀ ∧ I p.2 u ∧ p.1 ≠ p.2 ∧
        ∃ m, I p.1 m ∧ I p.2 m ∧ ¬ (Gd I J p.1 m ∧ Gd I J p.2 m)} ≤ 75 * (n * (R + R * R)) ∧
      #{x | I x m₀ ∧ Db I J x u} ≤ 75 * (R + R * R) := by
  have hT := many_changed hI hJ hG hO hE h1
  set E := R + R * R with hEd
  have h2n := hI.two
  set N := n ^ 2 + n + 1 with hN
  set T : Finset L := {m | (OO I J m).Nonempty} with hTd
  have hT0 : T.Nonempty := ⟨m₁, by simpa [hTd] using h1⟩
  set NB : Finset (P × L) := {p | I p.1 p.2 ∧ ¬ Gd I J p.1 p.2} with hNB
  have cNB : #NB ≤ 2 * (N * E) := card_not_Gd hI hJ hG hO
  set Z : Finset (P × P × L) := {z | z.1 ≠ z.2.1 ∧ I z.1 z.2.2 ∧ I z.2.1 z.2.2 ∧
    ¬ (Gd I J z.1 z.2.2 ∧ Gd I J z.2.1 z.2.2)} with hZ
  have cZ : #Z ≤ 2 * (#NB * (n + 1)) := by
    have : Z ⊆ ({z ∈ Z | (z.1, z.2.2) ∈ NB} : Finset _) ∪ ({z ∈ Z | (z.2.1, z.2.2) ∈ NB} : Finset _) := by
      intro z hz
      obtain ⟨-, a, b, c, d⟩ := mem_filter.1 hz
      by_cases h : Gd I J z.1 z.2.2
      · exact mem_union_right _ (mem_filter.2 ⟨hz, mem_filter.2 ⟨mem_univ _, c, fun h' => d ⟨h, h'⟩⟩⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hz, mem_filter.2 ⟨mem_univ _, b, h⟩⟩)
    have a1 : #({z ∈ Z | (z.1, z.2.2) ∈ NB} : Finset _) ≤ #NB * (n + 1) := by
      refine card_le_mul _ NB (fun z p => (z.1, z.2.2) = p) _
        (fun z hz => ⟨_, (mem_filter.1 hz).2, rfl⟩) fun p _ => ?_
      rw [← hI.on p.2]
      refine card_le_card_of_injOn (fun z => z.2.1) (fun z hz => ?_) ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 hz
        have h1 := (mem_filter.1 (mem_filter.1 h1).1).2
        subst h2
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1.2.2.1⟩)
      · rintro ⟨x, w, m⟩ hz ⟨x', w', m'⟩ hz' e
        have h1 := (mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm
        simp only [Prod.mk.injEq] at h1 e ⊢
        exact ⟨h1.1, e, h1.2⟩
    have a2 : #({z ∈ Z | (z.2.1, z.2.2) ∈ NB} : Finset _) ≤ #NB * (n + 1) := by
      refine card_le_mul _ NB (fun z p => (z.2.1, z.2.2) = p) _
        (fun z hz => ⟨_, (mem_filter.1 hz).2, rfl⟩) fun p _ => ?_
      rw [← hI.on p.2]
      refine card_le_card_of_injOn (fun z => z.1) (fun z hz => ?_) ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 hz
        have h1 := (mem_filter.1 (mem_filter.1 h1).1).2
        subst h2
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, h1.2.1⟩)
      · rintro ⟨x, w, m⟩ hz ⟨x', w', m'⟩ hz' e
        have h1 := (mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm
        simp only [Prod.mk.injEq] at h1 e ⊢
        exact ⟨e, h1.1, h1.2⟩
    have := (card_le_card this).trans (card_union_le _ _)
    omega
  -- the first line
  have s1 : ∑ m₀, #{z ∈ Z | I z.1 m₀} = #Z * (n + 1) := by
    rw [sum_swap Z (fun z m => I z.1 m), sum_congr rfl fun z _ => hI.th z.1]; simp
  have s2 : ∑ m₀, #{p ∈ NB | p.2 = m₀} = #NB :=
    (card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => by simp)).symm
  obtain ⟨m₀, hm₀, hW⟩ := pick_le hT0
    (fun m₀ => #{z ∈ Z | I z.1 m₀} + n ^ 2 * #{p ∈ NB | p.2 = m₀}) (12 * ((n + 1) ^ 2 * E)) (by
      refine (sum_le_sum_of_subset (subset_univ T)).trans ?_
      rw [sum_add_distrib, ← mul_sum, s1, s2]
      calc #Z * (n + 1) + n ^ 2 * #NB ≤ 2 * (2 * (N * E) * (n + 1)) * (n + 1) + n ^ 2 * (2 * (N * E)) := by
            gcongr; exact cZ.trans (by gcongr)
        _ ≤ 6 * ((n + 1) ^ 2 * (N * E)) := by nlinarith [Nat.zero_le (N * E), Nat.zero_le (n * (N * E))]
        _ ≤ 6 * ((n + 1) ^ 2 * (2 * #T * E)) := by gcongr
        _ = #T * (12 * ((n + 1) ^ 2 * E)) := by ring)
  have hm₀ : (OO I J m₀).Nonempty := (mem_filter.1 hm₀).2
  have hb : #{x | I x m₀ ∧ ¬ Gd I J x m₀} ≤ #{p ∈ NB | p.2 = m₀} := by
    refine card_le_card_of_injOn (fun x => (x, m₀)) (fun x hx => ?_) (fun _ _ _ _ h => (Prod.mk.inj h).1)
    exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩, rfl⟩)
  -- the second line
  set U : Finset L := {u | ∀ x ∈ OO I J m₀, ¬ I x u} with hU
  have cU : N ≤ #U + R * (n + 1) := by
    have h3 : #({u | ∃ x ∈ OO I J m₀, I x u} : Finset L) ≤ R * (n + 1) := by
      refine (card_le_mul _ (OO I J m₀) (fun u x => I x u) (n + 1) (fun u hu => (mem_filter.1 hu).2)
        fun x _ => ?_).trans (Nat.mul_le_mul_right _ (hO m₀))
      rw [← hI.th x]; exact card_le_card (filter_subset_filter _ (subset_univ _))
    have h4 : (univ : Finset L) ⊆ U ∪ ({u | ∃ x ∈ OO I J m₀, I x u} : Finset L) := by
      intro u _
      by_cases h : ∃ x ∈ OO I J m₀, I x u
      · exact mem_union_right _ (by simpa using h)
      · push Not at h; exact mem_union_left _ (by simpa [hU] using h)
    have := (card_le_card h4).trans (card_union_le _ _)
    rw [card_univ, hI.cL] at this; omega
  have cU3 : (n + 1) ^ 2 ≤ #U * 3 := by
    have : 2000 * R ≤ n := by rw [hEd] at hE; nlinarith [Nat.zero_le (R * R)]
    have : 2000 * (R * (n + 1)) ≤ n * (n + 1) := by nlinarith
    nlinarith
  have hU0 : U.Nonempty := by
    rw [← card_pos]; by_contra h0
    have : #U = 0 := by omega
    rw [this] at cU3; nlinarith
  have s3 : ∑ u, #{z ∈ ({z ∈ Z | I z.1 m₀} : Finset _) | I z.2.1 u} = #{z ∈ Z | I z.1 m₀} * (n + 1) := by
    rw [sum_swap _ (fun (z : P × P × L) u => I z.2.1 u), sum_congr rfl fun z _ => hI.th z.2.1]; simp
  have s4 : ∑ u, #{x ∈ ({x | I x m₀} : Finset P) | Db I J x u} ≤ (n + 1) * (R * R * (n + 1)) := by
    rw [sum_swap _ (fun x u => Db I J x u)]
    refine (sum_le_sum fun x _ => card_Db hI hG x).trans ?_
    rw [sum_const, hI.on, smul_eq_mul]
  obtain ⟨u, hu, hV⟩ := pick_le hU0
    (fun u => #{z ∈ ({z ∈ Z | I z.1 m₀} : Finset _) | I z.2.1 u} +
      n * #{x ∈ ({x | I x m₀} : Finset P) | Db I J x u}) (75 * (n * E)) (by
      refine (sum_le_sum_of_subset (subset_univ U)).trans ?_
      rw [sum_add_distrib, ← mul_sum, s3]
      have a1 : #{z ∈ Z | I z.1 m₀} ≤ 12 * ((n + 1) ^ 2 * E) := (Nat.le_add_right _ _).trans hW
      have a2 : R * R ≤ E := Nat.le_add_left _ _
      calc _ ≤ 12 * ((n + 1) ^ 2 * E) * (n + 1) + n * ((n + 1) * (E * (n + 1))) := by
            refine Nat.add_le_add (Nat.mul_le_mul_right _ a1) (Nat.mul_le_mul_left _ (s4.trans ?_))
            gcongr
        _ = (n + 1) ^ 2 * (12 * ((n + 1) * E) + n * E) := by ring
        _ ≤ (#U * 3) * (25 * (n * E)) := by
            refine Nat.mul_le_mul cU3 ?_
            nlinarith [Nat.zero_le E]
        _ = _ := by ring)
  refine ⟨m₀, u, hm₀, (mem_filter.1 hu).2, ?_, ?_, ?_⟩
  · have h3 : n ^ 2 * #{x | I x m₀ ∧ ¬ Gd I J x m₀} ≤ 12 * ((n + 1) ^ 2 * E) :=
      (Nat.mul_le_mul_left _ hb).trans ((Nat.le_add_left _ _).trans hW)
    rcases Nat.eq_zero_or_pos E with h0 | h0
    · rw [h0] at h3 ⊢; nlinarith [Nat.pos_of_ne_zero (show n ^ 2 ≠ 0 by positivity)]
    · have h4 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      refine Nat.le_of_mul_le_mul_left (c := n ^ 2) ?_ (by positivity)
      calc _ ≤ 12 * ((n + 1) ^ 2 * E) := h3
        _ ≤ 12 * ((2 * n ^ 2) * E) := by gcongr
        _ = _ := by ring
  · refine le_trans ?_ ((Nat.le_add_right _ _).trans hV)
    refine card_le_card_of_surjOn (fun z => (z.1, z.2.1)) ?_
    rintro ⟨x, w⟩ hp
    obtain ⟨-, a, b, c, m, d, e, f⟩ := mem_filter.1 (mem_coe.1 hp)
    exact ⟨(x, w, m), mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, c, d, e, f⟩, a⟩, b⟩), rfl⟩
  · have h3 := (Nat.le_add_left _ _).trans hV
    rw [filter_filter] at h3
    exact Nat.le_of_mul_le_mul_left (c := n) (by linarith) (by omega)

end

end DesarguesGap
