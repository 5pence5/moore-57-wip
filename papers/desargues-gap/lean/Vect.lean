import Scale

/-!
# Good directions and good scalings
-/

open Finset Classical

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

universe u

variable {A W ι : Type*} {Q : Type u} [Fintype A] [Fintype W] [Fintype ι] [AddCommGroup Q] [Fintype Q]
variable {St : W → A → A → Prop} {O : A} {ad : A → A → A} {φ : A → Q} {U : Finset A}
  {Bad : Finset (A × A)} {n w : ℕ} {σ : ι → A → A} {DA : W}

lemma ln_unique (H : Affine St O ad φ U Bad n) {D D' : W} {c : A} (h : St D O c) (h' : St D' O c)
    (hc : c ≠ O) : D = D' := by
  by_contra hne; exact hc (H.ne hne h h').symm

/-- **Good directions.** -/
theorem good_dirs (H : Affine St O ad φ U Bad n) (T : Scaling St O ad σ DA n w)
    (hnw : n ≤ w) (hw : 10 ^ 9 * w ≤ n ^ 2) (hB : ∑ D, #{p ∈ Bad | St D O p.1} ≤ w * n ^ 2)
    (hQ : Fintype.card Q ≤ n ^ 2 + w) :
    ∃ (S : Finset W) (G : W → AddSubgroup Q) (s : ℕ), DA ∉ S ∧ n * #Sᶜ ≤ 10001 * w ∧ Spr S G ∧
      Nat.card Q = s * s ∧ (∀ D ∈ S, Nat.card (G D) = s) ∧ n * s ≤ n ^ 2 + w ∧ n ^ 2 ≤ n * s + 202 * w ∧
      ∀ D ∈ S, 90 * #{c | St D O c ∧ ¬ (c ∈ U ∧ φ c ∈ G D)} ≤ n := by
  have hn0 : 0 < n := by have := T.cι; omega
  have hn : 10 ^ 9 ≤ n := by
    have : 10 ^ 9 * n ≤ n * n := by rw [← sq]; exact (Nat.mul_le_mul_left _ hnw).trans hw
    exact Nat.le_of_mul_le_mul_right this hn0
  set β : W → ℕ := fun D => #{p ∈ Bad | St D O p.1} with hβ
  set S : Finset W := {D | D ≠ DA ∧ 10000 * β D ≤ n ^ 3} with hS
  have mS : ∀ {D}, D ∈ S → D ≠ DA ∧ 10000 * β D ≤ n ^ 3 := fun h => (mem_filter.1 h).2
  have cS : n * #Sᶜ ≤ 10001 * w := by
    have h1 : Sᶜ ⊆ {DA} ∪ ({D | n ^ 3 ≤ 10000 * β D} : Finset W) := by
      intro D hD
      by_contra h
      simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and, not_or, not_le] at h
      exact mem_compl.1 hD (mem_filter.2 ⟨mem_univ _, h.1, h.2.le⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_singleton] at h2
    have h3 : #({D | n ^ 3 ≤ 10000 * β D} : Finset W) * n ^ 3 ≤ 10000 * (w * n ^ 2) := by
      rw [← smul_eq_mul]
      refine (card_nsmul_le_sum _ (fun D => 10000 * β D) _ fun D hD => (mem_filter.1 hD).2).trans ?_
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans hB)
    have h4 : n * #({D | n ^ 3 ≤ 10000 * β D} : Finset W) ≤ 10000 * w := by
      refine Nat.le_of_mul_le_mul_right (c := n ^ 2) ?_ (by positivity)
      calc _ = #({D | n ^ 3 ≤ 10000 * β D} : Finset W) * n ^ 3 := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    calc _ ≤ n * (1 + #({D | n ^ 3 ≤ 10000 * β D} : Finset W)) := Nat.mul_le_mul_left _ h2
      _ = n + n * #({D | n ^ 3 ≤ 10000 * β D} : Finset W) := by ring
      _ ≤ _ := by omega
  have hex : ∀ D ∈ S, ∃ G : AddSubgroup Q, (∀ g ∈ G, 10 * bd St φ U D g ≤ n ^ 2) ∧
      n ^ 2 * #{c | St D O c ∧ φ c ∉ G} ≤ 100 * β D := fun D hD =>
    exists_sub H (by omega) D (mS hD).2
  choose! G hG using hex
  have hspr : Spr S G := by
    intro D hD D' hD' hne g hg hg'
    have h1 := (hG D hD).1 g hg
    have h2 := (hG D' hD').1 g hg'
    have : 0 < n ^ 2 := by positivity
    exact bd_zero H hne (by omega)
  set dd : W → ℕ := fun D => #{c | St D O c ∧ ¬ (c ∈ U ∧ φ c ∈ G D)} with hdd
  have cd : ∀ D ∈ S, n ^ 2 * dd D ≤ 101 * β D := by
    intro D hD
    have h1 : ({c | St D O c ∧ ¬ (c ∈ U ∧ φ c ∈ G D)} : Finset A) ⊆
        ({c | St D O c ∧ c ∉ U} : Finset A) ∪ ({c | St D O c ∧ φ c ∉ G D} : Finset A) := by
      intro c hc
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
      by_cases h : c ∈ U
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, fun h' => h2 ⟨h, h'⟩⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, h⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 : #(({c | St D O c ∧ c ∉ U} : Finset A) ×ˢ (univ : Finset A)) ≤ β D := by
      refine card_le_card fun p hp => ?_
      obtain ⟨-, h3, h4⟩ := mem_filter.1 (mem_product.1 hp).1
      exact mem_filter.2 ⟨mem_Bad_of H h4 p.2, h3⟩
    rw [card_product, card_univ, H.card] at h3
    have h4 := (hG D hD).2
    calc n ^ 2 * dd D ≤ n ^ 2 * (#({c | St D O c ∧ c ∉ U} : Finset A) + #({c | St D O c ∧ φ c ∉ G D} : Finset A)) :=
          Nat.mul_le_mul_left _ h2
      _ = #({c | St D O c ∧ c ∉ U} : Finset A) * n ^ 2 + n ^ 2 * #({c | St D O c ∧ φ c ∉ G D} : Finset A) := by ring
      _ ≤ _ := by omega
  have dsm : ∀ D ∈ S, 90 * dd D ≤ n := by
    intro D hD
    have h1 := cd D hD
    have h2 := (mS hD).2
    refine Nat.le_of_mul_le_mul_left (c := n ^ 2) ?_ (by positivity)
    have e1 : n ^ 2 * (90 * dd D) = 90 * (n ^ 2 * dd D) := by ring
    have e2 : n ^ 2 * n = n ^ 3 := by ring
    rw [e1, e2]; omega
  have cG : ∀ D ∈ S, n ≤ Nat.card (G D) + dd D := by
    intro D hD
    rw [← H.ln D, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← card_filter_add_card_filter_not (s := ({c | St D O c} : Finset A)) (fun c => c ∈ U ∧ φ c ∈ G D), filter_filter, filter_filter]
    refine Nat.add_le_add_right (card_le_card_of_injOn φ (fun c hc => ?_) ?_) _
    · exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.2.2⟩)
    · intro c hc c' hc' e
      exact H.inj (mem_filter.1 hc).2.2.1 (mem_filter.1 hc').2.2.1 e
  have cW : #S + #Sᶜ = n + 1 := by rw [card_add_card_compl, T.cW]
  have cS' : 10000 * #Sᶜ ≤ n := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ hn0
    calc _ = 10000 * (n * #Sᶜ) := by ring
      _ ≤ 10000 * (10001 * w) := Nat.mul_le_mul_left _ cS
      _ ≤ n ^ 2 := by omega
      _ = _ := by ring
  have hQ' : Nat.card Q < 2 * ((n - n / 90) * (n - n / 90)) := by
    rw [Nat.card_eq_fintype_card]
    have h1 : 89 * n ≤ 90 * (n - n / 90) := by omega
    have h2 := Nat.mul_le_mul h1 h1
    have h3 : 89 * n * (89 * n) = 7921 * n ^ 2 := by ring
    have h4 : 90 * (n - n / 90) * (90 * (n - n / 90)) = 8100 * ((n - n / 90) * (n - n / 90)) := by ring
    have h5 : 0 < n ^ 2 := by positivity
    omega
  obtain ⟨s, s1, s2⟩ := sizes hspr (show 3 ≤ #S by omega) (a := n - n / 90) (fun D hD => by
    have := cG D hD; have := dsm D hD; omega) hQ'
  have s3 : n * s ≤ n ^ 2 + w := by
    by_cases h : n ≤ s
    · rw [Nat.card_eq_fintype_card] at s1
      exact (Nat.mul_le_mul_right s h).trans (s1 ▸ hQ)
    · push Not at h
      have := Nat.mul_le_mul_left n h.le
      rw [← sq] at this; omega
  refine ⟨S, G, s, fun h => (mS h).1 rfl, cS, hspr, s1, s2, s3, ?_, dsm⟩
  obtain ⟨D, hD, h1⟩ : ∃ D ∈ S, β D * #S ≤ w * n ^ 2 := by
    by_contra hh
    push Not at hh
    have h0 : S.Nonempty := by rw [← card_pos]; omega
    have h1 := sum_lt_sum_of_nonempty h0 hh
    rw [sum_const, smul_eq_mul, ← sum_mul, mul_comm] at h1
    exact absurd (Nat.lt_of_mul_lt_mul_right h1) (not_lt.2 ((sum_le_sum_of_subset (subset_univ _)).trans hB))
  have h2 : β D * n ≤ 2 * (w * n ^ 2) := by
    calc _ ≤ β D * (2 * #S) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (β D * #S) := by ring
      _ ≤ _ := by omega
  have h3 : n * dd D ≤ 202 * w := by
    refine Nat.le_of_mul_le_mul_left (c := n ^ 2) ?_ (by positivity)
    calc _ = n * (n ^ 2 * dd D) := by ring
      _ ≤ n * (101 * β D) := Nat.mul_le_mul_left _ (cd D hD)
      _ = 101 * (β D * n) := by ring
      _ ≤ 101 * (2 * (w * n ^ 2)) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  have h4 := Nat.mul_le_mul_left n (cG D hD)
  rw [s2 D hD] at h4
  calc n ^ 2 = n * n := by ring
    _ ≤ _ := h4
    _ = n * s + n * dd D := by ring
    _ ≤ _ := by omega

/-- **Good scalings.** -/
theorem good_scal (H : Affine St O ad φ U Bad n) (T : Scaling St O ad σ DA n w)
    (hw : 10 ^ 9 * w ≤ n ^ 2) (hB : ∑ D, #{p ∈ Bad | St D O p.1} ≤ w * n ^ 2)
    (hQ : Fintype.card Q ≤ n ^ 2 + w) :
    ∃ (l : ι → AddMonoid.End Q) (J : Finset ι), n * #Jᶜ ≤ 1000 * w ∧
      ∑ a ∈ J, #{b | l a b ≠ Fs φ U σ a b} ≤ 44 * (w * n) := by
  have hn0 : 0 < n := by have := T.cι; omega
  have hB' := card_BadS H T hB
  have hU := card_Uc H hn0 hB'
  have hQ2 : n ^ 2 ≤ Fintype.card Q + w := by
    have h1 : #(U.image φ) = #U := card_image_of_injOn H.inj
    have h2 := card_le_univ (U.image φ)
    have h3 := card_add_card_compl U
    rw [H.card] at h3
    omega
  set f : ι → ℕ := fun a => #{p | ¬ Ad St O ad σ DA a p} with hf
  set J : Finset ι := {a | 1000 * f a ≤ n ^ 4} with hJ
  have bp : ∀ a, #{p : Q × Q | Fs φ U σ a (p.1 + p.2) ≠ Fs φ U σ a p.1 + Fs φ U σ a p.2} ≤
      10 * (w * n ^ 2) + f a := by
    intro a
    refine (card_bp H T hn0 hB' hQ a).trans (Nat.add_le_add_right ?_ _)
    have : w * Fintype.card Q ≤ w * (2 * n ^ 2) := Nat.mul_le_mul_left _ (by omega)
    have e : w * (2 * n ^ 2) = 2 * (w * n ^ 2) := by ring
    omega
  have hex : ∀ a, ∃ l : AddMonoid.End Q, a ∈ J → n ^ 2 * #{b | l b ≠ Fs φ U σ a b} ≤ 40 * (w * n ^ 2) + 4 * f a := by
    intro a
    by_cases ha : a ∈ J
    · obtain ⟨l, hl⟩ := hom_lin (Fs φ U σ a) (by
        have h1 := bp a
        have h2 := (mem_filter.1 ha).2
        have h3 : 10 ^ 9 * (w * n ^ 2) ≤ n ^ 4 := by
          calc _ = 10 ^ 9 * w * n ^ 2 := by ring
            _ ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ hw
            _ = _ := by ring
        have h4 : n ^ 2 ≤ 2 * Fintype.card Q := by omega
        have h5 := Nat.mul_le_mul h4 h4
        have e1 : n ^ 2 * n ^ 2 = n ^ 4 := by ring
        have e2 : 2 * Fintype.card Q * (2 * Fintype.card Q) = 4 * Fintype.card Q ^ 2 := by ring
        omega)
      refine ⟨l, fun _ => ?_⟩
      have h1 := bp a
      have h4 : n ^ 2 ≤ 2 * Fintype.card Q := by omega
      calc _ ≤ 2 * Fintype.card Q * #{b | l b ≠ Fs φ U σ a b} := Nat.mul_le_mul_right _ h4
        _ = 2 * (Fintype.card Q * #{b | l b ≠ Fs φ U σ a b}) := by ring
        _ ≤ _ := by omega
    · exact ⟨0, fun h => absurd h ha⟩
  choose l hl using hex
  refine ⟨l, J, ?_, ?_⟩
  · have h3 : #Jᶜ * n ^ 4 ≤ 1000 * (w * n ^ 3) := by
      rw [← smul_eq_mul]
      refine (card_nsmul_le_sum _ (fun a => 1000 * f a) _ fun a ha => ?_).trans ?_
      · by_contra hh
        exact mem_compl.1 ha (mem_filter.2 ⟨mem_univ _, (not_le.1 hh).le⟩)
      · rw [← mul_sum]
        exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans T.fail)
    refine Nat.le_of_mul_le_mul_right (c := n ^ 3) ?_ (by positivity)
    calc _ = #Jᶜ * n ^ 4 := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  · have h1 := sum_le_sum hl
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h1
    have h2 : ∑ a ∈ J, f a ≤ w * n ^ 3 := (sum_le_sum_of_subset (subset_univ _)).trans T.fail
    have h3 : #J ≤ n := by have := card_le_univ J; have := T.cι; omega
    refine Nat.le_of_mul_le_mul_left (c := n ^ 2) ?_ (by positivity)
    refine h1.trans ?_
    have h4 := Nat.mul_le_mul_right (40 * (w * n ^ 2)) h3
    calc _ ≤ n * (40 * (w * n ^ 2)) + 4 * (w * n ^ 3) := Nat.add_le_add h4 (Nat.mul_le_mul_left _ h2)
      _ = _ := by ring

/-- a scaling disturbs few of the subgroups -/
lemma card_br (H : Affine St O ad φ U Bad n) (T : Scaling St O ad σ DA n w) (hφ : φ O = 0) (hO : O ∈ U)
    (hn : 1000 ≤ n) {S : Finset W} {G : W → AddSubgroup Q} {s : ℕ} (hDA : DA ∉ S) (hspr : Spr S G)
    (hs : ∀ D ∈ S, Nat.card (G D) = s) (hs' : 100 * s ≤ 101 * n)
    (hd : ∀ D ∈ S, 90 * #{c | St D O c ∧ ¬ (c ∈ U ∧ φ c ∈ G D)} ≤ n) (a : ι) (l : AddMonoid.End Q) :
    n * #(br S G l) ≤ 3 * #{b | l b ≠ Fs φ U σ a b} := by
  set E : Finset Q := {b | l b ≠ Fs φ U σ a b} with hE
  have h1 : ∀ D ∈ br S G l, n ≤ 3 * #{g ∈ E | g ∈ G D ∧ g ≠ 0} := by
    intro D hD
    obtain ⟨hDS, hb⟩ := mem_filter.1 hD
    have hne : D ≠ DA := fun h => hDA (h ▸ hDS)
    set V : Finset A := {c | St D O c ∧ c ∈ U ∧ φ c ∈ G D ∧ φ c ∉ E ∧ σ a c ∈ U ∧ φ (σ a c) ∈ G D ∧ c ≠ O} with hV
    have h2 : 2 * #(V.image φ) ≤ s := by
      by_contra hh
      refine hb (half_sub (G D) (G D) l (V.image φ) ?_ (by rw [hs D hDS]; omega))
      intro g hg
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hg
      obtain ⟨-, a1, a2, a3, a4, a5, a6, a7⟩ := mem_filter.1 hc
      refine ⟨a3, ?_⟩
      have : l (φ c) = Fs φ U σ a (φ c) := by
        by_contra h; exact a4 (mem_filter.2 ⟨mem_univ _, h⟩)
      rw [this, Fs_eq H a a2]; exact a6
    have h3 : #(V.image φ) = #V := card_image_of_injOn fun c hc c' hc' e =>
      H.inj (mem_filter.1 hc).2.2.1 (mem_filter.1 hc').2.2.1 e
    set X : Finset A := {c | St D O c ∧ ¬ (c ∈ U ∧ φ c ∈ G D)} with hX
    have noA : ∀ {c}, St D O c → c ≠ O → ¬ St DA O c := fun h h' h'' => hne (ln_unique H h h'' h')
    have cov : ({c | St D O c} : Finset A) ⊆ (V ∪ {O}) ∪ ((X ∪ ({c | (St D O c ∧ c ≠ O) ∧ σ a c ∈ X} : Finset A)) ∪
        ({c | (c ∈ U ∧ c ≠ O) ∧ φ c ∈ G D ∧ φ c ∈ E} : Finset A)) := by
      intro c hc
      have hc := (mem_filter.1 hc).2
      by_contra hh
      simp only [mem_union, mem_singleton, not_or] at hh
      obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5⟩ := hh
      have b3 : c ∈ U ∧ φ c ∈ G D := by by_contra h; exact b3 (mem_filter.2 ⟨mem_univ _, hc, h⟩)
      have b4 : σ a c ∈ U ∧ φ (σ a c) ∈ G D := by
        by_contra h
        exact b4 (mem_filter.2 ⟨mem_univ _, ⟨hc, b2⟩, mem_filter.2 ⟨mem_univ _, T.line (noA hc b2) hc, h⟩⟩)
      have b5 : φ c ∉ E := fun h => b5 (mem_filter.2 ⟨mem_univ _, ⟨b3.1, b2⟩, b3.2, h⟩)
      exact b1 (mem_filter.2 ⟨mem_univ _, hc, b3.1, b3.2, b5, b4.1, b4.2, b2⟩)
    have h4 := card_le_card cov
    rw [H.ln] at h4
    have h5 := card_union_le (V ∪ {O}) ((X ∪ ({c | (St D O c ∧ c ≠ O) ∧ σ a c ∈ X} : Finset A)) ∪
        ({c | (c ∈ U ∧ c ≠ O) ∧ φ c ∈ G D ∧ φ c ∈ E} : Finset A))
    have h6 := card_union_le V {O}
    have h7 := card_union_le (X ∪ ({c | (St D O c ∧ c ≠ O) ∧ σ a c ∈ X} : Finset A))
      ({c | (c ∈ U ∧ c ≠ O) ∧ φ c ∈ G D ∧ φ c ∈ E} : Finset A)
    have h8 := card_union_le X ({c | (St D O c ∧ c ≠ O) ∧ σ a c ∈ X} : Finset A)
    rw [card_singleton] at h6
    have h9 : #({c | (St D O c ∧ c ≠ O) ∧ σ a c ∈ X} : Finset A) ≤ #X :=
      card_le_card_of_injOn (σ a) (fun c hc => (mem_filter.1 hc).2.2) fun c hc c' hc' e => by
        have hc := (mem_filter.1 hc).2.1
        have hc' := (mem_filter.1 hc').2.1
        exact T.inj1 (noA hc.1 hc.2) (noA hc'.1 hc'.2) e
    have h10 : #({c | (c ∈ U ∧ c ≠ O) ∧ φ c ∈ G D ∧ φ c ∈ E} : Finset A) ≤ #{g ∈ E | g ∈ G D ∧ g ≠ 0} := by
      refine card_le_card_of_injOn φ (fun c hc => ?_) fun c hc c' hc' e =>
        H.inj (mem_filter.1 hc).2.1.1 (mem_filter.1 hc').2.1.1 e
      obtain ⟨-, ⟨b1, b2⟩, b3, b4⟩ := mem_filter.1 hc
      exact mem_coe.2 (mem_filter.2 ⟨b4, b3, fun h => b2 (H.inj b1 hO (h.trans hφ.symm))⟩)
    have h11 := hd D hDS
    change 90 * #X ≤ n at h11
    omega
  have h2 := sum_le_sum h1
  rw [sum_const, smul_eq_mul, ← mul_sum, ← card_sigma, mul_comm] at h2
  refine h2.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun t => t.2) ?_ ?_))
  · rintro ⟨D, g⟩ ht
    exact (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).1
  · rintro ⟨D, g⟩ ht ⟨D', g'⟩ ht' e
    obtain rfl : g = g' := e
    obtain ⟨a1, a2⟩ := mem_sigma.1 (mem_coe.1 ht)
    obtain ⟨b1, b2⟩ := mem_sigma.1 (mem_coe.1 ht')
    have a2 := (mem_filter.1 a2).2
    have b2 := (mem_filter.1 b2).2
    obtain rfl : D = D' := by
      by_contra hne
      exact a2.2 (hspr D (mem_filter.1 a1).1 D' (mem_filter.1 b1).1 hne g a2.1 b2.1)
    rfl

end

end DesarguesGap
