import Vect

/-!
# The coordinates over the field
-/

open Finset Classical

set_option linter.unusedSectionVars false

namespace DesarguesGap

noncomputable section

universe u

variable {A W ι : Type*} {Q : Type u} [Fintype A] [Fintype W] [Fintype ι] [AddCommGroup Q] [Fintype Q]
variable {St : W → A → A → Prop} {O : A} {ad : A → A → A} {φ : A → Q} {U : Finset A}
  {Bad : Finset (A × A)} {n w : ℕ} {σ : ι → A → A} {DA : W}

/-- some element of a nonempty set is at most the average -/
lemma ex_avg {α : Type*} {s : Finset α} (hs : s.Nonempty) (f : α → ℕ) {B : ℕ} (h : ∑ x ∈ s, f x ≤ B) :
    ∃ x ∈ s, f x * #s ≤ B := by
  obtain ⟨x, hx, h1⟩ := exists_min_image s f hs
  refine ⟨x, hx, le_trans ?_ h⟩
  rw [mul_comm, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ h1

set_option maxHeartbeats 1000000 in
/-- **Nearly all points of a line through `O` go to one line of a vector space over a field.** -/
theorem exists_space (H : Affine St O ad φ U Bad n) (T : Scaling St O ad σ DA n w) (hφ : φ O = 0) (hO : O ∈ U)
    (hnw : n ≤ w) (hw : 10 ^ 9 * w ≤ n ^ 2) (hB : ∑ D, #{p ∈ Bad | St D O p.1} ≤ w * n ^ 2)
    (hQ : Fintype.card Q ≤ n ^ 2 + w) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : Module K Q) (v : W → Q),
      Fintype.card Q = Fintype.card K * Fintype.card K ∧ n * Fintype.card K ≤ n ^ 2 + w ∧
      n ^ 2 ≤ n * Fintype.card K + 202 * w ∧ (∀ D, v D ≠ 0) ∧
      #{c | ¬ (c ∈ U ∧ ∀ D, St D O c → ∃ k : K, φ c = k • v D)} ≤ 15000 * w := by
  have hn0 : 0 < n := by have := T.cι; omega
  have hn : 10 ^ 9 ≤ n := by
    have : 10 ^ 9 * n ≤ n * n := by rw [← sq]; exact (Nat.mul_le_mul_left _ hnw).trans hw
    exact Nat.le_of_mul_le_mul_right this hn0
  have hU := card_Uc H hn0 (card_BadS H T hB)
  obtain ⟨S, G, s, hDA, cS, hspr, s1, s2, s3, s4, dsm⟩ := good_dirs H T hnw hw hB hQ
  obtain ⟨l, J, cJ, cE⟩ := good_scal H T hw hB hQ
  have hs' : 100 * s ≤ 101 * n := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ hn0
    have e1 : n * (100 * s) = 100 * (n * s) := by ring
    have e2 : n * (101 * n) = 101 * n ^ 2 := by ring
    rw [e1, e2]; omega
  have hs9 : 99 * n ≤ 100 * s := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ hn0
    have e1 : n * (100 * s) = 100 * (n * s) := by ring
    have e2 : n * (99 * n) = 99 * n ^ 2 := by ring
    rw [e1, e2]; omega
  have cW : #S + #Sᶜ = n + 1 := by rw [card_add_card_compl, T.cW]
  have cS' : 10000 * #Sᶜ ≤ n := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ hn0
    calc _ = 10000 * (n * #Sᶜ) := by ring
      _ ≤ 10000 * (10001 * w) := Nat.mul_le_mul_left _ cS
      _ ≤ n ^ 2 := by omega
      _ = _ := by ring
  have cBr : ∑ a ∈ J, #(br S G (l a)) ≤ 132 * w := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ hn0
    rw [mul_sum]
    refine (sum_le_sum fun a _ => card_br H T hφ hO (by omega) hDA hspr s2 hs' dsm a (l a)).trans ?_
    rw [← mul_sum]
    calc _ ≤ 3 * (44 * (w * n)) := Nat.mul_le_mul_left _ cE
      _ = _ := by ring
  have noA : ∀ {D c}, D ≠ DA → St D O c → c ≠ O → ¬ St DA O c := fun hne h h' h'' =>
    hne (ln_unique H h h'' h')
  let cs : A → Finset ι := fun X => {a ∈ J | ¬ (l a (φ X) = Fs φ U σ a (φ X) ∧ σ a X ∈ U)}
  let PD : W → Finset A := fun D => {X | St D O X ∧ X ∈ U ∧ X ≠ O}
  let SD : W → ℕ := fun D => ∑ X ∈ PD D, #(cs X)
  have cSD : ∑ D ∈ univ.erase DA, SD D ≤ 45 * (w * n) := by
    let Zs : Finset (Σ _ : W, Σ _ : A, ι) := (univ.erase DA).sigma fun D => (PD D).sigma fun X => cs X
    have h0 : ∑ D ∈ univ.erase DA, SD D = #Zs := by
      rw [card_sigma]; exact sum_congr rfl fun D _ => (card_sigma _ _).symm
    have mZ : ∀ {t : Σ _ : W, Σ _ : A, ι}, t ∈ Zs → t.1 ≠ DA ∧ (St t.1 O t.2.1 ∧ t.2.1 ∈ U ∧ t.2.1 ≠ O) ∧
        t.2.2 ∈ J ∧ ¬ (l t.2.2 (φ t.2.1) = Fs φ U σ t.2.2 (φ t.2.1) ∧ σ t.2.2 t.2.1 ∈ U) := by
      intro t ht
      obtain ⟨h1, h2⟩ := mem_sigma.1 ht
      obtain ⟨h2, h3⟩ := mem_sigma.1 h2
      exact ⟨(mem_erase.1 h1).1, (mem_filter.1 h2).2, (mem_filter.1 h3).1, (mem_filter.1 h3).2⟩
    have h1 := card_filter_add_card_filter_not (s := Zs) (fun t => l t.2.2 (φ t.2.1) ≠ Fs φ U σ t.2.2 (φ t.2.1))
    have h2 : #{t ∈ Zs | l t.2.2 (φ t.2.1) ≠ Fs φ U σ t.2.2 (φ t.2.1)} ≤ 44 * (w * n) := by
      refine le_trans ?_ cE
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun t => ⟨t.2.2, φ t.2.1⟩) (fun t ht => ?_) ?_
      · obtain ⟨ht, h⟩ := mem_filter.1 ht
        exact mem_coe.2 (mem_sigma.2 ⟨(mZ ht).2.2.1, mem_filter.2 ⟨mem_univ _, h⟩⟩)
      · rintro ⟨D, X, a⟩ ht ⟨D', X', a'⟩ ht' e
        have ht := mZ (mem_filter.1 ht).1
        have ht' := mZ (mem_filter.1 ht').1
        obtain ⟨rfl, e2⟩ := Sigma.mk.inj e
        obtain rfl : X = X' := H.inj ht.2.1.2.1 ht'.2.1.2.1 (eq_of_heq e2)
        obtain rfl : D = D' := ln_unique H ht.2.1.1 ht'.2.1.1 ht.2.1.2.2
        rfl
    have h3 : #{t ∈ Zs | ¬ l t.2.2 (φ t.2.1) ≠ Fs φ U σ t.2.2 (φ t.2.1)} ≤ #J * #Uᶜ := by
      rw [← card_product]
      refine card_le_card_of_injOn (fun t => (t.2.2, σ t.2.2 t.2.1)) (fun t ht => ?_) ?_
      · obtain ⟨ht, h⟩ := mem_filter.1 ht
        refine mem_coe.2 (mem_product.2 ⟨(mZ ht).2.2.1, mem_compl.2 fun h' => (mZ ht).2.2.2 ⟨not_not.1 h, h'⟩⟩)
      · rintro ⟨D, X, a⟩ ht ⟨D', X', a'⟩ ht' e
        have ht := mZ (mem_filter.1 ht).1
        have ht' := mZ (mem_filter.1 ht').1
        obtain ⟨rfl, e2⟩ := Prod.mk.inj e
        obtain rfl : X = X' := T.inj1 (noA ht.1 ht.2.1.1 ht.2.1.2.2) (noA ht'.1 ht'.2.1.1 ht'.2.1.2.2) e2
        obtain rfl : D = D' := ln_unique H ht.2.1.1 ht'.2.1.1 ht.2.1.2.2
        rfl
    have h4 : #J ≤ n := by have := card_le_univ J; have := T.cι; omega
    have h5 := Nat.mul_le_mul h4 hU
    rw [mul_comm n w] at h5
    omega
  -- the special direction
  let brc : W → ℕ := fun D => #{a ∈ J | D ∈ br S G (l a)}
  have cbrc : ∑ D ∈ S, brc D ≤ 132 * w := by
    refine le_trans (le_of_eq ?_) cBr
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := J) (fun D a => D ∈ br S G (l a))
    refine this.trans (sum_congr rfl fun a _ => congrArg card ?_)
    ext D
    exact ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨(mem_filter.1 h).1, h⟩⟩
  obtain ⟨D₀, hD₀, h1⟩ := ex_avg (s := S) (by rw [← card_pos]; omega) (fun D => n * brc D + SD D)
    (B := 177 * (w * n)) (by
      rw [sum_add_distrib, ← mul_sum]
      have h1 : ∑ D ∈ S, SD D ≤ ∑ D ∈ univ.erase DA, SD D := sum_le_sum_of_subset fun D hD =>
        mem_erase.2 ⟨fun h => hDA (h ▸ hD), mem_univ _⟩
      have h2 := Nat.mul_le_mul_left n cbrc
      have e : n * (132 * w) = 132 * (w * n) := by ring
      omega)
  have hv : n * brc D₀ + SD D₀ ≤ 354 * w := by
    refine Nat.le_of_mul_le_mul_right (c := n) ?_ hn0
    calc _ ≤ (n * brc D₀ + SD D₀) * (2 * #S) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((n * brc D₀ + SD D₀) * #S) := by ring
      _ ≤ 2 * (177 * (w * n)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have hne₀ : D₀ ≠ DA := fun h => hDA (h ▸ hD₀)
  obtain ⟨X₀, hX₀, h2⟩ : ∃ X ∈ PD D₀, φ X ∈ G D₀ ∧ n * #(cs X) ≤ 708 * w := by
    have h1 : n ≤ #{X ∈ PD D₀ | φ X ∈ G D₀} + 1 + n / 90 := by
      have h2 : ({c | St D₀ O c} : Finset A) ⊆ (({X ∈ PD D₀ | φ X ∈ G D₀} : Finset A) ∪ {O}) ∪
          ({c | St D₀ O c ∧ ¬ (c ∈ U ∧ φ c ∈ G D₀)} : Finset A) := by
        intro c hc
        have hc := (mem_filter.1 hc).2
        by_cases h : c ∈ U ∧ φ c ∈ G D₀
        · refine mem_union_left _ ?_
          by_cases h' : c = O
          · exact mem_union_right _ (mem_singleton.2 h')
          · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hc, h.1, h'⟩, h.2⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hc, h⟩)
      have h3 := (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      rw [H.ln, card_singleton] at h3
      have h4 := dsm D₀ hD₀
      omega
    obtain ⟨X, hX, h3⟩ := ex_avg (s := {X ∈ PD D₀ | φ X ∈ G D₀}) (by rw [← card_pos]; omega) (fun X => #(cs X))
      (B := 354 * w) ((sum_le_sum_of_subset (filter_subset _ _)).trans (by
        change SD D₀ ≤ _; omega))
    refine ⟨X, (mem_filter.1 hX).1, (mem_filter.1 hX).2, ?_⟩
    calc n * #(cs X) ≤ (2 * #{X ∈ PD D₀ | φ X ∈ G D₀}) * #(cs X) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (#(cs X) * #{X ∈ PD D₀ | φ X ∈ G D₀}) := by ring
      _ ≤ 2 * (354 * w) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  obtain ⟨hXG, h2⟩ := h2
  obtain ⟨x1, x2, x3⟩ := (mem_filter.1 hX₀).2
  let AA : Finset ι := {a ∈ J | 50 * #(br S G (l a)) ≤ #S ∧ D₀ ∉ br S G (l a)}
  have cAA : n * #AAᶜ ≤ 14600 * w := by
    have h1 : AAᶜ ⊆ (Jᶜ ∪ ({a ∈ J | #S ≤ 50 * #(br S G (l a))} : Finset ι)) ∪ ({a ∈ J | D₀ ∈ br S G (l a)} : Finset ι) := by
      intro a ha
      by_contra hh
      simp only [mem_union, mem_compl, mem_filter, not_or, not_not, not_and, not_le] at hh
      obtain ⟨⟨h1, h2⟩, h3⟩ := hh
      exact mem_compl.1 ha (mem_filter.2 ⟨h1, (h2 h1).le, h3 h1⟩)
    have h3 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    change _ ≤ _ + _ + brc D₀ at h3
    have h4 : #{a ∈ J | #S ≤ 50 * #(br S G (l a))} * #S ≤ 6600 * w := by
      rw [← smul_eq_mul]
      refine (card_nsmul_le_sum _ (fun a => 50 * #(br S G (l a))) _ fun a ha => (mem_filter.1 ha).2).trans ?_
      rw [← mul_sum]
      calc _ ≤ 50 * (132 * w) := Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (filter_subset _ _)).trans cBr)
        _ = _ := by ring
    have h5 : n * #{a ∈ J | #S ≤ 50 * #(br S G (l a))} ≤ 13200 * w := by
      calc _ ≤ (2 * #S) * #{a ∈ J | #S ≤ 50 * #(br S G (l a))} := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (#{a ∈ J | #S ≤ 50 * #(br S G (l a))} * #S) := by ring
        _ ≤ 2 * (6600 * w) := Nat.mul_le_mul_left _ h4
        _ = _ := by ring
    calc _ ≤ n * (#Jᶜ + #{a ∈ J | #S ≤ 50 * #(br S G (l a))} + brc D₀) := Nat.mul_le_mul_left _ h3
      _ = n * #Jᶜ + n * #{a ∈ J | #S ≤ 50 * #(br S G (l a))} + n * brc D₀ := by ring
      _ ≤ _ := by omega
  have low : ∀ x : ℕ, n * x ≤ 100000 * w → 1000 * x ≤ n := by
    intro x hx
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ hn0
    have e1 : n * (1000 * x) = 1000 * (n * x) := by ring
    have e2 : n * n = n ^ 2 := by ring
    rw [e1, e2]; omega
  have cAAn : #AA + #AAᶜ = n - 1 := by rw [card_add_card_compl]; have := T.cι; omega
  have l1 := low _ (cAA.trans (by omega))
  have l2 := low _ (h2.trans (by omega))
  -- values of the good scalings
  have val : ∀ {a X}, a ∈ AA \ cs X → X ∈ U → l a (φ X) = φ (σ a X) ∧ σ a X ∈ U := by
    intro a X ha hX
    obtain ⟨h1, h2⟩ := mem_sdiff.1 ha
    have h3 : l a (φ X) = Fs φ U σ a (φ X) ∧ σ a X ∈ U := by
      by_contra h; exact h2 (mem_filter.2 ⟨(mem_filter.1 h1).1, h⟩)
    exact ⟨h3.1.trans (Fs_eq H a hX), h3.2⟩
  have h00 : φ X₀ ≠ 0 := fun h => x3 (H.inj x2 hO (h.trans hφ.symm))
  have him : n ≤ #((AA.image l).image fun l => l (φ X₀)) + 1 + #AAᶜ + #(cs X₀) := by
    have h3 : #(AA \ cs X₀) ≤ #((AA.image l).image fun l => l (φ X₀)) := by
      refine card_le_card_of_injOn (fun a => l a (φ X₀)) (fun a ha => ?_) ?_
      · exact mem_coe.2 (mem_image.2 ⟨l a, mem_image_of_mem l (mem_sdiff.1 ha).1, rfl⟩)
      · intro a ha b hb e
        have h4 := val ha x2
        have h5 := val hb x2
        have h6 : φ (σ a X₀) = φ (σ b X₀) := h4.1.symm.trans (Eq.trans e h5.1)
        exact T.inj2 (noA hne₀ x1 x3) (H.inj h4.2 h5.2 h6)
    have h4 := le_card_sdiff (cs X₀) AA
    omega
  obtain ⟨K, fK, tK, mK, cK, hK⟩ := exists_field hspr s2 s1 (by omega) (by omega) hD₀ hXG h00 (AA.image l) (by
      intro m hm
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hm
      exact (mem_filter.1 ha).2.1) (by
      intro m hm
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hm
      have := (mem_filter.1 ha).2.2
      by_contra h
      exact this (mem_filter.2 ⟨hD₀, h⟩)) (by omega)
  have each : ∀ D, ∃ v : Q, v ≠ 0 ∧ (D ≠ DA → n * #{c ∈ PD D | ¬ ∃ k : K, φ c = k • v} ≤
      n * #AAᶜ + 2 * SD D + 3 * (n * #{c | St D O c ∧ c ∉ U})) := by
    intro D
    by_cases hD : D ≠ DA
    swap
    · exact ⟨_, h00, fun h => absurd h hD⟩
    have h1 : ({c | St D O c} : Finset A) ⊆ (PD D ∪ {O}) ∪ ({c | St D O c ∧ c ∉ U} : Finset A) := by
      intro c hc
      have hc := (mem_filter.1 hc).2
      by_cases h : c ∈ U
      · refine mem_union_left _ ?_
        by_cases h' : c = O
        · exact mem_union_right _ (mem_singleton.2 h')
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hc, h, h'⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hc, h⟩)
    have h3 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rw [H.ln, card_singleton] at h3
    have h4 : #(PD D) + 1 ≤ n := by
      have h5 : O ∉ PD D := fun h => (mem_filter.1 h).2.2.2 rfl
      rw [← card_insert_of_notMem h5, ← H.ln D]
      refine card_le_card fun c hc => mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_insert.1 hc with rfl | h
      · exact H.refl D _
      · exact (mem_filter.1 h).2.1
    by_cases hp : n ≤ 2 * #(PD D)
    · obtain ⟨X, hX, h5⟩ := ex_avg (s := PD D) (by rw [← card_pos]; omega) (fun X => #(cs X)) (B := SD D) le_rfl
      obtain ⟨y1, y2, y3⟩ := (mem_filter.1 hX).2
      have h6 : n * #(cs X) ≤ 2 * SD D := by
        calc _ ≤ (2 * #(PD D)) * #(cs X) := Nat.mul_le_mul_right _ hp
          _ = 2 * (#(cs X) * #(PD D)) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ h5
      refine ⟨φ X, fun h => y3 (H.inj y2 hO (h.trans hφ.symm)), fun _ => ?_⟩
      have h7 : #(AA \ cs X) ≤ #{c ∈ PD D | ∃ k : K, φ c = k • φ X} := by
        refine card_le_card_of_injOn (fun a => σ a X) (fun a ha => ?_) ?_
        · have h8 := val ha y2
          obtain ⟨k, hk⟩ := hK _ (mem_image_of_mem l (mem_sdiff.1 ha).1)
          refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, T.line (noA hD y1 y3) y1, h8.2, T.neO (noA hD y1 y3)⟩,
            k, ?_⟩)
          rw [← hk]; exact h8.1.symm
        · intro a ha b hb e
          exact T.inj2 (noA hD y1 y3) e
      have h8 := le_card_sdiff (cs X) AA
      have h9 := card_filter_add_card_filter_not (s := PD D) (fun c => ∃ k : K, φ c = k • φ X)
      have h10 : #{c ∈ PD D | ¬ ∃ k : K, φ c = k • φ X} ≤ #AAᶜ + #(cs X) := by omega
      have h11 := Nat.mul_le_mul_left n h10
      rw [mul_add] at h11
      omega
    · refine ⟨_, h00, fun _ => ?_⟩
      have h5 : #{c ∈ PD D | ¬ ∃ k : K, φ c = k • φ X₀} ≤ 3 * #{c | St D O c ∧ c ∉ U} := by
        have := card_filter_le (PD D) (fun c => ¬ ∃ k : K, φ c = k • φ X₀)
        omega
      have h6 := Nat.mul_le_mul_left n h5
      have e : n * (3 * #{c | St D O c ∧ c ∉ U}) = 3 * (n * #{c | St D O c ∧ c ∉ U}) := by ring
      omega
  choose v hv0 hv1 using each
  refine ⟨K, fK, tK, mK, v, ?_, by rw [cK]; exact s3, by rw [cK]; exact s4, hv0, ?_⟩
  · rw [cK, ← s1, Nat.card_eq_fintype_card]
  have f1 : ({c | ¬ (c ∈ U ∧ ∀ D, St D O c → ∃ k : K, φ c = k • v D)} : Finset A) ⊆
      (Uᶜ ∪ ({c | St DA O c} : Finset A)) ∪ (univ.erase DA).biUnion fun D => {c ∈ PD D | ¬ ∃ k : K, φ c = k • v D} := by
    intro c hc
    have hc := (mem_filter.1 hc).2
    by_contra hh
    simp only [mem_union, not_or] at hh
    obtain ⟨⟨a1, a2⟩, a3⟩ := hh
    have a1 : c ∈ U := by by_contra h; exact a1 (mem_compl.2 h)
    refine hc ⟨a1, fun D hD => ?_⟩
    by_cases hcO : c = O
    · exact ⟨0, by rw [hcO, hφ, zero_smul]⟩
    by_contra h
    have hne : D ≠ DA := by rintro rfl; exact a2 (mem_filter.2 ⟨mem_univ _, hD⟩)
    exact a3 (mem_biUnion.2 ⟨D, mem_erase.2 ⟨hne, mem_univ _⟩,
      mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hD, a1, hcO⟩, h⟩⟩)
  have f2 := (card_le_card f1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [H.ln] at f2
  have f3 : ∑ D ∈ univ.erase DA, #{c ∈ PD D | ¬ ∃ k : K, φ c = k • v D} ≤ 14693 * w := by
    refine Nat.le_of_mul_le_mul_left (c := n) ?_ hn0
    rw [mul_sum]
    refine (sum_le_sum fun D hD => hv1 D (mem_erase.1 hD).1).trans ?_
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum,
      card_erase_of_mem (mem_univ _), card_univ, T.cW]
    have g1 : ∑ D ∈ univ.erase DA, #{c | St D O c ∧ c ∉ U} ≤ #Uᶜ := by
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun t => t.2) (fun t ht => ?_) ?_
      · exact mem_coe.2 (mem_compl.2 (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2.2)
      · rintro ⟨D, c⟩ ht ⟨D', c'⟩ ht' e
        obtain rfl : c = c' := e
        have h1 := (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht)).2).2
        have h2 := (mem_filter.1 (mem_sigma.1 (mem_coe.1 ht')).2).2
        obtain rfl : D = D' := ln_unique H h1.1 h2.1 fun h => h1.2 (h ▸ hO)
        rfl
    have g2 := Nat.mul_le_mul_left n (g1.trans hU)
    have g3 := Nat.mul_le_mul_left n cAA
    have e1 : n * (14600 * w) = 14600 * (w * n) := by ring
    have e2 : n * w = w * n := by ring
    have e3 : n * (14693 * w) = 14693 * (w * n) := by ring
    have e4 : n + 1 - 1 = n := by omega
    rw [e4, e3]
    omega
  have f4 := card_biUnion_le (s := univ.erase DA) (t := fun D => {c ∈ PD D | ¬ ∃ k : K, φ c = k • v D})
  omega

end

end DesarguesGap
