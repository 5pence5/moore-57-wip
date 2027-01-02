import Points

/-!
# An "almost always" version of the Veblen–Young theorem

Let `S` be a system of `v` points whose lines have `q + 1` points each. If all but a small share of
the Veblen tests hold, then `q` is a prime power, `(q - 1) v + 1` is close to a power `q ^ n`, and
nearly all points embed in the projective space of an `n`-dimensional space over a field of `q`
elements, so that nearly all lines are respected.
-/

open Finset Pointwise

universe u

namespace NearProjective
namespace LS

/-! ### Constants and arithmetic -/

attribute [local irreducible] KK7

def cW (q : ℕ) : ℕ := 3 * q ^ 2 + 2 * KK7 q
def cB (q : ℕ) : ℕ := (q + 2) * (400 * cW q + 1) + 2 * KK7 q + (q + 1) ^ 2 * (402 * cW q) + 1
def cE (q : ℕ) : ℕ := 4 * q * (405 * cW q + 1) + q ^ 2 * cB q
def cP (q : ℕ) : ℕ := 400 * cW q + 1 + 2000 * q ^ 2 * cE q
def cA (q : ℕ) : ℕ := 200000 * cW q + 8000000 * q ^ 2 * cE q + 20000 * q ^ 2 + cB q +
  (q + 2) * cP q + cP q + q + 1

lemma ar_cancel {v a b : ℕ} (hv : 0 < v) (h : v * a ≤ v * b) : a ≤ b := Nat.le_of_mul_le_mul_left h hv

/-- a quantity bounded by `c M` is at most `v³ / d` -/
lemma ar_small {v M C c d x : ℕ} (hC : C * M ≤ 2 * v ^ 3) (hc : 2 * d * c ≤ C) (hx : x ≤ c * M) :
    d * x ≤ v ^ 3 := by
  have h1 : 2 * (d * x) ≤ 2 * v ^ 3 := by
    calc 2 * (d * x) ≤ 2 * (d * (c * M)) := by gcongr
      _ = (2 * d * c) * M := by ring
      _ ≤ C * M := Nat.mul_le_mul_right _ hc
      _ ≤ _ := hC
  omega

lemma ar_B {v M q β le N BP w K : ℕ} (h1 : v ^ 2 * β ≤ 400 * w * M) (h2 : v * le ≤ 2 * K * M)
    (h3 : v * N ≤ 402 * w * M) (h4 : v ^ 2 ≤ M)
    (h : BP ≤ (β + 1) * (v * (q + 2)) + le + (q + 1) ^ 2 * N + v) :
    v * BP ≤ ((q + 2) * (400 * w + 1) + 2 * K + (q + 1) ^ 2 * (402 * w) + 1) * M := by
  calc v * BP ≤ v * ((β + 1) * (v * (q + 2)) + le + (q + 1) ^ 2 * N + v) := by gcongr
    _ = (q + 2) * (v ^ 2 * β + v ^ 2) + v * le + (q + 1) ^ 2 * (v * N) + v ^ 2 := by ring
    _ ≤ (q + 2) * (400 * w * M + M) + 2 * K * M + (q + 1) ^ 2 * (402 * w * M) + M := by gcongr
    _ = _ := by ring

lemma ar_E {v M q β k BP NE G w b : ℕ} (h1 : v ^ 2 * (β + k) ≤ 405 * w * M)
    (h2 : v * BP ≤ b * M) (h4 : v ^ 2 ≤ M) (hG : G ≤ 2 * q * v)
    (h : NE ≤ 2 * ((k + β + 1) * G) + q ^ 2 * BP) :
    v * NE ≤ (4 * q * (405 * w + 1) + q ^ 2 * b) * M := by
  calc v * NE ≤ v * (2 * ((k + β + 1) * (2 * q * v)) + q ^ 2 * BP) := by gcongr; exact h.trans (by gcongr)
    _ = 4 * q * (v ^ 2 * (β + k) + v ^ 2) + q ^ 2 * (v * BP) := by ring
    _ ≤ 4 * q * (405 * w * M + M) + q ^ 2 * (b * M) := by gcongr
    _ = _ := by ring

variable {X : Type u} [Fintype X] [DecidableEq X] {q : ℕ} (S : LS X q)

open Classical in
/-- the pairs of group elements that are not on a good line -/
lemma card_not_Eg {o : X} {Q : Type u} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    {φ : Option (S.E o) → Q} {U : Finset (Option (S.E o))}
    {N : Finset (Option (S.E o) × Option (S.E o))} (M : Map S o φ U N) {k : ℕ}
    (hQ : Fintype.card Q ≤ Fintype.card (Option (S.E o)) + k) :
    #{p : Q × Q | ¬ Eg (AA φ U) q p.1 p.2} ≤ 2 * ((k + #Uᶜ + 1) * Fintype.card Q) +
      q ^ 2 * #{p : X × X | ¬ LG U N p.1 p.2} := by
  let T0 : Finset Q := (U.erase none).image φ
  have hT : #T0ᶜ ≤ k + #Uᶜ + 1 := by
    have h1 : #T0 = #U - 1 := by
      rw [card_image_of_injOn (M.inj.mono (by simp)), card_erase_of_mem M.mem]
    have h2 : #T0 + #T0ᶜ = Fintype.card Q := card_add_card_compl _
    have h3 : #U + #Uᶜ = Fintype.card (Option (S.E o)) := card_add_card_compl _
    have h4 : 0 < #U := card_pos.2 ⟨_, M.mem⟩
    omega
  let Z : Finset (S.E o × S.E o) := {p | ¬ LG U N p.1.1.1 p.2.1.1}
  have hs : ({p : Q × Q | ¬ Eg (AA φ U) q p.1 p.2} : Finset _) ⊆
      (T0ᶜ ×ˢ univ) ∪ (univ ×ˢ T0ᶜ) ∪ Z.image (fun p => (φ (some p.1), φ (some p.2))) := by
    intro p hp
    by_contra hc
    simp only [mem_union, mem_product, mem_univ, and_true, true_and, not_or, mem_compl,
      not_not] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    obtain ⟨a, ha, e1⟩ := mem_image.1 h1
    obtain ⟨b, hb, e2⟩ := mem_image.1 h2
    obtain ⟨a0, ha⟩ := mem_erase.1 ha
    obtain ⟨b0, hb⟩ := mem_erase.1 hb
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 a0
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.1 b0
    have h4 : LG U N a.1.1 b.1.1 := by
      by_contra h
      exact h3 (mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_univ _, h⟩, Prod.ext e1 e2⟩)
    have h5 := M.eg h4
    rw [e1, e2] at h5
    exact (mem_filter.1 hp).2 h5
  have hfib : ∀ x : X, #{a : S.E o | a.1.1 = x} ≤ q := by
    intro x
    by_cases hx : x = o
    · have : ({a : S.E o | a.1.1 = x} : Finset _) = ∅ :=
        filter_eq_empty_iff.2 fun a _ h => a.2.1 (h.trans hx)
      rw [this]; simp
    · have h1 := S.card_fib M.two hx
      have : #{a : S.E o | a.1.1 = x} = q - 1 := by convert h1
      omega
  have hZ : #Z ≤ q ^ 2 * #{p : X × X | ¬ LG U N p.1 p.2} := by
    refine card_le_mul_card_image_of_maps_to (f := fun p : S.E o × S.E o => (p.1.1.1, p.2.1.1))
      (t := ({p : X × X | ¬ LG U N p.1 p.2} : Finset _)) (fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩) _ fun t _ => ?_
    refine (card_le_card (t := ({a : S.E o | a.1.1 = t.1} : Finset _) ×ˢ
      ({a : S.E o | a.1.1 = t.2} : Finset _)) fun p hp => ?_).trans ?_
    · have := (mem_filter.1 hp).2
      exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, (Prod.ext_iff.1 this).1⟩,
        mem_filter.2 ⟨mem_univ _, (Prod.ext_iff.1 this).2⟩⟩
    · rw [card_product, pow_two]; exact Nat.mul_le_mul (hfib _) (hfib _)
  have h1 := card_le_card hs
  have h2 := card_union_le ((T0ᶜ ×ˢ univ) ∪ (univ ×ˢ T0ᶜ) : Finset (Q × Q))
    (Z.image (fun p => (φ (some p.1), φ (some p.2))))
  have h3 := card_union_le (T0ᶜ ×ˢ univ : Finset (Q × Q)) (univ ×ˢ T0ᶜ)
  have h4 : #(Z.image (fun p => (φ (some p.1), φ (some p.2)))) ≤ #Z := card_image_le
  rw [card_product, card_product, card_univ, mul_comm (Fintype.card Q)] at h3
  have h5 := Nat.mul_le_mul_right (Fintype.card Q) hT
  omega

open Classical in
/-- few points are not nice -/
lemma card_not_nice {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {Y : Type*}
    [DecidableEq Y] [Fintype Y] {A : Y → Finset G} (P : Pts A q) :
    #{y : Y | ¬ Nice A q y} * Fintype.card G ≤
      1000 * q ^ 2 * #{p : G × G | ¬ Eg A q p.1 p.2} := by
  choose e he h0 using fun y => exists_ne P y
  have h1 : ∑ y ∈ ({y : Y | ¬ Nice A q y} : Finset Y), #{h | ¬ Ex A q y h} ≤
      #{p : G × G | ¬ Eg A q p.1 p.2} := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun t => (e t.1, t.2)) ?_ ?_
    · intro t ht
      have h2 := (mem_sigma.1 ht).2
      exact mem_filter.2 ⟨mem_univ _, fun hE => (mem_filter.1 h2).2 (hE.ex P (he _))⟩
    · rintro ⟨y, h⟩ _ ⟨y', h'⟩ _ hh
      obtain ⟨h1, h2⟩ := Prod.mk.inj hh
      have : y = y' := P.disj (he y) (h1 ▸ he y') (h0 y)
      subst this
      have h3 : h = h' := h2
      rw [h3]
  have h2 : ∀ y ∈ ({y : Y | ¬ Nice A q y} : Finset Y), Fintype.card G ≤
      1000 * q ^ 2 * #{h | ¬ Ex A q y h} := fun y hy => by
    have := (mem_filter.1 hy).2
    unfold Nice at this; push Not at this; exact this.le
  have h3 := sum_le_sum h2
  rw [sum_const, smul_eq_mul, ← mul_sum] at h3
  exact h3.trans (Nat.mul_le_mul_left _ h1)

set_option maxHeartbeats 1600000 in
open Classical in
/-- **The Veblen–Young theorem when nearly all tests hold.** `#S.TF` is the number of failing
tests `(p, a, b, c, d)`. -/
theorem veblen_young (hq : 2 ≤ q) (hv : cA q ≤ Fintype.card X)
    (hD : cA q * #S.TF ≤ Fintype.card X ^ 3) :
    IsPrimePow q ∧
    ∃ (F : Type u) (_ : Field F) (_ : Fintype F) (V : Type u) (_ : AddCommGroup V) (_ : Module F V)
      (_ : Module.Finite F V) (P : Finset X) (ψ : X → Submodule F V),
      Fintype.card F = q ∧
      (Fintype.card X : ℤ) ^ 2 *
        |((q : ℤ) - 1) * Fintype.card X + 1 - (q : ℤ) ^ Module.finrank F V| ≤
          cA q * (Fintype.card X ^ 2 + #S.TF) ∧
      Set.InjOn ψ P ∧ (∀ x ∈ P, Module.finrank F (ψ x) = 1) ∧
      Fintype.card X ^ 2 * #Pᶜ ≤ cA q * (Fintype.card X ^ 2 + #S.TF) ∧
      Fintype.card X * #{p : X × X | ¬ ∀ z ∈ S.ln p.1 p.2, z ∈ P ∧ ψ z ≤ ψ p.1 ⊔ ψ p.2} ≤
        cA q * (Fintype.card X ^ 2 + #S.TF) := by
  set v := Fintype.card X with hvd
  set D := #S.TF with hDd
  set K := KK7 q with hK
  have hv0 : 0 < v := by unfold cA at hv; omega
  have : Nonempty X := Fintype.card_pos_iff.1 hv0
  set Mm := v ^ 2 + D with hMm
  have hvM : v ^ 2 ≤ Mm := Nat.le_add_right _ _
  have hCM : cA q * Mm ≤ 2 * v ^ 3 := by
    have h1 : cA q * v ^ 2 ≤ v * v ^ 2 := Nat.mul_le_mul_right _ hv
    have h2 : v * v ^ 2 = v ^ 3 := by ring
    rw [hMm, mul_add]; omega
  obtain ⟨o, ho⟩ := S.exists_centre
  rw [← hvd, ← hDd, ← hK, ← hMm] at ho
  set m := Fintype.card (Option (S.E o)) with hm
  have hmv : m = (q - 1) * (v - 1) + 1 := S.card_L hq
  have hvm : v ≤ m := by
    have : 1 * (v - 1) ≤ (q - 1) * (v - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hmz : (m : ℤ) = ((q : ℤ) - 1) * v + 1 - (q - 1) := by
    rw [hmv]; push_cast [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_sub (show 1 ≤ v from hv0)]
    ring
  have hmq : m ≤ q * v := by
    zify; rw [hmz]
    have h1 : (1 : ℤ) ≤ v := by exact_mod_cast hv0
    have h2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
    nlinarith
  set W := WW (S.RR o) with hWd
  have hW : W ≤ cW q * Mm := by
    have h1 := S.WW_le o
    rw [← hm, ← hWd] at h1
    have h2 : m ^ 2 ≤ q ^ 2 * Mm := by
      calc m ^ 2 ≤ (q * v) ^ 2 := Nat.pow_le_pow_left hmq 2
        _ = q ^ 2 * v ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hvM
    have h3 : cW q * Mm = 3 * (q ^ 2 * Mm) + 2 * K * Mm := by rw [cW]; ring
    have h4 : #{t ∈ S.QE | t.1 = o} ≤ 2 * K * Mm := (Nat.le_add_right _ _).trans ho
    rw [h3]; omega
  have hW3 : 100000 * W ≤ m ^ 3 := by
    refine (ar_small hCM ?_ hW).trans (Nat.pow_le_pow_left hvm 3)
    unfold cA; omega
  obtain ⟨Q, iG, iF, φ, U, hinj, hmem, h0, hU, ⟨k, hk1, hk2⟩, N, hN, hadd⟩ :=
    partial_group (S.RR_padd o) hW3
  have M : Map S o φ U N := ⟨hq, hinj, hmem, h0, hadd⟩
  rw [← hm] at hU hk1 hk2 hN
  rw [← hWd] at hU hk2 hN
  have hvm2 : v ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hvm 2
  have b1 : v ^ 2 * #Uᶜ ≤ 400 * cW q * Mm := by
    calc _ ≤ m ^ 2 * #Uᶜ := Nat.mul_le_mul_right _ hvm2
      _ ≤ 400 * W := hU
      _ ≤ 400 * (cW q * Mm) := Nat.mul_le_mul_left _ hW
      _ = _ := by ring
  have b2 : v ^ 2 * k ≤ 5 * cW q * Mm := by
    calc _ ≤ m ^ 2 * k := Nat.mul_le_mul_right _ hvm2
      _ ≤ 5 * W := hk2
      _ ≤ 5 * (cW q * Mm) := Nat.mul_le_mul_left _ hW
      _ = _ := by ring
  have b3 : v * #N ≤ 402 * cW q * Mm := by
    calc _ ≤ m * #N := Nat.mul_le_mul_right _ hvm
      _ ≤ 402 * W := hN
      _ ≤ 402 * (cW q * Mm) := Nat.mul_le_mul_left _ hW
      _ = _ := by ring
  have b4 : v ^ 2 * (#Uᶜ + k) ≤ 405 * cW q * Mm := by rw [mul_add]; nlinarith
  have b5 : v * #{t ∈ S.LE | t.1 = o} ≤ 2 * K * Mm := (Nat.le_add_left _ _).trans ho
  have b6 : v * #{p : X × X | ¬ LG U N p.1 p.2} ≤ cB q * Mm :=
    ar_B b1 b5 b3 hvM card_not_LG
  have hsm : 2 * (#Uᶜ + k) ≤ v := by
    have h1 : 1000 * (v ^ 2 * (#Uᶜ + k)) ≤ v ^ 3 * 1000 := by
      have := ar_small (d := 200) (c := 405 * cW q) hCM (by unfold cA; omega) b4
      omega
    have h2 : 200 * (v ^ 2 * (#Uᶜ + k)) ≤ v ^ 3 :=
      ar_small (d := 200) (c := 405 * cW q) hCM (by unfold cA; omega) b4
    have h3 : v ^ 2 * (200 * (#Uᶜ + k)) ≤ v ^ 2 * v := by
      calc _ = 200 * (v ^ 2 * (#Uᶜ + k)) := by ring
        _ ≤ v ^ 3 := h2
        _ = _ := by ring
    have := ar_cancel (by positivity) h3
    omega
  set G := Fintype.card Q with hG
  have hUc : #U + #Uᶜ = m := card_add_card_compl U
  have hGU : #U ≤ G := by
    rw [← card_image_of_injOn hinj]; exact card_le_univ _
  have hG2 : v ≤ 2 * G := by omega
  have hGq : G ≤ 2 * q * v := by
    have : 1 * v ≤ q * v := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * q * v = q * v + q * v := by ring
    omega
  have b7 : v * #{p : Q × Q | ¬ Eg (AA φ U) q p.1 p.2} ≤ cE q * Mm :=
    ar_E b4 b6 hvM hGq (S.card_not_Eg M hk1)
  have PT := M.pts
  have H : Core (AA φ U) q := by
    refine ⟨PT, ?_, ?_⟩
    · have h1 := ar_small (d := 4000000 * q ^ 2) hCM (by unfold cA; nlinarith) b7
      have h2 : v * (4000000 * q ^ 2 * #{p : Q × Q | ¬ Eg (AA φ U) q p.1 p.2}) ≤ v * v ^ 2 := by
        calc _ = 4000000 * q ^ 2 * (v * #{p : Q × Q | ¬ Eg (AA φ U) q p.1 p.2}) := by ring
          _ ≤ v ^ 3 := h1
          _ = _ := by ring
      have h3 := ar_cancel hv0 h2
      have h4 : v ^ 2 ≤ 4 * G ^ 2 := by
        calc v ^ 2 ≤ (2 * G) ^ 2 := Nat.pow_le_pow_left hG2 2
          _ = _ := by ring
      have h5 : 4 * (1000000 * q ^ 2 * #{p : Q × Q | ¬ Eg (AA φ U) q p.1 p.2}) ≤ 4 * G ^ 2 := by
        calc _ = 4000000 * q ^ 2 * #{p : Q × Q | ¬ Eg (AA φ U) q p.1 p.2} := by ring
          _ ≤ _ := h3.trans h4
      exact ar_cancel (by norm_num) h5
    · have : 20000 * q ^ 2 ≤ v := le_trans (by unfold cA; omega) hv
      omega
  refine ⟨isPrimePow H, ?_⟩
  obtain ⟨F, fF, tF, mF, hFc, hFs⟩ := exists_field H
  have : Module.Finite F Q := Module.Finite.of_finite
  -- points
  let P : Finset X := {x | ∃ h : Yp U x, Nice (AA φ U) q ⟨x, h⟩}
  let ψ : X → Submodule F Q := fun x =>
    if h : Yp U x then Submodule.span F (AA φ U ⟨x, h⟩ : Set Q) else ⊥
  have hψ : ∀ x (h : Yp U x), Nice (AA φ U) q ⟨x, h⟩ → ∀ g, g ∈ ψ x ↔ g ∈ AA φ U ⟨x, h⟩ := by
    intro x h hn g
    let s : Submodule F Q :=
      { carrier := (AA φ U ⟨x, h⟩ : Set Q)
        zero_mem' := PT.zero _
        add_mem' := fun ha hb => hn.add H ha hb
        smul_mem' := fun c b hb => hFs _ hn c b hb }
    have e : ψ x = s := by
      have : ψ x = Submodule.span F (AA φ U ⟨x, h⟩ : Set Q) := dite_eq_left h
      rw [this]; exact Submodule.span_eq s
    rw [e]; rfl
  have hcV : G = q ^ Module.finrank F Q := by rw [← hFc]; exact Module.card_eq_pow_finrank
  have b8 : v ^ 2 * #Pᶜ ≤ cP q * Mm := by
    have h1 : #Pᶜ ≤ #{x : X | ¬ Yp U x} + #{y : {x // Yp U x} | ¬ Nice (AA φ U) q y} := by
      have hs : Pᶜ ⊆ ({x : X | ¬ Yp U x} : Finset X) ∪
          ({y : {x // Yp U x} | ¬ Nice (AA φ U) q y} : Finset _).image Subtype.val := by
        intro x hx
        by_cases h : Yp U x
        · refine mem_union_right _ (mem_image.2 ⟨⟨x, h⟩, mem_filter.2 ⟨mem_univ _, fun hn => ?_⟩, rfl⟩)
          exact (mem_compl.1 hx) (mem_filter.2 ⟨mem_univ _, h, hn⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      exact (card_le_card hs).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _))
    have h2 : #{x : X | ¬ Yp U x} ≤ #Uᶜ + 1 := card_not_Yp
    have h3 := card_not_nice PT
    set n1 := #{y : {x // Yp U x} | ¬ Nice (AA φ U) q y}
    set NE := #{p : Q × Q | ¬ Eg (AA φ U) q p.1 p.2}
    have h4 : n1 * v ≤ 2000 * q ^ 2 * NE := by
      calc n1 * v ≤ n1 * (2 * G) := Nat.mul_le_mul_left _ hG2
        _ = 2 * (n1 * G) := by ring
        _ ≤ 2 * (1000 * q ^ 2 * NE) := Nat.mul_le_mul_left _ h3
        _ = _ := by ring
    calc v ^ 2 * #Pᶜ ≤ v ^ 2 * (#Uᶜ + 1 + n1) := Nat.mul_le_mul_left _ (by omega)
      _ = v ^ 2 * #Uᶜ + v ^ 2 + v * (n1 * v) := by ring
      _ ≤ 400 * cW q * Mm + Mm + v * (2000 * q ^ 2 * NE) := by gcongr
      _ = 400 * cW q * Mm + Mm + 2000 * q ^ 2 * (v * NE) := by ring
      _ ≤ 400 * cW q * Mm + Mm + 2000 * q ^ 2 * (cE q * Mm) := by gcongr
      _ = _ := by rw [cP]; ring
  refine ⟨F, fF, tF, Q, iG, mF, inferInstance, P, ψ, hFc, ?_, ?_, ?_, ?_, ?_⟩
  · -- the size
    have e1 : ((q : ℤ) ^ Module.finrank F Q) = G := by rw [hcV]; push_cast; rfl
    have e2 : ((q : ℤ) - 1) * v + 1 - G = (m - G) + (q - 1) := by rw [hmz]; ring
    rw [e1, e2]
    have h1 : |((m : ℤ) - G) + (q - 1)| ≤ ((#Uᶜ + k) + q : ℕ) := by
      have q1 : (G : ℤ) ≤ m + k := by exact_mod_cast hk1
      have q2 : (m : ℤ) ≤ G + #Uᶜ := by exact_mod_cast (by omega : m ≤ G + #Uᶜ)
      have q3 : (2 : ℤ) ≤ q := by exact_mod_cast hq
      have q4 := Int.natCast_nonneg k
      have q5 := Int.natCast_nonneg (#Uᶜ)
      push_cast
      rw [abs_le]; constructor <;> linarith
    have h2 : v ^ 2 * ((#Uᶜ + k) + q) ≤ cA q * Mm := by
      calc _ = v ^ 2 * (#Uᶜ + k) + q * v ^ 2 := by ring
        _ ≤ 405 * cW q * Mm + q * Mm := by gcongr
        _ = (405 * cW q + q) * Mm := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by unfold cA; omega)
    calc (v : ℤ) ^ 2 * |((m : ℤ) - G) + (q - 1)| ≤ (v : ℤ) ^ 2 * (((#Uᶜ + k) + q : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ ((cA q * Mm : ℕ) : ℤ) := by exact_mod_cast h2
      _ = _ := by rw [hMm]; push_cast; rfl
  · intro x hx y hy hxy
    obtain ⟨-, h1, n1⟩ := mem_filter.1 hx
    obtain ⟨-, h2, n2⟩ := mem_filter.1 hy
    obtain ⟨g, hg, g0⟩ := exists_ne PT ⟨x, h1⟩
    have : g ∈ AA φ U ⟨y, h2⟩ := (hψ y h2 n2 g).1 (hxy ▸ (hψ x h1 n1 g).2 hg)
    exact congrArg Subtype.val (PT.disj hg this g0)
  · intro x hx
    obtain ⟨-, h1, n1⟩ := mem_filter.1 hx
    have e1 : Nat.card (ψ x) = q := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight (hψ x h1 n1)), Nat.card_eq_fintype_card,
        Fintype.card_coe]
      exact PT.card _
    have : Fintype (ψ x) := Fintype.ofFinite _
    have e2 := Module.card_eq_pow_finrank (K := F) (V := ψ x)
    rw [← Nat.card_eq_fintype_card, e1, hFc] at e2
    exact (Nat.pow_right_injective hq (by simpa using e2)).symm
  · exact b8.trans (Nat.mul_le_mul_right _ (by unfold cA; omega))
  · have hs : ({p : X × X | ¬ ∀ z ∈ S.ln p.1 p.2, z ∈ P ∧ ψ z ≤ ψ p.1 ⊔ ψ p.2} : Finset _) ⊆
        ({p : X × X | ¬ LG U N p.1 p.2} : Finset _) ∪
        ({p : X × X | ∃ r ∈ Pᶜ, r ∈ S.ln p.1 p.2} : Finset _) := by
      intro p hp
      by_contra hc
      simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hc
      obtain ⟨hL, hP⟩ := hc
      push Not at hP
      have hP' : ∀ z ∈ S.ln p.1 p.2, z ∈ P := fun z hz => by
        by_contra h; exact hP z (mem_compl.2 h) hz
      apply (mem_filter.1 hp).2
      intro z hz
      refine ⟨hP' z hz, fun g hg => ?_⟩
      obtain ⟨-, h1, n1⟩ := mem_filter.1 (hP' z hz)
      obtain ⟨-, h2, n2⟩ := mem_filter.1 (hP' _ (S.left p.1 p.2))
      obtain ⟨-, h3, n3⟩ := mem_filter.1 (hP' _ (S.right p.1 p.2))
      have hne : p.1 ≠ p.2 := fun e => hL.2.1 (e ▸ S.right _ _)
      have hl := M.ln hL
      have h4 := hl.2 ⟨p.1, h2⟩ (by simp [lset, S.left]) ⟨p.2, h3⟩ (by simp [lset, S.right])
        (fun e => hne (congrArg Subtype.val e))
        (mem_biUnion.2 ⟨⟨z, h1⟩, by simpa [lset] using hz, (hψ z h1 n1 g).1 hg⟩)
      obtain ⟨a, ha, b, hb, e⟩ := mem_add.1 h4
      rw [← e]
      exact Submodule.add_mem_sup ((hψ _ h2 n2 a).2 ha) ((hψ _ h3 n3 b).2 hb)
    have h1 := (card_le_card hs).trans (card_union_le _ _)
    have h2 := card_meet (S := S) Pᶜ
    rw [← hvd] at h2
    calc _ ≤ v * (#{p : X × X | ¬ LG U N p.1 p.2} + #Pᶜ * (v * (q + 2))) :=
          Nat.mul_le_mul_left _ (h1.trans (Nat.add_le_add_left h2 _))
      _ = v * #{p : X × X | ¬ LG U N p.1 p.2} + (q + 2) * (v ^ 2 * #Pᶜ) := by ring
      _ ≤ cB q * Mm + (q + 2) * (cP q * Mm) := by gcongr
      _ = (cB q + (q + 2) * cP q) * Mm := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold cA; omega)

/-- If `q` is not a prime power, a fixed share of the tests fails in every large system. -/
theorem many_failures (hq : 2 ≤ q) (hn : ¬ IsPrimePow q) (hv : cA q ≤ Fintype.card X) :
    Fintype.card X ^ 3 < cA q * #S.TF := by
  by_contra h
  exact hn (S.veblen_young hq hv (not_lt.1 h)).1

end LS
end NearProjective
