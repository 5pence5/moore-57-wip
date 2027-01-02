import MooreWindows.Base

/-!
# The choice of seven positions

The inputs are local counts on one system of positions. All subsets below
are subsets of the *same* ground set. This is essential for the exchanges.
Counts are integers so that deficits can have either sign.
-/

namespace MooreWindows
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def outside (S : Finset I) : Finset I := univ \ S

@[simp] theorem out {S : Finset I} {b : I} : b ∈ outside S ↔ b ∉ S := by
  simp [outside]

theorem bigger {S : Finset I} {b : I} (hb : b ∈ outside S) :
    #(insert b S) = #S + 1 := card_insert_of_notMem (out.mp hb)

/-- Local counting statements in the order in which the proof uses them.
`r` counts components, `p` counts pentagons and `bi` means bipartite. -/
structure Counts (I : Type) [Fintype I] [DecidableEq I] where
  size : Fintype.card I = 57
  p : Finset I → ℤ
  r : Finset I → ℤ
  bi : Finset I → Prop
  nonneg : ∀ S, 0 ≤ p S
  mono : ∀ {S T}, S ⊆ T → p S ≤ p T
  pos : ∀ {S}, 5 ≤ #S → 1 ≤ r S
  merge : ∀ {S T}, 5 ≤ #S → S ⊆ T → r T ≤ r S
  subbi : ∀ {S T}, S ⊆ T → bi T → bi S
  zero : ∀ {S}, bi S → p S = 0
  four : ∀ S, #S = 4 → ∑ b ∈ outside S, p (insert b S) = 672
  five : ∀ S, #S = 5 → ∑ b ∈ outside S, p (insert b S) = 47 * p S + 3360
  six : ∀ U, #U = 6 → ∑ b ∈ outside U, p (insert b U) = 46 * p U + 10080
  delete : ∀ T, #T = 7 → ∑ a ∈ T, p (T.erase a) = 2 * p T
  width5 : ∀ S, #S = 5 → p S ≤ 75 → r S ≤ 9
  width6 : ∀ U, #U = 6 → p U ≤ 75 → r U ≤ 7
  -- Twice the collision count, summed over any subfamily of extensions.
  hits5 : ∀ S, #S = 5 → ∀ D ⊆ outside S,
    25 * (∑ b ∈ D, r (insert b S)) ≤ 20*(56-4*r S) + 5*D.card*r S
  hits6 : ∀ U, #U = 6 → ∀ D ⊆ outside U,
    36 * (∑ b ∈ D, r (insert b U)) ≤ 30*(56-5*r U) + 6*D.card*r U
  colour5 : ∀ S, #S = 5 → bi S → ∀ D ⊆ outside S, (∀ b ∈ D, bi (insert b S)) →
    25 * (∑ b ∈ D, r (insert b S)) ≤ 20*(28-3*r S) + 5*D.card*r S
  colour6 : ∀ U, #U = 6 → bi U → r U = 1 → ∀ D ⊆ outside U,
    (∀ b ∈ D, bi (insert b U)) → 168*(51-(D.card : ℤ)) + 420*D.card ≤ 10080

namespace Counts
variable (C : Counts I)

def g (U : Finset I) := 76 - C.p U
def h (T : Finset I) := 266 - C.p T
def good (U : Finset I) := (outside U).filter (fun b => 0 < C.h (insert b U))

/-- Negation of the desired selection. -/
def Bad := ∀ T, #T = 7 → 0 < C.h T → C.r T = 1 → C.bi T

include C in
theorem out_size (S : Finset I) : #(outside S) = 57 - #S := by
  rw [outside, card_sdiff_of_subset (subset_univ _), card_univ, C.size]

theorem gTotal (S : Finset I) (hs : #S = 5) :
    ∑ b ∈ outside S, C.g (insert b S) = 592 - 47 * C.p S := by
  simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul, C.out_size, hs, C.five S hs]
  norm_num
  ring

theorem hTotal (U : Finset I) (hu : #U = 6) :
    ∑ b ∈ outside U, C.h (insert b U) = 46 * C.g U - 10 := by
  simp only [h, g, sum_sub_distrib, sum_const, nsmul_eq_mul, C.out_size, hu, C.six U hu]
  norm_num
  ring

theorem hDel (T : Finset I) (ht : #T = 7) :
    2 * C.h T = ∑ a ∈ T, C.g (T.erase a) := by
  simp only [g, h, sum_sub_distrib, sum_const, nsmul_eq_mul, ht, C.delete T ht]
  norm_num
  ring

theorem posTotal (U : Finset I) (hu : #U = 6) :
    46 * C.g U - 10 ≤ ∑ b ∈ C.good U, C.h (insert b U) := by
  rw [← C.hTotal U hu, good, sum_filter]
  exact sum_le_sum fun b _ => by split <;> omega

theorem bound {α : Type} {S : Finset α} {f : α → ℤ} {n : ℤ}
    (hb : ∀ i ∈ S, f i ≤ n) : ∑ i ∈ S, f i ≤ S.card * n := by
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul S f n hb

theorem floorSum {α : Type} {S : Finset α} {f : α → ℤ} {n : ℤ}
    (hb : ∀ i ∈ S, n ≤ f i) : S.card * n ≤ ∑ i ∈ S, f i := by
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hb

theorem cost5 (S : Finset I) (hs : #S = 5) :
    5 * (∑ b ∈ outside S, (C.r (insert b S) - 1)) ≤ 36*(C.r S - 1) := by
  have hh := C.hits5 S hs (outside S) Subset.rfl
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [C.out_size, hs] at hh ⊢
  norm_num at hh ⊢
  omega

theorem cost6 (U : Finset I) (hu : #U = 6) :
    3 * (∑ b ∈ outside U, (C.r (insert b U) - 1)) ≤ 13*(C.r U - 1) := by
  have hh := C.hits6 U hu (outside U) Subset.rfl
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [C.out_size, hu] at hh ⊢
  norm_num at hh ⊢
  omega

def disc (U : Finset I) := (outside U).filter (fun b => 2 ≤ C.r (insert b U))

theorem discBound (U : Finset I) (hu : #U = 6) :
    3 * ((C.disc U).card : ℤ) ≤ 13*(C.r U - 1) ∧
    (C.r U = 7 → (C.disc U).card ≤ 21) := by
  have h₁ : ((C.disc U).card : ℤ) ≤ ∑ b ∈ outside U, (C.r (insert b U) - 1) := by
    rw [← mul_one ((C.disc U).card : ℤ)]
    refine le_trans (floorSum (f := fun b => C.r (insert b U) - 1) ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
    · intro b hb
      have := (mem_filter.mp hb).2
      omega
    · intro b hb _
      have := C.pos (S := insert b U) (by rw [bigger hb, hu]; decide)
      omega
  refine ⟨by have := C.cost6 U hu; omega, fun hr => ?_⟩
  have hh := C.hits6 U hu (C.disc U) (filter_subset _ _)
  have hl := floorSum (S := C.disc U) (f := fun b => C.r (insert b U)) (n := 2)
    fun _ hb => (mem_filter.mp hb).2
  rw [hr] at hh
  omega

theorem needed (U : Finset I) (hu : #U = 6) (hbi : C.bi U) :
    14 ≤ (C.good U).card := by
  have hb := C.posTotal U hu
  rw [g, C.zero hbi] at hb
  have hm := bound (S := C.good U) (f := fun b => C.h (insert b U)) (n := 266)
    (fun b _ => by unfold h; have := C.nonneg (insert b U); omega)
  omega


open Classical in
noncomputable def blue (U : Finset I) := (outside U).filter (fun b => C.bi (insert b U))

theorem blue_iff {U : Finset I} {b : I} :
    b ∈ C.blue U ↔ b ∈ outside U ∧ C.bi (insert b U) := by
  classical
  exact mem_filter

theorem cover (bad : C.Bad) {U : Finset I} (hu : #U = 6) :
    (C.good U).card ≤ (C.disc U).card + (C.blue U).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro b hb
  obtain ⟨ho, hh⟩ := mem_filter.mp hb
  have hs : #(insert b U) = 7 := by rw [bigger ho, hu]
  have hr := C.pos (S := insert b U) (by omega)
  by_cases h2 : 2 ≤ C.r (insert b U)
  · exact mem_union_left _ (mem_filter.mpr ⟨ho,h2⟩)
  · exact mem_union_right _ (C.blue_iff.mpr ⟨ho, bad _ hs hh (by omega)⟩)

theorem noBlue {U : Finset I} (hn : ¬ C.bi U) : (C.blue U).card = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun b hb =>
    hn (C.subbi (subset_insert b U) (C.blue_iff.mp hb).2)

theorem two (bad : C.Bad) (U : Finset I) (hu : #U = 6) (hbi : C.bi U) :
    2 ≤ C.r U := by
  have := C.pos (S := U) (by omega)
  by_contra! hn
  have hb := C.colour6 U hu hbi (by omega) (C.blue U)
    (fun _ h => (C.blue_iff.mp h).1) (fun _ h => (C.blue_iff.mp h).2)
  have := C.needed U hu hbi
  have := C.cover bad hu
  have := (C.discBound U hu).1
  omega

/-- An entire row of exchanges can be charged to one five-set. -/
theorem row {U D : Finset I} {a : I} (ha : a ∈ U) (hd : D ⊆ outside U) :
    a ∉ D ∧ insert a D ⊆ outside (U.erase a) := by
  constructor
  · exact fun h => (out.mp (hd h)) ha
  · intro b hb
    rw [out, mem_erase]
    rcases mem_insert.mp hb with rfl | hb
    · simp
    · exact fun h => out.mp (hd hb) h.2

private theorem blueArith {s j k : ℤ} (hs : j ≤ s) (hu : s ≤ 9)
    (hk : 25*(k*j) ≤ 20*(28-3*s)+5*k*s)
    (hs2 : j = 2 → s = 2 → 5*k ≤ 36) (hj : j = 2 ∨ j = 3 ∨ j = 4) :
    k ≤ 16-2*j ∧ (j = 2 → k ≤ 10) ∧ (j = 3 → k ≤ 6) ∧ (j = 4 → k ≤ 4) := by
  have hl : 2 ≤ s := by omega
  rcases hj with rfl|rfl|rfl <;> interval_cases s <;> omega

theorem blueBound (j : ℤ) (hj : j = 2 ∨ j = 3 ∨ j = 4)
    (hj' : ∀ V, #V = 6 → C.bi V → j ≤ C.r V)
    (U : Finset I) (hu : #U = 6) (hbi : C.bi U) :
    (j = 2 → (C.blue U).card ≤ 9) ∧ (j = 3 → (C.blue U).card ≤ 5) ∧
    (j = 4 → (C.blue U).card ≤ 3) := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < #U by omega)
  let S := U.erase a
  let D := insert a (C.blue U)
  have hs : #S = 5 := by rw [show S = _ from rfl, card_erase_of_mem ha, hu]
  have hsu : S ⊆ U := erase_subset _ _
  have hbs := C.subbi hsu hbi
  have hrow := row (D := C.blue U) ha (fun _ hb => (C.blue_iff.mp hb).1)
  have hcard : #D = (C.blue U).card + 1 := card_insert_of_notMem hrow.1
  have hd : D ⊆ outside S := hrow.2
  have hB : ∀ b ∈ D, C.bi (insert b S) := by
    intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · simpa [S, insert_erase ha] using hbi
    · exact C.subbi (insert_subset_insert b hsu) (C.blue_iff.mp hb).2
  have hmin : ∀ b ∈ D, j ≤ C.r (insert b S) :=
    fun b hb => hj' _ (by rw [bigger (hd hb), hs]) (hB b hb)
  have hit := C.colour5 S hs hbs D hd hB
  have hl := floorSum hmin
  have hjs := le_trans (hj' U hu hbi) (C.merge (by omega) hsu)
  have h9 := C.width5 S hs (by rw [C.zero hbs]; decide)
  have h2 : j = 2 → C.r S = 2 → 5*(D.card : ℤ) ≤ 36 := by
    intro hj2 hs2
    have hsub : (D.card : ℤ) * 1 ≤ ∑ b ∈ outside S, (C.r (insert b S) - 1) := by
      refine le_trans (floorSum (S := D) (f := fun b => C.r (insert b S) - 1) ?_)
        (sum_le_sum_of_subset_of_nonneg hd ?_)
      · intro b hb
        have := hmin b hb
        omega
      · intro b hb _
        have := C.pos (S := insert b S) (by rw [bigger hb, hs]; decide)
        omega
    have := C.cost5 S hs
    omega
  have hA := blueArith hjs h9 (k := D.card) (by omega) h2 hj
  omega

theorem bipMin (bad : C.Bad) :
    ∀ U, #U = 6 → C.bi U → 4 ≤ C.r U := by
  have h3 : ∀ U, #U = 6 → C.bi U → 3 ≤ C.r U := by
    intro U hu hb
    have := (C.blueBound 2 (by omega) (C.two bad) U hu hb).1 rfl
    have := C.needed U hu hb
    have := C.cover bad hu
    have := (C.discBound U hu).1
    omega
  intro U hu hb
  have := (C.blueBound 3 (by omega) h3 U hu hb).2.1 rfl
  have := C.needed U hu hb
  have := C.cover bad hu
  have := (C.discBound U hu).1
  omega

theorem positive (bad : C.Bad) {U : Finset I} (hu : #U = 6) (hg : 0 < C.g U) :
    2 ≤ C.r U := by
  by_cases hb : C.bi U
  · exact C.two bad U hu hb
  have h1 := C.cover bad hu
  have h2 := C.noBlue hb
  have h3 := C.posTotal U hu
  have h4 := (C.discBound U hu).1
  by_contra! hn
  rw [card_eq_zero.mp (show (C.good U).card = 0 by omega), sum_empty] at h3
  omega


theorem seed : ∃ S : Finset I, #S = 5 ∧ C.p S ≤ 12 := by
  obtain ⟨A, _, ha⟩ := exists_superset_card_eq (s := (∅ : Finset I)) (n := 4)
    (by simp) (by rw [C.size]; decide)
  by_contra! hn
  have hmin := floorSum (S := outside A) (f := fun b => C.p (insert b A)) (n := 13)
    fun b hb => by have := hn (insert b A) (by rw [bigger hb, ha]); omega
  rw [C.four A ha, C.out_size, ha] at hmin
  norm_num at hmin

/-- The rounding improvement comes from overlap. It cannot be read off
the average over all sets of six positions. -/
theorem strong (bad : C.Bad) : ∃ U, #U = 6 ∧ 2 ≤ C.g U := by
  by_contra! hn
  have small : ∀ T, #T = 7 → C.h T ≤ 3 := by
    intro T ht
    have hsum := bound (S := T) (f := fun a => C.g (T.erase a)) (n := 1)
      fun a ha => by have := hn (T.erase a) (by rw [card_erase_of_mem ha, ht]); omega
    rw [← C.hDel T ht, ht] at hsum
    omega
  have price : ∀ U, #U = 6 → 3 * C.g U ≤ C.r U - 1 := by
    intro U hu
    have h1 := hn _ hu
    have h2 := C.pos (S := U) (by omega)
    have hnb : ¬ C.bi U := by
      intro hb
      rw [g, C.zero hb] at h1
      omega
    have h3 := C.noBlue hnb
    have h4 := C.cover bad hu
    have h5 := (C.discBound U hu).1
    have h6 := C.posTotal U hu
    have h7 := bound (S := C.good U) (f := fun b => C.h (insert b U)) (n := 3)
      fun b hb => small _ (by rw [bigger (mem_filter.mp hb).1, hu])
    omega
  obtain ⟨S, hs, hp⟩ := C.seed
  have hh := sum_le_sum (s := outside S) (f := fun b => 3 * C.g (insert b S))
    (g := fun b => C.r (insert b S) - 1)
    fun b hb => price _ (by rw [bigger hb, hs])
  rw [← mul_sum, C.gTotal S hs] at hh
  have := C.cost5 S hs
  have := C.width5 S hs (by omega)
  omega

/-- `weight` is five times the truncated cost in the note.
The reciprocal scale has a common numerator of 70. -/
def weight (r : ℤ) := min (5 * (r-1)) 14

def scale (r : ℤ) : ℤ := if r = 2 then 14 else if r = 3 then 7 else 5

def score (U : Finset I) := C.g U * scale (C.r U)

theorem scaleFacts {r : ℤ} (hr : 2 ≤ r) :
    5 ≤ scale r ∧ 0 < weight r ∧ weight r * scale r = 70 := by
  unfold scale weight
  split_ifs <;> simp_all only [min_def] <;> split_ifs <;> omega

theorem maximum (bad : C.Bad) :
    ∃ U, #U = 6 ∧ 0 < C.g U ∧ 10 ≤ C.score U ∧
      ∀ V, #V = 6 → 70*C.g V ≤ C.score U * weight (C.r V) := by
  obtain ⟨A, ha, hga⟩ := C.strong bad
  let F := (univ : Finset I).powersetCard 6
  have mem : ∀ S, S ∈ F ↔ #S = 6 := fun S => by simp [F]
  obtain ⟨U, hu, hmax⟩ := exists_max_image F C.score ⟨A, (mem A).mpr ha⟩
  have hm : 10 ≤ C.score U := by
    have h1 := (scaleFacts (C.positive bad ha (by omega))).1
    apply le_trans _ (hmax A ((mem A).mpr ha))
    unfold score
    nlinarith
  have hgu : 0 < C.g U := by
    unfold score scale at hm
    split_ifs at hm <;> omega
  refine ⟨U,(mem U).mp hu,hgu,hm,?_⟩
  intro V hv
  by_cases hgv : 0 < C.g V
  · obtain ⟨_,hw,he⟩ := scaleFacts (C.positive bad hv hgv)
    have hi := mul_le_mul_of_nonneg_right (hmax V ((mem V).mpr hv)) hw.le
    unfold score at *
    nlinarith only [hi, congrArg (fun x => C.g V * x) he]
  · have := C.pos (S := V) (by omega)
    have hw : 0 ≤ weight (C.r V) := by unfold weight; omega
    exact le_trans (by omega) (mul_nonneg (by omega) hw)


/-- Column limits. The second parameter is 0 or 3, the allowance for
connected bipartite extensions. `L` includes the factor of five. -/
def K (r e : ℤ) := min (13*(r-1) / 3) 21 + e

def L (r e : ℤ) : ℤ :=
  if r = 2 then 56 else if r = 3 then 112 else if r = 4 then 130
  else if r = 5 then (if e = 0 then 130 else 140)
  else if r = 6 then (if e = 0 then 140 else 155)
  else (if e = 0 then 135 else 150)

set_option maxHeartbeats 1000000 in
private theorem limits {r s k e x w : ℤ} (hr : 2 ≤ r) (hr' : r ≤ 7)
    (he : e = 0 ∨ (e = 3 ∧ 4 ≤ r))
    (hs : r ≤ s) (hs' : s ≤ 9) (hk : k ≤ K r e) (hk' : 0 ≤ k)
    (h1 : w ≤ 14*k) (h2 : w ≤ 5*(x-k))
    (h3 : 25*(r+x) ≤ 20*(56-4*s) + 5*(k+1)*s) : w ≤ L r e := by
  -- Multiplying out only the two extremal choices of s also covers
  -- smaller rows. No fictitious extension has to be selected.
  have hh : (k-15)*s ≤ (k-15)*9 ∨ (k-15)*s ≤ (k-15)*r := by
    rcases le_total 0 (k-15) with h|h
    · exact .inl (mul_le_mul_of_nonneg_left hs' h)
    · exact .inr (mul_le_mul_of_nonpos_left hs h)
  have hh' : 25*(r+x) ≤ 1120 + 5*(k-15)*9 ∨ 25*(r+x) ≤ 1120+5*(k-15)*r := by
    rcases hh with h|h
    · left; linarith
    · right; linarith
  clear h3 hh
  unfold K at hk
  unfold L
  rcases he with rfl|⟨rfl,_⟩ <;> interval_cases r <;> norm_num at hk hh' ⊢ <;> omega

theorem rowBound {U : Finset I} {e : ℤ} (hu : #U = 6) (hp : C.p U ≤ 75)
    (hr : 2 ≤ C.r U) (he : e = 0 ∨ (e = 3 ∧ 4 ≤ C.r U))
    (hk : ((C.good U).card : ℤ) ≤ K (C.r U) e) (a : I) (ha : a ∈ U) :
    ∑ b ∈ C.good U, weight (C.r (insert b (U.erase a))) ≤ L (C.r U) e := by
  let S := U.erase a
  have hs : #S = 5 := by simp [S, card_erase_of_mem ha, hu]
  have hsu : S ⊆ U := erase_subset _ _
  obtain ⟨hna,hsub⟩ := row (D := C.good U) ha (filter_subset _ _)
  have hit := C.hits5 S hs (insert a (C.good U)) hsub
  rw [sum_insert hna, card_insert_of_notMem hna, Nat.cast_add, Nat.cast_one,
    show insert a S = U from insert_erase ha] at hit
  apply limits hr (C.width6 U hu hp) he (C.merge (by omega) hsu)
    (C.width5 S hs ((C.mono hsu).trans hp)) hk (by positivity) _ _ hit
  · rw [mul_comm]
    exact bound fun _ _ => min_le_right _ _
  · have h := sum_le_sum (s := C.good U)
      (f := fun b => weight (C.r (insert b S)))
      (g := fun b => 5*(C.r (insert b S)-1)) fun _ _ => min_le_left _ _
    rwa [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h

theorem factor {U : Finset I} (hu : #U = 6) {b : I} (hb : b ∈ outside U) :
    2 * C.h (insert b U) = C.g U + ∑ a ∈ U, C.g (insert b (U.erase a)) := by
  rw [C.hDel _ (by rw [bigger hb, hu]), sum_insert (out.mp hb),
    erase_insert (out.mp hb)]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [erase_insert_of_ne (show b ≠ a from fun h => out.mp hb (h.symm ▸ ha))]

private theorem finish {r e g m : ℤ} (hr : 2 ≤ r) (hr' : r ≤ 7)
    (he : e = 0 ∨ (e = 3 ∧ 4 ≤ r ∧ g = 76))
    (_hg : 0 < g) (hm : 10 ≤ m) (hm' : m = g * scale r)
    (hf : 140 * (46*g-10) ≤ K r e * (70*g) + 6*(m*L r e)) : False := by
  rcases he with rfl|⟨rfl,_,_⟩ <;> interval_cases r <;>
    norm_num [scale, K, L] at hm' hf <;> omega

/-- The selection theorem, from the local counting identities. -/
theorem select : ∃ T, #T = 7 ∧ C.r T = 1 ∧ ¬ C.bi T ∧ C.p T ≤ 265 := by
  by_contra! hn
  have bad : C.Bad := by
    intro T ht hh hr
    by_contra hb
    have := hn T ht hr hb
    unfold h at hh
    omega
  obtain ⟨U, hu, hg, hm, hmax⟩ := C.maximum bad
  have hr := C.positive bad hu hg
  have hp : C.p U ≤ 75 := by unfold g at hg; omega
  have hr' := C.width6 U hu hp
  have hd := C.discBound U hu
  have hc := C.cover bad hu
  obtain ⟨e, he, hk⟩ : ∃ e : ℤ, (e = 0 ∨ (e = 3 ∧ 4 ≤ C.r U ∧ C.g U = 76)) ∧
      ((C.good U).card : ℤ) ≤ K (C.r U) e := by
    by_cases hb : C.bi U
    · have h4 := C.bipMin bad U hu hb
      have := (C.blueBound 4 (by omega) (C.bipMin bad) U hu hb).2.2 rfl
      exact ⟨3, .inr ⟨rfl,h4,by simp [g,C.zero hb]⟩,by unfold K; omega⟩
    · have := C.noBlue hb
      exact ⟨0,.inl rfl,by unfold K; omega⟩
  apply finish hr hr' he hg hm rfl
  have he' : e = 0 ∨ (e = 3 ∧ 4 ≤ C.r U) := by omega
  have hrow : ∀ a ∈ U, ∑ b ∈ C.good U, 70*C.g (insert b (U.erase a)) ≤
      C.score U * L (C.r U) e := by
    intro a ha
    have hb := C.rowBound hu hp hr he' hk a ha
    apply le_trans _ (mul_le_mul_of_nonneg_left hb (by omega))
    rw [mul_sum]
    apply sum_le_sum
    intro b hbg
    apply hmax
    have ho : b ∉ U := out.mp (mem_filter.mp hbg).1
    rw [card_insert_of_notMem (fun h => ho (mem_of_mem_erase h)), card_erase_of_mem ha, hu]
  have hsum := bound hrow
  rw [hu, Nat.cast_ofNat, sum_comm] at hsum
  have hh := mul_le_mul_of_nonneg_left (C.posTotal U hu) (by decide : (0:ℤ) ≤ 140)
  apply le_trans hh
  calc
    _ = ∑ b ∈ C.good U, (70*C.g U + ∑ a ∈ U, 70*C.g (insert b (U.erase a))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      rw [← mul_sum]
      linarith only [C.factor hu (mem_filter.mp hb).1]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hk (by omega)) hsum

end Counts
end MooreWindows

