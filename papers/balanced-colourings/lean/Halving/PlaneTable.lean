import Halving.Plane

/-!
# The bound for particular orders

Checked by the kernel on integers of up to about three hundred million bits.
-/

open Finset Configuration

namespace Halving.Plane

set_option exponentiation.threshold 20000

theorem good_49 : Good 49 34 1225 2620 4 := by decide +kernel

theorem good_64 : Good 64 43 2080 4370 4 := by decide +kernel

theorem good_101 : Good 101 65 5151 10580 3 := by decide +kernel

theorem good_81 : Good 81 54 3321 6900 4 := by decide +kernel

theorem good_128 : Good 128 81 8256 16900 3 := by decide +kernel

variable {Pt L : Type*} [Membership Pt L] [Fintype Pt] [DecidableEq Pt] [Fintype L]
    [DecidableEq L] [ProjectivePlane Pt L] [∀ (p : Pt) (l : L), Decidable (p ∈ l)]

lemma diff {P D k : ℕ} (hD : 2 * P = k + D) {X T : Finset Pt} (hX : #X = k)
    (h : #(X ∩ T) ≤ P ∧ #(X \ T) ≤ P) : |(#(X ∩ T) : ℤ) - #(X \ T)| ≤ D := by
  have := card_inter_add_card_sdiff X T
  rw [abs_le]; omega

/-- Every projective plane of order 49 has a two-colouring of its points in which the two colour
counts on each line differ by at most 18. -/
theorem order_49 (h : ProjectivePlane.order Pt L = 49) :
    ∃ T : Finset Pt, ∀ l : L, |(#(pts Pt l ∩ T) : ℤ) - #(pts Pt l \ T)| ≤ 18 := by
  obtain ⟨T, hT⟩ := of_good (Pt := Pt) (L := L) 34 1225 2620 4 (by norm_num)
    (by rw [h]; norm_num) (by rw [h]; decide +kernel) (by rw [h]; exact good_49)
  exact ⟨T, fun l => diff (k := 50) (by norm_num) (by rw [card_pts, h]) (hT l)⟩

/-- Every projective plane of order 64 has a two-colouring of its points in which the two colour
counts on each line differ by at most 21. -/
theorem order_64 (h : ProjectivePlane.order Pt L = 64) :
    ∃ T : Finset Pt, ∀ l : L, |(#(pts Pt l ∩ T) : ℤ) - #(pts Pt l \ T)| ≤ 21 := by
  obtain ⟨T, hT⟩ := of_good (Pt := Pt) (L := L) 43 2080 4370 4 (by norm_num)
    (by rw [h]; norm_num) (by rw [h]; decide +kernel) (by rw [h]; exact good_64)
  exact ⟨T, fun l => diff (k := 65) (by norm_num) (by rw [card_pts, h]) (hT l)⟩

/-- Every projective plane of order 101 has a two-colouring of its points in which the two colour
counts on each line differ by at most 28. -/
theorem order_101 (h : ProjectivePlane.order Pt L = 101) :
    ∃ T : Finset Pt, ∀ l : L, |(#(pts Pt l ∩ T) : ℤ) - #(pts Pt l \ T)| ≤ 28 := by
  obtain ⟨T, hT⟩ := of_good (Pt := Pt) (L := L) 65 5151 10580 3 (by norm_num)
    (by rw [h]; norm_num) (by rw [h]; decide +kernel) (by rw [h]; exact good_101)
  exact ⟨T, fun l => diff (k := 102) (by norm_num) (by rw [card_pts, h]) (hT l)⟩

/-- Every projective plane of order 81 has a two-colouring of its points in which the two colour
counts on each line differ by at most 26. -/
theorem order_81 (h : ProjectivePlane.order Pt L = 81) :
    ∃ T : Finset Pt, ∀ l : L, |(#(pts Pt l ∩ T) : ℤ) - #(pts Pt l \ T)| ≤ 26 := by
  obtain ⟨T, hT⟩ := of_good (Pt := Pt) (L := L) 54 3321 6900 4 (by norm_num)
    (by rw [h]; norm_num) (by rw [h]; decide +kernel) (by rw [h]; exact good_81)
  exact ⟨T, fun l => diff (k := 82) (by norm_num) (by rw [card_pts, h]) (hT l)⟩

/-- Every projective plane of order 128 has a two-colouring of its points in which the two colour
counts on each line differ by at most 33. -/
theorem order_128 (h : ProjectivePlane.order Pt L = 128) :
    ∃ T : Finset Pt, ∀ l : L, |(#(pts Pt l ∩ T) : ℤ) - #(pts Pt l \ T)| ≤ 33 := by
  obtain ⟨T, hT⟩ := of_good (Pt := Pt) (L := L) 81 8256 16900 3 (by norm_num)
    (by rw [h]; norm_num) (by rw [h]; decide +kernel) (by rw [h]; exact good_128)
  exact ⟨T, fun l => diff (k := 129) (by norm_num) (by rw [card_pts, h]) (hT l)⟩

end Halving.Plane
