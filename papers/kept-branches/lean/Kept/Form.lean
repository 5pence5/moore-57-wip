import Mathlib

/-!
# Quadratic forms as lists

Small integer linear algebra on lists, fast enough for the kernel. Missing entries count as zero, so no
lengths have to be tracked.
-/

namespace Kept.Form

open Finset

/-- A linear form. -/
abbrev Lin := List ℤ
/-- A quadratic form, row by row. -/
abbrev Mat := List (List ℤ)

def dot : Lin → Lin → ℤ
  | a :: u, b :: v => a * b + dot u v
  | _, _ => 0

def add : Lin → Lin → Lin
  | a :: u, b :: v => (a + b) :: add u v
  | [], v => v
  | u, [] => u

def scale (c : ℤ) : Lin → Lin
  | [] => []
  | a :: u => (c * a) :: scale c u

def madd : Mat → Mat → Mat
  | a :: u, b :: v => add a b :: madd u v
  | [], v => v
  | u, [] => u

/-- `w (α · y) (β · y)`. -/
def outer (w : ℤ) : Lin → Lin → Mat
  | [], _ => []
  | a :: u, v => (if a = 0 then [] else scale (w * a) v) :: outer w u v

/-- The value of a form at `(u, v)`. -/
def mev : Mat → Lin → Lin → ℤ
  | r :: M, a :: u, v => (if a = 0 then 0 else a * dot r v) + mev M u v
  | _, _, _ => 0

/-- `w (α · y) (β · y)`, twice and symmetric. -/
def sy (w : ℤ) (α β : Lin) : Mat := madd (outer w α β) (outer w β α)

@[simp] theorem dot_nil_right (u : Lin) : dot u [] = 0 := by cases u <;> rfl
@[simp] theorem dot_nil_left (u : Lin) : dot [] u = 0 := rfl
@[simp] theorem dot_cons (a b : ℤ) (u v : Lin) : dot (a :: u) (b :: v) = a * b + dot u v := rfl

theorem dot_add (u v y : Lin) : dot (add u v) y = dot u y + dot v y := by
  induction u generalizing v y with
  | nil => simp [add]
  | cons a u ih =>
    cases v with
    | nil => simp [add]
    | cons b v =>
      cases y with
      | nil => simp
      | cons c y => simp only [add, dot_cons, ih]; ring

theorem dot_scale (c : ℤ) (u y : Lin) : dot (scale c u) y = c * dot u y := by
  induction u generalizing y with
  | nil => simp [scale]
  | cons a u ih =>
    cases y with
    | nil => simp
    | cons b y => simp only [scale, dot_cons, ih]; ring

@[simp] theorem mev_nil (u v : Lin) : mev [] u v = 0 := by cases u <;> rfl
@[simp] theorem mev_nil_left (M : Mat) (v : Lin) : mev M [] v = 0 := by cases M <;> rfl

theorem mev_cons (r : Lin) (M : Mat) (a : ℤ) (u v : Lin) :
    mev (r :: M) (a :: u) v = a * dot r v + mev M u v := by
  simp only [mev]; split_ifs with h <;> simp [h]

theorem mev_add (M N : Mat) (u v : Lin) : mev (madd M N) u v = mev M u v + mev N u v := by
  induction M generalizing N u with
  | nil => simp [madd]
  | cons r M ih =>
    cases N with
    | nil => simp [madd]
    | cons s N =>
      cases u with
      | nil => simp
      | cons a u => simp only [madd, mev_cons, ih, dot_add]; ring

theorem mev_outer (w : ℤ) (α β u v : Lin) : mev (outer w α β) u v = w * dot α u * dot β v := by
  induction α generalizing u with
  | nil => simp [outer]
  | cons a α ih =>
    cases u with
    | nil => simp
    | cons b u =>
      simp only [outer, mev_cons, ih, dot_cons]
      split_ifs with h
      · subst h; simp
      · rw [dot_scale]; ring

theorem mev_sy (w : ℤ) (α β y : Lin) : mev (sy w α β) y y = 2 * (w * dot α y * dot β y) := by
  rw [sy, mev_add, mev_outer, mev_outer]; ring

/-- Sum of `|a_i| h_i`. -/
def absdot : Lin → Lin → ℤ
  | a :: u, b :: v => |a| * b + absdot u v
  | _, _ => 0

def absmev : Mat → Lin → Lin → ℤ
  | r :: M, a :: u, v => a * absdot r v + absmev M u v
  | _, _, _ => 0

/-- Entrywise `0 ≤ u ≤ v`. -/
inductive Box : Lin → Lin → Prop
  | nil : Box [] []
  | cons {a b : ℤ} {u v : Lin} (h0 : 0 ≤ a) (h : a ≤ b) (t : Box u v) : Box (a :: u) (b :: v)

theorem absdot_nonneg (r : Lin) {u v : Lin} (h : Box u v) : 0 ≤ absdot r v := by
  induction r generalizing u v with
  | nil => simp [absdot]
  | cons a r ih =>
    cases v with
    | nil => simp [absdot]
    | cons b v =>
      cases h with
      | cons h0 h t => exact add_nonneg (mul_nonneg (abs_nonneg _) (h0.trans h)) (ih t)

theorem dot_le (r : Lin) {u v : Lin} (h : Box u v) : dot r u ≤ absdot r v := by
  induction r generalizing u v with
  | nil => simp [absdot]
  | cons a r ih =>
    cases h with
    | nil => simp [absdot]
    | cons h0 h t =>
      exact add_le_add ((mul_le_mul_of_nonneg_right (le_abs_self a) h0).trans
        (mul_le_mul_of_nonneg_left h (abs_nonneg a))) (ih t)

theorem mev_le (M : Mat) {u v u' v' : Lin} (h : Box u v) (h' : Box u' v') :
    mev M u u' ≤ absmev M v v' := by
  induction M generalizing u v with
  | nil => simp [absmev]
  | cons r M ih =>
    cases h with
    | nil => simp [absmev]
    | cons h0 h t =>
      rw [mev_cons]
      exact add_le_add ((mul_le_mul_of_nonneg_left (dot_le r h') h0).trans
        (mul_le_mul_of_nonneg_right h (absdot_nonneg r h'))) (ih t)

/-- Upper bound of a form at `1 :: u` for `u` in a box. -/
def ub : Mat → Lin → ℤ
  | (c :: r) :: M, v => c + absdot r v + absmev M v (1 :: v)
  | _, _ => 0

theorem le_ub (M : Mat) {u v : Lin} (h : Box u v) (hM : M.headD [] ≠ []) :
    mev M (1 :: u) (1 :: u) ≤ ub M v := by
  match M, hM with
  | (c :: r) :: M, _ =>
    have h1 := mev_le M h (Box.cons zero_le_one le_rfl h)
    have h2 := dot_le r h
    rw [mev_cons]; simp only [ub, dot_cons]; linarith

end Kept.Form
