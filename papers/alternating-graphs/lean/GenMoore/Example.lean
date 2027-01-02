import GenMoore.Plane

/-!
# The solution of degree 4 as a grid, and inside the projective plane of order 4
-/

set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

namespace GenMoore

open Matrix Finset

/-- The nine points of a 3 by 3 grid, the six lines `r + c = i` and `r - c = i`, and two centres. -/
abbrev Grid := (Fin 3 × Fin 3) ⊕ (Bool × Fin 3) ⊕ Bool

/-- The first graph also joins points in the same row, the second (`s = true`) points in the same
column. -/
def gridAdj (s : Bool) : Grid → Grid → Bool
  | .inl (r, c), .inl (r', c') => if s then c == c' && r != r' else r == r' && c != c'
  | .inl (r, c), .inr (.inl (b, i)) => if b then r - c == i else r + c == i
  | .inr (.inl (b, i)), .inl (r, c) => if b then r - c == i else r + c == i
  | .inr (.inl (b, _)), .inr (.inr b') => b == b'
  | .inr (.inr b'), .inr (.inl (b, _)) => b == b'
  | .inr (.inr b), .inr (.inr b') => b != b'
  | _, _ => false

def gridMat (s : Bool) : Matrix Grid Grid ℤ := Matrix.of fun x y => if gridAdj s x y then 1 else 0

theorem gridMat_zo (s : Bool) (x y : Grid) : gridMat s x y = 0 ∨ gridMat s x y = 1 := by
  simp only [gridMat, Matrix.of_apply]; split_ifs <;> simp

/-- **The grid is a solution of degree 4 with period 2**, and the two graphs differ. -/
theorem grid_pair : Pair 4 (gridMat false) (gridMat true) ∧ gridMat false ≠ gridMat true := by
  have sy : ∀ s, ∀ q : Grid × Grid, gridMat s q.1 q.2 = gridMat s q.2 q.1 := by decide +kernel
  have sq : ∀ s, ∀ q : Grid × Grid, ∑ z, gridMat s q.1 z * gridMat s z q.2 =
      (if q.1 = q.2 then 4 - 1 else 0) + 1 - gridMat (!s) q.1 q.2 := by decide +kernel
  have row : ∀ s, ∀ x, ∑ y, gridMat s x y = 4 := by decide +kernel
  have dg : ∀ s, ∀ x, gridMat s x x = 0 := by decide +kernel
  exact ⟨⟨⟨by decide, gridMat_zo _, gridMat_zo _, fun x y => sy _ (x, y), fun x y => sy _ (x, y),
    row _, row _, dg _, dg _, fun x y => sq false (x, y)⟩, fun x y => sq true (x, y)⟩, by decide +kernel⟩

/-! ### The Hermitian polarity of the plane over the field with four elements -/

/-- multiplication in the field with elements `0, 1, w, w + 1`, written `0, 1, 2, 3`; addition is `xor` -/
def mul4 (a b : Fin 4) : Fin 4 :=
  (![![0, 0, 0, 0], ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2]] : Fin 4 → Fin 4 → Fin 4) a b

/-- the 21 points, as normalised coordinates -/
def pt (i : Fin 21) : Fin 3 → Fin 4 :=
  if i.1 < 16 then ![1, Fin.ofNat 4 (i.1 / 4), Fin.ofNat 4 (i.1 % 4)]
  else if i.1 < 20 then ![0, 1, Fin.ofNat 4 (i.1 - 16)] else ![0, 0, 1]

/-- `x₀ ȳ₀ + x₁ ȳ₁ + x₂ ȳ₂ = 0`, where `ȳ = y²` -/
def herm (i j : Fin 21) : Prop :=
  let t := fun a => mul4 (pt i a) (mul4 (pt j a) (pt j a))
  t 0 ^^^ t 1 ^^^ t 2 = 0

instance (i j : Fin 21) : Decidable (herm i j) := by unfold herm; infer_instance

theorem herm_plane : PolarPlane 4 herm := by
  have h : ∀ q : Fin 21 × Fin 21, q.1 ≠ q.2 →
      ∃ z, (herm q.1 z ∧ herm q.2 z) ∧ ∀ w, herm q.1 w ∧ herm q.2 w → w = z := by decide +kernel
  refine ⟨by decide +kernel, fun x => ?_, fun x y hxy => h (x, y) hxy, by simp⟩
  rw [Nat.card_eq_fintype_card]
  revert x
  decide +kernel

/-- where the 17 vertices go -/
def place : Grid → Fin 21
  | .inl (r, c) => ![![0, 16, 20], ![9, 6, 15], ![7, 10, 13]] r c
  | .inr (.inl (b, i)) => if b then ![18, 8, 3] i else ![17, 1, 4] i
  | .inr (.inr b) => if b then 11 else 5

theorem place_injective : Function.Injective place := by decide +kernel

/-- **The degree 4 solution is an induced subgraph of the Hermitian polarity graph of `PG(2, 4)`.** -/
theorem grid_in_plane (x y : Grid) (h : x ≠ y) : herm (place x) (place y) ↔ gridMat false x y = 1 := by
  have h1 : ∀ q : Grid × Grid, q.1 ≠ q.2 → (herm (place q.1) (place q.2) ↔
      gridMat false q.1 q.2 = 1) := by decide +kernel
  exact h1 (x, y) h

/-- There are nine absolute points. The four deleted points are a point `d` that is not absolute and the
three absolute points on its polar line. The lines of the grid are the other absolute points. -/
theorem grid_deleted : (univ.filter fun i => herm i i).card = 9 ∧
    ∃ d, ¬ herm d d ∧ (∀ i, (∀ x, place x ≠ i) ↔ i = d ∨ (herm i i ∧ herm d i)) ∧
      ∀ x, herm (place x) (place x) ↔ ∃ l, x = .inr (.inl l) := by
  decide +kernel

end GenMoore
