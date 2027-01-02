import PlanesQuantum.Magic

/-! Two symmetric designs with 15 points and 15 planes: the points and planes of PG(3,2), and a
twisted version. Their incidence graphs are quantum isomorphic and not isomorphic. -/

open Finset

namespace Mate

/-- A vertex: `false` for a point, `true` for a plane, and a nonzero vector of length four over
the field with two elements, written as a number from 1 to 15. -/
abbrev Vx := Bool × Fin 15

def bit (n k : ℕ) : Bool := n.testBit k
/-- Inner product of a point and a plane. -/
def dot (p h : ℕ) : Bool :=
  xor (xor (bit p 0 && bit h 0) (bit p 1 && bit h 1)) (xor (bit p 2 && bit h 2) (bit p 3 && bit h 3))
/-- The twist: one when the last two bits of the point and the first two bits of the plane are
all one. -/
def twist (p h : ℕ) : Bool := bit p 2 && bit p 3 && (bit h 0 && bit h 1)

def inc (t : Bool) (x y : Vx) : Bool :=
  match x.1, y.1 with
  | false, true => !(xor (dot (x.2 + 1) (y.2 + 1)) (t && twist (x.2 + 1) (y.2 + 1)))
  | true, false => !(xor (dot (y.2 + 1) (x.2 + 1)) (t && twist (y.2 + 1) (x.2 + 1)))
  | _, _ => false

theorem inc_symm (t : Bool) (x y : Vx) : inc t x y = inc t y x := by
  rcases x with ⟨_ | _, x⟩ <;> rcases y with ⟨_ | _, y⟩ <;> rfl

theorem inc_self (t : Bool) (x : Vx) : inc t x x = false := by
  rcases x with ⟨_ | _, x⟩ <;> rfl

/-- `gr false` is the graph of points and planes of PG(3,2), `gr true` the twisted one. -/
def gr (t : Bool) : SimpleGraph Vx where
  Adj x y := inc t x y = true
  symm := ⟨fun x y h => by rw [inc_symm]; exact h⟩
  loopless := ⟨fun x h => by rw [inc_self] at h; exact absurd h (by decide)⟩

instance (t : Bool) : DecidableRel (gr t).Adj := fun x y => inferInstanceAs (Decidable (inc t x y = true))

def sg (b : Bool) : ℤ := if b then -1 else 1

/-- Entry `(i,j)` of the sign-and-shift matrix for `f`, `w`. -/
def X (f w i j : ℕ) : ℤ :=
  if i = Nat.xor j (if bit f 0 then w else 0) then
    sg (bit f 1 && xor (bit w 0 && bit j 1) (bit w 1 && bit j 0)) else 0

def dot2 (a b : ℕ) : Bool := xor (bit a 0 && bit b 0) (bit a 1 && bit b 1)

/-- Four times the entry of the magic unitary, as a matrix of integers. -/
def ent (x y : Vx) (i j : ℕ) : ℤ :=
  let p := x.2.1 + 1
  let r := y.2.1 + 1
  match x.1, y.1 with
  | false, false => if p / 4 = r / 4 then
      let s := Nat.xor (p % 4) (r % 4)
      let g := fun f => sg (dot2 f s) * X f (p / 4) i j
      g 0 + g 1 + g 2 + g 3 else 0
  | true, true => if p % 4 = r % 4 then
      let s := Nat.xor (p / 4) (r / 4)
      let g := fun w => sg (xor (dot2 s w) (w == 3 && p % 4 == 3)) * X (p % 4) w i j
      g 0 + g 1 + g 2 + g 3 else 0
  | _, _ => 0

def M (x y : Vx) : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => ent x y i j

theorem M_symm : ∀ x y, (M x y).transpose = M x y := by decide +kernel
theorem M_idem : ∀ x y, M x y * M x y = (4 : ℤ) • M x y := by decide +kernel
theorem M_row : ∀ x, ∑ y, M x y = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide +kernel
theorem M_col : ∀ y, ∑ x, M x y = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by decide +kernel
theorem M_inter : ∀ x y', ∑ y with (gr false).Adj x y, M y y'
    = ∑ x' with (gr true).Adj x' y', M x x' := by decide +kernel

open scoped Matrix.Norms.L2Operator

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

noncomputable def toC : Matrix (Fin 4) (Fin 4) ℤ →+* Mat := (Int.castRingHom ℂ).mapMatrix

theorem quarter (A : Mat) : (4⁻¹ : ℂ) • ((4 : ℤ) • A) = A := by
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul]; norm_num

/-- The magic unitary. -/
noncomputable def Q : QIso (gr false) (gr true) Mat where
  u x y := (4⁻¹ : ℂ) • toC (M x y)
  star_u x y := by
    have h : star (toC (M x y)) = toC (M x y) := by
      conv_rhs => rw [← M_symm x y]
      ext i j
      simp [toC, Matrix.star_apply]
    rw [star_smul, h]; simp
  idem x y := by
    rw [smul_mul_smul_comm, ← map_mul, M_idem, map_zsmul, mul_smul, quarter]
  row x := by rw [← Finset.smul_sum, ← map_sum, M_row, map_zsmul, map_one, quarter]
  col y := by rw [← Finset.smul_sum, ← map_sum, M_col, map_zsmul, map_one, quarter]
  inter x y' := by rw [← Finset.smul_sum, ← map_sum, M_inter, map_sum, Finset.smul_sum]

/-- Any two different vertices with a common neighbour have a third vertex adjacent to all their common
neighbours. -/
def Lines (G : SimpleGraph Vx) : Prop :=
  ∀ x y, x ≠ y → (∃ h, G.Adj h x ∧ G.Adj h y) → ∃ z, z ≠ x ∧ z ≠ y ∧ ∀ h, G.Adj h x → G.Adj h y → G.Adj h z

theorem lines_iso {G G' : SimpleGraph Vx} (f : G ≃g G') (h : Lines G) : Lines G' := by
  rintro x y hxy ⟨k, k1, k2⟩
  have a : ∀ {p q}, G'.Adj p q ↔ G.Adj (f.symm p) (f.symm q) := fun {p q} => f.symm.map_adj_iff.symm
  obtain ⟨z, z1, z2, z3⟩ := h (f.symm x) (f.symm y) (fun e => hxy (f.symm.injective e)) ⟨f.symm k, a.1 k1, a.1 k2⟩
  refine ⟨f z, fun e => z1 (by rw [← e]; simp), fun e => z2 (by rw [← e]; simp), fun p p1 p2 => ?_⟩
  rw [a]; simpa using z3 _ (a.1 p1) (a.1 p2)

theorem lines_gr : Lines (gr false) := by unfold Lines; decide +kernel
theorem not_lines_gr : ¬ Lines (gr true) := by unfold Lines; decide +kernel

/-- **The incidence graph of points and planes of PG(3,2) is quantum isomorphic to a graph that
is not isomorphic to it.** -/
theorem quantum_isomorphic_not_isomorphic :
    Nonempty (QIso (gr false) (gr true) Mat) ∧ IsEmpty (gr false ≃g gr true) :=
  ⟨⟨Q⟩, ⟨fun f => not_lines_gr (lines_iso f lines_gr)⟩⟩

end Mate
