import Kept.Form

/-!
# The certificates for 48 kept branches

A certificate adds up true statements about one false trace `b`. `Out` collects three quadratic forms: `T` in
the numbers `1, x₁, …, x₈` (and more when a trace has size 8), `R` for every leaf off `b` and `Q` for every
leaf of `b`, both in `1, n₀, …, n₈`. Every quantity is doubled, which keeps the forms symmetric.
-/

namespace Kept.Form

/-- A function of the sizes `0, …, 8`. -/
structure V9 where
  (f0 f1 f2 f3 f4 f5 f6 f7 f8 : ℤ)

namespace V9
def at' (f : V9) : ℕ → ℤ
  | 0 => f.f0 | 1 => f.f1 | 2 => f.f2 | 3 => f.f3 | 4 => f.f4 | 5 => f.f5 | 6 => f.f6 | 7 => f.f7 | 8 => f.f8
  | _ => 0
/-- Multiply by `c + d a`. -/
def mul (c d : ℤ) (f : V9) : V9 := ⟨c * f.f0, (c + d) * f.f1, (c + 2 * d) * f.f2, (c + 3 * d) * f.f3,
  (c + 4 * d) * f.f4, (c + 5 * d) * f.f5, (c + 6 * d) * f.f6, (c + 7 * d) * f.f7, (c + 8 * d) * f.f8⟩
def sq (f : V9) : V9 := ⟨f.f0 * f.f0, f.f1 * f.f1, f.f2 * f.f2, f.f3 * f.f3, f.f4 * f.f4, f.f5 * f.f5,
  f.f6 * f.f6, f.f7 * f.f7, f.f8 * f.f8⟩
/-- The sum over all 504 traces, as a form in `1, x₁, …, x₈`. -/
def tot (f : V9) : Lin := [504 * f.f0, f.f1 - f.f0, f.f2 - f.f0, f.f3 - f.f0, f.f4 - f.f0, f.f5 - f.f0,
  f.f6 - f.f0, f.f7 - f.f0, f.f8 - f.f0]
/-- The sum over the traces through a leaf, as a form in `1, n₀, …, n₈`. -/
def hat (f : V9) : Lin := [0, f.f0, f.f1, f.f2, f.f3, f.f4, f.f5, f.f6, f.f7, f.f8]
/-- The sum over the branch with `k` traces of size 8, as a form in `1, x₁, …, x₈, e₁, …, e₇`. -/
def own (k : ℤ) (f : V9) : Lin := [56 * f.f0 + k * (f.f8 - f.f0), 0, 0, 0, 0, 0, 0, 0, 0, f.f1 - f.f0,
  f.f2 - f.f0, f.f3 - f.f0, f.f4 - f.f0, f.f5 - f.f0, f.f6 - f.f0, f.f7 - f.f0]
end V9

/-- The indicator of size `a`. -/
def dl : ℕ → V9
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩ | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩ | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩ | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩ | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩ | 8 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩ | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def mscale (c : ℤ) : Mat → Mat
  | [] => []
  | r :: M => scale c r :: mscale c M

theorem mev_mscale (c : ℤ) (M : Mat) (u v : Lin) : mev (mscale c M) u v = c * mev M u v := by
  induction M generalizing u with
  | nil => simp [mscale]
  | cons r M ih =>
    cases u with
    | nil => simp
    | cons a u => simp only [mscale, mev_cons, ih, dot_scale]; ring

structure Out where
  (T R Q : Mat)

def Out.add (a b : Out) : Out := ⟨madd a.T b.T, madd a.R b.R, madd a.Q b.Q⟩

/-- What depends on the case: a lower bound `ssl` of 144 times the sum of the squared branch sums, forms that
are nonnegative, forms that vanish, and the rule for traces of size 8. -/
structure Mode where
  ssl : V9 → ℤ → ℤ → Mat
  nonneg : List Lin
  zero : List Lin
  eight : V9 → Out

def sqs (p : ℤ) (l : Lin) : Mat := madd (sy p l [1]) (sy (p * p) [1] [-1])

/-- No trace of size 8, or 72 traces that meet `b`. -/
def ssA (f : V9) (_ _ : ℤ) : Mat := sy 8 f.tot f.tot
/-- All `k` traces of size 8 in one branch. -/
def ssB (k : ℤ) (f : V9) (p q : ℤ) : Mat :=
  madd (mscale 72 (sqs p (scale 2 (f.own k))) ) (mscale 9 (sqs q (scale 2 (add f.tot (scale (-1) (f.own k))))))

/-- The bounds `l ≤ x ≤ h` as nonnegative forms. -/
def bounds (l h : Lin) : List Lin :=
  [1] :: ((List.range 8).map fun i => (- l.getD i 0) :: (List.replicate i 0 ++ [1])) ++
    ((List.range 8).map fun i => (h.getD i 0) :: (List.replicate i 0 ++ [-1]))

def sizes : List Lin := [[-432, 1, 2, 3, 4, 5, 6, 7, 8], [-2688, 1, 4, 9, 16, 25, 36, 49, 64]]

/-- The general case. -/
def mA (l h : Lin) : Mode := ⟨ssA, bounds l h, sizes, fun _ => ⟨[], [], []⟩⟩
/-- 72 traces meet `b`. -/
def mC (l h : Lin) : Mode :=
  ⟨ssA, bounds l h, sizes ++ [[-72, 1, 1, 1, 1, 1, 1, 1, 1]], fun _ => ⟨[], [], []⟩⟩
/-- All `k` traces of size 8 are in one branch. -/
def mB (k : ℤ) (l h : Lin) : Mode :=
  ⟨ssB k, bounds l h ++ ((List.range 7).map fun i => 0 :: (List.replicate (8 + i) 0 ++ [1])) ++
      ((List.range 7).map fun i => 0 :: (List.replicate i 0 ++ [1] ++ List.replicate 7 0 ++ [-1])) ++
      [[8, -1, 0, 0, 0, 0, 0, 0, 0, 1]],
    sizes ++ [[8 * k - 48, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7],
      [-64, 1, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, -1, -1, -1], [-k, 0, 0, 0, 0, 0, 0, 0, 1]],
    fun f => ⟨sy (-k) [0, f.f1, f.f2, f.f3, f.f4, f.f5, f.f6, f.f7, 0, -f.f1, -f.f2, -f.f3, -f.f4, -f.f5,
      -f.f6, -f.f7] [1], [], outer 2 (dl 8).hat [0, 0, f.f1, f.f2, f.f3, f.f4, f.f5, f.f6, f.f7]⟩⟩

structure Cert where
  /-- weights for the count on all leaves -/
  Y : List (V9 × ℤ × ℤ)
  /-- weights for the count inside `b` -/
  G : List (V9 × ℤ × ℤ)
  /-- squares -/
  H : List Lin
  /-- two traces share at most one leaf -/
  P : List (ℕ × ℕ × ℤ × ℤ × ℤ)
  /-- products of nonnegative forms -/
  N : List (ℕ × ℕ × ℤ)
  /-- multiples of forms that vanish -/
  E : List (ℕ × Lin)
  a0 : ℤ
  A : V9
  b0 : ℤ
  B : V9
  mu : ℤ
  r8 : V9
  /-- the two leaf forms, written out -/
  R : Mat
  Q : Mat

def sq5 (m : Mode) (x : V9 × ℤ × ℤ) : Out :=
  let r := outer (-32256) x.1.hat x.1.hat
  ⟨madd (sy 907200 x.1.sq.tot [1]) (madd (sy 13824 x.1.tot x.1.tot) (mscale (-225) (m.ssl x.1 x.2.1 x.2.2))), r, r⟩

def sq6 (m : Mode) (x : V9 × ℤ × ℤ) : Out :=
  ⟨madd (sy 32707584 x.1.sq.tot [1]) (madd (sy 85176 (x.1.mul 0 1).tot (x.1.mul 0 1).tot)
    (madd (sy (-288) (x.1.mul (-6) 7).tot (x.1.mul (-6) 7).tot) (mscale (-8112) (m.ssl x.1 x.2.1 x.2.2)))),
    [], outer (-8176896) x.1.hat x.1.hat⟩

def pair (m : Mode) (x : ℕ × ℕ × ℤ × ℤ × ℤ) : Out :=
  if x.1 = x.2.1 then
    let r := outer (-150994944 * x.2.2.1) (dl x.1).hat (dl x.1).hat
    ⟨madd (sy (3623878656 * x.2.2.1) (dl x.1).tot [1]) (madd (sy (75497472 * x.2.2.1) (dl x.1).tot (dl x.1).tot)
      (mscale (-x.2.2.1) (m.ssl ((dl x.1).mul 1024 0) x.2.2.2.1 x.2.2.2.2))), r, r⟩
  else
    let r := outer (-144 * x.2.2.1) (dl x.1).hat (dl x.2.1).hat
    ⟨sy (72 * x.2.2.1) (dl x.1).tot (dl x.2.1).tot, r, r⟩

def sum' {α : Type} (g : α → Out) : List α → Out
  | [] => ⟨[], [], []⟩
  | a :: l => (g a).add (sum' g l)

def Cert.out (m : Mode) (c : Cert) : Out :=
  (sum' (sq5 m) c.Y).add <| (sum' (sq6 m) c.G).add <| (sum' (fun h => ⟨sy 1 h h, [], []⟩) c.H).add <|
  (sum' (pair m) c.P).add <|
  (sum' (fun x => ⟨sy x.2.2 (m.nonneg.getD x.1 []) (m.nonneg.getD x.2.1 []), [], []⟩) c.N).add <|
  (sum' (fun x => ⟨sy 1 (m.zero.getD x.1 []) x.2, [], []⟩) c.E).add <|
  (Out.mk (madd (sy (-1) (c.A.mul 48 (-1)).tot [1]) (sy (-2640 * c.a0) [1] [1]))
    (madd (outer 2 c.A.hat [1]) (outer 2 [c.a0] [1])) []).add <|
  (Out.mk (madd (sy (-1) (c.B.mul 0 1).tot [1]) (sy (-48 * c.b0) [1] [1])) []
    (madd (outer 2 c.B.hat [1]) (outer 2 [c.b0] [1]))).add <|
  (Out.mk (sy (3080 * c.mu) [1] [1])
    (outer (-2 * c.mu) [8, 0, -1, -2, -3, -4, -5, -6, -7, -8] [7, 0, -1, -2, -3, -4, -5, -6, -7, -8]) []).add <|
  m.eight c.r8

def Cert.signs (c : Cert) : Bool :=
  c.P.all (fun x => decide (0 ≤ x.2.2.1)) && c.N.all (fun x => decide (0 ≤ x.2.2))
    && decide (0 ≤ c.mu)

/-- All vectors `n` with total `k` and `∑ size * n = s`. -/
def enum : List ℕ → ℕ → ℕ → List Lin
  | [], k, s => if k = 0 ∧ s = 0 then [[]] else []
  | a :: l, k, s => (List.range (k + 1)).flatMap fun n =>
      if n * a ≤ s then (enum l (k - n) (s - n * a)).map fun v => (n : ℤ) :: v else []

def offs : List Lin := ((List.range 9).flatMap fun s => enum [0, 1, 2, 3, 4, 5, 6, 7, 8] 9 s).map (1 :: ·)
def ins : List Lin := (enum [1, 2, 3, 4, 5, 6, 7, 8] 9 56).map fun v => 1 :: 0 :: v

def Cert.check (off inn : List Lin) (m : Mode) (hi : Lin) (c : Cert) : Bool :=
  c.signs && decide ((c.out m).R = c.R) && decide ((c.out m).Q = c.Q) &&
    off.all (fun v => decide (mev c.R v v ≤ 0)) && inn.all (fun v => decide (mev c.Q v v ≤ 0)) &&
    (match (c.out m).T with | (_ :: _) :: _ => true | _ => false) && decide (ub (c.out m).T hi < 0)

theorem mem_enum (l : List ℕ) (k s : ℕ) (v : List ℕ) (h : v.length = l.length) (hk : v.sum = k)
    (hs : (List.zipWith (· * ·) v l).sum = s) : v.map (fun n : ℕ => (n : ℤ)) ∈ enum l k s := by
  induction l generalizing k s v with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 h
    simp at hk hs; simp [enum, ← hk, ← hs]
  | cons a l ih =>
    match v, h with
    | n :: v, h =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.sum_cons, List.zipWith_cons_cons] at hk hs
      simp only [enum, List.mem_flatMap, List.mem_range, List.map_cons]
      refine ⟨n, by omega, ?_⟩
      rw [if_pos (by omega)]
      exact List.mem_map.2 ⟨_, ih (k - n) (s - n * a) v h (by omega) (by omega), rfl⟩

end Kept.Form
