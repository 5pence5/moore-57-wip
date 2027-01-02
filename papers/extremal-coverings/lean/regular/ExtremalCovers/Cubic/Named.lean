import ExtremalCovers.Cubic.Cover

/-! The named cubic graphs and the six coverings. -/

open SimpleGraph

namespace ExtremalCovers.Cubic

/-- neighbours in LCF notation: the cycle `0, 1, …, n-1` with the chords `i, i + l[i mod |l|]` -/
def lcf (n : ℕ) (l : List ℤ) (i j : ℕ) : Bool :=
  j == (i + 1) % n || (j : ℤ) == ((i : ℤ) + l.getD (i % l.length) 0) % (n : ℤ)

/-- the Petersen graph: a pentagon, a pentagram and five spokes -/
def petersenB (i j : ℕ) : Bool :=
  if i < 5 then j == (i + 1) % 5 || j == i + 5 else j == 5 + (i - 5 + 2) % 5

def Q3B : ℕ → ℕ → Bool := lcf 8 [3, -3]
def K33B : ℕ → ℕ → Bool := lcf 6 [3, -3]
def desarguesB : ℕ → ℕ → Bool := lcf 20 [5, -5, 9, -9]
def f40B : ℕ → ℕ → Bool := lcf 40 [15, 9, -9, -15]
def tutteB : ℕ → ℕ → Bool := lcf 30 [-13, -9, 7, -7, 9, 13]
def mobiusKantorB : ℕ → ℕ → Bool := lcf 16 [5, -5]
def pappusB : ℕ → ℕ → Bool := lcf 18 [5, 7, -7, 7, -7, -5]
def dodecahedronB : ℕ → ℕ → Bool := lcf 20 [10, 7, 4, -4, -7, 10, -4, 7, -7, 4]
def f80B : ℕ → ℕ → Bool := lcf 80 [-25, 9, -9, 25]
def fosterB : ℕ → ℕ → Bool := lcf 90 [17, -9, 37, -37, 9, -17]

/-- the graph on `0, …, n-1` with these neighbours -/
def ofB (n : ℕ) (f : ℕ → ℕ → Bool) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (f i j || f j i) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [Bool.or_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

instance (n : ℕ) (f : ℕ → ℕ → Bool) : DecidableRel (ofB n f).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ _ = true))

/-- a covering of named graphs: level, number of sheets, sizes, neighbours, and the projection -/
structure Item where
  m : ℕ
  r : ℕ
  n : ℕ
  N : ℕ
  g : ℕ → ℕ → Bool
  h : ℕ → ℕ → Bool
  P : List ℕ
  pos : 0 < n

abbrev Item.base (X : Item) : SimpleGraph (Fin X.n) := ofB X.n X.g
abbrev Item.cover (X : Item) : SimpleGraph (Fin X.N) := ofB X.N X.h
/-- the projection -/
def Item.proj (X : Item) (k : Fin X.N) : Fin X.n := ⟨X.P.getD k 0 % X.n, Nat.mod_lt _ X.pos⟩

def Q3_mobiusKantor : Item := ⟨2, 2, 8, 16, Q3B, mobiusKantorB,
  [0, 1, 6, 5, 2, 3, 4, 7, 0, 1, 6, 5, 2, 3, 4, 7], by decide⟩

def K33_pappus : Item := ⟨2, 3, 6, 18, K33B, pappusB,
  [0, 1, 4, 3, 2, 5, 4, 3, 2, 5, 0, 1, 2, 5, 0, 1, 4, 3], by decide⟩

def petersen_dodecahedron : Item := ⟨3, 2, 10, 20, petersenB, dodecahedronB,
  [2, 1, 6, 8, 5, 7, 9, 4, 0, 5, 7, 9, 6, 8, 3, 2, 1, 0, 4, 3], by decide⟩

def desargues_f40 : Item := ⟨3, 2, 20, 40, desarguesB, f40B,
  [16, 1, 0, 19, 18, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6, 15, 14, 13, 12, 17, 16, 1, 0, 19, 18, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6, 15, 14, 13, 12, 17], by decide⟩

def f40_f80 : Item := ⟨4, 2, 40, 80, f40B, f80B,
  [2, 1, 0, 15, 14, 5, 6, 37, 36, 11, 10, 9, 18, 19, 4, 3, 28, 27, 12, 13, 22, 21, 20, 35, 34, 25, 26, 17, 16, 31, 30, 29, 38, 39, 24, 23, 8, 7, 32, 33, 2, 1, 0, 15, 14, 5, 6, 37, 36, 11, 10, 9, 18, 19, 4, 3, 28, 27, 12, 13, 22, 21, 20, 35, 34, 25, 26, 17, 16, 31, 30, 29, 38, 39, 24, 23, 8, 7, 32, 33], by decide⟩

def tutte_foster : Item := ⟨4, 3, 30, 90, tutteB, fosterB,
  [2, 9, 8, 15, 14, 13, 12, 29, 28, 7, 6, 23, 22, 21, 20, 27, 26, 3, 4, 5, 18, 19, 10, 11, 24, 25, 16, 17, 0, 1, 2, 9, 8, 15, 14, 13, 12, 29, 28, 7, 6, 23, 22, 21, 20, 27, 26, 3, 4, 5, 18, 19, 10, 11, 24, 25, 16, 17, 0, 1, 2, 9, 8, 15, 14, 13, 12, 29, 28, 7, 6, 23, 22, 21, 20, 27, 26, 3, 4, 5, 18, 19, 10, 11, 24, 25, 16, 17, 0, 1], by decide⟩

/-- the list of six -/
def six : List Item := [Q3_mobiusKantor, K33_pappus, petersen_dodecahedron, desargues_f40, f40_f80, tutte_foster]

end ExtremalCovers.Cubic
