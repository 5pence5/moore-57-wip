import PetersenParity.Forced.Cases
/-! # The search for patterns that cannot be taken apart

A state is a part of the pattern `H`: points `0, ..., m-1`, the lines `A` between them, a set `P` of points all of whose
neighbours are already drawn, and a set `S` of points of `P` with exactly two neighbours. `go` takes an unfinished point,
tries every set of neighbours for it, and drops a state as soon as `H` can be taken apart or has too many lines.
The functions use `Nat.rec` and the basic operations directly, because Lean's kernel runs them. -/
namespace PetersenParity.Forced

/-- `x` if `b`, else `y`. -/
def cd {α : Type} (b : Bool) (x y : α) : α := Bool.rec y x b
@[simp] theorem cd_true {α : Type} (x y : α) : cd true x y = x := rfl
@[simp] theorem cd_false {α : Type} (x y : α) : cd false x y = y := rfl
/-- Evaluate `n` before use. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n
theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

/-- Bit `i` of `r`. -/
def tb (r i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight r i) 1) 1
def bit (i : ℕ) : ℕ := Nat.pow 2 i
/-- Some bit `i` of `r` has `p i`; at most `f` bits are tried, from the top. -/
def anyB (p : ℕ → Bool) (f : ℕ) : ℕ → Bool := Nat.rec (fun _ => false) (fun _ ih r => cd (Nat.beq r 0) false
  (force (Nat.log2 r) fun i => cd (p i) true (force (Nat.xor r (bit i)) ih))) f
/-- The number of bits, up to `f`. -/
def cnt (f : ℕ) : ℕ → ℕ := Nat.rec (fun _ => 0) (fun _ ih r => cd (Nat.beq r 0) 0
  (Nat.succ (force (Nat.xor r (bit (Nat.log2 r))) ih))) f
/-- Bitwise or of `g i` over the bits `i` of `r`. -/
def orB (g : ℕ → ℕ) (f : ℕ) : ℕ → ℕ := Nat.rec (fun _ => 0) (fun _ ih r => cd (Nat.beq r 0) 0
  (force (Nat.log2 r) fun i => Nat.lor (g i) (force (Nat.xor r (bit i)) ih))) f
def allN (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun i ih => cd (p i) ih false) n
def sumN (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i ih => Nat.add (f i) ih) n

/-- The neighbours of `i`, as bits. -/
def rw' (A i : ℕ) : ℕ := Nat.mod (Nat.shiftRight A (Nat.mul 64 i)) 18446744073709551616
/-- Remove the bits of `r` from `C`. -/
def del (C r : ℕ) : ℕ := Nat.xor C (Nat.land C r)
/-- At most one bit. -/
def one (o : ℕ) : Bool := cd (Nat.beq o 0) true (Nat.beq o (Nat.pow 2 (Nat.log2 o)))
/-- `s` has at most one neighbour besides `t` that is not in `S`. -/
def okEnd (A S s t : ℕ) : Bool := force (rw' A s) fun r => force (del r (Nat.lor S (bit t))) one
/-- The line `st` between finished points allows the second rule. -/
def okLine (A S s t : ℕ) : Bool := cd (okEnd A S s t) (okEnd A S t s) false
def loose2 (P A S s : ℕ) : Bool := force (Nat.land (rw' A s) P) (anyB (okLine A S s) 16)
/-- Look for such a line at `u`, and if `b` also at the neighbours of `u`. -/
def loose (P A S u : ℕ) (b : Bool) : Bool := force (Nat.land (rw' A u) P)
  (anyB (fun s => cd (okLine A S u s) true (cd b (loose2 P A S s) false)) 16)
/-- The unfinished point `x` with known neighbours `r` must have at least three neighbours. -/
def three (P A S x r : ℕ) : Bool := force (Nat.lor S (bit x)) fun S' =>
  anyB (fun y => cd (tb P y) (cd (okEnd A S y x) true (loose2 P A S' y)) false) 16 r
def low2 (d P A S i r c : ℕ) : ℕ :=
  cd (tb P i) c (cd (Nat.beq c 0) (cd (three P A S i r) 1 (Nat.sub d 2)) c)
/-- A lower bound for the number of neighbours of `i`, less two. -/
def low (d P A S i : ℕ) : ℕ := force (rw' A i) fun r => force (Nat.sub (cnt 16 r) 2) (low2 d P A S i r)
/-- Add `j` new neighbours of `u`, numbered from `m`. -/
def addNew (A u m j : ℕ) : ℕ := Nat.rec A (fun j ih => addE ih u (m + j)) j
/-- All neighbours of the points in `r`. -/
def sp (A r : ℕ) : ℕ := orB (rw' A) 16 r
def subs2 (A C r : ℕ) : ℕ := del (del C r) (sp A r)
/-- Go through the sets of further neighbours of `u` in `C`. -/
def subs (A u : ℕ) (k : ℕ → Bool) (n : ℕ) : ℕ → ℕ → Bool := Nat.rec (fun B _ => k B) (fun w ih B C =>
  cd (tb C w) (cd (ih B C) (force (force (rw' A w) (subs2 A C)) fun C' => force (addE B u w) fun B' => ih B' C') false) (ih B C)) n
def cand2 (D r q p : ℕ) : ℕ := del (del (del D r) q) p
/-- Points that may still be joined to `u`: unfinished, and at distance more than three. -/
def cand (m A P u : ℕ) : ℕ := force (rw' A u) fun r => force (sp A r) fun q => force (sp A q) (cand2 (del (Nat.sub (bit m) 1) P) r q)
/-- The number of bits of `r < 2 ^ 16`. Used only to choose the next point, so nothing has to be proved about it. -/
def quick (r : ℕ) : ℕ := Nat.mod (Nat.land (Nat.mul r 1766874025136433896750911497805568136923323180981774075523881651146915841)
  57896486333794311352466587372716853682903935386526539088661048023915243372545) 131071
/-- The unfinished point with the most neighbours so far, or the last of several. -/
def pick (m P A : ℕ) : ℕ := Nat.rec (fun a _ => a) (fun _ ih a r => cd (Nat.beq r 0) a (force (Nat.log2 r) fun i =>
  force (Nat.add (Nat.mul 64 (quick (rw' A i))) i) fun c => force (Nat.xor r (bit i)) (cd (Nat.ble a c) (ih c) (ih a)))) 16
  0 (del (Nat.sub (bit m) 1) P)

/-- What the search needs to know: the test for complete states, a list of states to leave open, the least number of
neighbours, the number of points, the excess of lines, and whether to use it. -/
structure Par where
  leaf : ℕ → ℕ → Bool
  tab : ℕ → ℕ → ℕ → ℕ → Bool
  d : ℕ
  nmax : ℕ
  ex : ℕ
  b : Bool

def go5 (ih : ℕ → ℕ → ℕ → ℕ → Bool) (u q P' B' m' S' : ℕ) : Bool := cd (loose P' B' S' u (Nat.beq q 2)) true (ih m' P' B' S')
def go4 (ih : ℕ → ℕ → ℕ → ℕ → Bool) (m S u P' B j q : ℕ) : Bool :=
  force (addNew B u m j) fun B' => force (Nat.add m j) fun m' =>
    force (cd (Nat.beq q 2) (Nat.lor S (bit u)) S) (go5 ih u q P' B' m')
def go3 (T : Par) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (m S u P' e B j q : ℕ) : Bool :=
  cd (Nat.blt q T.d) true (cd (cd T.b (Nat.blt T.ex (Nat.add e (Nat.sub q 2))) false) true (go4 ih m S u P' B j q))
def go2 (T : Par) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (m S u P' e B : ℕ) : Bool := force (cnt 16 (rw' B u)) fun c =>
  allN (fun j => force (Nat.add c j) (go3 T ih m S u P' e B j)) (Nat.sub (Nat.succ T.nmax) m)
def go1 (T : Par) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (m P A S E u : ℕ) : Bool := cd (Nat.blt u m) (cd (tb P u) false
  (force (Nat.lor P (bit u)) fun P' => force (Nat.sub E (low T.d P A S u)) fun e => force (cand m A P' u) fun C =>
    subs A u (go2 T ih m S u P' e) m A C)) false
def go0 (T : Par) (ih : ℕ → ℕ → ℕ → ℕ → Bool) (m P A S E : ℕ) : Bool :=
  cd (Nat.blt T.ex E) true (force (pick m P A) fun u => force (Nat.mod u 64) (go1 T ih m P A S E))
/-- The search with `f` steps. A state that is still open after that must pass the test `tab`. -/
def go (T : Par) (f : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec T.tab (fun _ ih m P A S =>
  cd (Nat.beq (Nat.succ P) (bit m)) (T.leaf m A) (force (cd T.b (sumN (low T.d P A S) m) 0) (go0 T ih m P A S))) f
end PetersenParity.Forced
