import Mathlib

/-! A small checker for growing a cubic graph together with an `r`-fold covering.
A state lists, for each known vertex, its known neighbours and the matching of the sheets. -/

namespace ExtremalCovers.Cubic

abbrev St := List (List (ℕ × List ℕ))

inductive Cert
  | stop
  | near (p : List ℕ)
  | two (h : ℕ) (p q : List ℕ)
  | split (l : List Cert)
  | step (a b : List Cert) (c : Cert)
  | grow (a : ℕ) (b : List Cert) (c : Cert)
  | go (k : ℕ) (σ : List ℕ) (g : List (List ℕ))
  | walk (p : List ℕ) (j : ℕ) (c : Cert)
  | fin (k : ℕ)

def ports (s : St) (a : ℕ) : List (ℕ × List ℕ) := s.getD a []
def adjB (s : St) (a b : ℕ) : Bool := (ports s a).any fun e => e.1 == b
def app (p : List ℕ) (i : ℕ) : ℕ := p.getD i 0
def idp (r : ℕ) : List ℕ := List.range r
def invp (p : List ℕ) : List ℕ := (List.range p.length).map fun i => p.idxOf i
def perms (r : ℕ) : List (List ℕ) :=
  if r = 2 then [[0, 1], [1, 0]]
  else [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

def addE (s : St) (a b : ℕ) (p : List ℕ) : St :=
  (s.set a (ports s a ++ [(b, p)])).set b (ports s b ++ [(a, invp p)])
def addN (r : ℕ) (s : St) (a : ℕ) : St :=
  (s.set a (ports s a ++ [(s.length, idp r)])) ++ [[(a, idp r)]]

def wf (r : ℕ) (s : St) : Bool :=
  (List.range s.length).all fun a =>
    decide ((ports s a).length ≤ 3) && decide (((ports s a).map Prod.fst).Nodup) &&
    (ports s a).all fun e => decide (e.1 < s.length) && e.1 != a && (perms r).contains e.2 && adjB s e.1 a

/-- consecutive adjacency along a list -/
def chain (s : St) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: l => adjB s a b && chain s b l

/-- follow a walk that never turns back from node `a`, sheet `h`, previous node `pr`; end node and sheet -/
def follow (s : St) : ℕ → ℕ → ℕ → List ℕ → Option (ℕ × ℕ)
  | _, a, h, [] => some (a, h)
  | pr, a, h, b :: l =>
    if b = pr then none else
    match (ports s a).find? (fun e => e.1 == b) with
    | none => none
    | some e => follow s a b (app e.2 h) l

def olds (s : St) (a : ℕ) : List ℕ :=
  (List.range s.length).filter fun y => y != a && decide ((ports s y).length < 3) && !adjB s a y

def nearB (m : ℕ) (s : St) (a y : ℕ) (p : List ℕ) : Bool :=
  match p with
  | [] => false
  | x :: l => x == a && chain s x l && decide ((x :: l).Nodup) && (x :: l).all (· < s.length) &&
      (x :: l).getLastD 0 == y && decide (2 ≤ l.length) && decide (l.length + 1 < 2 * m - 1)

def twoB (m r : ℕ) (s : St) (h : ℕ) (p q : List ℕ) : Bool :=
  match p, q with
  | x :: a :: l, x' :: b :: l' => x == x' && a != b && decide (x < s.length) && decide (h < r) &&
      l.length + 1 == m && l'.length + 1 == m &&
      (match follow s s.length x h (a :: l), follow s s.length x h (b :: l') with
        | some e, some e' => e == e'
        | _, _ => false)
  | _, _ => false

def goB (r : ℕ) (k s : St) (σ : List ℕ) (g : List (List ℕ)) : Bool :=
  σ.length == k.length && decide σ.Nodup && σ.all (· < s.length) &&
  (List.range k.length).all fun a => (perms r).contains (g.getD a []) &&
    (ports k a).all fun e => (ports s (app σ a)).any fun e' => e'.1 == app σ e.1 &&
      (List.range r).all fun i => app e'.2 (app (g.getD a []) i) == app (g.getD e.1 []) (app e.2 i)

def zipAll {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: l, b :: l' => f a b && zipAll f l l'
  | _, _ => false

/-- the checker. Pending walk: `d` steps left, previous node `pr`, now at `(a, sh)`, target `(z, j)`. -/
def chk (m r : ℕ) (K : List St) (F : St → Bool) :
    ℕ → St → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Cert → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | f + 1, s, d, pr, a, sh, z, j, c =>
    let old := fun (d' a' sh' : ℕ) (y : ℕ) (cb : Cert) =>
      match cb with
      | .near p => nearB m s a' y p
      | .split l => zipAll (fun p c' => chk m r K F f (addE s a' y p) d' a' y (app p sh') z j c') (perms r) l
      | _ => false
    match c with
    | .stop => d == 0 && !(a == z && sh == j)
    | .near _ => false
    | .split _ => false
    | .fin _ => wf r s && F s
    | .two h p q => wf r s && twoB m r s h p q
    | .go k σ g => match K[k]? with
      | some t => goB r t s σ g
      | none => false
    | .walk p j' c' => match p with
      | x :: b :: l => wf r s && l.length + 1 == m && decide (x < s.length) && decide (j' < r) &&
          (match follow s s.length x 0 (b :: l) with
            | some e => e.2 != j' && chk m r K F f s m b x 0 e.1 j' c'
            | none => false)
      | _ => false
    | .step A B C => d != 0 && wf r s &&
        zipAll (fun e c' => chk m r K F f s (d - 1) a e.1 (app e.2 sh) z j c')
          ((ports s a).filter fun e => e.1 != pr) A &&
        ((ports s a).length == 3 || (zipAll (old (d - 1) a sh) (olds s a) B &&
          chk m r K F f (addN r s a) (d - 1) a s.length sh z j C))
    | .grow a' B C => wf r s && decide (a' < s.length) && (ports s a').length != 3 &&
        zipAll (fun y cb => match cb with
          | .near p => nearB m s a' y p
          | _ => false) (olds s a') B &&
        chk m r K F f (addN r s a') 0 0 0 0 0 0 C

def chkAll (m r : ℕ) (F : St → Bool) : List St → List (St × Cert) → Bool
  | _, [] => true
  | K, (s, c) :: l => chk m r K F 60 s 0 0 0 0 0 0 c && chkAll m r F (K ++ [s]) l

theorem chkAll_cons {m r : ℕ} {F : St → Bool} {K : List St} {s : St} {c : Cert} {l : List (St × Cert)}
    (h1 : chk m r K F 60 s 0 0 0 0 0 0 c = true) (h2 : chkAll m r F (K ++ [s]) l = true) :
    chkAll m r F K ((s, c) :: l) = true := by
  simp only [chkAll, h1, h2, Bool.and_self]

end ExtremalCovers.Cubic
