import networkx as nx
from fin import *
names={"Q3":"lcf 8 [3, -3]","K33":"lcf 6 [3, -3]","petersen":"petersenB","desargues":"lcf 20 [5, -5, 9, -9]","f40":"lcf 40 [15, 9, -9, -15]",
"tutte":"lcf 30 [-13, -9, 7, -7, 9, 13]","mobiusKantor":"lcf 16 [5, -5]","pappus":"lcf 18 [5, 7, -7, 7, -7, -5]",
"dodecahedron":"lcf 20 [10, 7, 4, -4, -7, 10, -4, 7, -7, 4]","f80":"lcf 80 [-25, 9, -9, 25]","foster":"lcf 90 [17, -9, 37, -37, 9, -17]"}
def g(nm):
    if nm=="petersen":
        G=nx.Graph()
        for i in range(5): G.add_edges_from([(i,(i+1)%5),(i,i+5),(5+i,5+(i+2)%5)])
        return G
    _,n,rest=names[nm].split(" ",2); return lcf(int(n),ast.literal_eval(rest))
six=[("2_2",{8:("Q3","mobiusKantor")}),("2_3",{6:("K33","pappus")}),("3_2",{10:("petersen","dodecahedron"),20:("desargues","f40")}),("4_2",{40:("f40","f80")}),("4_3",{30:("tutte","foster")})]
TT=[]
def tab(nm,A,B): TT.append((nm,[sorted(A[i]) for i in range(len(A))],[sorted(B[i]) for i in range(len(B))]))
items="";chk="";lst=[]
def iso(A,B): # A named -> B
    return next(nx.isomorphism.vf2pp_all_isomorphisms(A,B))
for a,d in six:
    m,r=a.split("_")
    for i,s in load(a):
        G,H=graphs(s);b,h=d[len(s)]
        t=iso(g(b),G);u=iso(g(h),H);inv={v:k for k,v in t.items()}
        n=len(G);N=len(H)
        P=[inv[u[k][0]] for k in range(N)]
        nm=f"{b}_{h}"
        items+=f"\ndef {nm} : Item := ⟨{m}, {r}, {n}, {N}, {b}B, {h}B,\n  {P}, by decide⟩\n"
        lst.append((nm,a,i)); tab(nm,g(b),g(h))
        chk+=f"\ntheorem match_{nm} : matchB {nm} s{a}_{i} {[t[k] for k in range(n)]}\n  {[u[k] for k in range(N)]} = true := by decide +kernel\n"
TT=TT
defs="".join(f"def {k}B : ℕ → ℕ → Bool := {v}\n" for k,v in names.items() if k!="petersen")
open("../lean/regular/ExtremalCovers/Cubic/Named.lean","w").write(f'''import ExtremalCovers.Cubic.Cover

/-! The named cubic graphs and the six coverings. -/

open SimpleGraph

namespace ExtremalCovers.Cubic

/-- neighbours in LCF notation: the cycle `0, 1, …, n-1` with the chords `i, i + l[i mod |l|]` -/
def lcf (n : ℕ) (l : List ℤ) (i j : ℕ) : Bool :=
  j == (i + 1) % n || (j : ℤ) == ((i : ℤ) + l.getD (i % l.length) 0) % (n : ℤ)

/-- the Petersen graph: a pentagon, a pentagram and five spokes -/
def petersenB (i j : ℕ) : Bool :=
  if i < 5 then j == (i + 1) % 5 || j == i + 5 else j == 5 + (i - 5 + 2) % 5

{defs}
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
{items}
/-- the list of six -/
def six : List Item := [{", ".join(x[0] for x in lst)}]

end ExtremalCovers.Cubic
''')
open("../lean/regular/ExtremalCovers/Cubic/Match.lean","w").write(f'''import ExtremalCovers.Cubic.Named
import ExtremalCovers.Cubic.D2_2
import ExtremalCovers.Cubic.D2_3
import ExtremalCovers.Cubic.D3_2
import ExtremalCovers.Cubic.D3_3
import ExtremalCovers.Cubic.D4_2
import ExtremalCovers.Cubic.D4_3

/-! The final states of the searches are the named coverings. -/

set_option maxRecDepth 100000

namespace ExtremalCovers.Cubic

def adj2 (f : ℕ → ℕ → Bool) (i j : ℕ) : Bool := i != j && (f i j || f j i)

/-- `t` and `u` translate the named covering `X` into the state `s` -/
def matchB (X : Item) (s : St) (t : List ℕ) (u : List (ℕ × ℕ)) : Bool :=
  s.length == X.n && (List.range X.n).all (fun a => (ports s a).length == 3) && t.length == X.n && u.length == X.N &&
  decide t.Nodup && decide u.Nodup && t.all (· < X.n) && u.all (fun x => decide (x.1 < X.n) && decide (x.2 < X.r)) &&
  (List.range X.n).all (fun a => t.contains a && (List.range X.r).all fun i => u.contains (a, i)) &&
  (List.range X.n).all (fun k => (List.range X.n).all fun l => adj2 X.g k l == adjB s (app t k) (app t l)) &&
  (List.range X.N).all (fun k => decide (X.P.getD k 0 < X.n) && app t (X.P.getD k 0) == (u.getD k (0, 0)).1 &&
    (List.range X.N).all fun l => adj2 X.h k l ==
      (ports s (u.getD k (0, 0)).1).any fun e => e.1 == (u.getD l (0, 0)).1 && app e.2 (u.getD k (0, 0)).2 == (u.getD l (0, 0)).2)
{chk}
end ExtremalCovers.Cubic
''')

o="""import ExtremalCovers.Cubic.Converse

/-! The six coverings have the stated property. -/

set_option maxRecDepth 100000

namespace ExtremalCovers.Cubic
"""
for nm,A,B in TT:
    o+=f"\ntheorem good_{nm} : goodB {nm}\n  {A}\n  {B} = true := by decide +kernel\n"
    o+=f"\ntheorem raw_{nm} : Raw {nm} := by unfold Raw; decide +kernel\n"
open("../lean/regular/ExtremalCovers/Cubic/Good.lean","w").write(o+"\nend ExtremalCovers.Cubic\n")
