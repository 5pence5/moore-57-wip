"""Which T occur with r=1? Usage: python3 search_small.py n, for n=3 or 4. Needs python-sat. About a minute for n=4."""
import sys,itertools,time
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def ds(n): return {2:[0,1,3],3:[0,1,3,9],4:[0,1,4,14,16],5:[0,1,3,8,12,18],7:[0,1,3,13,32,36,43,52]}[n]
n=int(sys.argv[1]);v=n*n+n+1;D=ds(n)
assert len({(a-b)%v for a in D for b in D if a!=b})==v-1
A=[[(w+p)%v in D for w in range(v)] for p in range(v)]
X=lambda p,w:p*v+w+1  # change variable
top=v*v
cl=[]
def amo(l):
    global top
    c=CardEnc.atmost(l,1,top_id=top,encoding=1 if len(l)>6 else 0);top=max(top,c.nv);cl.extend(c.clauses)
# per row/col: lost<=1, gained<=1, lost iff gained
for line in [[(p,w) for w in range(v)] for p in range(v)]+[[(p,w) for p in range(v)] for w in range(v)]:
    L=[X(*c) for c in line if A[c[0]][c[1]]];G=[X(*c) for c in line if not A[c[0]][c[1]]]
    amo(L);amo(G)
    for l in L: cl.append([-l]+G)
    for g in G: cl.append([-g]+L)
B=lambda p,w:(-X(p,w) if A[p][w] else X(p,w))  # literal: incident in B
# lines w1,w2 meet exactly once in B. at most once, for all pairs of points: only when few changes needed
for w1,w2 in itertools.combinations(range(v),2):
    for p1,p2 in itertools.combinations(range(v),2):
        g=[(not A[p][w]) for p in(p1,p2) for w in(w1,w2)]
        if A[p1][w1]+A[p1][w2]+A[p2][w1]+A[p2][w2]>=2:  # each line/point gains<=1 so need >=2 present
            cl.append([-B(p,w) for p in(p1,p2) for w in(w1,w2)])
from pysat.card import EncType
fl=[X(p,w) for p in range(v) for w in range(v) if A[p][w]]
for T in range(n*n-n,v+1):   # Lemma 2.2 allows no other T when r=1
    c=CardEnc.equals(fl,T,top_id=top,encoding=EncType.seqcounter)
    with Cadical153(bootstrap_with=cl+c.clauses) as s: print("n =",n,"T =",T,"exists" if s.solve() else "none",flush=True)
