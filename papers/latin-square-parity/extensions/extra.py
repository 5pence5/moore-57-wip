"""Extra tests for the signed count and the conference-matrix argument."""
from itertools import combinations,permutations
from math import comb, factorial, sqrt
from collections import Counter
from fractions import Fraction
from verify import parity

def reduced(n):
    # Permutations are rows, first row and column already sorted.
    options=[[p for p in permutations(range(n)) if p[0]==i and all(x!=j for j,x in enumerate(p))] for i in range(n)]
    used=[1<<i for i in range(n)]
    def fill(rows):
        if len(rows)==n:
            yield rows
            return
        for p in options[len(rows)]:
            if any(used[j]>>a&1 for j,a in enumerate(p)):continue
            for j,a in enumerate(p): used[j]|=1<<a
            yield from fill(rows+[p])
            for j,a in enumerate(p): used[j]^=1<<a
    yield from fill([tuple(range(n))])
def pairings(vertices):
    if not vertices:yield ();return
    a=vertices[0]
    for i,b in enumerate(vertices[1:],1):
        for P in pairings(vertices[1:i]+vertices[i+1:]):
            yield ((a,b),)+P
def all_even(p,q):
    f=[p.index(x) for x in q]
    seen=set()
    for i in range(len(p)):
        j=i; l=0
        while j not in seen:
            seen.add(j); l+=1; j=f[j]
        if l%2:return False
    return True
def count(n):
    P=list(pairings(list(range(n))))
    reduced_count=Counter(); residual=Counter(); matrix=Counter()
    for L in reduced(n):
        s=(-1)**sum(map(parity,L+list(zip(*L))))
        reduced_count[s]+=1
        good={(i,j) for i,j in combinations(range(n),2) if all_even(L[i],L[j])}
        v=sum(all(e in good for e in M) for M in P)
        residual[s]+=v
        matrix[s,v]+=1
    D=reduced_count[1]-reduced_count[-1]
    assert D*len(P)==residual[1]-residual[-1]
    print(f"n={n}: reduced +,- {reduced_count[1]},{reduced_count[-1]}. Signed difference {D}. Labelled difference {D*factorial(n)*factorial(n-1)}")
    print(f"  Reduced squares x matchings: {len(P)*sum(reduced_count.values())}, survivors +,- {residual[1]},{residual[-1]}")
    print("  (sign, number of surviving pairings): counts",sorted(matrix.items()))

def rat_rank(matrix):
    piv={}
    for vec in matrix:
        r=list(map(Fraction,vec))
        for j in range(len(r)):
            if not r[j]:continue
            if j not in piv:
                piv[j]=[x/r[j] for x in r];break
            r=[x-r[j]*y for x,y in zip(r,piv[j])]
    return len(piv)

def conference(q):
    sq={x*x%q for x in range(1,q)}
    def ch(x):return 0 if not x%q else 1 if x%q in sq else -1
    # Map a visible point to infinity and two missing points to 0 and 1.
    # Enumerate all remaining possibilities, allowing equivalent repeats.
    for r in range(2,6):
        checked=0; best=0
        for more in combinations(range(2,q),r-2):
            R=list(range(2))+list(more)
            B=[[ch(a-x) for a in R] for x in range(q) if x not in R]+[[ch(-1)]*r]
            Z=[[v[i]*v[j] for i,j in combinations(range(r),2)] for v in B]
            a=rat_rank(B); b=rat_rank(Z)
            if q>(r-1)**2 and q-r>(comb(r,2)-1)*(3*sqrt(q)+r):assert a==r and b==comb(r,2)
            checked+=1; best+=(a==r and b==comb(r,2))
        print(f"  q={q}, missing={r}, full rank for B and products in {best}/{checked} normalised cases")
if __name__=='__main__':
    for n in (4,6):count(n)
    for q in (7,11,13,17,19):conference(q)
    print('Passed.')
