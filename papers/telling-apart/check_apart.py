"""Checks for paper 18. Needs NumPy only."""
import itertools, random
from functools import lru_cache
import numpy as np

def petersen():
    V=list(itertools.combinations(range(5),2))
    return np.array([[int(not set(a)&set(b)) for b in V] for a in V])

def hs():
    A=np.zeros((50,50),int)
    for h in range(5):
        for j in range(5):
            for d in (1,4): A[5*h+j,5*h+(j+d)%5]=1
            for d in (2,3): A[25+5*h+j,25+5*h+(j+d)%5]=1
            for i in range(5):
                x,y=5*h+j,25+5*i+(h*i+j)%5; A[x,y]=A[y,x]=1
    return A

def codes(A,S):
    S=set(S); return [frozenset(np.flatnonzero(A[v]))&S for v in range(len(A)) if v not in S]
def resolves(A,S,dom=False):
    c=codes(A,S); return len(set(c))==len(c) and not(dom and frozenset() in c)

C2=lambda x:x*(x-1)//2
rng=random.Random(1)
for name,A in (("Petersen",petersen()),("Hoffman-Singleton",hs())):
    n=len(A); k=int(A[0].sum())
    assert (A@A+A==(k-1)*np.eye(n,dtype=int)+1).all()
    for a in range(n):
        for b in np.flatnonzero(A[a]):
            N=(set(np.flatnonzero(A[a]))|set(np.flatnonzero(A[b])))-{a,b}
            assert len(N)==2*k-2 and resolves(A,N,True)
            for y in set(np.flatnonzero(A[b]))-{a}: assert resolves(A,N-{y})
    for _ in range(3000):
        s=rng.randint(1,n-1); S=rng.sample(range(n),s); T=set(S)
        c=A[:,S].sum(1); e=int(A[np.ix_(S,S)].sum())//2
        assert c.sum()==k*s and sum(C2(int(x)) for x in c)==C2(s)-e
        x0=sum(c[v]==0 for v in range(n) if v not in T); x1=sum(c[v]==1 for v in range(n) if v not in T)
        # (2) before x0<=1, x1<=s are used; it holds for every set S
        assert 2*(C2(s)-e) <= -2*k*(n-s-x0-x1)+(k+1)*(k*s-2*e-x1)+2*(k-1)*e
        if resolves(A,S): assert s*s-k*(k+4)*s+2*k**3<=-2*e
    print(name,"degree",k,"constructions, identities and inequality hold")
assert not any(resolves(petersen(),S) for S in itertools.combinations(range(10),2))
for k in range(3,2000):
    assert all(s*s-k*(k+4)*s+2*k**3>0 for s in ((1,k,2*k-5,2*k-4) if k>3 else (1,2)))
    K=k; assert (2*K-6)**2-K*(K+4)*(2*K-6)+2*K*K*(K-1)==36

k,s=57,111; out=k*k+1-s
assert k*s-(s+2*(out-s))==160 and C2(s)-(out-s)==3077
g=lambda c:max((c-2)*(c-19),c*(c-20))          # twice g
assert all(g(c)<=0 for c in range(2,20)) and all(c*(c-20)<=0 for c in range(2))
@lru_cache(None)
def best(m,last,total):
    """twice the largest possible sum of g over the terms after the first m"""
    b=0
    for c in range(20,min(last,s+C2(m+1)-total)+1):
        if m==1 and total+c>94: break
        if (m+1)*18<=160: b=max(b,g(c)+best(m+1,c,total+c))
    return b
print("largest sum of g:",best(0,57,0)/2,"allowed by the count, needed:",3077-1600)
assert best(0,57,0)==2757


def field(q):
    if q==4:
        M=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]; return (lambda a,b:a^b),(lambda a,b:M[a][b])
    return (lambda a,b:(a+b)%q),(lambda a,b:a*b%q)

def polarity_graph(q,hermitian=False):
    add,mul=field(q); conj=(lambda a:mul(a,a)) if hermitian else (lambda a:a)
    P=[p for p in itertools.product(range(q),repeat=3) if any(p) and next(c for c in p if c)==1]
    f=lambda a,b:add(add(mul(a[0],conj(b[0])),mul(a[1],conj(b[1]))),mul(a[2],conj(b[2])))
    return np.array([[int(i!=j and f(a,b)==0) for j,b in enumerate(P)] for i,a in enumerate(P)])

def smallest(A,dom=False):
    for s in range(1,len(A)+1):
        if any(resolves(A,S,dom) for S in itertools.combinations(range(len(A)),s)): return s

for q in (3,4,5,7,11,13):
    for her in ((False,True) if q==4 else (False,)):
        A=polarity_graph(q,her); deg=A.sum(1); count=0
        for a in np.flatnonzero(deg==q):
            for b in np.flatnonzero(A[a]):
                for j in set(np.flatnonzero(A[b]))-{a}:
                    S=(set(np.flatnonzero(A[a]))|set(np.flatnonzero(A[b])))-{a,b,j}
                    assert len(S)==2*q-2 and resolves(A,S); count+=1
        print("order",q,"Hermitian" if her else "symmetric","sets of size 2q-2 checked:",count)
got=(smallest(polarity_graph(2)),smallest(polarity_graph(4)),smallest(polarity_graph(4,True)),smallest(petersen(),True))
print("smallest sets: order 2, order 4 symmetric, order 4 Hermitian, Petersen with every vertex seen:",got)
assert got==(3,5,6,4)
print("all checks passed")
