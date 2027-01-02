"""Checks for "Three branches of a Moore graph can be built for every degree from 7".
Standard library only; about a second. An array X(m) consists of m-2 classes of m triples (x,y,z) in {0..m-1}^3.
verify() tests the definition directly, including the hexagon on the last two symbols.
main: verifies the 7 starting arrays and the two formulas, builds X(m) for every m in a range and verifies each,
and confirms by complete search that no array exists for m = 3, 4, 5. The paper proves all of this by hand.
"""
import itertools,sys
from math import gcd
from multiprocessing import Pool
EVEN={8:[2,1,6,7,3,5],10:[4,8,7,2,3,6,9,1]}
ODD={11:[[10,8,5],[5,0,2],[7,3,1],[8,2,6],[1,7,3],[9,5,4],[6,4,9],[2,1,10],[4,6,0],[3,9,7],[0,10,8]],
17:[[2,15,7],[3,9,0],[8,7,1],[1,13,12],[4,14,6],[0,16,9],[9,11,4],[14,8,3],[12,0,11],[11,4,2],[10,6,8],[7,5,10],[5,12,16],[13,3,15],[6,10,13],[16,2,14],[15,1,5]],
23:[[17,12,0],[0,6,18],[10,8,15],[6,13,17],[20,7,2],[15,9,1],[22,1,20],[8,10,7],[7,17,19],[21,11,5],[12,0,8],[13,3,6],[16,19,4],[11,4,9],[19,15,14],[4,16,12],[9,14,3],[3,2,13],[5,18,11],[1,5,21],[2,20,22],[14,21,16],[18,22,10]],
29:[[25,19,4],[2,6,0],[22,24,27],[18,11,22],[16,7,26],[3,26,2],[1,12,17],[21,13,15],[20,18,11],[13,20,18],[23,5,28],[17,4,1],[4,16,12],[6,23,9],[11,8,3],[10,9,23],[8,3,20],[15,21,10],[9,22,5],[0,15,24],[12,1,19],[19,0,7],[7,17,21],[5,10,25],[26,2,8],[27,25,6],[28,14,13],[14,27,16],[24,28,14]]}

def verify(m,X):
    """X: list of m-2 classes. Returns the permutation sigma."""
    R=range(m);assert len(X)==m-2
    for c in X:
        assert len(c)==m and all(sorted(t[p] for t in c)==list(R) for p in range(3))
    left=[]
    for p,r in((0,1),(1,2),(0,2)):
        s={(t[p],t[r]) for c in X for t in c};assert len(s)==m*(m-2)
        left.append({(a,b) for a in R for b in R}-s)
    # every uncovered graph must be {(a,a)} and {(a,sigma a)} with the same sigma
    assert left[0]==left[1]==left[2] and all((a,a) in left[0] for a in R)
    sig={a:b for a,b in left[0] if a!=b};assert sorted(sig)==sorted(sig.values())==list(R)
    assert sig[m-1]==m-2 and sig[m-2]==m-1
    return sig
def relabel(m,X,a,b):
    """send symbols a,b to m-2,m-1"""
    f=list(range(m));o=[x for x in range(m) if x not in(a,b)]+[a,b]
    for i,x in enumerate(o):f[x]=i
    return [[tuple(f[v] for v in t) for t in c] for c in X]
def theta(h):
    """the formula for even m=2h>=12"""
    m=2*h;n=h//2
    if h%2==0:ex={1:h-1,2:h+3,n:2,n+1:1,h+n-1:-2,h+n+1:-1,m-1:h-2}
    else:ex={1:h+2,2:h+1,n:1,n+2:2,h+n:-1,h+n+1:-2,m-1:h-3}
    return [ex.get(a,2*a-2 if a<h else 2*a+1)%m for a in range(m) if a%h]
def even(m):
    h=m//2;D=[a for a in range(m) if a%h];th=EVEN[m] if m in EVEN else theta(h)
    assert sorted(th)==D and sorted((b-a)%m for a,b in zip(D,th))==D
    X=[[(x,(x+a)%m,(x+b)%m) for x in range(m)] for a,b in zip(D,th)];return relabel(m,X,0,h)
def odd(m):
    q=m-2;f=lambda v,s:v if v>=q else (v+s)%q
    return [[tuple(f(v,s) for v in t) for t in ODD[m]] for s in range(q)]
def line(m):
    """the formula for m=q+2 with q prime to 6"""
    q=m-2;I,J=q,q+1;B=[(x,(2*x+2)%q,(3*x+4)%q) for x in range(2,q-3)]
    B+=[(-3%q,0,1),(-2%q,I,4%q),(-1%q,-2%q,I),(0,J,-2%q),(1,2,J),(I,-4%q,-5%q),(J,4,7%q)]
    f=lambda v,s:v if v>=q else (v+s)%q
    return [[tuple(f(v,s) for v in t) for t in B] for s in range(q)]
def six():
    """three branches of the Hoffman-Singleton graph"""
    G=[set() for _ in range(50)]
    def e(x,y):G[x].add(y);G[y].add(x)
    for h in range(5):
        for j in range(5):
            e(5*h+j,5*h+(j+1)%5);e(25+5*h+j,25+5*h+(j+2)%5)
            for i in range(5):e(5*h+j,25+5*i+(h*i+j)%5)
    br=sorted(G[0]);a,b,c=br[:3];N=lambda v,i:next(iter(G[v]&G[i]))
    A=sorted(G[a]-{0});B=[N(x,b) for x in A];C=[N(y,c) for y in B]
    X=[[(A.index(N(w,a)),B.index(N(w,b)),C.index(N(w,c))) for w in G[d]-{0}] for d in br[3:]]
    s={(t[0],t[1]) for k in X for t in k};b=next(b for b in range(1,6) if (0,b) not in s)
    return relabel(6,X,0,b)
class GF:
    def __init__(S,p,k):
        S.q=p**k;S.p=p;S.k=k
        dig=lambda v:[v//p**i%p for i in range(k)];num=lambda d:sum(c*p**i for i,c in enumerate(d))
        S.add=[[num([(a+b)%p for a,b in zip(dig(x),dig(y))]) for y in range(S.q)] for x in range(S.q)]
        for red in itertools.product(range(p),repeat=k):
            def mul(x,y):
                r=[0]*(2*k-1)
                for i,a in enumerate(dig(x)):
                    for j,b in enumerate(dig(y)):r[i+j]+=a*b
                for i in range(2*k-2,k-1,-1):
                    c=r[i];r[i]=0
                    for j in range(k):r[i-k+j]+=c*red[j]
                return num([c%p for c in r[:k]])
            S.mul=[[mul(x,y) for y in range(S.q)] for x in range(S.q)]
            if all(0 not in S.mul[x][1:] for x in range(1,S.q)):return
        assert 0
def factors(t):
    r=[];p=2
    while t>1:
        k=0
        while t%p==0:t//=p;k+=1
        if k:r.append((p,k))
        p+=1
    return r
def td5(t):
    """blocks of a transversal design with 5 groups of size t"""
    f=[GF(p,k) for p,k in factors(t)];assert all(g.q>=4 for g in f)
    def comb(x,y,e):
        out=0;mult=1
        for g in f:
            a,b=x%g.q,y%g.q;x//=g.q;y//=g.q;out+=mult*g.add[b][g.mul[e][a]];mult*=g.q
        return out
    return [(a,)+tuple(comb(a,b,e) for e in range(4)) for a in range(t) for b in range(t)]
IDEM={}
for n in(4,5):
    g=GF(*((2,2) if n==4 else (5,1)))
    IDEM[n]=[tuple(g.add[x][g.mul[c][d]] for c in range(4)) for x in range(n) for d in range(1,n)]
MEMO={}
def split(m):
    """t prime to 6 with s=m-2-4t prime to 6 and 5<=s<=t, or one of three exceptions"""
    if m in(41,47,71):return {41:(8,7),47:(9,9),71:(16,5)}[m]
    g=m-2
    for t in range((g+4)//5,(g-5)//4+1):
        if gcd(t,6)==1:
            s=g-4*t;assert gcd(s,6)==1 and 5<=s<=t;return t,s
def X(m):
    if m not in MEMO:
        if m==6:r=six()
        elif m%2==0:r=even(m)
        elif gcd(m-2,6)==1:r=line(m)
        elif m in ODD:r=odd(m)
        else:r=recurse(*split(m))
        MEMO[m]=r
    return MEMO[m]
def recurse(t,s):
    v=4*t+s;w=[[] for _ in range(v)];inf=(v,v+1)
    for B in td5(t):
        P=[i*t+b for i,b in enumerate(B) if i<4 or b<s]
        for d in IDEM[len(P)]:w[P[d[3]]].append(tuple(P[i] for i in d[:3]))
    for i in range(5 if s else 4):
        h=t if i<4 else s;f=[i*t+a for a in range(h)]+list(inf)
        # X(h+2) has h classes, and its last two symbols are the two extra ones
        for a,c in enumerate(X(h+2)):w[i*t+a]+=[tuple(f[u] for u in k) for k in c]
    return w
def none(m):
    """complete search: no array for symmetric-group representatives sigma"""
    def parts(n,mx):
        if n==0:yield ()
        for a in range(min(n,mx),1,-1):
            for r in parts(n-a,a):yield (a,)+r
    for ty in parts(m,m):
        sg=[]
        for a in ty:b=len(sg);sg+=[b+(i+1)%a for i in range(a)]
        ok=lambda a,b:b!=a and b!=sg[a]
        cls=[]
        for y in itertools.permutations(range(m)):
            if all(ok(x,y[x]) for x in range(m)):
                for z in itertools.permutations(range(m)):
                    if all(ok(x,z[x]) and ok(y[x],z[x]) for x in range(m)):
                        cls.append(frozenset(k for x in range(m) for k in((0,x,y[x]),(1,x,z[x]),(2,y[x],z[x]))))
        def rec(k,c):
            if k==0:return True
            c0=c
            return any(rec(k-1,[d for d in c0[i+1:] if not d&c0[i]]) for i in range(len(c0)))
        assert not rec(m-2,cls),(m,ty)
    return True
def job(m):return m,sorted(len(c) for c in [verify(m,X(m))])
if __name__=="__main__":
    for m in(3,4,5):assert none(m)
    print("no array for m = 3, 4, 5, so no three branches at degree 4, 5, 6")
    base=sorted([6,*EVEN,*ODD])
    for m in base:verify(m,X(m))
    print(len(base),"starting arrays verified:",*base)
    top=int(sys.argv[1]) if len(sys.argv)>1 else 120
    with Pool() as p:r=p.map(job,range(6,top+1),chunksize=1)
    print("X(m) built and verified for every m from 6 to",top)
    for m in range(6,1501):
        if m%6==5 and m not in ODD:assert split(m),m
    print("the choice of t and s is possible for every m up to 1500")
