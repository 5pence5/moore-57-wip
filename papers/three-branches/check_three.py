"""Checks for "Three branches of a Moore graph can be built for every degree from 7".
Standard library only; about a second. An array X(m) consists of m-2 classes of m triples (x,y,z) in {0..m-1}^3.
verify() tests the definition directly, including the hexagon on the last two symbols.
main: verifies the 23 starting arrays, builds X(m) by the recursion for every m in a range and verifies each,
and shows that no array exists for m = 3, 4, 5 by complete search.
"""
import itertools,sys
from multiprocessing import Pool
EVEN={8:[2,1,6,7,3,5],
10:[4,8,7,2,3,6,9,1],
12:[8,5,7,2,1,4,9,11,3,10],
14:[5,3,8,1,11,2,10,4,13,9,6,12],
16:[12,14,7,2,15,9,6,11,1,4,13,10,3,5],
20:[3,18,15,17,9,12,6,11,7,2,19,14,8,4,1,5,13,16],
24:[16,1,5,23,13,4,18,9,15,19,3,10,21,8,20,7,14,22,6,2,11,17],
28:[25,3,13,17,10,4,24,27,20,2,19,15,8,22,9,1,12,23,7,18,21,11,26,6,16,5],
32:[18,27,10,19,8,11,25,2,5,1,22,31,14,23,28,9,13,29,26,20,12,21,4,7,15,24,30,17,6,3],
48:[13,6,33,10,41,35,12,18,47,11,28,20,15,42,36,7,9,45,2,23,14,29,37,44,39,25,46,38,5,30,21,19,1,3,8,34,32,26,17,4,16,27,22,40,31,43],
68:[12,59,21,33,11,44,42,45,23,43,2,13,8,30,27,47,53,61,5,19,48,32,65,16,1,28,52,18,55,58,36,15,54,31,29,17,41,3,57,22,24,14,67,39,66,26,25,37,6,64,56,50,62,9,63,35,20,10,7,46,60,4,51,49,38,40]}
ODD={7:[[4,5,1],[3,6,2],[1,0,4],[5,1,3],[6,2,0],[0,3,6],[2,4,5]],
9:[[7,3,0],[8,2,5],[3,1,6],[1,4,3],[6,5,8],[5,0,7],[2,6,1],[0,7,4],[4,8,2]],
11:[[10,8,5],[5,0,2],[7,3,1],[8,2,6],[1,7,3],[9,5,4],[6,4,9],[2,1,10],[4,6,0],[3,9,7],[0,10,8]],
13:[[5,1,3],[12,8,4],[9,11,2],[0,6,5],[7,0,6],[4,9,7],[3,12,0],[10,2,12],[6,4,1],[1,3,8],[11,5,9],[2,10,11],[8,7,10]],
15:[[1,11,3],[12,3,6],[9,1,12],[2,8,10],[5,0,4],[3,13,7],[8,4,1],[11,9,8],[0,7,13],[7,10,5],[10,12,14],[6,5,11],[4,14,0],[13,2,9],[14,6,2]],
17:[[2,15,7],[3,9,0],[8,7,1],[1,13,12],[4,14,6],[0,16,9],[9,11,4],[14,8,3],[12,0,11],[11,4,2],[10,6,8],[7,5,10],[5,12,16],[13,3,15],[6,10,13],[16,2,14],[15,1,5]],
19:[[18,3,10],[9,4,14],[7,1,4],[8,10,1],[0,14,16],[3,16,11],[15,8,0],[11,15,9],[17,0,5],[4,9,7],[14,12,8],[10,2,6],[16,6,3],[1,7,13],[5,13,12],[12,11,17],[2,5,18],[6,18,15],[13,17,2]],
23:[[17,12,0],[0,6,18],[10,8,15],[6,13,17],[20,7,2],[15,9,1],[22,1,20],[8,10,7],[7,17,19],[21,11,5],[12,0,8],[13,3,6],[16,19,4],[11,4,9],[19,15,14],[4,16,12],[9,14,3],[3,2,13],[5,18,11],[1,5,21],[2,20,22],[14,21,16],[18,22,10]],
25:[[0,10,6],[10,14,1],[13,16,2],[8,13,3],[19,3,11],[2,1,7],[6,4,22],[22,17,21],[5,19,8],[18,24,16],[21,0,15],[11,20,13],[9,15,18],[16,9,20],[17,6,4],[7,23,14],[1,18,12],[14,11,10],[4,12,17],[12,2,9],[20,8,5],[24,5,19],[23,21,0],[15,7,24],[3,22,23]],
29:[[25,19,4],[2,6,0],[22,24,27],[18,11,22],[16,7,26],[3,26,2],[1,12,17],[21,13,15],[20,18,11],[13,20,18],[23,5,28],[17,4,1],[4,16,12],[6,23,9],[11,8,3],[10,9,23],[8,3,20],[15,21,10],[9,22,5],[0,15,24],[12,1,19],[19,0,7],[7,17,21],[5,10,25],[26,2,8],[27,25,6],[28,14,13],[14,27,16],[24,28,14]]}
CYC={31:[[20,5,18],[15,4,25],[3,10,22],[12,11,16],[23,26,6],[19,13,8],[1,9,24],[27,14,7],[17,21],[2,28]]}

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
def even(m):
    h=m//2;D=[a for a in range(m) if a%h];th=EVEN[m]
    X=[[(x,(x+a)%m,(x+b)%m) for x in range(m)] for a,b in zip(D,th)];return relabel(m,X,0,h)
def odd(m):
    q=m-2;f=lambda v,s:v if v>=q else (v+s)%q
    return [[tuple(f(v,s) for v in t) for t in ODD[m]] for s in range(q)]
def cyc(m):
    """symmetric under rotation of the three coordinates; then shift coordinates so that one matching is the identity"""
    q=m-2;B=[(0,0,0)]
    for t in CYC[m]:
        u=tuple(t) if len(t)==3 else (q,t[0],t[1])
        B+=[u,u[1:]+u[:1],u[2:]+u[:2]]
    # the two pairs use the two different fixed symbols
    P=[t for t in CYC[m] if len(t)==2];B=[b for b in B if q not in b]
    for i,(y,z) in enumerate(P):u=(q+i,y,z);B+=[u,u[1:]+u[:1],u[2:]+u[:2]]
    # uncovered differences y-x, z-y, x-z are 1 and -2; move to y'=y-1, z'=z-2
    f=lambda v,s:v if v>=q else (v+s)%q
    return [[(f(x,s),f(y,s-1),f(z,s-2)) for x,y,z in B] for s in range(q)]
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
ADM=[t for t in range(4,400) if all(p**k>=4 for p,k in factors(t))]
MEMO={}
def X(m):
    if m in MEMO:return MEMO[m]
    if m==6:r=six()
    elif m in EVEN:r=even(m)
    elif m in ODD:r=odd(m)
    elif m in CYC:r=cyc(m)
    else:r=None
    if r is None:
        for t in ADM:
            s=m-2-4*t
            if 0<=s<=t and (s==0 or s>=4):r=recurse(t,s);break
    if r is None:
        for a in range(3,m,2):
            if m%2 and m%a==0 and m//a>=7:r=product(m//a,a);break
    assert r,m
    MEMO[m]=r;return r
def product(m0,n):
    """m0, n odd: classes y=x+g, z=x+2g over Z_n x Z_m0 for g outside 0 x Z_m0, plus X(m0) in every coset"""
    m=m0*n;ad=lambda u,v:((u//m0+v//m0)%n)*m0+(u%m0+v%m0)%m0
    R=[[(x,ad(x,g),ad(x,ad(g,g))) for x in range(m)] for g in range(m0,m)]
    return R+[[tuple(i*m0+v for v in t) for i in range(n) for t in c] for c in X(m0)]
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
    base=[6]+sorted([*EVEN,*ODD,*CYC])
    for m in base:verify(m,X(m))
    print(len(base),"starting arrays verified:",*base)
    top=int(sys.argv[1]) if len(sys.argv)>1 else 120
    with Pool() as p:r=p.map(job,range(6,top+1),chunksize=1)
    print("X(m) built and verified for every m from 6 to",top)
    have=set()
    for m in range(6,1501):
        ok=m in base or any(0<=(s:=m-2-4*t)<=t and (s==0 or s>=4) for t in ADM if 4*t<m) or (m%2 and any(m%a==0 and m//a>=7 for a in range(3,m,2)))
        assert ok,m
    print("the recursion reaches every m from 6 to 1500")
