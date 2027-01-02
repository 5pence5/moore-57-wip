# How a Petersen graph (P), the graph U, or U with one or two further edges (U1, U2) can meet when the union has girth at least five.
# Usage: python3 meet.py P U 5   (two graphs, and how many of the largest types to print)
import itertools,sys
from itertools import combinations
Pe=[(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(1,6),(2,7),(3,8),(4,9),(5,7),(7,9),(9,6),(6,8),(8,5)]
E=[(0,1),(1,2),(2,3),(3,4),(0,5),(1,6),(2,7),(3,8),(4,9),(0,10),(1,11),(2,12),(3,13),(4,14),(5,7),(7,9),(9,6),(6,8),(8,5),(10,12),(12,14),(14,11),(11,13),(13,10)]
def adj(n,es):
    a=[set() for _ in range(n)]
    for x,y in es:a[x].add(y);a[y].add(x)
    return a
def autos(n,a):
    out=[]
    def rec(m):
        i=len(m)
        if i==n: out.append(tuple(m));return
        for v in range(n):
            if v not in m and all((v in a[m[j]])==(i in a[j]) for j in range(i)): rec(m+[v])
    rec([]);return out
G={'P':(10,adj(10,Pe)),'U':(15,adj(15,E)),'U1':(15,adj(15,E+[(9,10)])),'U2':(15,adj(15,E+[(9,10),(5,14)]))}
def cn(a,x,y):
    s=a[x]&a[y]
    return next(iter(s)) if s else None
def overlaps(A,B):
    n,a=G[A];m,b=G[B]
    res={}
    # partial maps A->B, induced; extend in order, check at the end
    autA=autos(n,a)
    cnA=[[cn(a,x,y) if x!=y and y not in a[x] else None for y in range(n)] for x in range(n)]
    cnB=[[cn(b,x,y) if x!=y and y not in b[x] else None for y in range(m)] for x in range(m)]
    seen=set()
    def closure(f):
        # close under common neighbours known on both sides; None if inconsistent
        f=dict(f);inv={v:k for k,v in f.items()};
        ch=True
        while ch:
            ch=False
            ks=list(f)
            for x,y in combinations(ks,2):
                X,Y=f[x],f[y]
                if (y in a[x])!=(Y in b[X]): return None
                if y in a[x]: continue
                z,Z=cnA[x][y],cnB[X][Y]
                if z is not None and Z is not None:
                    if z in f:
                        if f[z]!=Z: return None
                    elif Z in inv: return None
                    else: f[z]=Z;inv[Z]=z;ch=True
        return f
    def ok(f): # union: unjoined pairs across must not get two common neighbours, no triangle
        inv={v:k for k,v in f.items()}
        M=n+m; lab=lambda v: inv[v] if v in inv else n+v
        u=[set() for _ in range(n+m)]
        for x in range(n):
            for y in a[x]: u[x].add(y)
        for x in range(m):
            for y in b[x]: u[lab(x)].add(lab(y))
        return all(len(u[x]&u[y])<= (0 if y in u[x] else 1) for x,y in combinations(range(M),2))
    frontier=[{}]
    seen={frozenset()}
    while frontier:
        nf=[]
        for f in frontier:
            for x in range(n):
                if x in f: continue
                for X in range(m):
                    if X in f.values(): continue
                    g=dict(f);g[x]=X
                    g=closure(g)
                    if g is None: continue
                    key=min(frozenset((s[k],v) for k,v in g.items()) for s in autA[:1]) 
                    if key in seen: continue
                    seen.add(key)
                    nf.append(g)
                    if len(seen)>4000000: print('cap');return
                    if ok(g):
                        ks=sorted(g);e=sum(1 for p,q in combinations(ks,2) if q in a[p])
                        ds=tuple(sorted(len(a[p]&set(ks)) for p in ks))
                        res.setdefault((len(ks),e,ds),g)
        frontier=nf
    print(A,B,'maps',len(seen),'types',len(res),'max',max(res)[:2] if res else None)
    for k in sorted(res)[-int(sys.argv[3]):]: print('  ',k,res[k])
overlaps(sys.argv[1],sys.argv[2])
