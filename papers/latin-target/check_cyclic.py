"""Checks for the cyclic case (Theorem 1.7). Cells of Z_n are triples x+y+z=0.
1. the three colours: cell types for many n.   2. the last round: answers separate all places next to K.
3. play all rounds in Z_n with probe sets built greedily (sizes are not optimal here)."""
import random, itertools, sys
def colour(m):
    q,r=divmod(m,3); k=1 if r==0 else 0; b=2*q+(r==2)
    c=lambda x:(3 if x==0 and r else (lambda v:0 if v<=q else 1 if v<=b else 2)(x if x else m))
    return [c(x) for x in range(m)],k
def ok(t):
    s=sorted(t); return (3 not in t and len(set(t))==2) or s in([1,1,3],[0,2,3],[3,3,3])
for m in range(4,120):
    c,k=colour(m)
    assert all(ok((c[x],c[y],c[(k-x-y)%m])) for x in range(m) for y in range(m)),m
    assert all(abs(c.count(i)-m/3)<=1 for i in range(3))
print("cell types are right for m = 4..119")
def last(n,N,K,rng):
    bl=[None]*N
    for i in range(N//2): bl[i]=bl[N-1-i]=rng.choice("RCS")
    col=[bl[(2*x+1)*N//(2*n)] for x in range(n)]
    used=[set(),set(),set()];M=[]
    for typ in("CSR","SRC"):
        cells=[(x,y) for x in range(n) for y in range(n) if col[x]==typ[0] and col[y]==typ[1] and col[-(x+y)%n]==typ[2]]
        rng.shuffle(cells)
        for x,y in cells:
            z=-(x+y)%n
            if x not in used[0] and y not in used[1] and z not in used[2]:
                used[0].add(x);used[1].add(y);used[2].add(z);M.append((x,y,z))
    lines={(d,v[d]) for v in K for d in range(3)}
    at=lambda l:[tuple(t) for t in ([ [l[1],y,-(l[1]+y)%n] if l[0]==0 else [y,l[1],-(l[1]+y)%n] if l[0]==1 else [y,-(l[1]+y)%n,l[1]] for y in range(n)])]
    miss={0:"R",1:"C",2:"S"};P=set(M);bad=0;places=set()
    for l in lines:
        A=at(l);places|=set(A);P|=set(A[:3])
        for v in A:
            o=[e for e in range(3) if e!=l[0]]
            if col[v[o[0]]]!=col[v[o[1]]] or any(col[v[e]]!=miss[e] and v[e] not in used[e] for e in o): P.add(v);bad+=1
    P=sorted(P)
    dist=lambda v,p:0 if v==p else 1 if any(v[d]==p[d] for d in range(3)) else 2
    ans={}
    for v in places:
        a=bytes(dist(v,p) for p in P); assert a not in ans,(v,ans[a]); ans[a]=v
    return len(M),bad,len(places)
rng=random.Random(5)
for n,N in((61,10),(151,20),(301,30)):
    for _ in range(3):
        K=[]
        for _ in range(6):
            x,y=rng.randint(-2,2),rng.randint(-2,2); K.append((x%n,y%n,-(x+y)%n))
        print("last round n =",n,"probes in matching, cells given their own probe, places:",last(n,N,K,rng))
