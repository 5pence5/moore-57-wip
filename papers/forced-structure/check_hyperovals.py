# The quadrangles of orders (3,5) and (7,9) in paper 44: two hyperovals of PG(2,q), q = 4 and 8, that share
# q/2+1 points give two quadrangles with half of the lines changed at each point.
import itertools,sys,random
def field(q):
    poly={4:7,8:11,16:19}[q]
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            a<<=1
            if a&q:a^=poly
            b>>=1
        return r
    return [[mul(a,b) for b in range(q)] for a in range(q)]
def run(q,trials):
    M=field(q);inv=[0]*q
    for a in range(1,q):
        for b in range(1,q):
            if M[a][b]==1:inv[a]=b
    def norm(v):
        for c in v:
            if c:
                i=inv[c];return tuple(M[i][x] for x in v)
    H=[(1,t,M[t][t]) for t in range(q)]+[(0,0,1),(0,1,0)]
    random.seed(1);best={};Hs=set(H)
    for _ in range(trials):
        A=[[random.randrange(q) for _ in range(3)] for _ in range(3)]
        im=set()
        for p in H:
            v=tuple(M[r[0]][p[0]]^M[r[1]][p[1]]^M[r[2]][p[2]] for r in A)
            if not any(v):break
            im.add(norm(v))
        if len(im)<q+2:continue
        k=len(im&Hs)
        if k not in best:best[k]=sorted(im)
    return H,best
for q,t in((4,20000),(8,300000)):
    H,b=run(q,t);print(q,"half",q//2+1,"meetings found",sorted(b))
    O=b[q//2+1]
    M=field(q)
    # quadrangle T2*(O): points AG(3,q), lines with directions in O
    import itertools
    pts=list(itertools.product(range(q),repeat=3))
    def lines(O):
        L=set()
        for d in O:
            for p in pts:
                L.add(frozenset(tuple(p[i]^M[c][d[i]] for i in range(3)) for c in range(q)))
        return L
    for OO in(H,O):
        L=lines(OO);at={}
        for l in L:
            for p in l:at.setdefault(p,[]).append(l)
        p0=(0,0,0)   # translations are transitive on points
        nb={x:l for l in at[p0] for x in l}
        ok=all(len(at[p])==q+2 for p in pts) and all(sum(x in nb for x in l)==1 for l in L if p0 not in l)
        assert ok;print("  GQ",(q-1,q+1),ok)
    A,B=lines(H),lines(O);D=A-B;c={sum(p in l for l in D) for p in pts}
    assert c=={q//2+1};print("  lines at each point, changed:",c,"of",q+2)
    print("  second hyperoval:",O)
print("all checks passed")
