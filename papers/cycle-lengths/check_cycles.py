"""Checks for "A Moore graph of degree 57 has cycles of every length from 5 to 3250".
Standard library only; under a minute on four cores.
1. Table 1 in exact arithmetic, rounded up.
2. The lengths covered in Section 5, for every possible list of laps with at most three ones.
3. The constructions for each length 1431..3250 on artificial systems of matchings with prescribed laps.
   These systems may contain triangles and 4-cycles. When one causes a coincidence that girth five rules
   out, a new system is drawn; the number of redraws is printed.
4. Cycles of every length 5..50 in the Hoffman-Singleton graph, each verified.
"""
import random
from fractions import Fraction as Fr
from multiprocessing import Pool
K=57;N=56
def system(laps,m):
    """random matchings; M_0..M_{m-1} identity except last, which has cycle type `laps`"""
    P=[[None]*K for _ in range(K)]
    def put(i,j,p):
        q=[0]*N
        for x in range(N):q[p[x]]=x
        P[i][j]=p;P[j][i]=q
    for i in range(K):
        for j in range(i):
            p=list(range(N));random.shuffle(p);put(i,j,p)
    lab=[list(range(N)) for _ in range(m)]
    for l in lab:random.shuffle(l)
    for i in range(m-1):
        p=[0]*N
        for t in range(N):p[lab[i][t]]=lab[i+1][t]
        put(i,i+1,p)
    s=[0]*N;t=0
    for h in laps:
        for u in range(h):s[t+u]=t+(u+1)%h
        t+=h
    p=[0]*N
    for t in range(N):p[lab[m-1][t]]=lab[0][s[t]]
    put(m-1,0,p)
    return P
class W:
    def __init__(S,P,m):
        S.P=P;S.m=m;S.A={}
        for i in range(m):
            for x in range(N):S.A[i,x]=[((i-1)%m,P[i][(i-1)%m][x]),((i+1)%m,P[i][(i+1)%m][x])]
        S.owe=[]   # spare centres owing +2
        S.F={v:tuple(a) for v,a in S.A.items()}
    def nb(S,v,j):return (j,S.P[v[0]][j][v[1]])
    def f(S,v):return S.F[v][1]
    def b(S,v):return S.F[v][0]
    def cut(S,x,y):S.A[x].remove(y);S.A[y].remove(x)
    def path(S,*q):
        for v in q[1:-1]:assert v not in S.A or S.A[v]==[],('reuse',v)
        for v in q[1:-1]:S.A[v]=[]
        for x,y in zip(q,q[1:]):S.A[x].append(y);S.A[y].append(x)
    def comp(S):
        c={};L=[]
        for s in S.A:
            if s in c:continue
            l=[s];c[s]=len(L);st=[s]
            # ordered walk
            p,cur=None,s
            while True:
                n=[w for w in S.A[cur] if w!=p]
                n=[w for w in n if w not in c]
                if not n:break
                p,cur=cur,n[0];c[cur]=len(L);l.append(cur)
            L.append(l)
        return c,L
    def link(S,x,y,s):
        u,v=S.nb(x,s),S.nb(y,s)
        if u==v:S.path(x,u,y);S.owe.append(s)
        else:S.path(x,u,('a',s),v,y)
    def remove(S,start,d):
        q=[start]
        for _ in range(d-1):q.append(S.f(q[-1]))
        e2,e1=S.b(start),S.f(q[-1])
        assert all(v in S.A for v in q+[e1,e2])
        S.cut(e2,q[0]);S.cut(q[-1],e1)
        for v in q:S.A.pop(v)
        for v in S.A:S.A[v]=[w for w in S.A[v] if w in S.A]
        return e1,e2
    def M(S,i):
        m=S.m
        return [((i,x),S.nb((i,x),(i+1)%m)) for x in range(N) if (i,x) in S.A and S.nb((i,x),(i+1)%m) in S.A[i,x]]
    def pair(S,i,bonus=False):
        c,L=S.comp();E=S.M(i);j=(i+1)%S.m
        if len(L)>1:
            e=E[0];g=next(g for g in E if c[g[0]]!=c[e[0]])
        else:
            pos={v:t for t,v in enumerate(L[0])};n=len(L[0]);assert len(E)>=3
            d=[(pos[y]-pos[x])%n==1 for x,y in E[:3]];k=sum(d)>=2
            e,g=[E[t] for t in range(3) if d[t]==k][:2]
        S.cut(*e);S.cut(*g);S.path(e[0],('a',i),g[0]);S.path(e[1],('a',j),g[1])
    def top(S,s,k):
        V=[v for v in S.A if isinstance(v[0],int) and v[0]<S.m]
        for z in V:
            z1=S.f(z)
            if z1 not in S.A[z]:continue
            if k==3:w=z1
            else:
                w=S.f(z1)
                if w not in S.A.get(z1,[]):continue
            u,v=S.nb(z,s),S.nb(w,s)
            if u==v or u in S.A or v in S.A:continue
            if k==3:S.cut(z,z1)
            else:S.cut(z,z1);S.cut(z1,w);S.A.pop(z1)
            S.path(z,u,('a',s),v,w);return
        assert 0
    def valid(S,Lw):
        def e(p,q):
            if p==('r',):p,q=q,p
            if q==('r',):return p[0]=='a'
            if p[0]=='a':p,q=q,p
            if q[0]=='a':return p[0]==q[1]
            return p[0]!=q[0] and S.P[p[0]][q[0]][p[1]]==q[1]
        c,L=S.comp()
        return len(L)==1 and len(S.A)==Lw and all(len(a)==2 and len(set(a))==2 and all(e(v,w) and v in S.A[w] for w in a) for v,a in S.A.items())
def cycles(S):
    c,L=S.comp();L=[l for l in L];out=[]
    for l in L:
        v=l[0];q=[v];w=S.f(v)
        while w!=v:q.append(w);w=S.f(w)
        out.append(q)
    return sorted(out,key=len,reverse=True)
def drop(S,q):
    for v in q:S.A.pop(v)
def build(P,m,L):
    S=W(P,m);C=cycles(S);c=len(C);h=[len(q)//m for q in C]
    if m==57:
        d=3250-L;skip=None
        if d==0 or d==1:
            best=None
            comp,_=S.comp()
            for k in range(57):
                for x in range(N):
                    u=(k,x);up=S.f(u);w=S.nb(up,(k-1)%57);v=S.f(w)
                    if u==v:continue
                    if best is None or comp[u]!=comp[v]:best=(k,u,up,w,v)
                    if comp[u]!=comp[v]:break
                else:continue
                break
            k,u,up,w,v=best;S.cut(u,up);S.cut(w,v);S.path(u,('a',k),v)
            if d==0:S.path(up,('a',(k+1)%57),('r',),('a',(k-1)%57),w);st=k+2
            else:S.path(up,w);st=k+1
            for i in range(27+d):S.pair((st+2*i)%57)
            return S
        Z=C[-1] if c==29 else C[0]
        for t in range(len(Z)):
            z1=Z[t];e2=Z[t-1];zd=Z[(t+d-1)%len(Z)];e1=S.f(zd);b=e1[0]
            v=S.nb(e2,(b-1)%57)
            if v!=zd:break
        else:assert 0
        S.remove(z1,d);vp=S.f(v);S.cut(v,vp);S.path(e2,v);S.path(e1,('a',b),vp)
        for i in range(27):S.pair((b+1+2*i)%57)
        x,y=S.M((b+55)%57)[0];S.cut(x,y);S.path(x,('a',x[0]),('r',),('a',y[0]),y)
        return S
    spare=list(range(m,57));pairs=m//2;st=0;tops=[]
    def cutspare(q,d):
        t=spare.pop();e1,e2=S.remove(q[0],d);S.link(e2,e1,t)
    def special(D):
        nonlocal st
        q=next(q for q in C if len(q)==2*m);cutspare(q,D);s=spare.pop();Zs=set(q)
        for x in [v for v in q if v in S.A][:3]:
            y=S.nb(x,s);o=[S.nb(y,b) for b in range(m) if S.nb(y,b) not in Zs]
            if o:break
        xp=o[0];xh=next(w for w in S.F[x] if w in S.A[x]);xph=S.f(xp);i1=xp[0]
        S.cut(x,xh);S.cut(xp,xph);S.path(x,y,xp);S.link(xh,xph,s)
        st=(i1+1)%m      # first pair avoids index i1
    if m==56:cutspare(C[0],3195-L)
    elif m==55:
        if c==29:special(3141-L)
        else:
            k=3 if 3140-L<=54 else 2
            cutspare(C[0],3137+k-L);tops=[(spare.pop(),k)]
    else:
        if c==29 and L>3028:special(3085-L)
        else:
            if c==29:drop(S,C.pop());h.pop()
            big=[i for i in range(len(C)) if h[i]>=2]
            if len(big)>=3:
                j=len(C);H=sum(h)
                while j>3 and 54*(H-h[j-1])+60>=L:
                    j-=1;H-=h[j]
                for q in C[j:]:drop(S,q)
                D=54*H+63-L;cap=[54*(h[i]-1)-1 for i in range(3)];assert 3<=D<=sum(cap)
                ds=[1,1,1];D-=3
                for i in range(3):
                    a=min(D,cap[i]-1);ds[i]+=a;D-=a
                for i in range(3):cutspare(C[i],ds[i])
            else:
                g=len(big);cap=[54*(h[i]-1)-1 for i in range(g)]
                D=54*56+54+3*g-L;k=0
                while D<g:
                    D+=3;tops.append((spare.pop(),3))
                ds=[1]*g;D-=g
                for i in range(g):
                    a=min(D,cap[i]-1);ds[i]+=a;D-=a
                assert D==0
                for i in range(g):cutspare(C[i],ds[i])
    for i in range(pairs):S.pair((st+2*i)%m)
    for s,k in tops:S.top(s,k)
    for s in S.owe:S.top(s,2)
    return S

def table():
    B={0:1000,1:1000,2:1000,3:1000,4:1000}          # bounds in thousandths
    def up(n):
        return B[max(k for k in B if k<=n)]
    claim={5:880,6:768,7:694,8:641,11:480,14:377,15:351,24:198,37:112,53:69}
    for n,j in [(5,2),(6,3),(7,3),(8,4),(11,4),(14,6),(15,6),(24,8),(37,12),(53,15)]:
        a=Fr(up(j-1),1000*j);b=Fr(up(n-j-1),1000*(n-j));x=Fr(claim[n],1000)
        assert x>=a/2 and x*x>=a*x+b,(n,x)          # equivalent to x >= (a+sqrt(a^2+4b))/2
        B[n]=claim[n]
    assert 56*B[53]<4000
    print("Table 1 holds; 56*0.069 =",56*B[53]/1000)
def partitions(n,mx,f):
    """partitions of n into parts 2..mx, plus f ones"""
    if n==0:yield (1,)*f;return
    for h in range(min(n,mx),1,-1):
        for r in partitions(n-h,h,f):yield (h,)+r
def coverage():
    seen=set();num=0
    for f in range(4):
        for h in partitions(56-f,56,f):
            num+=1;c=len(h);assert c<=29
            if c==29:assert h.count(2)>=1 and f>=2
            k=h[:-1] if c==29 else h
            key=(k[:3],tuple(sorted(set((sum(k[:j]),) for j in range(3,len(k)+1)))) if len(k)>2 and k[2]>1 else k,c==29)
            if key in seen:continue
            seen.add(key);I=[]
            if c==29:I.append((3031,3084))
            if len(k)>2 and k[2]>=2:
                H=sum(k[:3])
                for j in range(3,len(k)+1):
                    Hj=sum(k[:j]);I.append((54*(Hj-H)+228,54*Hj+60))
            else:
                g=sum(x>1 for x in k);t=54*(56-f-g)-g
                lo,hi=54*57+3*g-t,54*57+2*g
                I.append((lo,hi));I+=[(lo+3*e,hi+3*e) for e in range(1,4-g)]
            p=1430
            for a,b in sorted(I):
                if a<=p+1:p=max(p,b)
            assert p>=3084,(h,p)
    print("lengths 1431..3084 covered for all",num,"possible lists of laps")
TYPES=[[2]*28,[2]*27+[1]*2,[3]+[2]*25+[1]*3,[56],[53,1,1,1],[30,25,1],[27,26,1,1,1],[9,8,7,7,6,5,5,4,3,1,1],[3]*17+[2,2,1],[2]*26+[3,1]]
def block(a):
    t,Ls=a;random.seed(t);again=0
    def m(L):return 54 if L<=3084 else 55 if L<=3139 else 56 if L<=3194 else 57
    P={}
    for L in Ls:
        while True:
            if m(L) not in P:P[m(L)]=system(TYPES[t%len(TYPES)],m(L))
            try:S=build(P[m(L)],m(L),L)
            except AssertionError as e:
                assert e.args and e.args[0][0]=="reuse";again+=1;del P[m(L)];continue
            assert S.valid(L);break
    return len(Ls),again
def hoffman_singleton():
    G=[set() for _ in range(50)]
    def e(x,y):G[x].add(y);G[y].add(x)
    for h in range(5):
        for j in range(5):
            e(5*h+j,5*h+(j+1)%5);e(25+5*h+j,25+5*h+(j+2)%5)
            for i in range(5):e(5*h+j,25+5*i+(h*i+j)%5)
    assert all(len(a)==7 for a in G) and all(len(G[x]&G[y])==(0 if y in G[x] else 1) for x in range(50) for y in range(x))
    found={};random.seed(1)
    while len(found)<46:
        p=[random.randrange(50)]
        for _ in range(400):
            for w in G[p[-1]]:
                if w in p:
                    c=p[p.index(w):]
                    if len(c)>2:found.setdefault(len(c),c)
            f=[w for w in G[p[-1]] if w not in p]
            if f:p.append(random.choice(f))
            else:
                i=p.index(random.choice(sorted(G[p[-1]])));p=p[:i+1]+p[i+1:][::-1]
    for n,c in found.items():assert len(set(c))==n and all(c[i-1] in G[c[i]] for i in range(n))
    assert sorted(found)==list(range(5,51));print("Hoffman-Singleton graph: cycles of all lengths 5..50")
if __name__=="__main__":
    table();coverage();hoffman_singleton()
    L=list(range(1431,3251));jobs=[(t,L[t::40]) for t in range(40)]
    with Pool() as p:R=p.map(block,jobs,chunksize=1)
    print("constructed and verified",sum(r[0] for r in R),"lengths 1431..3250; redraws",sum(r[1] for r in R))
