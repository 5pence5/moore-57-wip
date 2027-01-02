"""The program that found the case analyses. Not needed to check them: that is check_cases.py.
Start from a graph known to occur, add common neighbours one at a time, and ask a SAT solver whether the target graphs
can all be absent. When they cannot, the list of pairs is the one stored in cases13.json and cases14.json.
A variable e(i,j) says that vertices i and j are adjacent, and q(i,j) that they are equal.

Needs NumPy and python-sat. First: g++ -O2 -shared -fPIC -o maps.so maps.cpp
Usage: search.py finds the five case analyses on 13 vertices again (not always the same ones)."""
import sys,os,ctypes,json,numpy as np,time,itertools,collections
from pysat.solvers import Solver
lib=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'maps.so'))
def homs(P,g,lim=200000):
    n=len(g);G=(ctypes.c_uint64*(2*n))(*[x for a in g for x in(a&(2**64-1),a>>64)]);o=np.zeros((lim,16),np.int8)
    c=lib.homs(len(P),(ctypes.c_int*len(P))(*P),n,G,o.ctypes.data_as(ctypes.c_void_p),lim);return o[:c,:len(P)]
def dist(P):
    n=len(P);D=[[99]*n for _ in range(n)]
    for s in range(n):
        D[s][s]=0;F=1<<s;seen=F;d=0
        while F:
            d+=1;N=0
            for v in range(n):
                if F>>v&1:N|=P[v]
            F=N&~seen;seen|=F
            for v in range(n):
                if F>>v&1:D[s][v]=d
    return D
def rem(P,v):
    keep=[u for u in range(len(P)) if u!=v];pos={u:i for i,u in enumerate(keep)}
    return [sum(1<<pos[w] for w in keep if P[u]>>w&1) for u in keep],[pos[w] for w in keep if P[v]>>w&1]
class Chase:
    def __init__(s,seed,rules,log=True):
        s.S=Solver('cadical153');s.n=0;s.nv=0;s.v={};s.term=[];s.R=[(P,dist(P)) for P in rules];s.log=log;s.seen=set();s.ncl=0;s.used=set()
        s.small=[rem(P,v) for P in rules for v in range(len(P)) if bin(P[v]).count('1')==2]
        for i in range(len(seed)): s.add(None)
        for i in range(len(seed)):
            for j in range(i):
                s.cl([s.e(i,j) if seed[i]>>j&1 else -s.e(i,j)]);s.cl([-s.q(i,j)])
    def cl(s,c): s.S.add_clause(c);s.ncl+=1
    def e(s,i,j): return s.v[min(i,j),max(i,j)]
    def q(s,i,j): return s.v[min(i,j),max(i,j)]+1
    def add(s,t):
        z=s.n;s.n+=1;s.term.append(t)
        for i in range(z): s.v[i,z]=s.nv+1;s.nv+=2
        for i in range(z): s.cl([-s.e(i,z),-s.q(i,z)])
        for i in range(z):
            for j in range(i):
                a,b,c=s.q(i,j),s.q(i,z),s.q(j,z);s.cl([-a,-b,c]);s.cl([-a,b,-c]);s.cl([a,-b,-c])
                x,y,w=s.e(i,j),s.e(i,z),s.e(j,z);s.cl([-x,-y,-w])
                for (p,l,r) in((a,y,w),(b,x,w),(c,x,y)): s.cl([-p,-l,r]);s.cl([-p,l,-r])
        if t:
            x,y=t;s.cl([s.e(x,y),s.q(x,y),s.e(z,x)]);s.cl([s.e(x,y),s.q(x,y),s.e(z,y)]);s.used.add((min(x,y),max(x,y)))
        return z
    def model(s):
        """class graph of a model with all rules satisfied, or None"""
        while 1:
            if not s.S.solve(): return None
            M=s.S.get_model();T=lambda l:M[l-1]>0
            rep=[]
            for i in range(s.n): rep.append(next((j for j in range(i) if rep[j]==j and T(s.q(i,j))),i))
            C=[i for i in range(s.n) if rep[i]==i];pos={c:i for i,c in enumerate(C)};g=[0]*len(C)
            for a,i in enumerate(C):
                for b in range(a):
                    if T(s.e(i,C[b])): g[a]|=1<<b;g[b]|=1<<a
            new=0
            for a in range(len(C)):
                for b in range(a):
                    c=g[a]&g[b]
                    if c&(c-1):
                        L=[i for i in range(len(C)) if c>>i&1]
                        for u,w in itertools.combinations(L,2):
                            A,B,U,W=C[a],C[b],C[u],C[w];s.cl([-s.e(A,U),-s.e(A,W),-s.e(B,U),-s.e(B,W),s.q(A,B),s.q(U,W)]);new+=1
            if new: continue
            for r,(P,D) in enumerate(s.R):
                seen=set()
                for m in homs(P,g,20000):
                    m=[int(x) for x in m];n=len(P);bad=False;c=[]
                    for i in range(n):
                        for j in range(i):
                            x,y=C[m[i]],C[m[j]]
                            if D[i][j]==1:c.append(-s.e(x,y))
                            else:
                                if D[i][j]!=3:c.append(s.q(x,y))
                                if D[i][j]>3:
                                    if g[m[i]]>>m[j]&1:bad=True
                                    c.append(s.e(x,y))
                    if bad:continue
                    k=frozenset(c)
                    if k in seen:continue
                    seen.add(k);s.cl(c);new+=1
                    if new>400:break
            if not new: s.C,s.g,s.M=C,g,M;return g
    def grow(s,m):
        g,C=s.g,s.C;sc=collections.Counter()
        for P,(a,b) in s.small:
            H=homs(P,g,50000)
            if len(H):
                x=H[:,a].astype(int);y=H[:,b].astype(int)
                for k,c in zip(*np.unique(np.minimum(x,y)*128+np.maximum(x,y),return_counts=True)):
                    x,y=divmod(int(k),128)
                    if not g[x]>>y&1 and not g[x]&g[y]: sc[x,y]+=int(c)
        L=[(C[x],C[y]) for (x,y),c in sc.most_common(m) ]
        return L,sc
def run(seed,rules,maxn=60,step=1,T=60,log=True):
    t=time.time();s=Chase(seed,rules)
    while 1:
        g=s.model()
        if g is None: return ('CONTRADICTION',s.n,s.term,s.ncl,round(time.time()-t,1))
        if s.n>=maxn or time.time()-t>T: return ('open',s.n,len(g),s.ncl,round(time.time()-t,1))
        L,sc=s.grow(step)
        if not L:
            # fall back: any pair without a common neighbour, prefer high degree
            n=len(g);c=[(-bin(g[x]).count('1')-bin(g[y]).count('1'),x,y) for x in range(n) for y in range(x) if not g[x]>>y&1 and not g[x]&g[y]]
            if not c: return('complete',s.n,len(g))
            _,x,y=min(c);L=[(s.C[x],s.C[y])]
        for x,y in L: s.add((x,y))

if __name__=='__main__':
    def masks(E):
        a=[0]*(1+max(map(max,E)))
        for x,y in E:a[x]|=1<<y;a[y]|=1<<x
        return a
    for r in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../cases13.json'))):
        x=run(masks(r['seed']),[masks(t) for t in r['targets']],maxn=60,T=300)
        print(r['count'],x[0],'with',x[1]-len(masks(r['seed'])),'common neighbours',flush=True)
