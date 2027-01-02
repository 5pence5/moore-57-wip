"""Runs the construction of section 8 on artificial systems: k = qt branches, t-1 cliques of size q in each branch,
matchings that never join two cliques twice. Each result is checked to be a Hamilton cycle whose edges are all allowed."""
import random
from collections import Counter
def system(q,t,kind,R):
    k=q*t;T=t-1;n=q*T;M=[]
    def shifts(c): return [((l//q+c[l%q])%T)*q+l%q for l in range(n)]
    for i in range(k):
        while 1:
            p=list(range(n));R.shuffle(p)          # repair to a simple clique graph
            for _ in range(20000):
                cnt=Counter((l//q,p[l]//q) for l in range(n));b=[l for l in range(n) if cnt[l//q,p[l]//q]>1]
                if not b:break
                x=R.choice(b);y=R.randrange(n);p[x],p[y]=p[y],p[x]
            if not b:break
        M.append(p)
    if kind=='one-lap':                               # every F-cycle has one lap
        M=[shifts(range(q)) if i%2==0 else shifts([-j for j in range(q)]) for i in range(k)]
        if k%2: M[-3:]=[shifts(range(q)),shifts(range(q)),shifts([-2*j for j in range(q)])]
    return k,n,M
def run(q,t,kind,R):
    k,n,M=system(q,t,kind,R);adj={}
    def add(u,v): adj.setdefault(u,[]).append(v);adj.setdefault(v,[]).append(u)
    def cut(u,v): adj[u].remove(v);adj[v].remove(u)
    for i in range(k):
        for l in range(n): add((i,l),((i+1)%k,M[i][l]))
    def walk(s):
        o=[s];p=None
        while 1:
            w=[x for x in adj[o[-1]] if x!=p] or [p]
            if w[0]==o[0] and len(o)>2:return o
            p=o[-1];o.append(w[0])
    def comps():
        c={};j=0
        for v in adj:
            if v not in c:
                for w in walk(v):c[w]=j
                j+=1
        return c,j
    edges=lambda i:[((i,l),((i+1)%k,M[i][l])) for l in range(n) if ((i+1)%k,M[i][l]) in adj[i,l]]
    a=lambda i:('a',i%k)
    def pair(i):   # centres at positions i,i+1; only edges of M_i removed
        c,j=comps();E=edges(i)
        if j>1:
            e=E[0];f=next(x for x in E if c[x[0]]!=c[e[0]])
        else:
            o=walk(E[0][0]);P={v:z for z,v in enumerate(o)};L=len(o)
            d=[x for x in E if (P[x[1]]-P[x[0]])%L==1];d=d if len(d)>1 else [x for x in E if x not in d]
            e,f=d[0],d[1]
        cut(*e);cut(*f);add(e[0],a(i));add(a(i),f[0]);add(e[1],a(i+1));add(a(i+1),f[1])
    c,j=comps();start=j;used=0;pairs=[i for i in range(0,k-1,2)]
    def root():
        nonlocal pairs
        c,j=comps()
        if k%2:                                           # root with the last three centres
            pairs=[i for i in range(0,k-3,2)]
            if j==1:
                E=edges(0);o=walk(E[0][0]);P={v:z for z,v in enumerate(o)};e=E[0];fw=(P[e[1]]-P[e[0]])%len(o)==1
                f=min((x for x in E[1:]),key=lambda x:(P[x[0]]-P[e[0]])%len(o))
                cut(*e);cut(*f);add(e[0],a(0));add(a(0),f[0]);add(e[1],a(1));add(a(1),f[1]);pairs=pairs[1:]
                o=walk(E[0][0]);P={v:z for z,v in enumerate(o)};L=len(o);dr=lambda x:(P[x[1]]-P[x[0]])%L==1
                g,h=next((g,h) for g in edges(k-3) for h in edges(k-2) if dr(g)!=dr(h))
            else:
                g,h=next((g,h) for g in edges(k-3) for h in edges(k-2) if c[g[0]]!=c[h[0]])
            cut(*g);cut(*h)
            for u,v in((g[0],a(k-3)),(a(k-3),'r'),('r',a(k-1)),(a(k-1),h[1]),(g[1],a(k-2)),(a(k-2),h[0])):add(u,v)
        else:
            i=pairs.pop();e=edges(i)[0];cut(*e)
            for u,v in((e[0],a(i)),(a(i),'r'),('r',a(i+1)),(a(i+1),e[1])):add(u,v)
    def switches():
        nonlocal used
        for i in range(1,k-2 if k%2 else k,2):            # clique switches, no centres used
            c,j=comps()
            if j<2*(t-1):break
            pick={}
            for e in edges(i):pick.setdefault(c[e[0]],e)
            g={}                                          # clique graph: find a cycle
            for e in pick.values():
                u,w=(0,e[0][1]//q),(1,e[1][1]//q);g.setdefault(u,[]).append((w,e));g.setdefault(w,[]).append((u,e))
            while any(len(z)==1 for z in g.values()):
                u=next(u for u in g if len(g[u])==1);w,e=g.pop(u)[0];g[w].remove((u,e))
                if not g[w]:del g[w]
            u=next(iter(g));trail=[];seen=[u];last=None
            while 1:
                w,e=next(z for z in g[u] if z[1]!=last);trail.append(e);last=e;u=w
                if u in seen:trail=trail[seen.index(u):];break
                seen.append(u)
            assert len(trail)>=4
            for e in trail:cut(*e)
            for x,y in zip(trail,trail[1:]+trail[:1]):
                s=next(s for s in(0,1) if x[s][1]//q==y[s][1]//q and x[s]!=y[s]);assert x[s][0]==y[s][0]
                add(x[s],y[s])
            used+=1
    if q==3:switches();root()
    else:root();switches()
    for i in pairs:pair(i)
    c,j=comps();assert j==1 and len(adj)==k*n+k+1 and all(len(set(z))==2 for z in adj.values())
    for v in adj:                                      # allowed edges only
        for w in adj[v]:
            if 'r' in(v,w): z=w if v=='r' else v;assert z[0]=='a'
            elif v[0]=='a':assert w[0]==v[1]
            elif w[0]!='a':
                if v[0]==w[0]:assert v[1]//q==w[1]//q
                else:assert M[v[0]][v[1]]==w[1] and (v[0]+1)%k==w[0] or M[w[0]][w[1]]==v[1] and (w[0]+1)%k==v[0]
    return start,used
if __name__=='__main__':
    R=random.Random(1)
    for q,t,N in((3,7,400),(4,9,8),(4,7,10),(5,9,4)):
        r=[run(q,t,kind,R) for kind in('random','one-lap') for _ in range(N if kind=='random' else 2)]
        print('q',q,'t',t,'k',q*t,'runs',len(r),'starting cycles',min(r)[0],'to',max(r)[0],'most clique switches',max(x[1] for x in r))
