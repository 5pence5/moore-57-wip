"""Checks for the deletion theorem. Standard library only, well under a minute on four cores.
1. The recursion for returns in exact fractions, and the count of possible roots.
2. The construction for 0 to 26 deleted vertices on artificial systems of 57 branches of 56 leaves.
   Every result is checked to be one cycle through all remaining vertices. The matchings are random, so these
   systems contain triangles and 4-cycles. Where such a coincidence blocks a step, another branch or system is tried.
"""
import random
from fractions import Fraction as Fr
from multiprocessing import Pool
K=57;H=56
def bounds():
    for n in range(28,57):
        e=[Fr(1)]
        for j in range(1,n-13): e.append((e[-1]+Fr(1,n-j+1))/j)
        a=e[14]-Fr(1,56*14);b=e[n-14]-Fr(1,56*(n-14))
        assert a>=0 and b>=0
        p=Fr(1,56)+Fr(15,4)*(a+b)          # (x^2+y^2)/2 >= xy
        assert p<Fr(471,10000)
        if n==28: first=p
    for s in range(27):
        bad=max(53*((s*(s-1)-9*b)//12)+54*b for b in range(s+1) if 9*b<=s*(s-1)) if s>1 else 0
        assert s+bad<3250
    return first
class Stuck(Exception): pass
class System:
    def __init__(self,rng): self.r=rng;self.P={}
    def N(self,v,j):
        i,a=v
        if (i,j) not in self.P:
            p=list(range(H));self.r.shuffle(p);q=[0]*H
            for x,y in enumerate(p): q[y]=x
            self.P[i,j]=p;self.P[j,i]=q
        return (j,self.P[i,j][a])
def options(G,ends,j,D):
    """All ways to let ends wait at branch j: (waiting, moving, u)."""
    at={}
    for w in ends: at.setdefault(G.N(w,j)[1],[]).append(w)
    missed=[x for x in range(H) if x not in at and x not in D]
    if len(missed)>1: return
    for u in (missed or [x for x in range(H) if x not in D]):
        wait=[w for x in D|{u} for w in at.get(x,[])]
        rest=[x for x in at if x not in D and x!=u]
        twin=[x for x in rest if len(at[x])>1]
        picks=[{}]
        for x in twin: picks=[dict(q,**{str(x):w}) for q in picks for w in at[x]]
        for q in picks:
            go=[q.get(str(x),at[x][0]) for x in rest]
            yield wait+[w for x in twin for w in at[x] if w!=q[str(x)]],go,u
def best(G,ends,j,D,k,centre,fixed=None):
    """Choose the waiting ends and the leaf a so that the next branch k misses as little as possible."""
    top=None
    if not centre:
        at={G.N(w,j)[1]:w for w in ends}
        if len(at)<H: raise Stuck
        wait=[at[x] for x in D];go=[w for w in ends if w not in wait]
        gaps=D;f={G.N(G.N(w,k),j)[1] for w in wait}&gaps
        return len(gaps)-len(f),wait,go,None,None
    for wait,go,u in options(G,ends,j,D):
        back=[G.N(G.N(w,k),j)[1] for w in wait]
        for a in ([fixed] if fixed is not None else set(back)|{(u+1)%H,(u+2)%H,(u+3)%H,(u+4)%H,(u+5)%H}):
            if a==u or a in D: continue
            gaps=D|{a};left=len(gaps-set(back))
            if top is None or left<top[0]: top=(left,wait,go,u,a)
    if top is None: raise Stuck
    return top
def build(s,seed):
    rng=random.Random(seed);G=System(rng)
    # deleted vertices: at most three leaves in a branch, or a centre and at most two leaves
    gone={j:set() for j in range(K)};cen=set();names=list(range(K));rng.shuffle(names);left=s;mode=seed%4
    while left:
        j=names.pop();c=min(left,3 if mode==0 else rng.randint(1,3) if mode<3 else 1)
        if rng.random()<.3: cen.add(j);c2=c-1
        else: c2=c
        gone[j]=set(rng.sample(range(H),c2));left-=c
    clean=names;p=clean.pop()
    succ={};ends=[(p,a) for a in range(H)];used=[p]
    def go_on(j,wait,go,u,a):
        nonlocal ends
        new=[]
        for w in go:
            x=G.N(w,j);assert x[1] not in gone[j];succ[w]=x
            if u is not None and x[1]==a: succ[x]=('a',j);succ['a',j]=(j,u);new.append((j,u))
            else: new.append(x)
        ends=list(wait)+new;used.append(j)
        assert len(set(ends))==H
    def values(j): return len({G.N(w,j) for w in ends})
    def size(j): return len(gone[j])+(j in cen)
    def three(i,j):
        for k in free():
            for x in gone[j]:
                xi=G.N((j,x),i);w=next((w for w in ends if G.N(w,k)==G.N((j,x),k)),None)
                if w is None or G.N(w,i)==xi: continue
                try: r=best(G,[w]+[(i,b) for b in range(H) if b!=xi[1]],j,gone[j],k,j not in cen)
                except Stuck: continue
                if r[0]<=1:
                    go_on(i,[w],[v for v in ends if v!=w],G.N(w,i)[1],xi[1]);go_on(j,*r[1:]);return k
        raise Stuck
    hard=[j for j in range(K) if j in cen or len(gone[j])>1];easy=[j for j in range(K) if j not in cen and len(gone[j])==1]
    free=lambda:rng.sample(clean,len(clean))
    def choose(j,cands,low=1):
        for k in cands:
            r=best(G,ends,j,gone[j],k,j not in cen)
            if r[0]<=low: go_on(j,*r[1:]);return k
        raise Stuck
    def repair(k,nxt):        # pass the clean branch k so that the next branch is filled
        clean.remove(k);r=best(G,ends,k,set(),nxt,True)
        if r[0]: raise Stuck
        go_on(k,*r[1:])
    # a branch with three deleted vertices has a clean branch before it; the last target is q
    before=[clean.pop() if size(j)==3 else None for j in hard];q=clean.pop()
    target=[b if b is not None else j for b,j in zip(before,hard)]+[easy[0] if easy else q]
    for t,j in enumerate(hard):
        assert values(target[t])==H
        k=None
        if size(j)==3: k=three(before[t],j)
        elif size(j)==1: go_on(j,[],ends,None,None)      # only the centre: every further branch is filled
        else: k=choose(j,free())
        if k is not None: repair(k,target[t+1])
    for t,j in enumerate(easy):
        k=choose(j,[easy[t+1]] if t+1<len(easy) else free())
    if easy: repair(k,q)
    assert values(q)==H and len(used)<=s+2
    J=len(used);m=58-J
    for _ in range(200):
        order=rng.sample(clean,len(clean));lane=[q]+order+[p];f=dict(succ)
        for w in ends: f[w]=G.N(w,q)
        for x,y in zip(lane,lane[1:]):
            for a in range(H): f[x,a]=G.N((x,a),y)
        cyc=[];seen=set()
        for v in f:
            if v in seen: continue
            c=[]
            while v not in seen: seen.add(v);c.append(v);v=f[v]
            cyc.append(c)
        if len(cyc)<=m-1: break
    else: raise Stuck
    join(f,cyc,lane,rng)
    return len(used)-s
def join(f,cyc,lane,rng):
    adj={v:set() for v in f}
    def link(x,y): assert x!=y;adj.setdefault(x,set()).add(y);adj.setdefault(y,set()).add(x)
    def cut(x,y): adj[x].remove(y);adj[y].remove(x)
    for v,w in f.items(): link(v,w)
    m=len(lane);c=len(cyc);A=lambda i:('a',lane[i])
    edge=lambda C,i:next((v,f[v]) for v in C if v[0]==lane[i])
    def route(edges,first):     # the cycle r, a, C, a, C, ..., a
        link('r',A(first))
        for t,(x,y) in enumerate(edges): cut(x,y);link(A(first+t),x);link(y,A(first+t+1))
        link(A(first+len(edges)),'r')
    if (m-c)%2: route([edge(C,i) for i,C in enumerate(cyc)],0);t=c+1
    elif c>1:
        (x,X),(y,Y)=edge(cyc[0],0),edge(cyc[1],0);cut(x,X);cut(y,Y)
        link(x,A(0));link(A(0),y);link(X,A(1));link(A(1),Y)
        route([edge(C,i+2) for i,C in enumerate(cyc[1:])],2);t=c+2
    else:
        x,p2=edge(cyc[0],0);p=[p2]
        while len(p)<4: p.append(f[p[-1]])
        q=[next(v for v in cyc[0] if v[0]==lane[1] and v!=p2)]
        while len(q)<4: q.append(f[q[-1]])
        cut(x,p[0]);cut(p[2],p[3]);cut(q[0],q[1]);cut(q[2],q[3])
        for a,b in [('r',A(0)),(A(0),x),(q[3],A(4)),(A(4),p[3]),(q[0],A(1)),(A(1),p[0]),(p[2],A(3)),(A(3),q[2]),(q[1],A(2)),(A(2),'r')]: link(a,b)
        t=5
    def walk():
        seq=['r'];prev=None
        while True:
            n=next(w for w in sorted(adj[seq[-1]],key=str) if w!=prev)
            if n=='r': return seq
            prev=seq[-1];seq.append(n)
    while t<m:
        pos={v:i for i,v in enumerate(walk())};way={1:[],-1:[]}
        for a in range(H):
            v=(lane[t],a)
            if f[v] in adj[v]: way[1 if pos[f[v]]>pos[v] else -1].append(v)
        x,y=rng.sample(max(way.values(),key=len),2);X,Y=f[x],f[y];cut(x,X);cut(y,Y)
        link(x,A(t));link(A(t),y);link(X,A(t+1));link(A(t+1),Y);t+=2
    seq=walk()
    assert all(len(z)==2 for z in adj.values()) and len(seq)==len(adj)==len(set(seq))
    join.size=len(seq)
def job(z):
    s,seed=z
    for t in range(200):
        try: d=build(s,seed+4*1000*t)
        except Stuck: continue
        assert join.size==3250-s
        return s,d,t
    raise AssertionError((s,seed))
if __name__=="__main__":
    print("returns for 28 branches:",round(float(bounds()),5),"< 0.0471; a root exists for up to 26 deleted vertices")
    with Pool() as P: R=P.map(job,[(s,x) for s in range(27) for x in range(8)])
    print(len(R),"constructions, each one cycle through all remaining vertices; branches used at most s +",max(d for _,d,_ in R))
    print("new random systems needed:",sum(t for *_,t in R))
