"""Checks for the deletion theorem. Standard library only, about a minute on four cores.
1. The recursion for one-lap returns, in exact fractions.
2. The construction on artificial systems of 57 branches of 56 leaves, for 0 to 18 deleted vertices and
   prescribed laps. Every result is checked to be one cycle through all remaining vertices.
   These systems can contain 4-cycles, so a few runs are skipped where two deleted neighbours coincide.
"""
import random,sys,math
from fractions import Fraction as Fr
from multiprocessing import Pool
M=57;H=56
class Sys:
    def __init__(s,laps,rng):
        s.rng=rng;s.P={}
        for i in range(M-1): s.P[i,i+1]=s.perm()
        # close up with the prescribed cycle type
        comp=list(range(H))
        for i in range(M-1): comp=[s.P[i,i+1][v] for v in comp]   # L0->L56
        o=s.perm();sig=[0]*H;c=0
        for h in laps:
            b=o[c:c+h];c+=h
            for j in range(h): sig[b[j]]=b[(j+1)%h]
        inv=[0]*H
        for a in range(H): inv[comp[a]]=sig[a]
        s.P[M-1,0]=inv
        s.adj={('l',i,a):set() for i in range(M) for a in range(H)}
        for i in range(M):
            for a in range(H): s.link(('l',i,a),s.N(('l',i,a),(i+1)%M))
    def perm(s): p=list(range(H));s.rng.shuffle(p);return p
    def N(s,v,j):
        _,i,a=v
        if (i,j) not in s.P:
            if (j,i) not in s.P: s.P[i,j]=s.perm()
        if (i,j) in s.P: return ('l',j,s.P[i,j][a])
        q=s.P[j,i]; return ('l',j,q.index(a))
    def link(s,u,v):
        assert u!=v; s.adj.setdefault(u,set()).add(v); s.adj.setdefault(v,set()).add(u)
    def cut(s,u,v): s.adj[u].remove(v); s.adj[v].remove(u)
    def has(s,u,v): return v in s.adj[u]
    def succ(s,v): return s.N(v,(v[1]+1)%M)
    def pred(s,v): return s.N(v,(v[1]-1)%M)
    def comps(s):
        seen={};out=[]
        for v in s.adj:
            if v in seen: continue
            w=v;prev=None;c=[v];seen[v]=len(out)
            st=[v]
            while st:
                w=st.pop()
                for z in s.adj[w]:
                    if z not in seen: seen[z]=len(out);c.append(z);st.append(z)
            out.append(c)
        return out,seen
    def delete(s,v):
        for w in list(s.adj[v]): s.cut(v,w)
        del s.adj[v]
def order(s,x):           # vertices of the path ending at x, from the other end
    seq=[x];prev=None
    while True:
        n=[w for w in s.adj[seq[-1]] if w!=prev]
        if not n: return seq[::-1]
        prev=seq[-1];seq.append(n[0])
def strands(s,k,S,ok=lambda v:True):
    return [w for w in (('l',k%M,a) for a in range(H)) if w in s.adj and w not in S and ok(w)
            and s.has(w,s.succ(w)) and s.has(w,s.pred(w))]
def A(i): return ('a',i%M)
def closeT(s,X,Y,k,S,rng):
    """path with ends X in L_{k-1}, Y in L_{k+1}; two strands through L_k"""
    seq=order(s,X);pos={v:i for i,v in enumerate(seq)}; assert seq[0]==Y
    st=[w for w in strands(s,k,S) if w in pos]; w1,w2=sorted(rng.sample(st,2),key=pos.get)
    f=lambda w:pos[s.succ(w)]>pos[w]
    # cut e=(w^-,w) at one strand, e'=(w,w^+) at the other
    if f(w1): e,d=(w2,w1) if f(w2) else (w1,w2)
    else: e,d=(w1,w2)
    joinT(s,X,Y,k,e,d)
def joinT(s,X,Y,k,e,d):
    q=s.pred(e);t=s.succ(d); s.cut(q,e);s.cut(d,t)
    s.link(X,A(k-1));s.link(A(k-1),q);s.link(e,A(k));s.link(A(k),d);s.link(t,A(k+1));s.link(A(k+1),Y)
def pair(s,i,rng):
    cs,id=s.comps()
    E=[z for z in (('l',i%M,a) for a in range(H)) if z in s.adj and s.succ(z) in s.adj and s.has(z,s.succ(z))]
    if len(cs)>1:
        x=rng.choice(E);y=rng.choice([z for z in E if id[z]!=id[x]])
    else:
        x0=E[0];s.cut(x0,s.succ(x0));seq=order(s,x0);s.link(x0,s.succ(x0));pos={v:i for i,v in enumerate(seq)}
        fw=[z for z in E[1:] if pos[s.succ(z)]>pos[z]];bw=[z for z in E[1:] if pos[s.succ(z)]<pos[z]]
        x,y=rng.sample(fw if len(fw)>1 else bw,2)
    X,Y=s.succ(x),s.succ(y)
    s.cut(x,X);s.cut(y,Y);s.link(x,A(i));s.link(A(i),y);s.link(X,A(i+1));s.link(A(i+1),Y)
def root3(s,i,rng):
    cs,id=s.comps()
    E=[('l',i%M,a) for a in range(H)];Ed=[('l',(i+1)%M,a) for a in range(H)]
    if len(cs)>1:
        q=rng.choice(E);tm=rng.choice([z for z in Ed if id[z]!=id[q]])
    else:
        x0=('l',(i+5)%M,0)
        seq=[next(iter(s.adj))];prev=None
        while True:
            n=[w for w in s.adj[seq[-1]] if w!=prev]
            if n[0]==seq[0] and len(seq)>2: break
            prev=seq[-1];seq.append(n[0])
        pos={v:i for i,v in enumerate(seq)};L=len(seq)
        fw=lambda z:(pos[s.succ(z)]-pos[z])%L==1
        a=[z for z in E if fw(z)];b=[z for z in Ed if not fw(z)]
        if a and b: q,tm=rng.choice(a),rng.choice(b)
        else: q,tm=rng.choice([z for z in E if not fw(z)]),rng.choice([z for z in Ed if fw(z)])
    Q,t=s.succ(q),s.succ(tm)
    s.cut(q,Q);s.cut(tm,t);s.link(q,A(i));s.link(A(i),'r');s.link('r',A(i+2));s.link(A(i+2),t);s.link(Q,A(i+1));s.link(A(i+1),tm)
def run(laps,sv,y,seed,opp=False):
    rng=random.Random(seed);s=Sys(laps,rng);x=sv-y;nc=len(laps)
    mid=lambda j:3*j+2
    prim=[('l',mid(j),rng.randrange(H)) for j in range(x)]
    sec=[]
    while len(sec)<y:
        v=('l',mid(rng.randrange(min(x,1+seed%4))),rng.randrange(H))
        if v not in prim+sec: sec.append(v)
    S=set(prim+sec);yk=lambda v:sum(w[1]==v[1] for w in sec)
    def T(v,many):
        k=v[1];cs,id=s.comps();X,Y=s.pred(v),s.succ(v);me=id[v];n=len(cs);s.delete(v)
        if many:
            st=[w for w in strands(s,k,S) if id[w]!=me];e=rng.choice(st);d=rng.choice([w for w in st if id[w]!=id[e]])
            joinT(s,X,Y,k,e,d); assert len(s.comps()[0])==n-2
        else:
            assert n==1
            if opp:   # consecutive strands, as in the proof, so both directions occur afterwards
                seq=order(s,X);pos={u:i for i,u in enumerate(seq)};st=sorted((w for w in strands(s,k,S)),key=pos.get)
                j=next(j for j in range(1,len(st)-1) if pos[s.succ(st[j])]>pos[st[j]] and pos[s.succ(st[j+1])]>pos[st[j+1]] and pos[st[j+1]]-pos[st[j]]==57)
                joinT(s,X,Y,k,st[j+1],st[j])
            else: closeT(s,X,Y,k,S,rng)
            assert len(s.comps()[0])==1
    n=lambda:len(s.comps()[0])
    later=[]
    for v in [v for v in prim if yk(v)]:
        if n()>=3+yk(v): T(v,True)
        else: later.append(v)
    clean=[v for v in prim if not yk(v)]
    while clean and n()>=3: T(clean.pop(),True)
    D=[3*j+2 for j in range(x,sv)]
    if sv%2==0: pairs=list(range(3*sv+1,55,2));R3=True
    else:
        pairs=list(range(3*sv+1,57,2));R3=False;i=pairs.pop()
        z=('l',i,0);Z=s.succ(z);s.cut(z,Z);s.link(z,A(i));s.link(A(i),'r');s.link('r',A(i+1));s.link(A(i+1),Z)
    if R3 and n()>=2: root3(s,55,rng);R3=False
    while pairs and n()>=2:
        m=n();pair(s,pairs.pop(),rng);assert n()==m-1
    assert n()==1,(laps,sv,y,n())
    if R3:
        if nc==1 and sv==0: pair(s,pairs.pop(),rng)
        elif nc==1:
            opp=True;T((clean or later).pop(),False);opp=False
        root3(s,55,rng);assert n()==1
    for i in pairs: pair(s,i,rng);assert n()==1
    for v in clean+later: T(v,False)
    for v,i in zip(sec,D):
        X,Y=s.pred(v),s.succ(v);s.delete(v);p,pp=s.N(X,i),s.N(Y,i)
        if p==pp: return None      # cannot happen in a Moore graph
        seq=order(s,X);pos={u:j for j,u in enumerate(seq)};e1=seq[pos[p]+1]
        s.link(X,p);s.cut(p,e1)
        seq=order(s,Y);pos={u:j for j,u in enumerate(seq)};assert seq[0]==e1;e2=seq[pos[pp]+1]
        s.link(Y,pp);s.cut(pp,e2)
        if e1[1]==e2[1]:
            s.link(e1,('a',e1[1]));s.link(e2,('a',e1[1]));assert n()==1
            pair(s,i if e1[1]==i-1 else i-1,rng)
        else:
            X1,Y1=(e1,e2) if e1[1]==i-1 else (e2,e1); closeT(s,X1,Y1,i,S,rng)
        assert n()==1
    assert len(s.adj)==M*H-sv+M+1 and not S&set(s.adj) and all(len(a)==2 for a in s.adj.values()) and n()==1
    return True
def types(rng):
    out=[[56],[28,28],[54,1,1],[1,1,54],[2]*28,[2]*27+[1,1],[3]+[2]*25+[1]*3,[53,1,1,1],[19,19,18],[3]*18+[1,1],[10,10,10,10,10,6]]
    for c in range(2,30):
        f=rng.randrange(0,min(4,c));f=max(f,2*c-56) 
        if f>3 or c-f<1: continue
        h=[2]*(c-f)
        for _ in range(56-f-2*(c-f)): h[rng.randrange(len(h))]+=1
        out.append(h+[1]*f)
    return out
def recursion(types,total):
    """types of the positions met from position 0; returns the best bound E_k"""
    used={'o':0,'s':0};E=best=Fr(1)
    for k in range(1,len(types)):
        t=types[k-1];used[t]+=1;D=E/used[t];u=types[k];E=min(Fr(1),D+Fr(1,total[u]-used[u]));best=min(best,E)
    return best
def returns(m,x=0):
    """bound for the probability that a given leaf returns after one lap; x special branches in the middles of blocks"""
    typ=lambda p:'s' if p%3==2 and p<3*x else 'o'
    h=27;tot={'o':m-1-x,'s':x};f=[typ(p) for p in range(1,h+1)];b=[typ(p) for p in range(m-1,h,-1)]
    a,c=recursion(f,tot)-Fr(1,56),recursion(b,tot)-Fr(1,56)
    return 1/56+7.5*math.sqrt(a*c/(f.count('o')*b.count('o')))
def job(a):
    h,sv,y,seed=a;return run(h,sv,y,seed)
if __name__=='__main__':
    for m in(56,57): print('m =',m,'return probability at most %.5f'%returns(m)); assert returns(m)<1/50
    v=[56*returns(57,x) for x in range(19)];print('expected one-lap cycles, x = 0..18:',' '.join('%.3f'%z for z in v));assert max(v)<1.49
    rng=random.Random(5);jobs=[(h,sv,y,rng.randrange(10**9)) for sv in range(19) for y in range(min(3,max(0,sv-1)//4)+1) for h in types(rng)]
    with Pool() as p: r=p.map(job,jobs,chunksize=8)
    print('constructions verified',r.count(True),'skipped',r.count(None))
