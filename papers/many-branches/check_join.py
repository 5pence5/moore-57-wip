"""Lemma 7.1 for t = 3: joins the arrays of paper 12 for sizes 7 and 8 and checks every pair of leaves."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'three-branches'))
import check_three as ct
def td(m,g):                                   # g groups of size m, blocks as tuples; prime powers
    if m==1: return [(0,)*g]
    f=ct.GF(*ct.factors(m)[0]); assert g<=m+1
    return [tuple([a]+[f.add[b][f.mul[e][a]] for e in range(g-1)]) for a in range(m) for b in range(m)]
def window(u):                                 # inside edges as dict (i,j)->perm, classes of rows
    X=ct.X(u); sig=ct.verify(u,X); return {(0,1):list(range(u)),(1,2):list(range(u)),(0,2):[sig[x] for x in range(u)]},X
def check(n,E,cls):
    assert len(cls)==n-2
    for c in cls: assert len(c)==n and all(sorted(r[i] for r in c)==list(range(n)) for i in range(3))
    e={}
    for (i,j),p in E.items():
        assert sorted(p)==list(range(n)); e[i,j]=p; q=[0]*n
        for x,y in enumerate(p): q[y]=x
        e[j,i]=q
    for i,j,m in((0,1,2),(0,2,1),(1,2,0)):
        P=[(r[i],r[j]) for c in cls for r in c]+[(x,e[i,j][x]) for x in range(n)]+[(x,e[m,j][e[i,m][x]]) for x in range(n)]
        assert len(P)==n*n==len(set(P))
def join(M,u,w):
    n=M*u+w; pt=lambda a,c:a*u+c; W=lambda e:M*u+e
    (Ea,Xa)=window(u); (Eb,Xb)=window(u+1); r0=Xb[-1][0]          # row removed; its leaves become the W-leaves
    ren=[[0]*(u+1) for _ in range(3)]
    for i in range(3):
        o=[x for x in range(u+1) if x!=r0[i]]
        for k,x in enumerate(o): ren[i][x]=k
        ren[i][r0[i]]=u
    Xb=[[tuple(ren[i][r[i]] for i in range(3)) for r in c] for c in Xb]
    Eb={(i,j):dict((ren[i][x],ren[j][y]) for x,y in enumerate(p)) for (i,j),p in Eb.items()}
    Ta=td(u,4); tb=td(u+1,4); b0=tb[0]                            # last coordinate = class
    sw=[{b0[i]:u,u:b0[i]} for i in range(4)]
    Tb=[tuple(sw[i].get(x,x) for i,x in enumerate(b)) for b in tb]; assert (u,)*4 in Tb; Tb.remove((u,)*4)
    cls={}; E={k:[None]*n for k in Eb}; y=0
    for B in td(M,5):
        e=B[4]; f=lambda i,x:W(e) if x==u else pt(B[i],x)
        if B[3]!=y:
            for b in (Tb if e<w else Ta): cls.setdefault(f(3,b[3]),[]).append(tuple(f(i,b[i]) for i in range(3)))
        else:
            Ei,X=(Eb,Xb) if e<w else (Ea,Xa)
            for (i,j),p in Ei.items():
                for x in range(u+(e<w)): E[i,j][f(i,x)]=f(j,p[x])
            for k,c in enumerate(X):
                name=W(e) if e<w and k==len(X)-1 else pt(y,k)
                for r in c:
                    if not(e<w and r==(u,u,u)): cls.setdefault(name,[]).append(tuple(f(i,r[i]) for i in range(3)))
    if w:
        for b in td(w,4): cls.setdefault(W(b[3]),[]).append(tuple(W(x) for x in b[:3]))
    check(n,E,list(cls.values())); print('size',n,'= ',M,'*',u,'+',w,'ok')
for M,w in((4,0),(4,1),(4,3),(4,4),(5,5),(7,5),(7,7)): join(M,7,w)
join(5,8,4)
