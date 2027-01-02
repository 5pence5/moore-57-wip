from cls import *
import itertools
X=g6('L??E@agX?[J?d?');cX=canon(X)[0]
def near(a,x,y):
    if x==y or a[x]>>y&1 or a[x]&a[y]:return True
    return any(a[x]>>w&1 and a[w]&a[y] for w in range(len(a)))
def dele(a,S):
    k=[i for i in range(len(a)) if i not in S];return [sum(1<<p for p,j in enumerate(k) if a[i]>>j&1) for i in k]
pc=lambda x:bin(x).count('1')
def settled(a):
    n=len(a);r=[]
    for v in range(n):
        if pc(a[v])<=1 or (pc(a[v])==2 and all(near(a,v,w) for w in range(n))):
            if canon(dele(a,{v}))[0]!=cX:return 'put back'
    for s in range(n):
        for t in range(s):
            if a[s]>>t&1:
                f=lambda s,t:sum(pc(a[w])>2 for w in range(n) if a[s]>>w&1 and w!=t)
                if f(s,t)<=1 and f(t,s)<=1:return 'line'
    return None
S={}
for nb in [()]+[(i,) for i in range(13)]+[p for p in itertools.combinations(range(13),2)]:
    if len(nb)==2 and (X[nb[0]]>>nb[1]&1 or X[nb[0]]&X[nb[1]]):continue
    a=X+[0]
    for i in nb:a[i]|=1<<13;a[13]|=1<<i
    S[canon(a)[0]]=a
opn={k:v for k,v in S.items() if not settled(v)}
print(len(S),'extensions of X; not settled by rules:',len(opn))
O=[l.split()[0] for l in open('O.txt')];cO={canon(g6(s))[0]:s for s in O}
print('in O:',[to6(v) for k,v in opn.items() if k in cO])
irr={canon(g6(l.split()[0]))[0]:l.split()[0] for l in open('s3.14.txt')}
der=set()
for f in ('c14all.txt','miss14.txt','one14.txt'):
    for l in open(f):
        der.add(l.split()[0])
cd={canon(g6(s))[0] for s in der}
A=set(cO)|{k for k in opn if k not in cd}
print('irreducible listed',len(irr),'derived',len(cd&set(irr)),'undecided total',len(A))
for s in O:
    a=g6(s);print(s,'contains X' if canon(a)[0] in S else '',sum(map(pc,a))//2, settled(a))
for k in A-set(cO):print('extra',to6(opn[k]),[pc(opn[k][13])],sum(map(pc,opn[k]))//2)
