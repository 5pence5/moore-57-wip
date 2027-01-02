"""A 7-regular graph on 120 vertices, girth 5, with 5-cycles covering every two-edge path exactly once.
Vertices: cosets in A7 of H = <x->x+1, x->2x> (order 21) acting on Z/7. Neighbours of Hg: Ht h g, t an involution
normalising <x->2x>, with t*(shift^k) of order 5 for some k. Everything is checked from the adjacency lists alone."""
from itertools import permutations, combinations
from collections import Counter
I=tuple(range(7)); mul=lambda p,q: tuple(q[p[i]] for i in range(7))   # first p then q
def inv(p):
    r=[0]*7
    for i,x in enumerate(p): r[x]=i
    return tuple(r)
def order(p):
    k,q=1,p
    while q!=I: q=mul(q,p);k+=1
    return k
even=lambda p: sum(p[i]>p[j] for i in range(7) for j in range(i+1,7))%2==0
A7=[p for p in permutations(range(7)) if even(p)]
H=[tuple((a*x+b)%7 for x in range(7)) for a in (1,2,4) for b in range(7)]
c=tuple(2*x%7 for x in range(7))
best=None
for t in A7:
    if order(t)!=2: continue
    d=mul(mul(t,c),t)
    if d not in (c,inv(c)): continue
    for k in range(1,7):
        g=mul(t,tuple((x+k)%7 for x in range(7)))
        if order(g)!=5: continue
        rep={}; cos=[]
        for p in A7:
            if p not in rep:
                for h in H: rep[mul(h,p)]=len(cos)
                cos.append(p)
        adj=[{rep[mul(mul(t,h),p)] for h in H} for p in cos]
        n=len(cos)
        if {len(a) for a in adj}!={7} or any(u not in adj[v] for u in range(n) for v in adj[u]): continue
        if any(u in adj[u] for u in range(n)): continue
        if any(len(adj[u]&adj[v])>(0 if v in adj[u] else 1) for u,v in combinations(range(n),2)): continue
        # connected
        seen={0}; st=[0]
        while st:
            for y in adj[st.pop()]:
                if y not in seen: seen.add(y); st.append(y)
        # orbit of the cycle i -> H g^i under right multiplication
        pw=[I]
        for _ in range(4): pw.append(mul(pw[-1],g))
        cyc={frozenset(rep[mul(q,p)] for q in pw) for p in A7}
        cnt=Counter(); ok=True
        for C in cyc:
            if len(C)!=5 or any(len(adj[v]&C)!=2 for v in C): ok=False;break
            for v in C: cnt[(v,frozenset(adj[v]&C))]+=1
        tot=0
        for u in range(n):
            for v in adj[u]:
                for w in adj[v]-{u}:
                    tot+=sum(1 for x in adj[w]-{v} for y in adj[x]&adj[u] if y not in(v,w))
        print("t",t,"k",k,"n",n,"connected",len(seen)==n,"chosen",len(cyc),"each path once",ok and len(cnt)==n*21 and set(cnt.values())=={1},"all 5-cycles",tot//10)
        if best is None: best=(t,k)
