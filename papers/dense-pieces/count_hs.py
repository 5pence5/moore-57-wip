"""Direct count in the Hoffman-Singleton graph: N(Z) for all Z on one edge (the graph is edge-transitive)."""
import networkx as nx, collections
G=nx.hoffman_singleton_graph(); A={v:set(G[v]) for v in G}
cn=lambda x,y:next(iter(A[x]&A[y]))
a=0;b=next(iter(G[0])); n=k=0; H=collections.Counter(); dist=[]; weak=0
pats=[((0,2),(0,3),(1,3),(1,4),(2,4)),((0,3),(0,4),(1,2),(1,3),(2,4))]
far=set(G)-A[a]-A[b]
for d in far:
    for c in A[d]&far:
        for e in A[d]&far-{c}:
            z=(a,b,c,d,e); S=[]
            for P in pats:
                nb={i:[j for x in P if i in x for j in x if j!=i] for i in range(5)}
                order=[0]; 
                while len(order)<5: order.append(next(j for j in nb[order[-1]] if j not in order))
                for s0 in A[z[0]]-set(z):
                    s={0:s0};ok=True
                    for p,q in zip(order,order[1:]):
                        if z[q]==s[p] or z[q] in A[s[p]]: ok=False;break
                        s[q]=cn(s[p],z[q])
                        if s[q] in z: ok=False;break
                    if ok and s[order[-1]] in A[s0] and len(set(s.values()))==5: S.append(s)
            H[len(S)]+=1
            for s in S:
                for t in S:
                    if s is not t and len(nx.k_core(G.subgraph(set(z)|set(s.values())|set(t.values())),3))==0: weak+=1
c=63000;p=63000;k=7
Z=sum(H.values())*350; print('N distribution',dict(H),'#Z',Z,c*(k-3),'sum N',350*sum(i*x for i,x in H.items()),2*c*(k-4)+2*p,'weak pairs',weak*350,2*c-2*p)
