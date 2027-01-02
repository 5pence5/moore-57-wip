"""Lists the overlaps for Theorem 1.3 of paper 23. Needs networkx.
Z = edge 0-1 and path 2-3-4. S = pentagon attached to Z so that Z+S is a Petersen graph minus two edges.
1. lists all ways two different S on the same Z can overlap, with all possible cross edges of girth >= 5;
2. checks that each union has a subgraph of minimum degree >= 3 except a few 2-degenerate ones, listed with 2v-e;
3. rooted orders for the near-Moore version."""
import itertools, networkx as nx, collections
Z=[(0,1),(2,3),(3,4)]
pats={}
for p in itertools.permutations(range(5)):
    ring={frozenset((p[i],p[(i+2)%5])) for i in range(5)}
    if all(frozenset(e) in ring for e in Z):
        S=frozenset(frozenset((p[i],p[(i+1)%5])) for i in range(5)); pats[S]=1    # name s_z = vertex of S attached to z
pats=list(pats); print('patterns',[sorted(map(sorted,S)) for S in pats])
# a copy is a map z -> s_z, edges by pattern
def G(pairs):
    g=nx.Graph(Z)
    for lab,S in pairs:
        g.add_edges_from((z,lab[z]) for z in range(5)); g.add_edges_from((lab[a],lab[b]) for a,b in map(tuple,S))
    return g
def ok(g): return nx.girth(g)>=5
for S in pats:
    g=G([(list(range(5,10)),S)]); assert len(g)==10 and g.size()==13 and ok(g)
    miss=[e for e in itertools.combinations(range(5),2) if not g.has_edge(*e)]
    assert any(nx.is_isomorphic(nx.Graph(list(g.edges)+[a,b]),nx.petersen_graph()) for a,b in itertools.combinations(miss,2))
A=list(range(5,10)); cores=[]; weak=collections.Counter(); weakg=[]; pet=0; total=0
for S1,S2 in itertools.product(pats,repeat=2):
    for B in itertools.product([None]+A,repeat=5):       # B[z] = vertex of first copy, or new
        u=[b for b in B if b is not None]
        if len(set(u))<len(u): continue
        lab=[b if b is not None else 10+z for z,b in enumerate(B)]
        g=G([(A,S1),(lab,S2)])
        if set(lab)==set(A) and S1==S2 and lab==A: continue
        # copies are vertex sets with induced structure: shared vertices must have the same neighbours in Z and among themselves
        g1=G([(A,S1)]); g2=G([(lab,S2)])
        V1=set(g1); V2=set(g2)
        if any(g1.has_edge(x,y)!=g2.has_edge(x,y) for x,y in itertools.combinations(V1&V2,2)): continue
        if V1==V2: raise SystemExit('same vertex set twice')
        if not ok(g): continue
        cr=[(x,y) for x in V1-V2 for y in V2-V1]
        def rec(i,h):
            global pet,total
            if i==len(cr):
                total+=1; c=nx.k_core(h,3)
                if len(c): cores.append((h.copy(),c.copy(),S1==S2)) 
                else: weak[len(h),h.size(),2*len(h)-h.size()]+=1; weakg.append(h.copy())
                return
            rec(i+1,h); h.add_edge(*cr[i])
            if ok(h): rec(i+1,h)
            h.remove_edge(*cr[i])
        rec(0,g)
print('unions',total,'with a dense part',collections.Counter((len(h),len(c)) for h,c,_ in cores),'without',dict(weak))
cls=[]
for h,c,_ in cores:
    for r in cls:
        if r[0].size()==c.size() and nx.is_isomorphic(r[0],c): r[1]+=1;break
    else: cls.append([c,1])
print('different dense graphs',len(cls),collections.Counter((len(c),c.size()) for c,_ in cls))

P=nx.petersen_graph()
for c,m in cls:
    sub=[]
    for name,T in(('Petersen',P),):
        if nx.algorithms.isomorphism.GraphMatcher(c,T).subgraph_is_monomorphic() if False else nx.algorithms.isomorphism.GraphMatcher(c,T).subgraph_is_isomorphic(): sub.append(name)
    # smallest min-degree-3 induced subgraph by vertex deletion + core
    best=len(c)
    for r in range(1,4):
        for X in itertools.combinations(c,r):
            d=nx.k_core(c.subgraph(set(c)-set(X)),3); 
            if len(d): best=min(best,len(d))
    L=nx.convert_node_labels_to_integers(c);print(sorted(L.edges));print(len(c),c.size(),'aut',sum(1 for _ in nx.algorithms.isomorphism.GraphMatcher(c,c).isomorphisms_iter()),'smallest dense part',best,sub,m)
# 3. near-Moore: build Z+S one vertex at a time; at each step with two back-neighbours u,w the earlier part, rooted at u,w, must be orderable with <=2 back-neighbours
def rootable(h,R):
    left=set(h)-set(R)
    while left:      # peel a vertex of degree <= 2 (roots stay)
        v=next((v for v in left if h.subgraph(left|set(R)).degree(v)<=2),None)
        if v is None: return False
        left.remove(v)
    return True
for S in pats:
    g=G([(A,S)]); best=None
    def go(order):
        h=g.subgraph(order)
        if len(order)==10: return order
        for v in g:
            if v in order: continue
            b=[x for x in g[v] if x in order]
            if not 1<=len(b)<=2: continue
            if len(b)==2 and not rootable(h,b): continue
            r=go(order+[v])
            if r: return r
    o=go([0]) ; print('order',o,'two-step',sum(len([x for x in g[v] if x in o[:i]])==2 for i,v in enumerate(o)))
for h in weakg[:4]: print('weak',sorted(h.edges))
