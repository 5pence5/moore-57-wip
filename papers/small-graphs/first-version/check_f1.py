"""Finite steps of the first version's proof of Proposition 4.2, and its pairing statement in the Hoffman-Singleton graph. Needs NetworkX."""
import itertools, networkx as nx
F1 = nx.Graph([(0,5),(0,7),(0,8),(1,6),(1,7),(1,11),(2,6),(2,8),(2,10),(3,7),(3,9),(3,10),(4,8),(4,9),(4,11),(5,10),(5,11),(6,9)])
# x in A, u in D, v in E; b2 = nbr of u in B, c1 = nbr of v in C, b2 ~ c1; c2 = nbr of u in C, b1 = nbr of v in B; x2 = nbr of c2 in A
g = nx.Graph([('r','a'),('r','b'),('r','c'),('a','x'),('a','x2'),('b','b1'),('b','b2'),('c','c1'),('c','c2'),
              ('x','u'),('x','v'),('u','b2'),('b2','c1'),('c1','v'),('u','c2'),('v','b1'),('c2','x2')])
assert len(g) == 12 and g.size() == 17 and nx.girth(g) >= 5
d = dict(nx.all_pairs_shortest_path_length(g))
far = {frozenset(p) for p in itertools.combinations(g, 2) if d[p[0]][p[1]] > 3}
assert far == {frozenset(('b1','x2')), frozenset(('b1','c2'))}, far
h = g.copy(); h.add_edge('b1','x2'); assert nx.is_isomorphic(h, F1)
auts = list(nx.algorithms.isomorphism.GraphMatcher(h, h).isomorphisms_iter())
# the deleted edge is in the orbit of 0-7 or 0-5
iso = next(nx.algorithms.isomorphism.GraphMatcher(h, F1).isomorphisms_iter()); e = iso['b1'], iso['x2']
A1 = list(nx.algorithms.isomorphism.GraphMatcher(F1, F1).isomorphisms_iter())
orb = {tuple(sorted((p[e[0]], p[e[1]]))) for p in A1}; print('orbit of the deleted edge', sorted(orb)); assert (0,7) in orb or (0,5) in orb
# the other two-pentagon picture: b1 ~ c2 gives Petersen minus the edge r x
P = g.copy(); P.add_edge('b1','c2'); P.remove_nodes_from(['a','x2']); P.add_edge('r','x')
assert nx.is_isomorphic(P, nx.petersen_graph()); print('pictures hold')
# phi, theta are bijections as stated, in Hoffman-Singleton, for every r, x, D, E with r fixed
V = [(t,i,j) for t in (0,1) for i in range(5) for j in range(5)]; H = nx.Graph()
for i in range(5):
    for j in range(5):
        H.add_edge((0,i,j),(0,i,(j+1)%5)); H.add_edge((1,i,j),(1,i,(j+2)%5))
        for m in range(5): H.add_edge((0,i,j),(1,m,(i*m+j)%5))
r = V[0]; N = set(H[r]); cn = lambda a, b: next(iter(set(H[a]) & set(H[b])))
tot = 0
for A in N:
    for x in set(H[A])-{r}:
        for u, v in itertools.permutations(set(H[x])-{A}, 2):
            D, E = cn(u, r), cn(v, r); R = N-{A, D, E}
            phi = {B: cn(cn(cn(u, B), v), r) for B in R}; assert set(phi.values()) == R and all(phi[B] != B for B in R)
            al = lambda w, C: cn(cn(w, C), A); inv = {al(v, C): C for C in N-{A, E}}; th = {C: inv[al(u, C)] for C in N-{A, D}}
            assert set(th.values()) == N-{A, E}; S = {C for C in R if phi[phi[C]] == C}; tot += 1
            assert not S and th[E] == D and all(phi[th[C]] == C for C in R)
print('Hoffman-Singleton:', tot, 'charts agree')
