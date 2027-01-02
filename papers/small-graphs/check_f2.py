"""Finite steps of Proposition 3.2. Needs NetworkX and SymPy."""
import itertools, networkx as nx
from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup
F2 = nx.Graph([(0,4),(0,7),(0,10),(1,5),(1,7),(1,8),(2,6),(2,8),(2,11),(3,7),(3,9),(3,11),(4,8),(4,9),(5,10),(5,11),(6,9),(6,10)])
assert nx.girth(F2) == 5 and set(dict(F2.degree()).values()) == {3}
# 1. pentagon t x y z s (branches D x y z E) with root, and the rotated path t y z x : F2 minus an edge
def rooted(missing):
    g = nx.Graph([('r', h) for h in 'xyz'])   # D, E hubs are not in the pattern
    g.add_edges_from([('x','x1'),('y','y1'),('z','z1'),('t','x1'),('x1','y1'),('y1','z1'),('z1','s'),('s','t')])
    g.add_edges_from([('y','y2'),('z','z2'),('x','x2'),('t','y2'),('y2','z2'),('z2','x2'),('x2','s')])
    g.remove_edge(*missing) if missing else None
    return g
assert nx.is_isomorphic(rooted(None), F2); assert len(rooted(None)) == 12
# 2. six pentagons on five branches: closed words at branch 0 form a group of order 120, and (032)^2 has order 5
def even(p): return sum(p[i] > p[j] for i in range(5) for j in range(i)) % 2 == 0
base = (0, 4, 1, 2, 3); cyc = set()
for q in itertools.permutations(range(5)):
    if even(q) and q[0] == 0: cyc.add(tuple(base[i] for i in q))
cyc = {min(tuple(s*(1 if d else 1) for s in (c[i:]+c[:i])[::1]) for i in range(5) for c in (w, w[::-1]) for d in (0,)) for w in cyc}
assert len(cyc) == 6
names = [(i, j) for i in range(1, 5) for j in range(i+1, 5)]      # tree = star at 0
R = free_group(','.join(f'g{i}{j}' for i, j in names)); G, gen = R[0], dict(zip(names, R[1:]))
def e(i, j): return G.identity if 0 in (i, j) else gen[i, j] if i < j else gen[j, i]**-1
def word(w):
    r = G.identity
    for a, b in zip(w, w[1:]): r *= e(a, b)
    return r
rel = [word(c+c[:1]) for c in cyc]; Gr = FpGroup(G, rel)
assert Gr.order() == 120
w = word((0,3,2,0,3,2,0)); C = Gr.coset_enumeration([w]); C.compress(); assert len(C.table) == 24
# 3. a hexagon 0 3 2 0 3 2 gives F2 minus an edge whose two missing ends lie in branch 3
E = [('q0','q3'),('q3','q2'),                       # q0 q3 q2 q0' q3' q2' is the hexagon
     ('q2','e4'),('e4','f1'),('f1',"q3'"),          # q2 -> q0' -> q3' replaced by q2 -> 4 -> 1 -> q3'
     ("q3'",'g4'),('g4','h1'),('h1','q0'),          # q3' -> q2' -> q0 replaced by q3' -> 4 -> 1 -> q0
     ('q0','p4'),('p4','s1'),('s1','q2'),           # the pentagon 0 3 2 1 4 on q0 q3 q2
     ('A4','e4'),('A4','g4'),('A4','p4'),('A1','f1'),('A1','h1'),('A1','s1')]
def iscls(w): return min((c[i:]+c[:i]) for i in range(5) for c in (w, w[::-1])) in cyc
assert iscls((2,0,3,1,4)) and iscls((3,2,0,1,4)) and iscls((0,3,2,1,4))
H = nx.Graph(E); assert len(H) == 12 and H.size() == 17 and nx.girth(H) == 5
def tight(g, a, b):      # every other nonadjacent pair is at distance <= 3, so no further edge is possible
    d = dict(nx.all_pairs_shortest_path_length(g))
    return all(d[u][v] <= 3 for u, v in itertools.combinations(g, 2) if {u, v} != {a, b})
assert tight(H, 'q3', "q3'") and tight(rooted(('x2', 's')), 'x2', 's')
H.add_edge('q3', "q3'"); assert nx.is_isomorphic(H, F2)
# 4. number of leaf pentagons at a root, k = 57
k = 57; T = k*(k-1)**2*(k-2)*(k-3)//10; assert T == 53089344 and T % 5 == 4
print('all finite steps hold; T mod 5 =', T % 5)
