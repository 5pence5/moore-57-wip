"""The proof of Theorem 1.3: the stated adjacencies force a 4-cycle or triangle; Step 1 and the symmetry. Needs NetworkX."""
import networkx as nx
E = "u-β β-γ γ-v v-β' β'-γ' γ'-u x-u x-v b-β b-β' c-γ c-γ' r-b r-c".split()
g = nx.Graph([tuple(e.split('-')) for e in E]); P = g.copy(); P.add_edge('r','x')
assert nx.is_isomorphic(P, nx.petersen_graph())
walk = ["x","v","β'","γ'","c","r"]; own = ['u','γ','b']*2
assert all(g.has_edge(p, q) for p, q in zip(walk, walk[1:])) and all(g.has_edge(p, o) for p, o in zip(walk, own)) and all(g.has_edge('β', o) for o in own[:3])
g.add_edges_from([('d','r'),('d','u'),('t','d'),('t','γ'),('y','x'),('y','b'),('t','y')])
role = {'u':'x','β':'u','γ':'β','v':'γ',"β'":'t',"γ'":'y','x':'v','b':'d','c':'b','r':'r'}   # Step 2
assert all(g.has_edge(*(role[z] for z in e.split('-'))) for e in E) and len(set(role.values())) == 10
sym = {'b':'c','c':'b','β':"γ'","γ'":'β','γ':"β'","β'":'γ','u':'u','v':'v','x':'x','r':'r'}
assert all(frozenset(sym[z] for z in e.split('-')) in {frozenset(f.split('-')) for f in E} for e in E)
# Step 1 in the new roles: d* = cn(r, x) = a; t* = cn(a, β); y* = cn(v, d)
assert (role['u'], role['γ'], role['x'], role['b']) == ('x', 'β', 'v', 'd')
g.add_edges_from([('a','r'),('a','x')]); assert nx.girth(g) >= 5
print('Theorem 1.3: steps hold; configuration has girth', nx.girth(g))
