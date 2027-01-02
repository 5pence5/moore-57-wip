"""Compare the 13-vertex formulas at k = 7 with direct counts in the Hoffman-Singleton graph, for a
sample of graphs. Usage: hs_check13.py c13_7.pkl (from counts.py 13 7)"""
import pickle, sys, random, networkx as nx
k, free, out = pickle.load(open(sys.argv[1], 'rb'))
hs = nx.hoffman_singleton_graph(); V = list(hs); A = [sum(1 << V.index(w) for w in hs[v]) for v in V]; ALL = (1 << 50)-1
def count(H):                       # labelled induced copies with the first vertex fixed (the graph is vertex-transitive)
    n = len(H); o = [max(range(n), key=lambda v: bin(H[v]).count('1'))]
    while len(o) < n: o.append(max((v for v in range(n) if v not in o), key=lambda v: sum(H[v] >> u & 1 for u in o)))
    m = [0]*n
    def rec(d, used):
        c = ALL & ~used
        for i in range(d): c &= A[m[i]] if H[o[d]] >> o[i] & 1 else ~A[m[i]]
        if d == n-1: return bin(c).count('1')
        t = 0
        while c: b = c & -c; c ^= b; m[d] = b.bit_length()-1; t += rec(d+1, used | b)
        return t
    return 50*rec(1, 1)
f = {0: 1}; f.update({i+1: count(H) for i, H in enumerate(free)}); print('core counts at k = 7:', f)
E = lambda H: sum(bin(x).count('1') for x in H)//2
L = [t for t in out if len(t[0]) == 13 and E(t[0]) >= 17]; random.Random(1).shuffle(L); L = L[:int(sys.argv[2]) if len(sys.argv) > 2 else 120]
bad = sum(count(H) != sum(x*f[i] for i, x in z.items()) for H, z in L); print('compared', len(L), 'differ', bad); assert not bad
