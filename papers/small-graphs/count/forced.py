"""Which 2-degenerate graphs on <= 12 vertices have a positive count in every Moore graph of degree 57?
Exact integers. Uses only 0 <= p <= c-120 (Petersen; the parity theorem), 0 <= f1 <= c(k-4)+p, 0 <= f2 <= c(k-3).
These are themselves the non-negativity of four of the counts. A linear function on this polytope
is smallest at a vertex. Usage: forced.py c12.pkl (from counts.py 12 57)"""
import sys, pickle, itertools, collections
k, free, out = pickle.load(open(sys.argv[1], 'rb'))
c = (k*k+1)*k*(k-1)**2*(k-2)
def core(a):
    al = (1 << len(a))-1; ch = True
    while ch:
        ch = False
        for v in range(len(a)):
            if al >> v & 1 and bin(a[v] & al).count('1') < 3: al ^= 1 << v; ch = True
    return al
V = [(p, f1, f2) for p in (0, c-120) for f1 in (0, c*(k-4)+p) for f2 in (0, c*(k-3))]
tab = collections.Counter(); und = []; small = []
for a, z in out:
    if core(a): tab[len(a), 'has a subgraph of minimum degree >= 3'] += 1; continue
    lo = min(z.get(0, 0)+z.get(1, 0)*p+z.get(2, 0)*f1+z.get(3, 0)*f2 for p, f1, f2 in V)
    tab[len(a), 'forced' if lo > 0 else 'undecided'] += 1
    if lo <= 0: und.append((a, z))
for t in sorted(tab): print(*t, tab[t])
for a, z in und: print('undecided: order', len(a), 'edges', sum(bin(x).count('1') for x in a)//2, 'count =', z, '; c(k-3) =', c*(k-3), ' c(k-4) =', c*(k-4))
