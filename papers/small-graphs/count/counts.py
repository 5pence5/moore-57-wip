"""Exact counts of every girth->=5 graph on <= M vertices in a Moore graph of degree k.
Each labelled induced count is an integer affine function of the counts of the graphs
of minimum degree >= 3 (order 10: Petersen; order 12: F1, F2). Output: pickle.
Usage: counts.py M k out.pkl. Needs pynauty, and nauty's geng on the path or named in the variable GENG."""
import sys, pickle
from graphs import *
M, k = int(sys.argv[1]), int(sys.argv[2]); n = k*k+1
z = {cert(()): {0: 1}}; free = []; out = []
for m, L in gen_all(M).items():
    for H in sorted(L, key=lambda a: -sum(map(popcount, a))):
        d = [popcount(x) for x in H]
        if min(d) >= 3:
            free.append(H); r = {len(free): 1}
        else:
            # delete v of degree d<=2; count pairs (embedding of H-v, outside vertex adjacent to N(v))
            v = max((u for u in range(m) if d[u] <= 2), key=lambda u: d[u])
            F, pos = remove_vertex(H, v); T = [pos[u] for u in range(m) if H[v] >> u & 1]
            c = n-m+1 if not T else k-popcount(F[T[0]]) if len(T) == 1 else 1
            r = {i: c*x for i, x in z[cert(F)].items()}; Tm = sum(1 << t for t in T)
            for S in admissible_sets(F, T):
                if S != Tm:
                    for i, x in z[cert(extend(F, S))].items(): r[i] = r.get(i, 0)-x
        z[cert(H)] = {i: x for i, x in r.items() if x}; out.append((H, z[cert(H)]))
pickle.dump((k, free, out), open(sys.argv[3], 'wb'))
print('graphs', len(out), 'of minimum degree >= 3:', [len(f) for f in free])
