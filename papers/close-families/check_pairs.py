"""Two nonisomorphic generalised quadrangles of order (q,q), q = 8 or 16, that differ in 2q^3 - 2q^2 incidences.

H = conic + nucleus, a hyperoval of PG(2,q). T2(H - P) and T2(H - R) are written on the same points and lines.
The script checks the quadrangle axioms, counts the lost incidences, and tells the two apart by the sizes of
the sets {x,y}^perp^perp.   python3 check_pairs.py 8
"""
import sys, itertools, numpy as np
q = int(sys.argv[1]) if len(sys.argv) > 1 else 8
e = q.bit_length() - 1
poly = {2: 7, 3: 11, 4: 19}[e]
def mul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        a <<= 1; b >>= 1
        if a & q: a ^= poly
    return r
M = [[mul(a, b) for b in range(q)] for a in range(q)]
inv = [0] + [next(b for b in range(q) if M[a][b] == 1) for a in range(1, q)]
def norm(v):
    c = next(x for x in v if x)
    return tuple(M[inv[c]][x] for x in v)
def dot(u, v):
    r = 0
    for a, b in zip(u, v): r ^= M[a][b]
    return r
def cross(u, v):
    return norm(tuple(M[u[i]][v[j]] ^ M[u[j]][v[i]] for i, j in ((1, 2), (2, 0), (0, 1))))
def line(p, d):
    return frozenset(tuple(a ^ M[t][b] for a, b in zip(p, d)) for t in range(q))
aff = list(itertools.product(range(q), repeat=3)); ai = {p: i for i, p in enumerate(aff)}
N = (0, 1, 0); R = (0, 0, 1)
H = [(1, t, M[t][t]) for t in range(q)] + [R, N]
common = [X for X in H if X not in (N, R)]
def dirlines(d): return sorted({line(p, d) for p in aff}, key=sorted)

# slots for the two structures: points = affine points, planes, (oo); lines = affine lines, points of the oval
def build(P, other):
    """T2(H - P); `other` is the removed point of the second structure."""
    w = cross(P, other)                       # the line P other at infinity
    planes = [(w, c) for c in range(q)] + [(cross(X, P), c) for X in common for c in range(q)]
    first = []
    for c in range(q):                        # lines of direction `other`, plane by plane
        first += [l for l in dirlines(other) if dot(w, min(l)) == c]
    L = [(l, X) for X in common for l in dirlines(X)] + [(l, other) for l in first]
    oval = common + [other]
    I = np.zeros((q**3 + len(planes) + 1, len(L) + q + 1), dtype=np.int32)
    for j, (l, X) in enumerate(L):
        for p in l: I[ai[p], j] = 1
        for i, (n, c) in enumerate(planes):
            if dot(n, X) == 0 and dot(n, min(l)) == c: I[q**3 + i, j] = 1
    for i, (n, c) in enumerate(planes):
        for j, X in enumerate(oval):
            if dot(n, X) == 0: I[q**3 + i, len(L) + j] = 1
    I[-1, len(L):] = 1
    return I
A, B = build(N, R), build(R, N)
v = (q + 1) * (q * q + 1)
for I in (A, B):
    assert I.shape == (v, v) and (I.sum(0) == q + 1).all() and (I.sum(1) == q + 1).all()
    G = I.astype(np.float32) @ I.T.astype(np.float32)
    C = G - (q + 1) * np.eye(v)
    assert C.max() == 1
    assert (G @ I.astype(np.float32) == 2 * q * I + 1).all()      # exactly one path of length three
lost = int((A & (1 - B)).sum())
print("q =", q, " lost incidences:", lost, " 2q^3-2q^2 =", 2 * q**3 - 2 * q**2)
assert lost == 2 * q**3 - 2 * q**2
def spans(I):
    J = I.astype(np.float32); C = J @ J.T > 0
    out = {}
    for x in (0, v - 1, q**3, q**3 + q):
        for y in range(0, v, 1 if q < 16 else 37):
            if not C[x, y]:
                s = int(C[np.flatnonzero(C[x] & C[y])].all(0).sum()); out[s] = out.get(s, 0) + 1
    return out
print("sizes of spans, conic:", spans(A), " pointed conic:", spans(B))
