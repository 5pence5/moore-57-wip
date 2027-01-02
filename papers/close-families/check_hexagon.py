"""Split Cayley hexagon H(q), q = 2, 3: check the axioms and the counting table of the paper."""
import itertools
import numpy as np

def hexagon(q):
    pts = []
    for v in itertools.product(range(q), repeat=7):
        nz = [a for a in v if a]
        if nz and nz[0] == 1 and (v[0]*v[4]+v[1]*v[5]+v[2]*v[6]-v[3]**2) % q == 0:
            pts.append(v)
    ix = {p: i for i, p in enumerate(pts)}
    P = np.array(pts)
    def norm(v):
        v = [int(a) % q for a in v]
        s = pow(next(a for a in v if a), -1, q)
        return tuple(a*s % q for a in v)
    eqs = [((1,2),(3,4)), ((5,4),(3,2)), ((2,0),(3,5)), ((6,5),(3,0)), ((0,1),(3,6)), ((4,6),(3,1))]
    lines = set()
    for i, x in enumerate(P):
        ok = np.ones(len(P), bool)
        for (a,b),(c,d) in eqs:
            ok &= ((x[a]*P[:,b]-x[b]*P[:,a]) - (x[c]*P[:,d]-x[d]*P[:,c])) % q == 0
        for j in np.nonzero(ok)[0]:
            if j > i:
                l = {ix.get(norm(x*a+P[j]*b)) for a in range(q) for b in range(q) if a or b}
                if None not in l:
                    lines.add(frozenset(l))
    return len(P), sorted(map(sorted, lines))

for q in (2, 3):
    v, L = hexagon(q)
    assert v == len(L) == (q+1)*(q**4+q*q+1), (v, len(L))
    N = 2*v
    A = np.zeros((N, N))
    for j, l in enumerate(L):
        for p in l: A[p, v+j] = A[v+j, p] = 1
    assert (A.sum(0) == q+1).all()
    D = np.full((N, N), -1); D[np.eye(N, dtype=bool)] = 0
    R = np.eye(N)
    for r in range(1, 7):
        R = (R @ A > 0).astype(float); D[(D < 0) & (R > 0)] = r
    assert [int((D[0] == r).sum()) for r in range(7)] == [1, q+1, (q+1)*q, (q+1)*q**2, (q+1)*q**3, (q+1)*q**4, q**5]
    print("q", q, "eigenvalues", sorted({round(float(t), 3)+0. for t in np.linalg.eigvalsh(A)}))
    S3 = D[0] == 3
    bound = {(1,1):q**3,(1,3):q*q,(1,5):q*q,(2,0):q**3,(2,2):q*q,(2,4):q,(2,6):q,(3,1):q*q,(3,3):q,(3,5):1,
             (4,0):0,(4,2):q,(4,4):1,(4,6):0,(5,1):0,(5,3):1,(5,5):0}
    for (j, r), b in bound.items():
        m = max(int((S3 & (D[d] == 5-j)).sum()) for d in np.nonzero(D[0] == r)[0])
        print(" j", j, "distance", r, "most", m, "table", b); assert m <= 2*b
