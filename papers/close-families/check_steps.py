"""Test the counting steps of the paper on relabelled small examples. Needs numpy. A few seconds."""
import itertools, random
import numpy as np
rng = random.Random(57)

def sym(N):                       # incidence matrix -> bipartite graph
    a, b = N.shape
    return np.block([[np.zeros((a, a), int), N], [N.T, np.zeros((b, b), int)]])

def quadrangle(q):                # W(q), q prime: totally isotropic lines of PG(3,q)
    P = [p for p in itertools.product(range(q), repeat=4) if any(p) and next(x for x in p if x) == 1]
    idx = {p: i for i, p in enumerate(P)}
    form = lambda a, b: (a[0]*b[1] - a[1]*b[0] + a[2]*b[3] - a[3]*b[2]) % q
    def norm(p):
        c = pow(next(x for x in p if x), -1, q); return tuple(x*c % q for x in p)
    L = set()
    for a, b in itertools.combinations(P, 2):
        if form(a, b) == 0:
            L.add(frozenset([idx[b]] + [idx[norm(tuple((x + t*y) % q for x, y in zip(a, b)))] for t in range(q)]))
    N = np.zeros((len(P), len(L)), int)
    for j, l in enumerate(L):
        for i in l: N[i, j] = 1
    return sym(N)

def cyclic(v, D):                 # symmetric design from a difference set
    return sym(np.array([[int((j - i) % v in D) for j in range(v)] for i in range(v)]))

def graph(n, adj): return np.array([[int(i != j and adj(i, j)) for j in range(n)] for i in range(n)])

def copies(A, parts, trials):
    n = len(A)
    for t in range(trials):
        p = np.arange(n)
        for lo, hi in parts:
            m = rng.randrange(2, hi - lo + 1) if t % 2 else rng.randrange(2, min(6, hi - lo) + 1)
            s = rng.sample(range(lo, hi), m); r = s[:]; rng.shuffle(r); p[s] = r
        yield A[np.ix_(p, p)]

def flow_small(name, A, parts, trials=60):
    k = A[0].sum(); C = A @ A; np.fill_diagonal(C, 0); m = C.max(); gap = 10**9
    for B in copies(A, parts, trials):
        f = (A * (1 - B)).sum(1)
        gap = min(gap, (A @ f - f*(k - 1) + m*f*f + 2*m*f).min())
    assert gap >= 0; print(f"{name}: k={k}, m={m}, flow inequality holds, least slack {gap}")

def flow_quad(q, trials=60):
    A = quadrangle(q); n = len(A); v = n // 2; I = np.eye(n, dtype=int)
    assert v == (q+1)*(q*q+1) and set(A.sum(1)) == {q+1}
    ev = np.linalg.eigvalsh(A); assert abs(sorted(abs(ev))[-3] - (2*q)**.5) < 1e-8
    A2 = A @ A - (q+1)*I; gap = gap2 = 10**9
    for B in copies(A, [(0, v), (v, n)], trials):
        f = (A * (1 - B)).sum(1); M = q*(A @ f) + A2 @ f
        gap = min(gap, (M - f*(q*q - q*f - 1)).min())
        S = f.sum(); gap2 = min(gap2, q*S*S/(q*q+1) + (q*(2*q)**.5 + q)*(f*f).sum() - (f*M).sum())
        # unshared pairs of lines at a point x (step 4)
        for x in rng.sample(range(n), 4):
            Y = np.flatnonzero(A[x]); CB = B @ B
            for y1, y2 in itertools.permutations(Y, 2):
                if CB[y1, y2]: continue
                good = 0
                for p in np.flatnonzero(A[y1] & B[y1]):
                    if p == x: continue
                    us = [(u, l) for u in np.flatnonzero(B[y2]) for l in np.flatnonzero(B[p] & B[u])]
                    assert len(us) == 1
                    u, l = us[0]
                    if A[y2, u] and u != x:
                        good += 1; assert not (A[p, l] and A[u, l])
                assert good >= q - f[y1] - f[y2] - 1
    assert gap >= 0 and gap2 >= -1e-6
    print(f"W({q}): v={v}, flow, eigenvalue and pair steps hold, least flow slack {gap}")

flow_small("plane of order 5", cyclic(31, {1, 5, 11, 24, 25, 27}), [(0, 31), (31, 62)])
flow_small("biplane (11,5,2)", cyclic(11, {1, 3, 4, 5, 9}), [(0, 11), (11, 22)])
flow_small("biplane (37,9,2)", cyclic(37, {1, 7, 9, 10, 12, 16, 26, 33, 34}), [(0, 37), (37, 74)])
flow_small("rook graph 4x4", graph(16, lambda i, j: i//4 == j//4 or i % 4 == j % 4), [(0, 16)])
flow_small("Clebsch (16,5,0,2)", graph(16, lambda i, j: bin(i ^ j).count("1") in (1, 4)), [(0, 16)])
flow_quad(2); flow_quad(3); flow_quad(5, 12)

# Where closeness fails: turning a 2x2 subsquare of the cyclic Latin square of even order n.
for n in (8, 12, 16):
    L = [[(i + j) % n for j in range(n)] for i in range(n)]
    K = [r[:] for r in L]; h = n // 2
    for i in (0, h):
        for j in (0, h): K[i][j] = (K[i][j] + h) % n
    def lg(X):
        c = [(i, j, X[i][j]) for i in range(n) for j in range(n)]
        return graph(n*n, lambda a, b: sum(s == t for s, t in zip(c[a], c[b])) == 1)
    def cycles(X, a, b):          # cycle lengths of the permutation taking row a to row b
        g = dict(zip(X[a], X[b])); out = []
        while g:
            x = next(iter(g)); c = 0
            while x in g: x = g.pop(x); c += 1
            out.append(c)
        return sorted(out)
    G, H = lg(L), lg(K); k = G[0].sum(); lam = (G @ G)[G == 1].min(); mu = 6
    for X in (G, H): assert (X @ X == lam*X + mu*(1 - X - np.eye(n*n, dtype=int)) + k*np.eye(n*n, dtype=int)).all()
    e = (G*(1 - H)).sum() // 2
    assert e == 2*(k - lam - 1) == 4*(n - 2) 
    assert all(len(set(cycles(L, a, b))) == 1 for a in range(n) for b in range(n))
    assert cycles(K, 0, 2) == [n//4, n//4, n//2]
    print(f"Latin square graph n={n}: two nonisomorphic graphs differ in {e} = 2(k-lambda-1) edges")
