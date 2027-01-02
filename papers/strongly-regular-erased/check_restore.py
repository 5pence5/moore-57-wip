"""Checks for 'Erased vertices of strongly regular graphs'. Standard library only.

1. The construction of Section 4 for some (d, q) with q prime: B is strongly regular with the
   parameters of A, agrees with A outside S, and no permutation of S takes A to B.
2. The numbers in the text, and that the bound of Theorem 1.1 stays below the sets of 2q vertices.
"""
from itertools import product


def holds(k, l, m, s):
    """Condition (1), doubled."""
    M = max(l, m)
    delta = 0 if (l, m) == (0, 1) else max(0, l + 2 - M)
    return 2 * M * (s + 2) + (2 - delta) * min(2 * l, max(s - 2, 0)) + 2 * delta * max(s - 1, 0) < 4 * k


def bound(k, l, m):
    s = 0
    while holds(k, l, m, s + 1):
        s += 1
    return s


def symplectic(d, q):
    pts = []
    for v in product(range(q), repeat=2 * d):
        nz = next((x for x in v if x), None)
        if nz == 1:
            pts.append(v)
    form = lambda u, v: sum(u[2*i]*v[2*i+1] - u[2*i+1]*v[2*i] for i in range(d)) % q
    n = len(pts)
    adj = [0] * n
    for i in range(n):
        for j in range(i):
            if form(pts[i], pts[j]) == 0:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return pts, adj, form


def params(adj):
    n = len(adj)
    ks = {a.bit_count() for a in adj}
    ls, ms = set(), set()
    for i in range(n):
        for j in range(i):
            (ls if adj[i] >> j & 1 else ms).add((adj[i] & adj[j]).bit_count())
    assert len(ks) == len(ls) == len(ms) == 1
    return n, ks.pop(), ls.pop(), ms.pop()


def line(u, v, q):
    out = set()
    for a, b in product(range(q), repeat=2):
        w = [(a * x + b * y) % q for x, y in zip(u, v)]
        nz = next((x for x in w if x), None)
        if nz:
            inv = pow(nz, -1, q)
            out.add(tuple(x * inv % q for x in w))
    return out


def check(d, q):
    pts, A, form = symplectic(d, q)
    idx = {p: i for i, p in enumerate(pts)}
    p = params(A)
    mu = (q ** (2 * d - 2) - 1) // (q - 1)
    assert p[1:] == (q * mu, mu - 2, mu)
    z = pts[0]
    H = line(z, next(u for u in pts if form(z, u)), q)
    K = line(z, next(u for u in pts if form(z, u) and u not in H), q)
    C1 = sum(1 << idx[u] for u in H if u != z)
    C2 = sum(1 << idx[u] for u in K if u != z)
    S = C1 | C2
    assert S.bit_count() == 2 * q
    B, moved = A[:], 0
    for u in range(len(pts)):
        if not S >> u & 1 and {A[u] & C1, A[u] & C2} in ({0, C1}, {0, C2}):
            B[u] ^= S
            moved += 1
            for w in range(len(pts)):
                if S >> w & 1:
                    B[w] ^= 1 << u
    assert moved and params(B) == p
    traces = lambda G: sorted(G[w] & ~S for w in range(len(pts)) if S >> w & 1)
    assert traces(A) != traces(B)
    b = bound(*p[1:])
    assert b < 2 * q
    print(f"d={d} q={q}: parameters {p}, {2*q} vertices fail, Theorem 1.1 gives {b}")


for d, q in ((2, 3), (2, 5), (3, 2), (3, 3)):
    check(d, q)

for q in (2, 3, 4, 5, 7, 8, 9, 11, 13, 16):
    for d in (3, 4, 5):
        mu = (q ** (2 * d - 2) - 1) // (q - 1)
        assert holds(q * mu, mu - 2, mu, 2 * q - 3)
assert bound(57, 0, 1) == 111 and bound(7, 0, 1) == 11 and bound(3, 0, 1) == 3
assert max(t for t in range(57) if t * t + 1 < 57) == 7
assert max(t for t in range(7) if t * t + 1 < 7) == 2
assert max(b for b in range(1, 57) if (b - 1) ** 2 < 57 - b) == 7 and 7 * 57 == 399
assert max(b for b in range(1, 57) if (b - 1) ** 2 <= 57 - b) == 8 and 8 * 57 == 456
for name, k, l, m in (("Clebsch", 5, 0, 2), ("Gewirtz", 10, 0, 2), ("M22", 16, 0, 4),
                      ("Higman-Sims", 22, 0, 6), ("Shrikhande", 6, 2, 2)):
    print(f"{name}: Theorem 1.1 gives {bound(k, l, m)}")
print("all checks passed")
