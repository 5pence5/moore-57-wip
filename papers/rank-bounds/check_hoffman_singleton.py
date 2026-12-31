"""Exact test of the column argument on the Hoffman-Singleton graph over F_5.
There the fibres have 6 leaves, the balanced spaces have dimension 5 and
G = (matching array) - 2I plays the role of the Gram matrix, with G^2 = 0."""

from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise SystemExit("Run without -O. The checks use assertions.")

p = 5


def rank(M):
    M = [[x % p for x in r] for r in M]
    r = 0
    if not M:
        return 0
    for c in range(len(M[0])):
        k = next((i for i in range(r, len(M)) if M[i][c]), None)
        if k is None:
            continue
        M[r], M[k] = M[k], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [x * inv % p for x in M[r]]
        for i in range(r + 1, len(M)):
            if M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r


# Robertson's pentagons and pentagrams
adj = [set() for _ in range(50)]


def e(a, b):
    adj[a].add(b)
    adj[b].add(a)


for h in range(5):
    for j in range(5):
        e(5 * h + j, 5 * h + (j + 1) % 5)
        e(25 + 5 * h + j, 25 + 5 * h + (j + 2) % 5)
        for i in range(5):
            e(5 * h + j, 25 + 5 * i + (h * i + j) % 5)
assert all(len(a) == 7 for a in adj)
assert all(len(adj[a] & adj[b]) == (0 if b in adj[a] else 1) for a, b in combinations(range(50), 2))
root = 0
nb = sorted(adj[root])
fib = [sorted(adj[v] - {root}) for v in nb]
t = 7


def P(i, j):
    return [[1 if b in adj[a] else 0 for b in fib[j]] for a in fib[i]]


def balanced(M):  # e_a-e_0 bases on both sides, output read as differences
    return [[M[a][b] - M[a][0] - M[0][b] + M[0][0] for b in range(1, 6)] for a in range(1, 6)]


I6 = [[int(a == b) for b in range(6)] for a in range(6)]


# Work inside F_5^42: a_i(t) is the vector (G_{mi} t)_m of its restrictions, so
# a_i^* is reading coordinate block i and W is the column space of G.
def blk(m, i):
    return [[-2 * x for x in r] for r in I6] if m == i else P(m, i)


G = [[0] * 42 for _ in range(42)]
for m in range(7):
    for i in range(7):
        for a, r in enumerate(blk(m, i)):
            for b, x in enumerate(r):
                G[6 * m + a][6 * i + b] = x % p


def app(i, vec):  # a_i applied to block i of vec (balanced)
    return [sum(G[r][6 * i + b] * vec[6 * i + b] for b in range(6)) % p for r in range(42)]


gens = [
    [[(G[r][6 * i + b] - G[r][6 * i]) % p for r in range(42)] for b in range(1, 6)]
    for i in range(7)
]
W = []
for i in range(7):
    for v in gens[i]:
        if rank(W + [v]) > len(W):
            W.append(v)
w = len(W)
for v in W:  # sum of Q_i vanishes; Q_i = a_i a_i^*
    s = [0] * 42
    for i in range(7):
        s = [(x + y) % p for x, y in zip(s, app(i, v))]
    assert not any(s)


def nullspace(M, n):
    M = [r[:] for r in M]
    piv = []
    r = 0
    for c in range(n):
        k = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if k is None:
            continue
        M[r], M[k] = M[k], M[r]
        inv = pow(M[r][c], -1, p)
        M[r] = [x * inv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p:
                f = M[i][c]
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    out = []
    for c in range(n):
        if c in piv:
            continue
        v = [0] * n
        v[c] = 1
        for i, q in enumerate(piv):
            v[q] = -M[i][c] % p
        out.append(v)
    return out


perp = []
for i in range(7):
    ns = nullspace([[v[6 * i + b] for v in W] for b in range(6)], w)
    perp.append([[sum(c * v[r] for c, v in zip(n, W)) % p for r in range(42)] for n in ns])
    assert len(perp[i]) == w - 5


def cols(i):  # columns of H on U_i^perp, all 7 output slots
    out = []
    for x in perp[i]:
        col = []
        for m in range(7):
            if m == i:
                col += [0] * 42
            else:
                y = app(i, app(m, x))
                col += [(a - b) % p for a, b in zip(x, y)]
        out.append(col)
    return out


C = [cols(i) for i in range(7)]
f = {(): 0}
g = {(): 0}
for s in range(1, 8):
    for S in combinations(range(7), s):
        f[S] = rank([c for i in S for c in C[i]])
        g[S] = rank([v for i in S for v in gens[i]])


def rho(rows, cs):
    return rank([[x for m in rows for x in v[6 * m : 6 * m + 6]] for j in cs for v in gens[j]])


mean = lambda L: F(sum(L), len(L))
print(
    "w",
    w,
    "dim U_S by size",
    [str(mean([g[S] for S in combinations(range(7), s)])) for s in range(8)],
)
print("f(S) mean by size", [str(mean([f[S] for S in combinations(range(7), s)])) for s in range(8)])
n4 = n5 = tight = 0
for s in range(1, 8):
    for S in combinations(range(7), s):
        for i in S:
            T = tuple(j for j in S if j != i)
            h = f[S] - f[T]
            r = 5 - g[S] + g[T]
            out = [m for m in range(7) if m not in S]
            for l in range(len(out) + 1):
                for L in combinations(out, l):
                    L = (i,) + L
                    lo4 = w - 5 - g[T] + (rho(L, T) if T else 0) - l * r
                    lo5 = g[tuple(sorted(L))] - 5 - l * r
                    assert h >= lo4 and h >= lo5
                    n4 += 1
                    tight += h == max(lo4, lo5)
print("pointwise inequalities checked", 2 * n4, "cases where the better one is an equality", tight)
# Two-fibre component recursion, 6 labels: exact means against the recursion
c = F(6)
k = 1


def comps(i, j, K):
    par = list(range(12))

    def fd(x):
        while par[x] != x:
            x = par[x]
        return x

    for q in K:
        for z in range(6):
            a = next(a for a in range(6) if fib[i][a] in adj[fib[q][z]])
            b = next(b for b in range(6) if fib[j][b] in adj[fib[q][z]])
            par[fd(a)] = fd(6 + b)
    return len({fd(x) for x in range(12)})


for k in range(1, 4):
    v = mean(
        [
            comps(i, j, K)
            for i, j in combinations(range(7), 2)
            for K in combinations([q for q in range(7) if q not in (i, j)], k)
        ]
    )
    for i, j in combinations(range(7), 2):
        for K in combinations([q for q in range(7) if q not in (i, j)], k):
            assert rho((i, j), K) == 11 - comps(i, j, K)
    print("k", k, "mean components", v, "recursion bound", c)
    assert v <= c
    if k < 3:
        c = (F(5 - 2 * k) * c + 6) / (2 * (5 - k))
