"""Check the quinary formulas on the Hoffman–Singleton graph and the degree-57 constants.
Requires Python 3 and NumPy. Run with assertions enabled."""

from fractions import Fraction
from itertools import combinations, product
from math import ceil

import numpy as np

if not __debug__:
    raise SystemExit("Run without -O. The checks use assertions.")


def reduce5(mat):
    a = mat.copy() % 5
    piv = []
    for j in range(a.shape[1]):
        i = len(piv)
        hits = np.flatnonzero(a[i:, j])
        if not len(hits):
            continue
        l = i + hits[0]
        a[[i, l]] = a[[l, i]]
        a[i] = (a[i] * pow(int(a[i, j]), -1, 5)) % 5
        u = a[:, j].copy()
        u[i] = 0
        a = (a - u[:, None] * a[i]) % 5
        piv.append(j)
    return a, piv


def kernel(a):
    z, piv = reduce5(a)
    free = sorted(set(range(a.shape[1])) - set(piv))
    b = np.eye(a.shape[1], dtype=int)[:, free]
    b[piv] = -z[: len(piv), free] % 5
    assert not (a @ b % 5).any()
    return b


def rank(a):
    return len(reduce5(a)[1])


A = np.zeros((50, 50), dtype=np.int64)


def edge(i, j):
    A[i, j] = A[j, i] = 1


for i, j in product(range(5), repeat=2):
    edge(5 * i + j, 5 * i + (j + 1) % 5)
    edge(25 + 5 * i + j, 25 + 5 * i + (j + 2) % 5)
    for l in range(5):
        edge(5 * i + j, 25 + 5 * l + (i * l + j) % 5)
assert (A @ A + A == 6 * np.eye(50) + 1).all()
Id = np.eye(50, dtype=int)
B = (A - 2 * Id) % 5
r = rank(B)
v = 0
S = list(np.flatnonzero(A[v]))
star = [v] + S
fibres = [list(set(np.flatnonzero(A[i])) - {v}) for i in S]
l, t = np.where(np.triu(A))
M = Id[:, l] + Id[:, t]
E = Id[:, reduce5(B)[1]]
C = E @ kernel((B @ E)[star]) % 5
W = B @ C % 5
F = C.T @ B @ C % 5
assert r == 21 and rank(F) == 13
w = r - 8
one = B[:, 0]
Z = (one - Id[:, v]) % 5
U = [kernel(W[fib]) for fib in fibres]
pairs = list(combinations(S, 2))


# Represent each product by its two preimages under B. Compute the
# projection directly by inverting the full 175 by 175 edge Gram.
def blocks(data):
    x = np.asarray([a for a, b in data]).T
    y = np.asarray([b for a, b in data]).T
    return (x, y)


def gram(left, right):
    x, y = left
    z, q = right
    return ((x.T @ B @ z) * (y.T @ B @ q) + (x.T @ B @ q) * (y.T @ B @ z)) % 5


edgeblock = (Id[:, l], Id[:, t])
edgegram = gram(edgeblock, edgeblock)
assert not ((edgegram - M.T @ M + 2 * np.eye(175, dtype=int)) % 5).any()
ig, piv = reduce5(np.hstack([edgegram, np.eye(175, dtype=int)]))
assert len(piv) == 175 and piv[-1] == 174
ig = ig[:, 175:]


def G(left, right):
    return 2 * (gram(left, right) - gram(left, edgeblock) @ ig @ gram(edgeblock, right)) % 5


P = blocks([(Id[:, i], Id[:, j]) for i, j in pairs])
M0 = np.stack([Id[S, i] + Id[S, j] for i, j in pairs], axis=1)
assert np.array_equal(G(P, P), 4 * (np.eye(21, dtype=int) + M0.T @ M0 - 1) % 5)
assert rank(G(P, P)) == 21


def slot(e, X=C):
    return blocks([(e, x) for x in X.T])


z = slot(Z)
assert np.array_equal(G(z, z), 2 * F % 5)
assert not G(z, P).any()
mixed = [slot(Id[:, i], C @ u % 5) for i, u in zip(S, U)]
allrows = [slot(Id[:, i]) for i in star]
assert not any(G(p, q).any() for p in [P] for q in allrows)
assert not any(G(z, q).any() for q in mixed)
for i, q in enumerate(mixed):
    x = W @ U[i] % 5
    assert np.array_equal(G(allrows[0], q), 2 * F @ U[i] % 5)
    for m, row in enumerate(allrows[1:]):
        if m == i:
            expected = F @ U[i]
        else:
            Qmx = B[:, fibres[m]] @ x[fibres[m]] % 5
            expected = W[fibres[i]].T @ Qmx[fibres[i]] + 3 * W[fibres[m]].T @ x[fibres[m]]
        assert np.array_equal(G(row, q), expected % 5)
h = np.block([[G(p, q) for q in mixed] for p in allrows])
print(
    "Hoffman–Singleton: r",
    r,
    "pure rank",
    rank(G(P, P)),
    "shifted root",
    rank(G(z, z)),
    "mixed rank",
    rank(h),
    "residual dimension",
    r * (r + 1) // 2 - 175,
)
assert 21 + 13 + rank(h) <= 56
for r in range(430, 440):
    lower = ceil(Fraction(5356 + 29 * (r - 429), 3))
    upper = r * (r + 1) // 2 - 92625 - 1596 - (r - 58)
    print("Degree 57: r", r, "mixed lower", lower, "mixed upper", upper)
    assert (lower > upper) == (r <= 438)
