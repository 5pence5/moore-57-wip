"""Tests the Lean definition `Regular` word for word on the incidence graph of W(q), q = 2, 3, 4.
It should hold for q even and not for q odd. Needs numpy. A few seconds."""
import itertools, numpy as np
def field(q):
    if q == 4:
        mul = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
        return (lambda a, b: a ^ b), (lambda a, b: mul[a][b]), (lambda a: a)
    return (lambda a, b: (a + b) % q), (lambda a, b: a * b % q), (lambda a: -a % q)
def W(q):
    add, mul, neg = field(q)
    P = [p for p in itertools.product(range(q), repeat=4) if any(p) and next(c for c in p if c) == 1]
    def form(x, y):
        r = 0
        for i, j in ((0, 1), (2, 3)): r = add(r, add(mul(x[i], y[j]), neg(mul(x[j], y[i]))))
        return r
    O = np.array([[form(x, y) == 0 for y in P] for x in P])
    L = {frozenset(np.nonzero(O[i] & O[j])[0]) & frozenset(np.nonzero(O[:, list(np.nonzero(O[i] & O[j])[0])].all(1))[0])
         for i in range(len(P)) for j in range(i) if O[i, j]}
    L = sorted(map(sorted, L)); v = len(P); A = np.zeros((2 * v, 2 * v), dtype=int)
    assert len(L) == v and all(len(l) == q + 1 for l in L)
    for k, l in enumerate(L): A[l, v + k] = A[v + k, l] = 1
    return A
for q in (2, 3, 4):
    A = W(q); n = len(A); Col = (A @ A) > 0                 # Col x y: some t is joined to both
    good = True
    for x in range(n):
        for y in range(n):
            if Col[x, y]: continue
            tr = np.nonzero(Col[x] & Col[y])[0]
            for u, v in itertools.permutations(tr, 2):
                ks = Col[u] & Col[v]
                if not Col[np.ix_(ks, tr)].all(): good = False
    print(f"W({q}): Regular = {good}"); assert good == (q % 2 == 0)
