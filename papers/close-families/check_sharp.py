"""Tests the counts of the section on the constant for large quadrangles on real pairs of quadrangles: relabelled W(3), W(5), and the
close pair of check_pairs.py with q = 8. Needs numpy. A few seconds."""
import random, numpy as np, runpy, sys
from pathlib import Path
rng = random.Random(5)
from check_steps import quadrangle

def split(A):                                   # bipartite graph -> incidence matrix
    v = len(A) // 2; return A[:v, v:]

def test(A, B, name):
    v, q = len(A), int(A[0].sum()) - 1
    L = A & (1 - B); G = B & (1 - A); K = A & B; I = np.eye(v, dtype=int)
    P2 = (A @ A.T - (q + 1) * I); R2 = (A.T @ A - (q + 1) * I)      # distance two in A
    f = L.sum(1); g = L.sum(0); T = int(f.sum())
    # E2: pairs (lost (x,y), gained (p,w)) with x,p at distance two and y,w at distance two
    M = P2 @ L @ R2                              # M[p,w] = number of lost flags seen from (p,w)
    E2 = int((M * G).sum()); top = int((M * G).max()) if T else 0
    a = int((f * f).sum())
    b = int(((A @ L.T @ A) * G).sum())           # lost (x,y), gained (p,y'), x on y', p on y
    c = int((L.sum(1) @ A @ g))
    d = (q + 1) * a
    e1 = q * a + int(f @ B @ g)
    near = int(((L @ A.T) * (G @ B.T)).sum())    # x,p on a line y that x loses, and on a line y' of B that x gains
    lhs = q * q * T
    rhs = E2 + a + q * b + c + d + e1 + q * near
    assert lhs <= rhs and top <= q * q + 2 * q - 1 and b <= T
    cc = A.T @ B                                  # c(y,y')
    for y in range(v):
        for z in range(v):
            if y != z: assert cc[y, z] <= g[y] + 1
    return T, lhs, rhs, E2

for q in (3, 5):
    A = split(quadrangle(q)); v = len(A)
    for t in range(40):
        B = A.copy()
        m = rng.choice([2, 3, 5, v // 2, v]); s = rng.sample(range(v), m); r = s[:]; rng.shuffle(r)
        B = B.copy(); B[s] = A[r]
        if t % 2:
            s = rng.sample(range(v), m); r = s[:]; rng.shuffle(r); C = B.copy(); B[:, s] = C[:, r]
        for X, Y in ((A, B), (A.T, B.T)): out = test(X, Y, q)
    print(f"W({q}): all counts hold on 80 relabelled copies; last (T, needed, available, main term) = {out}")
sys.argv = [str(Path(__file__).with_name("check_pairs.py")), "8"]
ns = runpy.run_path(str(Path(__file__).with_name("check_pairs.py"))); A, B, q = ns["A"].astype(int), ns["B"].astype(int), 8
print("close pair, q = 8:", test(A, B, "pair"), test(A.T, B.T, "pair"))
f = (A & (1 - B)).sum(1); g = (A & (1 - B)).sum(0)
for name, h in (("points", f), ("lines", g)):
    print(name, {int(x): int((h == x).sum()) for x in np.unique(h)})
