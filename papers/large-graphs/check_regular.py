"""Build the regular graph of the paper for a prime q and check it from its edges.
Usage: python3 regular_graph.py q D c1 c2 ...   (parabolas y = x^2 + c, repeats allowed)
       python3 regular_graph.py table           (only counts points of parabolas on lines)"""
import sys, random
TABLE = {(53, 59): [12, 40], (89, 97): [37, 72, 6], (199, 211): [46, 42, 79, 152, 149, 3],
         (317, 331): [65, 288, 49, 3, 311, 278, 289, 66],
         (887, 907): [134, 182, 157, 391, 11, 214, 70, 327, 655, 5, 759, 54]}

def max_load(q, cs):
    """Largest number of parabola points, with repeats, on a line y = a x + b or x = a."""
    root = [0] * q
    for x in range(q): root[x * x % q] += 1
    # x^2 - a x + (c - b) = 0 has as many roots as z^2 = a^2/4 + b - c
    return max([len(cs)] + [sum(root[(e - c) % q] for c in cs) for e in range(q)])

def build(q, D, cs, seed=1):
    rnd = random.Random(seed)
    pts = [(x, y, 1) for x in range(q) for y in range(q)] + [(1, y, 0) for y in range(q)] + [(0, 1, 0)]
    w = dict.fromkeys(pts, 1)
    for c in cs:
        for x in range(q): w[x, (x * x + c) % q, 1] += 1
    V = [(p, i) for p in pts for i in range(w[p])]
    if len(V) * D % 2: V.remove(next(v for v in V if v[1]))
    ids = {}
    for j, (p, _) in enumerate(V): ids.setdefault(p, []).append(j)
    inv = [0] + [pow(a, -1, q) for a in range(1, q)]
    def line(a, b, c):
        if b: return [(x, -(a * x + c) * inv[b] % q, 1) for x in range(q)] + [(1, -a * inv[b] % q, 0)]
        if a: return [(-c * inv[a] % q, y, 1) for y in range(q)] + [(0, 1, 0)]
        return [(1, y, 0) for y in range(q)] + [(0, 1, 0)]
    A = [set() for _ in V]
    for p in pts:
        nb = {j for r in line(*p) if r != p for j in ids[r]}
        for i in ids[p]: A[i] = set(nb)
    assert max(map(len, A)) <= D
    F, S, switches = [], [v for v in range(len(V)) if len(A[v]) < D], 0
    def add(a, b): A[a].add(b); A[b].add(a); F.append((a, b))
    fails = 0
    while S:
        u, v = rnd.choice(S), rnd.choice(S)
        if len(A[u]) >= D or len(A[v]) >= D: S = [v for v in S if len(A[v]) < D]; continue
        if u != v and v not in A[u]: add(u, v); fails = 0; continue
        fails += 1
        if fails < 200: continue
        if u == v and len(A[u]) > D - 2:
            if len(S) == 1: raise RuntimeError("parity")
            continue
        k = rnd.randrange(len(F)); x, y = F[k]
        if x != u and x not in A[u] and y != v and y not in A[v]:
            F[k] = F[-1]; F.pop(); A[x].discard(y); A[y].discard(x); add(u, x); add(v, y); switches += 1
    return A, switches

def check(A, D):
    n = len(A)
    assert all(v not in A[v] and len(A[v]) == D and all(v in A[u] for u in A[v]) for v in range(n))
    return all(len({v}.union(A[v], *(A[u] for u in A[v]))) == n for v in range(n))

if sys.argv[1] == "table":
    for (q, D), cs in TABLE.items():
        print(q, D, "m =", len(cs), "load", max_load(q, cs), "allowed", D - q - 1, "order", q*q + q + 1 + q*len(cs), "Brown", q*q+q+1)
else:
    q, D = int(sys.argv[1]), int(sys.argv[2])
    A, s = build(q, D, [int(c) for c in sys.argv[3:]] or TABLE[q, D])
    print(f"q={q} D={D} vertices={len(A)} switches={s} regular of degree {D}, diameter two: {check(A, D)}")
