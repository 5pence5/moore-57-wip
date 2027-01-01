#!/usr/bin/env python3
"""Exact checks for "Planar graphs recognise the Desarguesian planes". Standard library only.

  python3 check_planar.py          everything below (about a minute and a half)
  python3 check_planar.py --write  also writes the three planes as text files for count_closed.cpp

1. Reduces the chamfered cube, with exact polynomials in n.
2. Finds hom(D) - inj(D) by inclusion-exclusion over 14 pairs.
3. Counts homomorphisms directly in small planes, without the reduction rules.
4. Checks that planes9.json holds three planes of order 9.
"""
import itertools, json, os, sys
from collections import defaultdict
sys.setrecursionlimit(20000)
HERE = os.path.dirname(os.path.abspath(__file__))

def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)
    print("ok  ", what)

# ---- coloured bipartite graphs: vertices ('p', name) and ('l', name); adj = {v: set}
def graph(edges):
    A = defaultdict(set)
    for p, l in edges:
        A["p", p].add(("l", l)); A["l", l].add(("p", p))
    return dict(A)

def merge(A, a, b):
    A = {v: set(s) for v, s in A.items()}
    for w in A.pop(b):
        A[w].discard(b); A[w].add(a); A[a].add(w)
    return A

def isomorphic(A, B):
    """Graph isomorphism by backtracking (colours ignored); enough for small connected graphs."""
    if sorted(map(len, A.values())) != sorted(map(len, B.values())): return False
    first = next(iter(A)); order = [first]; seen = {first}
    for v in order:
        for w in sorted(A[v]):
            if w not in seen: seen.add(w); order.append(w)
    if len(order) != len(A): return False
    f, used = {}, set()
    def go(i):
        if i == len(order): return True
        v = order[i]; known = [f[w] for w in A[v] if w in f]
        for x in (B[known[0]] if known else B):
            if x in used or len(B[x]) != len(A[v]) or any(k not in B[x] for k in known): continue
            f[v] = x; used.add(x)
            if go(i + 1): return True
            del f[v]; used.discard(x)
        return False
    return go(0)

# ---- polynomials in n as {degree: coefficient}; a result is {core index or None: polynomial}
cores, memo = [], {}
def accumulate(R, S, mul):
    for k, p in S.items():
        q = R.setdefault(k, defaultdict(int))
        for i, a in p.items():
            for j, b in mul.items(): q[i + j] += a * b
def clean(R):
    R = {k: {i: a for i, a in p.items() if a} for k, p in R.items()}
    return {k: p for k, p in R.items() if p}

def hom(A):
    key = frozenset((v, frozenset(s)) for v, s in A.items())
    if key in memo: return memo[key]
    R = {}
    if not A:
        R = {None: {0: 1}}
    else:
        v = min(A, key=lambda v: (len(A[v]), v)); d = len(A[v])
        if d <= 2:
            B = {w: s - {v} for w, s in A.items() if w != v}
            if d == 0: accumulate(R, hom(B), {0: 1, 1: 1, 2: 1})
            elif d == 1: accumulate(R, hom(B), {0: 1, 1: 1})
            else:
                a, b = sorted(A[v])
                accumulate(R, hom(B), {0: 1}); accumulate(R, hom(merge(B, a, b)), {1: 1})
        else:
            for x, y in itertools.combinations(sorted(A), 2):
                if x[0] == y[0] and len(A[x] & A[y]) > 1:
                    l, m = sorted(A[x] & A[y])[:2]; X = merge(A, x, y)
                    accumulate(R, hom(X), {0: 1}); accumulate(R, hom(merge(A, l, m)), {0: 1})
                    accumulate(R, hom(merge(X, l, m)), {0: -1}); break
            else:
                for i, C in enumerate(cores):
                    if isomorphic(A, C): break
                else:
                    i = len(cores); cores.append(A)
                R = {i: {0: 1}}
    memo[key] = clean(R); return memo[key]

def value(p, n): return sum(a * n ** i for i, a in p.items())

# ---- the two graphs
cube = list(itertools.product((0, 1), repeat=3))
E = []
for v in cube:
    for i in range(3):
        E.append((("v",) + v, ("f", i, v[i]) + v))
        for j in range(3):
            if j != i:
                w = tuple(x ^ (t == j) for t, x in enumerate(v)); E.append((("f", i, v[i]) + v, ("f", i, v[i]) + w))
colour = lambda x: sum(x[-3:]) % 2 if x[0] == "v" else 1 - sum(x[-3:]) % 2
CC = graph([(a, b) if colour(a) == 0 else (b, a) for a, b in E])
DES = graph([(p, t) for t in itertools.combinations(range(5), 3) for p in itertools.combinations(t, 2)])
edges = lambda A: sum(map(len, A.values())) // 2
need(len(CC) == 32 and edges(CC) == 48 and all(len(s) == 3 for s in CC.values()), "chamfered cube: 32 vertices, 48 edges, 3-regular")

U1 = {18: 2, 17: 82, 16: 1878, 15: 28604, 14: 234560, 13: 1008188, 12: 2544442, 11: 4233350, 10: 4972570, 9: 4261418,
      8: 2714562, 7: 1303640, 6: 473934, 5: 129066, 4: 25632, 3: 3520, 2: 300, 1: 12}
U2 = {12: 2, 11: 47, 10: 527, 9: 2640, 8: 6725, 7: 10334, 6: 10489, 5: 7134, 4: 3205, 3: 954, 2: 180, 1: 20, 0: 1}
def M(n): return (n*n + n + 1) * (n + 1) * n**3 * (n - 1)**2 * (n - 2) * (n*n - 2*n + 2)

r = hom(CC)
need(set(r) == {None, 0} and len(cores) == 1 and isomorphic(cores[0], DES) and r[0] == {0: 1}, "hom(CC) = u1(n) + 1 * hom(D), D the Desargues graph")
need(r[None] == U1, "u1(n) is the polynomial printed in the paper")

# ---- 14 pairs: O = 34, A_i = i3, B_i = i4, m_i = i34, sides a_k = {i,j,3}, b_k = {i,j,4}
P = lambda a, b: ("p", (a, b)); L = lambda *t: ("l", tuple(sorted(t))); O = P(3, 4)
pairs = [(L(i, 3, 4), L(j, 3, 4)) for i, j in ((0, 1), (0, 2), (1, 2))]
pairs += [q for i in range(3) for q in ((P(i, 3), O), (P(i, 4), O), (P(i, 3), P(i, 4)))]
pairs += [(L(0, 1, 3), L(0, 2, 3)), (L(0, 1, 4), L(0, 2, 4))]
need(len(pairs) == 14, "fourteen pairs")
coef = defaultdict(int)
for mask in range(1, 1 << 14):
    par = {v: v for v in DES}
    def find(v):
        while par[v] != v: v = par[v]
        return v
    for i in range(14):
        if mask >> i & 1:
            a, b = find(pairs[i][0]), find(pairs[i][1])
            if a != b: par[max(a, b)] = min(a, b)
    Q = defaultdict(set)
    for v in DES:
        for w in DES[v]: Q[find(v)].add(find(w))
    coef[frozenset((v, frozenset(s)) for v, s in Q.items())] -= (-1) ** bin(mask).count("1")
total = {}
for k, c in coef.items():
    if c: accumulate(total, hom({v: set(s) for v, s in k}), {0: c})
need(len(cores) == 1, "no further irreducible graph appears in any of the quotients")
need(clean(total) == {None: U2}, "hom(D) - inj(D) = u2(n), the polynomial printed in the paper")

# ---- direct counts (no reduction rules): sum over images, one vertex at a time
def plane(D, v):
    return [[(j - i) % v in D for j in range(v)] for i in range(v)]
def direct(A, N):
    v = len(N); nb = {"p": [[j for j in range(v) if N[i][j]] for i in range(v)], "l": [[i for i in range(v) if N[i][j]] for j in range(v)]}
    sets = {c: [set(x) for x in nb[c]] for c in nb}
    best = None
    for s in A:                       # greedy order with a small frontier
        seq, S, cost = [s], {s}, 0
        fr = lambda S: [x for x in S if A[x] - S]
        while len(S) < len(A):
            x = min((x for x in A if x not in S and A[x] & S), key=lambda x: (len(fr(S | {x})), x))
            S.add(x); seq.append(x); cost += v ** len(fr(S))
        if best is None or cost < best[0]: best = (cost, seq)
    seq = best[1]; pos = {x: i for i, x in enumerate(seq)}
    state, front = {(): 1}, []
    for i, x in enumerate(seq):
        prev = [front.index(y) for y in A[x] if pos[y] < i]; cols = [front[j][0] for j in prev]
        keep = [j for j, y in enumerate(front) if any(pos[z] > i for z in A[y])]; stay = any(pos[z] > i for z in A[x])
        new = defaultdict(int)
        for st, c in state.items():
            if prev:
                cand = sets[cols[0]][st[prev[0]]]
                for j, cc in zip(prev[1:], cols[1:]): cand = cand & sets[cc][st[j]]
            else: cand = range(v)
            base = tuple(st[j] for j in keep)
            for z in cand: new[base + (z,) if stay else base] += c
        state, front = new, [front[j] for j in keep] + ([x] if stay else [])
    return state[()]
F2, F3 = plane({0, 1, 3}, 7), plane({0, 1, 3, 9}, 13)
for n, N in ((2, F2), (3, F3)):
    need(direct(DES, N) == value(U2, n) + M(n), f"direct count of hom(D) at order {n}: {value(U2, n) + M(n)}")
need(direct(CC, F2) == value(U1, 2) + value(U2, 2) + M(2), f"direct count of hom(CC) at order 2: {value(U1, 2) + value(U2, 2) + M(2)}")

# ---- planes of order 9
planes = json.load(open(os.path.join(HERE, "planes9.json")))
for name, lines in planes.items():
    good = len(lines) == 91 and all(len(set(l)) == 10 for l in lines) and len({p for l in lines for p in itertools.combinations(sorted(l), 2)}) == 91 * 90 // 2
    need(good, f"{name}: a projective plane of order 9")
    if "--write" in sys.argv:
        with open(os.path.join(HERE, name + ".txt"), "w") as f:
            f.write("91\n"); S = [set(l) for l in lines]
            for i in range(91): f.write(" ".join("1" if i in s else "0" for s in S) + "\n")
need(6 * 91 * 35380800 == M(9), "M(9) agrees with 35,380,800 near-configurations at each centre")
print("All checks passed. For the order-9 counts, use --write, then: g++ -O3 -o count_closed count_closed.cpp && ./count_closed hall.txt")
