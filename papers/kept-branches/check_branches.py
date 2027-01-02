"""Checks for "How many branches determine a Moore graph".  Exact; standard library only; about a minute.

1. Symmetries of the kept part of the 50-vertex graph that fix the root, and how many extend (5, 4, 3 kept branches).
2. The two completions for 3 kept branches, and how their traces meet.
3. The pairs of erased vertices revealed by integer vectors.
4. The arithmetic of the plane pattern for 48 branches at degree 57.
"""
import itertools
from collections import Counter

V = [(s, i, j) for s in (0, 1) for i in range(5) for j in range(5)]


def adj(a, b):
    (s, i, j), (t, k, l) = a, b
    if s == t:
        return i == k and (j - l) % 5 in ((1, 4) if s == 0 else (2, 3))
    if s == 1:
        return adj(b, a)
    return l == (i * k + j) % 5


n = 50
N = [{b for b in range(n) if adj(V[a], V[b])} for a in range(n)]
assert all(len(x) == 7 for x in N)
assert all((b in N[a]) + len(N[a] & N[b]) == 1 for a in range(n) for b in range(n) if a != b)
P = sorted(N[0])


def kept(t):
    return [0] + P[:t] + [x for p in P[:t] for x in N[p] if x]


def symmetries(vs):
    """All symmetries of the induced graph on vs that fix vertex 0."""
    order, S = [0], set(vs)
    while len(order) < len(vs):
        order.append(max((v for v in vs if v not in order), key=lambda v: len(N[v] & set(order))))
    image, used, out = {}, set(), []

    def rec(i):
        if i == len(order):
            out.append(dict(image))
            return
        v = order[i]
        back = [u for u in order[:i] if u in N[v]]
        cand = {0} if i == 0 else (set.intersection(*[N[image[u]] for u in back]) & S if back else S) - used
        for w in cand:
            if len(N[w] & S) == len(N[v] & S) and len(N[w] & used) == len(back):
                image[v] = w
                used.add(w)
                rec(i + 1)
                used.discard(w)
                del image[v]

    rec(0)
    return out


def erased(t):
    return [[x for x in sorted(N[p]) if x] for p in P[t:]]


def extends(g, t):
    """g extends iff it permutes the traces and respects edges and branches of the erased leaves."""
    L = set(g) - {0} - set(P)
    br = erased(t)
    X = [(x, i) for i, b in enumerate(br) for x in b]
    where = {frozenset(N[x] & L): (x, i) for x, i in X}
    im = {}
    for x, i in X:
        y = where.get(frozenset(g[p] for p in N[x] & L))
        if y is None:
            return False
        im[x] = y
    return all((y in N[x]) == (im[y][0] in N[im[x][0]]) and (i == j) == (im[x][1] == im[y][1])
               for x, i in X for y, j in X)


for t, want in ((5, (240, 240)), (4, (144, 144)), (3, (288, 144))):
    A = symmetries(kept(t))
    got = (len(A), sum(extends(g, t) for g in A))
    print(t, "kept branches: symmetries, and those that extend:", got)
    assert got == want

# the two completions for three kept branches
L = set(kept(3)) - {0} - set(P)
br = erased(3)
true = [[frozenset(N[x] & L) for x in b] for b in br]
T = frozenset(sum(true, []))
comps = {frozenset(frozenset(g[p] for p in c) for c in T) for g in symmetries(kept(3))}
assert len(comps) == 2 and T in comps
other = next(c for c in comps if c != T)
assert not T & other
for c in other:
    sizes = sorted(tuple(sorted((len(c & x) for x in b), reverse=True)) for b in true)
    assert sizes == [(1, 1, 1, 0, 0, 0)] + [(2, 1, 0, 0, 0, 0)] * 3
print("3 kept branches: two completions, no common trace, overlaps as described")


def echelon(rows):
    rows, out = [r[:] for r in rows], []
    for c in range(len(rows[0])):
        while True:
            nz = [r for r in rows if r[c]]
            if len(nz) <= 1:
                break
            p = min(nz, key=lambda r: abs(r[c]))
            for r in rows:
                if r is not p and r[c]:
                    q = r[c] // p[c]
                    r[:] = [x - q * y for x, y in zip(r, p)]
        if nz:
            out.append((c, nz[0]))
            rows = [r for r in rows if r is not nz[0] and any(r)]
        if not rows:
            break
    return out


def member(B, v):
    for c, r in B:
        if v[c] % r[c]:
            return False
        q = v[c] // r[c]
        v = [x - q * y for x, y in zip(v, r)]
    return not any(v)


for t, want in ((5, 15), (4, 3), (3, 0)):
    X = erased(t)
    flat = sum(X, [])
    leaves = sorted(set(kept(t)) - {0} - set(P))
    B = echelon([[int(x in N[p]) for x in flat] for p in leaves])
    got = [sum(member(B, [(x == a) - (x == b) for x in flat]) for a, b in itertools.combinations(c, 2)) for c in X]
    print(t, "kept branches: pairs revealed in each erased branch:", got)
    assert got == [want] * len(X)

# degree 57, 48 kept branches
k, m, t = 57, 9, 48
plane = [7] * 48 + [6] * 8
assert sum(plane) + 48 == m * t == 432
assert sum(a * a for a in plane) + 48 == t * (t + m - 1) == 2688
outside = t * (k - 2)
covered = sum(t - a for a in plane)
assert (outside, covered, outside - covered) == (2640, 2304, 336)
misses = (k - 1) - t
assert misses == 8 and 336 * 7 * 6 == 14112 > 3080 == (m - 1) * (m - 2) * (misses ** 2 - m)
print("degree 57: 14112 > 3080, so the plane pattern does not occur with 48 branches")
print("all checks passed")
