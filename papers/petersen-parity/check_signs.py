"""Finite checks of the sign identities and arithmetic in petersen-parity.tex.

Standard library only.  Written from the paper's statements, not from earlier
project code.  Graphs: Petersen (k=3) and Hoffman-Singleton (k=7).  Every
neighbourhood gets a random order, so frame-independence is tested too.
These checks calibrate the identities; they prove nothing about degree 57.
"""

import itertools
import random
import sys
from math import comb

if sys.flags.optimize:
    sys.exit("run without -O: the checks are assertions")


def prod(it):
    r = 1
    for x in it:
        r *= x
    return r


def sign(seq):
    seq, s = list(seq), 1
    for i in range(len(seq)):
        while seq[i] != i:
            j = seq[i]
            seq[i], seq[j] = seq[j], seq[i]
            s = -s
    return s


def petersen():
    V = list(itertools.combinations(range(5), 2))
    return [{j for j, b in enumerate(V) if not set(a) & set(b)} for a in V]


def hoffman_singleton():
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
    return adj


def check(adj, name, seed):
    rng = random.Random(seed)
    n, k = len(adj), len(adj[0])
    m = k - 1
    eps = (-1) ** (m // 2)
    assert n == k * k + 1 and all(len(a) == k for a in adj)
    cn = {}
    for p in range(n):
        for q in range(n):
            if p != q:
                c = adj[p] & adj[q]
                assert len(c) == (0 if q in adj[p] else 1)
                if c:
                    cn[p, q] = next(iter(c))
    order = [rng.sample(sorted(a), k) for a in adj]
    pos = [{v: i for i, v in enumerate(o)} for o in order]

    def beta(p, q, x):  # N(p) -> N(q)
        return x if x in adj[q] else cn[x, q]

    b = {(p, q): sign([pos[q][beta(p, q, x)] for x in order[p]]) for p, q in cn}
    assert all(b[p, q] == b[q, p] for p, q in b)
    # every claw return is a fixed-point-free involution
    for w in range(n):
        for p, q, s in itertools.combinations(sorted(adj[w]), 3):
            f = {x: beta(s, p, beta(q, s, beta(p, q, x))) for x in adj[p]}
            assert f[w] == w and all(f[x] != x and f[f[x]] == x for x in f if x != w)
            assert b[p, q] * b[q, s] * b[s, p] == eps
    # local factorisation b(p,q) = eps g_w(p) g_w(q)
    g = []
    for w in range(n):
        g.append({p: prod(b[p, x] for x in adj[w] if x != p) for p in adj[w]})
        for p, q in itertools.combinations(adj[w], 2):
            assert b[p, q] == eps * g[w][p] * g[w][q]
    c = lambda u, v: g[u][v] * g[v][u]
    # pentagram return = one transposition; product of c on a pentagon = -eps
    pent = 0
    for r in range(n):
        for a, bb in itertools.permutations(sorted(adj[r]), 2):
            for u in adj[a] - {r}:
                v = beta(a, bb, u)
                path = [r, u, bb, a, v, r]
                f = {}
                for x in adj[r]:
                    y = x
                    for s, t in itertools.pairwise(path):
                        y = beta(s, t, y)
                    f[x] = y
                assert f[a] == bb and f[bb] == a and all(f[x] == x for x in f if x not in (a, bb))
                assert c(r, a) * c(a, u) * c(u, v) * c(v, bb) * c(bb, r) == -eps
                pent += 1
    # one-factorisations: tau = c_m prod pf, reciprocity, and tau as transports
    cm = (-1) ** (m // 2 + comb(m, 4))
    for r in range(n):
        for i in sorted(adj[r]):
            X = sorted(adj[i] - {r})
            ix = {x: t for t, x in enumerate(X)}
            total = 1
            for j in adj[r] - {i}:
                cols = sorted(adj[r] - {i, j})
                L = [[0] * m for _ in X]
                pf = 1
                for t, l in enumerate(cols, 1):
                    M = {x: beta(l, i, beta(j, l, beta(i, j, x))) for x in X}
                    assert all(M[M[x]] == x != M[x] for x in X)
                    for x in X:
                        L[ix[x]][ix[M[x]]] = t
                    pf *= sign([ix[z] for x in X if x < M[x] for z in (x, M[x])])
                assert all(sorted(row) == list(range(m)) for row in L)
                tau = prod(sign(row) for row in L)
                assert tau == cm * pf
                assert tau == prod(b[i, y] * b[r, y] for y in adj[j] - {r})
                total *= tau
            assert total == 1
    # c is a coboundary: c(u,v) = q_u q_v
    q = [prod(b[v, z] for z in range(n) if z != v and z not in adj[v]) for v in range(n)]
    assert all(c(u, v) == q[u] * q[v] for u in range(n) for v in adj[u])
    print(
        f"{name}: k={k}, eps={eps:+d}, {pent} rooted oriented pentagons, all identities hold (seed {seed})"
    )


def factorisations(m):
    pts = range(m)

    def matchings(left):
        if not left:
            yield ()
            return
        a = min(left)
        for z in sorted(left - {a}):
            for rest in matchings(left - {a, z}):
                yield ((a, z),) + rest

    allm = list(matchings(frozenset(pts)))

    def rec(used, F):
        if len(F) == m - 1:
            yield F
            return
        z = min(y for y in range(1, m) if (0, y) not in used)
        for M in allm:
            if M[0] == (0, z) and not used & set(M):
                yield from rec(used | set(M), F + [M])

    yield from rec(frozenset(), [])


def pfaffian_lemma(m):
    cm = (-1) ** (m // 2 + comb(m, 4))
    count = 0
    taus = set()
    for F in factorisations(m):
        L = [[0] * m for _ in range(m)]
        for t, M in enumerate(F, 1):
            for x, y in M:
                L[x][y] = L[y][x] = t
        tau = prod(map(sign, L))
        taus.add(tau)
        count += 1
        assert tau == cm * prod(sign([z for e in M for z in e]) for M in F)
    print(
        f"Pfaffian lemma, m={m}: all {count} labelled one-factorisations, tau values {sorted(taus)}"
    )


def degree57_arithmetic():
    """Numbers in Section 6: cut bound, support graphs of the gap lemma, totals."""
    from fractions import Fraction as Q

    n, edges = 3250, 3250 * 57 // 2
    # C is an integer and sigma is even; both cut inequalities at once
    cut = max(
        min(Q(65 * n, 4) - Q(65 * s * s, 4 * n), Q(120 * n + 15 * 57 * n - n + s * s, 60))
        for s in range(0, n + 1, 2)
    )
    assert (edges, cut) == (92625, 52800)
    # the same bound from the two-colouring: c_v odd, classes of odd size
    best = 0
    for a in range(1, n, 2):
        s2 = abs(2 * a - n)
        top_c = min((3594500 + s2 * s2 - 264 * s2) // 68, (10562500 - s2 * s2) // 200)
        for C in range(top_c, best, -1):
            m = 2736500 + s2 * s2 - 52 * C
            if C % 2 and m >= 0 and m % 32 == 0:
                best = C
                break
    assert best <= 52681
    # graphs with 1..5 edges in which non-isolated vertices have degree >= 2
    shapes = set()
    pairs = list(itertools.combinations(range(5), 2))
    for r in range(1, 6):
        for E in itertools.combinations(pairs, r):
            deg = [sum(v in e for e in E) for v in range(5)]
            if all(d != 1 for d in deg):
                shapes.add((r, tuple(sorted(d for d in deg if d))))
    assert shapes == {(3, (2,) * 3), (4, (2,) * 4), (5, (2,) * 5), (5, (2, 2, 3, 3))}
    top = 28 * n * comb(57, 3) // 10
    assert 28 * comb(56, 2) == 43120 and 43120 * edges == 15 * top and top == 266266000
    assert top - 18 * (edges - 52800) // 15 == 266218210
    print("degree 57 arithmetic: cut bound 52800, at most 266218210 Petersen subgraphs")


def sgn_map(f, src, tgt):
    """sign of bijection f between ordered lists src -> tgt"""
    pos = {v: i for i, v in enumerate(tgt)}
    return sign([pos[f[x]] for x in src])


def universal(adj, name, seed):
    rng = random.Random(seed)
    n, k = len(adj), len(adj[0])
    m = k - 1
    eps = (-1) ** (m // 2)
    theta = (-1) ** comb(k - 2, 2)
    assert theta == -eps
    cn = {}
    for p in range(n):
        for q in range(n):
            if p != q and q not in adj[p]:
                cn[p, q] = next(iter(adj[p] & adj[q]))
    order = [rng.sample(sorted(a), k) for a in adj]
    pos = [{v: i for i, v in enumerate(o)} for o in order]
    beta = lambda p, q, x: x if x in adj[q] else cn[x, q]
    s = {(p, q): sign([pos[q][beta(p, q, x)] for x in order[p]]) for p, q in cn}
    g = [{p: prod(s[p, x] for x in adj[w] if x != p) for p in adj[w]} for w in range(n)]
    eta = lambda w, p, q: s[p, q] * g[w][p] * g[w][q]
    c = lambda u, v: g[u][v] * g[v][u]
    # chord identity (Lemma chord) for every nonadjacent pair
    for (p, q), w in cn.items():
        lhs = (
            prod(s[q, x] * s[w, x] for x in adj[p] - {w})
            * prod(s[p, y] * s[w, y] for y in adj[q] - {w})
            * eta(w, p, q)
        )
        assert lhs == eps
    # order-(k-2) Latin square for every (i,j,a)
    count = 0
    for (i, j), r in cn.items():
        if i > j:
            continue
        for a in adj[i] - {r}:
            Om = sorted(adj[i] - {r, a})
            pr = lambda x, i=i, j=j: beta(i, j, x)  # x -> x'
            ap = pr(a)
            qz = {z: cn[a, pr(z)] for z in Om}
            assert sorted(qz.values()) == sorted(adj[a] - {i, ap})
            L = {}
            for z in Om:
                q = qz[z]
                rho = {x: beta(j, i, beta(q, j, beta(i, q, x))) for x in adj[i]}
                assert rho[r] == r and rho[a] == a and rho[z] == z
                for b in Om:
                    L[z, b] = rho[b]
                assert sgn_map(rho, order[i], order[i]) == s[i, q] * s[q, j] * s[j, i]
            assert all(sorted(L[z, b] for b in Om) == Om for z in Om)
            assert all(sorted(L[z, b] for z in Om) == Om for b in Om)
            rows = prod(sgn_map({b: L[z, b] for b in Om}, Om, Om) for z in Om)
            cols = 1
            for b in Om:
                T = {y: beta(b, j, beta(a, b, beta(j, a, y))) for y in adj[j]}
                assert T[r] == r and T[ap] == ap and all(T[pr(z)] == pr(L[z, b]) for z in Om)
                assert sgn_map({z: L[z, b] for z in Om}, Om, Om) == s[j, a] * s[a, b] * s[b, j]
                cols *= s[j, a] * s[a, b] * s[b, j]
            syms = 1
            for cc in Om:
                c1 = pr(cc)
                F = {y: beta(c1, i, beta(a, c1, beta(j, a, y))) for y in adj[j]}
                assert F[r] == cc and F[ap] == r and F[c1] == a
                psi = {z: next(b for b in Om if L[z, b] == cc) for z in Om}
                assert all(F[pr(z)] == psi[z] for z in Om if z != cc)
                assert sgn_map(psi, Om, Om) == s[i, j] * s[j, a] * s[a, c1] * s[c1, i]
                syms *= sgn_map(psi, Om, Om)
            assert rows * cols * syms == theta
            # the three identities multiply to the pentagon product
            assert c(i, a) * c(a, ap) * c(ap, j) * c(j, r) * c(r, i) == theta
            count += 1
    print(
        f"{name}: chord identity and {count} order-{k - 2} Latin squares, pentagon product {theta:+d} (seed {seed})"
    )
    # grid identities at every edge
    edges = 0
    for u in range(n):
        for v in adj[u]:
            if v < u:
                continue
            I = rng.sample(sorted(adj[u] - {v}), m)
            X = rng.sample(sorted(adj[v] - {u}), m)
            cell = {(a, x): cn[a, x] for a in I for x in X}
            inv = {z: ax for ax, z in cell.items()}
            assert len(inv) == m * m
            S = prod(s[u, z] * s[v, z] for z in inv)
            assert S == prod(
                s[u, z] * s[v, z] for z in range(n) if z not in adj[u] | adj[v] | {u, v}
            )
            assert S == q_(s, adj, u, n) * q_(s, adj, v, n) * c(u, v)
            etas = 1
            for (a, x), z in cell.items():
                f = {}
                for w in adj[z] - {a, x}:
                    l, y = inv[w]
                    f[l] = y
                etas *= sgn_map(f, [b for b in I if b != a], [y for y in X if y != x])
            assert etas == S
            P = Q = 1
            R = 0
            M = {}
            for a, b in itertools.permutations(I, 2):
                M[a, b] = {x: inv[next(iter(adj[cell[a, x]] & adj[b]))][1] for x in X}
            for ia, a in enumerate(I):
                for b in I[ia + 1 :]:
                    P *= sgn_map(M[a, b], X, X)
                    R += sum(X.index(M[a, b][x]) < X.index(x) for x in X)
            for ix, x in enumerate(X):
                for y in X[ix + 1 :]:
                    Rxy = {a: next(b for b in I if b != a and M[a, b][x] == y) for a in I}
                    Q *= sgn_map(Rxy, I, I)
            assert S == eps * P * Q * (-1) ** R
            edges += 1
    print(f"{name}: dart identity S = eps P Q R at all {edges} edges")


def q_(s, adj, v, n):
    return prod(s[v, z] for z in range(n) if z != v and z not in adj[v])


def random_arrays(m, count, seed):
    """Lemma dart and Corollary kappa (row products) on random reciprocal arrays:
    M_ab derangements of X with M_ba = M_ab^-1, and for each (a,x) the values
    M_ab(x), b != a, distinct.  These have the row/column structure of the grid."""
    rng = random.Random(seed)
    X = list(range(m))
    I = list(range(m))
    der = [p for p in itertools.permutations(X) if all(p[x] != x for x in X)]
    pairs = list(itertools.combinations(I, 2))

    def search():
        used = {(a, x): set() for a in I for x in X}
        M = {}

        def rec(t):
            if t == len(pairs):
                return True
            a, b = pairs[t]
            cand = der[:]
            rng.shuffle(cand)
            for p in cand[:400]:
                pinv = [0] * m
                for x in X:
                    pinv[p[x]] = x
                if any(p[x] in used[a, x] for x in X) or any(pinv[y] in used[b, y] for y in X):
                    continue
                for x in X:
                    used[a, x].add(p[x])
                    used[b, x].add(pinv[x])
                M[a, b] = p
                M[b, a] = tuple(pinv)
                if rec(t + 1):
                    return True
                for x in X:
                    used[a, x].discard(p[x])
                    used[b, x].discard(pinv[x])
            return False

        return M if rec(0) else None

    eps = (-1) ** (m // 2)
    got = {1: 0, -1: 0}
    while sum(got.values()) < count:
        M = search()
        if M is None:
            continue
        S = 1
        for a in I:
            for x in X:
                f = {b: M[a, b][x] for b in I if b != a}
                S *= sgn_map(f, [b for b in I if b != a], [y for y in X if y != x])
        P = prod(sgn_map(dict(enumerate(M[a, b])), X, X) for a, b in pairs)
        R = sum(M[a, b][x] < x for a, b in pairs for x in X)
        kap = {(a, b): (-1) ** (m // 2 + sum(M[a, b][x] < x for x in X)) for a, b in pairs}
        Q = 1
        for x, y in pairs:
            Q *= sgn_map({a: next(b for b in I if b != a and M[a, b][x] == y) for a in I}, I, I)
        assert S == eps * P * Q * (-1) ** R == P * Q * prod(kap.values())
        for a in I:
            assert prod(kap[min(a, b), max(a, b)] for b in I if b != a) == 1
        got[S] += 1
    assert got[-1] > 0 or m == 4
    print(
        f"random arrays of order {m}: dart identity and row kappa products hold ({got[1]} with S=+1, {got[-1]} with S=-1)"
    )


def sections_8_9_arithmetic():
    from fractions import Fraction as Q

    n, edges, d = 3250, 92625, 377
    norm = 120 * d + d * d - 16 * 65 * d + 64 * n
    tot = 65 * d - 8 * n
    assert (norm, tot, norm + tot) == (3289, -1495, 1794) and 56 * 32 <= 1794 < 56 * 33
    assert norm - (n - d) == 416
    Qt = lambda t: 70 * t**4 - 1264 * t**3 + 6237 * t**2 - 1264 * t - 17129
    for t in (Q(1, 1), Q(3, 1), Q(7, 2)):  # Q(t) = (1+t^2)(6(57+t^2)+(79-8t)^2) - 416(57+t^2)
        assert Qt(t) == (1 + t * t) * (6 * (57 + t * t) + (79 - 8 * t) ** 2) - 416 * (57 + t * t)
    assert (Qt(Q(12, 5)), Qt(Q(28, 5))) == (Q(76427, 125), Q(2280971, 125))
    Q2 = lambda t: 840 * t * t - 7584 * t + 12474
    assert Q2(Q(12, 5)) == Q(-4446, 5) and Q2(Q(28, 5)) == -3654
    assert Q(12, 5) ** 2 <= 6 and Q(28, 5) ** 2 >= 31 and 36 + Q(378**2, 372) == Q(13023, 31) > 416
    assert 3249 % 8 == 1 and [b % 8 for b in (377, 379, 381)] == [1, 3, 5]
    assert edges - 57 * d == 71136
    # Lemma pressure
    assert 3 * 215 // 57 == 11 and 5 * 51 == 255
    assert 6 * 55 + 55 * 18 == 1320 and 6 * 108 + 54 * 12 == 1296 == 6 * 110 + 53 * 12
    assert 6 * 159 + 51 * 9 == 1413 and 6 * 208 + 49 * 4 == 1444 and -(-1444 // 3) == 482
    # Theorem deficit
    base = Q(2 * edges, 4) - 2 * n  # lower bound for n_1 at z = M = 0
    W0 = 33 * base
    assert base == Q(79625, 2) and W0 == Q(2627625, 2)
    assert (
        -Q(33, 2) * 57 + 12 * 57 + 33 * 2 + 306 == Q(231, 2) > 0
    )  # coefficient of z after M <= 57z
    D1 = -(-W0 // 15)
    D2 = -(-33 * 71136 // 15)
    assert D1 == 87588 and 266266000 - D1 == 266178412
    assert D2 == 156500 and 266266000 - D2 == 266109500
    # Lemma gap33: in the special ten-edge graph, delta = 4a+4b+2r with a,b,r >= 3 and delta <= 32 forces a = b = 3
    assert all(
        (a, b) == (3, 3)
        for a in range(3, 9)
        for b in range(3, 9)
        for r in range(3, 9)
        if 4 * a + 4 * b + 2 * r <= 32
    )
    print("Sections 8-10 arithmetic: 377 bound, odd-claw cases, deficits 87588 and 156500")


def counting_identities():
    rng = random.Random(3)
    for trial in range(300):
        nb = 57
        E = set()
        for _ in range(rng.randrange(1, 12)):
            a, b = rng.sample(range(1, nb), 2)
            E.add((min(a, b), max(a, b)))
        mm = len(E)
        deg = [sum(v in e for e in E) for v in range(nb)]
        t3 = sum(
            1
            for a, b, cc in itertools.combinations(range(nb), 3)
            if {(a, b), (a, cc), (b, cc)} <= E
        )
        T = sum(
            1
            for tri in itertools.combinations(range(nb), 3)
            if sum((x, y) in E for x, y in itertools.combinations(tri, 2)) % 2
        )
        assert T == 55 * mm - 2 * sum(comb(d, 2) for d in deg) + 4 * t3 >= mm * (56 - mm)
    print("odd-claw count T = 55m - 2 sum C(deg,2) + 4 t3 >= m(56-m) on 300 random sign graphs")


degree57_arithmetic()
for seed in (1, 2, 3):
    check(petersen(), "Petersen", seed)
for seed in (1, 2):
    check(hoffman_singleton(), "Hoffman-Singleton", seed)
for m in (4, 6, 8):
    pfaffian_lemma(m)
for seed in (1, 2):
    universal(petersen(), "Petersen", seed)
universal(hoffman_singleton(), "Hoffman-Singleton", 1)
random_arrays(4, 10, 1)
random_arrays(6, 30, 2)
counting_identities()
sections_8_9_arithmetic()
print("ALL CHECKS PASSED")
