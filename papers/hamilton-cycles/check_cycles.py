"""Exact checks for paper 20 (hamilton-cycles.tex). Needs numpy; a few seconds and about 1 GB of memory."""
import itertools
from fractions import Fraction as F
from math import isqrt
import numpy as np

def hamilton(n, N):
    """Hamilton cycle in the graph on 0..n-1 with neighbour masks N, as a list, or None."""
    path = [0]; full = (1 << n) - 1
    def go(x, used):
        if used == full:
            return bool(N[x] & 1)
        rest = full & ~used
        r = rest
        while r:                                     # every unused vertex needs two usable neighbours
            y = (r & -r).bit_length() - 1; r &= r - 1
            if bin(N[y] & (rest | 1 | 1 << x)).count('1') < 2:
                return False
        c = N[x] & rest
        while c:
            y = (c & -c).bit_length() - 1; c &= c - 1
            path.append(y)
            if go(y, used | 1 << y): return True
            path.pop()
        return False
    return path if go(0, 1) else None

def pattern(b, aw, w_first, rw, q, i, q2, i2, join):
    """Cycle with successors s_0..s_{b-1}; arc t runs from s_t to a_{t+1}. Zero z in arc 0, block of rw
    zeros in arc aw, a spare vertex between any two named vertices; vertex h joined to every a."""
    seq = []
    for t in range(b):
        seq += [('s', t), ('f', t)]
        B = ([('z', 1)] if t == 0 else []) + ([('w', rw)] if t == aw else [])
        if w_first: B.reverse()
        for c, r in B:
            seq += [(c, '-')] + [(c, j) for j in range(1, r + 1)] + [(c, '+'), ('g', c)]
        seq += [('a', (t + 1) % b)]
    P = {x: j + 1 for j, x in enumerate(seq)}; L = len(seq); N = [0] * (L + 1)
    def e(x, y): N[x] |= 1 << y; N[y] |= 1 << x
    for x in range(1, L + 1): e(x, x % L + 1)
    for t in range(b): e(0, P['a', t])
    e(P['s', q], P['z', '-']); e(P['s', i], P['z', '+'])
    e(P['s', q2], P['w', '-']); e(P['s', i2], P['w', '+'])
    if join: e(P['z', 1], P['w', join])
    H = hamilton(L + 1, N)
    if H:
        assert sorted(H) == list(range(L + 1)) and all(N[H[j]] >> H[j - 1] & 1 for j in range(L + 1))
    return H is not None

def places(b):
    for aw in range(b):
        for first in ((0, 1) if aw == 0 else (0,)):
            yield aw, first

def lemma2():
    n = 0
    for b in (2, 3, 4):
        for aw, first in places(b):
            pos = lambda arc, j: (j - arc - 1) % b       # order in which the indices are met from the arc
            for q, i, q2, i2 in itertools.product(range(b), repeat=4):
                if pos(0, q) < pos(0, i) and pos(aw, q2) < pos(aw, i2):
                    assert pattern(b, aw, first, 1, q, i, q2, i2, 1), (b, aw, first, q, i, q2, i2)
                    n += 1
    assert not pattern(3, 1, 0, 1, 1, 0, 2, 1, 0)        # without the edge zz' there is none
    print('Lemma 3.2:', n, 'patterns, a Hamilton cycle in each')

def lemma3():
    n = 0
    for b in (2, 3, 4):
        for aw, first in places(b):
            got = pattern(b, aw, first, 2, 1 % b, 0, (aw + 1) % b, aw, 2)
            assert got == (not (aw == 0 and not first)); n += 1
    print('Proposition 6.5, neighbours of a pair:', n, 'patterns; second zero of a full pair: only earlier zeros of its own arc remain')

def switches():
    """The five cycles in the proof of Lemma 3.1, carried out on every cyclic order that they are used for."""
    n = 0
    for order, steps in (('zPpZ', "z+ >aP h ap <sP Z+ >z Z <sp"), ('zPZp', "z+ >aP h ap <Z+ sP >Z z <sp"),
                         ('ZPzq', "Z+ >aP h aq <z Z <sq z- <sP"), ('ZzPq', "Z+ >z- sq >Z z >aP h aq <sP"),
                         ('ZzqP', "Z+ >z- sq >aP h aq <z Z <sP")):
        # order: z, Z = z' and indices p, P = p', q as met along C. In steps, '>x' ('<x') follows C forwards (backwards) to x.
        seq = []
        for c in order: seq += [c + '-', c, c + '+', 'f'] if c in 'zZ' else ['a' + c, 's' + c, 'f' + c]
        seq = [x + str(j) if x[0] == 'f' else x for j, x in enumerate(seq)]; L = len(seq); at = {x: j for j, x in enumerate(seq)}
        walk = []
        for w in steps.split():
            if w[0] in '<>':
                d = 1 if w[0] == '>' else -1; j = at[walk[-1]]
                while seq[j] != w[1:]: j = (j + d) % L; walk.append(seq[j])
            else: walk.append(w)
        assert sorted(walk) == sorted(seq + ['h']), (order, walk)
        new = {frozenset(x) for x in (('z', 'Z'), ('sp', 'z+'), ('sq', 'z-'), ('sP', 'Z+'), ('ap', 'h'), ('aq', 'h'), ('aP', 'h'))}
        for x, y in zip(walk, walk[1:] + walk[:1]):
            assert 'h' in (x, y) or (at[x] - at[y]) % L in (1, L - 1) or frozenset((x, y)) in new, (order, x, y)
        n += 1
    print('Lemma 3.1:', n, 'cycles followed step by step')

def theorem(K=700):
    """The inequality of Proposition 4.2 against all feasible parameters with mu >= 2, 2k < v, k <= K."""
    left = []; n = 0
    for mu in range(2, 41):
        for r in range(1, K):
            for m in range(2, mu + r + 1):
                k = mu + r * m; l = mu + r - m
                if k > K: break
                if k * (k - 1 - l) % mu: continue
                v = 1 + k + k * (k - 1 - l) // mu
                if 2 * k >= v or ((v - 1) * m - k) % (r + m): continue
                al = v * m // (k + m); n += 1
                t, j = (F(1, 3), 2) if mu == 2 else (F(1, mu), mu)
                c = 2 * (1 - 2 * t) / (j * (j + 1)); a = -c - 2 * t; u = 2 * t + c * j
                L = F(mu, 2) * a * k * (k - 1) + u * k * k + mu * ((t - t * t) * k * k - F(1, 4))
                ok = L > v + al - 4
                if mu == 2 and l == 0 and k >= 12: ok = ok or L + F(2 * (k + 1), 3) > v + al - 2
                if not ok: left.append((v, k, l, mu))
    print('Proposition 4.2:', n, 'parameter sets; left for section 6:', left)
    assert left == [(16, 5, 0, 2), (56, 10, 0, 2), (352, 26, 0, 2)]

def certificate(W, u, c1, c2, den):
    """sum of W over pairs + u|A| <= c1 + c2*(span+1) for every nonempty A in 26 ordered places, exactly."""
    W = [int(x * den) for x in W]; u, c1, c2 = (int(x * den) for x in (u, c1, c2))
    w = [0] + [W[min(g, 26 - g) - 1] for g in range(1, 26)]
    f = np.array([u], dtype=np.int64)                    # sets with least element 0, by mask of the others
    worst = u - c1 - c2
    for t in range(1, 26):
        p = np.array([w[t] + u], dtype=np.int64)         # adding place t to each earlier set
        for j in range(1, t): p = np.concatenate([p, p + w[t - j]])
        new = f + p; worst = max(worst, int(new.max()) - c1 - c2 * (t + 1))
        f = np.concatenate([f, new]).astype(np.int64)
    assert worst <= 0
    return F(sum(52 * W[g] for g in range(12)) + 26 * W[12] + 676 * u, den)

def case352():
    W = [F(x) for x in '-77/117 -68/117 -241/468 -35/78 -179/468 -37/117 -1/4 -43/234 -55/468 -25/234 -5/52 -10/117 -35/468'.split()]
    assert [int(468 * x) for x in W] == [min(36*g - 344, 31*g - 334, 5*g - 100) for g in range(1, 14)]
    T = certificate(W, F(106, 117), F(1), F(1, 13), 468)
    assert F(106, 117) + T > 416                         # no vertex outside the cycle has a neighbour in S
    assert T > 415 and (T - 416) * 13 > -1
    # second certificate: -N1 + (13/5)(N1 + sum(span+1)/13) >= T2
    W2 = [F(x, 5) for x in (-8, -7, -6, -5, -4, -3, -2, -1, 0, 0, 0, 0, 0)]
    T2 = certificate(W2, F(9, 5), F(8, 5), F(1, 5), 5)
    N1 = F(13, 5) * 416 - T2
    print('352: T =', T, '=', float(T), '; nonzero vertices at most', float(N1))
    assert N1 < 240
    need = lambda c: -(-18 * c // (c + 2))
    ok = [c for c in range(1, 27) if need(c) + c <= 25]
    best = {0: 0}
    for c in range(1, 27):
        best[c] = min((best[c - a] + need(a) for a in ok if a <= c), default=10 ** 6)
    assert ok == list(range(1, 11)) and all(best[c] > 39 for c in range(23, 27))
    print('352: one arc holds at most', max(ok), 'pairs; isolated zeros needed for 23..26 pairs:', [best[c] for c in range(23, 27)])

def case56():
    import itertools as it
    W = lambda x: min(4 * min(x, 10 - x) - 19, min(x, 10 - x) - 7)
    for d in range(10):
        for q in it.combinations(range(1, 10), d):
            A = (0,) + q
            assert sum(W(y - x) for x, y in it.combinations(A, 2)) + 25 * len(A) <= 30 + 5 * A[-1]
    assert 20 * sum(W(g) for g in (1, 2, 3, 4)) + 10 * W(5) + 2500 == 1760 > 25 * 70
    print('56: the inequality holds for all sets; 1760 > 1750')

def srg(N, k, l, m):
    n = len(N)
    assert all(bin(N[x]).count('1') == k and not N[x] >> x & 1 for x in range(n))
    assert all(bin(N[x] & N[y]).count('1') == (l if N[x] >> y & 1 else m) for x in range(n) for y in range(x))

def small():
    N = [sum(1 << (x ^ d) for d in (1, 2, 4, 8, 15)) for x in range(16)]
    srg(N, 5, 0, 2); assert hamilton(16, N)
    # 56 hyperovals of PG(2,4) in one class, joined when disjoint
    mul = lambda a, b: 0 if 0 in (a, b) else (a - 1 + b - 1) % 3 + 1
    pts = [(0, 0, 1)] + [(0, 1, a) for a in range(4)] + [(1, a, b) for a in range(4) for b in range(4)]
    lines = [sum(1 << j for j, p in enumerate(pts) if mul(c[0], p[0]) ^ mul(c[1], p[1]) ^ mul(c[2], p[2]) == 0) for c in pts]
    hyp = []
    def grow(S, start):
        if bin(S).count('1') == 6: hyp.append(S); return
        for x in range(start, 21):
            if all(bin(L & (S | 1 << x)).count('1') <= 2 for L in lines): grow(S | 1 << x, x + 1)
    grow(0, 0); assert len(hyp) == 168
    cls = [S for S in hyp if bin(S & hyp[0]).count('1') % 2 == 0]; assert len(cls) == 56
    N = [sum(1 << j for j, T in enumerate(cls) if S & T == 0) for S in cls]
    srg(N, 10, 0, 2)
    import random
    R = random.Random(1); path = [0]; seen = {0}          # rotation-extension search, checked at the end
    while len(path) < 56 or not N[path[-1]] >> path[0] & 1:
        x = path[-1]; nb = [y for y in range(56) if N[x] >> y & 1]; new = [y for y in nb if y not in seen]
        if new: y = R.choice(new); path.append(y); seen.add(y)
        else: j = path.index(R.choice(nb)); path[j + 1:] = path[:j:-1]
    assert sorted(path) == list(range(56)) and all(N[path[j]] >> path[j - 1] & 1 for j in range(56))
    print('16 and 56: Hamilton cycles found')

if __name__ == '__main__':
    switches(); lemma2(); lemma3(); theorem(); small(); case56(); case352()
