"""Checks of the finite statements in potential-subgraphs.tex.

Usage: python3 verify_note.py
Everything is exact integer arithmetic except the spectrum of X22 (numpy).
Leaf h of branch q has number 56q+h.  Graphs are built from the text of the note.
"""

import json
import re
import sys
from itertools import combinations
from pathlib import Path

import numpy as np

if sys.flags.optimize:
    sys.exit("run without -O: the checks are assertions")


def add(a, b):
    return ((a % 8) ^ (b % 8)) + 8 * ((a // 8 + b // 8) % 7)


def from_matchings(t, partner):
    adj = [set() for _ in range(56 * t)]
    for q, r in combinations(range(t), 2):
        for h in range(56):
            x, y = 56 * q + h, 56 * r + partner(q, r, h)
            adj[x].add(y)
            adj[y].add(x)
    return adj


def f8mul(a, b):
    r = 0
    for i in range(3):
        if b >> i & 1:
            r ^= a << i
    for i in (4, 3):
        if r >> i & 1:
            r ^= 0b1011 << (i - 3)
    return r


def f8pow(a, e):
    r = 1
    for _ in range(e):
        r = f8mul(r, a)
    return r


def x23():
    S0 = [
        (0, 0, 1, 0),
        (5, 1, 2, 0),
        (6, 5, 3, 0),
        (1, 0, 0, 1),
        (4, 1, 1, 1),
        (2, 3, 2, 1),
        (4, 2, 3, 1),
        (4, 5, 4, 1),
        (7, 1, 5, 1),
        (5, 2, 6, 1),
    ]

    def mul(g, s):
        b, c, x, k = g
        d, e, y, l = s
        return (
            b ^ f8mul(f8pow(2, x), f8pow(d, 2**k)),
            (c + 2**k * e) % 7,
            (x + 2**k * y) % 7,
            (k + l) % 3,
        )

    G = [(b, c, x, k) for b in range(8) for c in range(7) for x in range(7) for k in range(3)]
    num = lambda g: 56 * (g[2] + 7 * g[3]) + g[0] + 8 * g[1]
    inv = {}
    for s in S0:
        inv[s] = next(g for g in G if mul(s, g) == (0, 0, 0, 0))
    adj = [set() for _ in range(56 * 23)]
    for g in G:
        for s in S0:
            a, b = num(g), num(mul(g, s))
            adj[a].add(b)
            adj[b].add(a)
            assert mul(mul(g, s), inv[s]) == g
    A = (0, 1, 29, 11, 27, 31, 3, 35, 51, 33, 27, 37, 30, 24, 25, 27, 43, 40, 19, 26, 45)
    B = (0, 4, 7, 1, 6, 3, 2, 18, 16, 20, 23, 17, 22, 19, 54, 51, 50, 48, 52, 55, 49, 22)
    for new, arr in ((21, A), (22, B)):
        for q, s in enumerate(arr):
            for h in range(56):
                a, b = 56 * new + h, 56 * q + add(h, s)
                adj[a].add(b)
                adj[b].add(a)
    return adj


def semiplane():
    q = 29
    dirs = [(1, m) for m in range(q)] + [(0, 1)]
    pts, lines = {}, {}
    for i, (x, y) in enumerate(dirs):
        for s in range(1, q):
            pts[s * x % q, s * y % q] = 56 * i + s - 1  # point s*d
            lines[-s * y % q, s * x % q] = 56 * i + 28 + s - 1  # line a.x = 1 with a.d = 0
    assert len(pts) == len(lines) == 840
    adj = [set() for _ in range(1680)]
    for (x, y), p in pts.items():
        for (a, b), l in lines.items():
            if (a * x + b * y) % q == 1:
                adj[p].add(l)
                adj[l].add(p)
    return adj


def is_potential(adj, name):
    t = len(adj) // 56
    for v, nb in enumerate(adj):
        assert sorted(w // 56 for w in nb) == [r for r in range(t) if r != v // 56]
    assert all(v in adj[w] for v, nb in enumerate(adj) for w in nb)
    full = [nb | {56 * t + v // 56} for v, nb in enumerate(adj)] + [
        set(range(56 * q, 56 * q + 56)) for q in range(t)
    ]
    seen = set()
    E = sum(map(len, full)) // 2
    assert (len(full), E) == {"X22": (1254, 14168), "X23": (1311, 15456), "X30": (1710, 26040)}[
        name
    ]
    for v, nb in enumerate(full):
        for a, b in combinations(sorted(nb), 2):
            assert b not in full[a] and (a, b) not in seen  # no triangle, no 4-cycle
            seen.add((a, b))
    # a 5-cycle: leaf x in branch 0, y in 1, z in 2, w back in 0
    x = 0
    y = next(w for w in adj[x] if w // 56 == 1)
    z = next(w for w in adj[y] if w // 56 == 2)
    w = next(u for u in adj[z] if u // 56 == 0)
    assert w != x
    print(f"{name}: potential {t}-subgraph, {len(full)} vertices, {E} edges, girth 5")
    return full


def transversals(adj, *start):
    """number of transversals containing the given leaves"""
    t = len(adj) // 56
    allowed = []
    for v in range(len(adj)):
        near = {v} | adj[v]
        for w in adj[v]:
            near |= adj[w]
        allowed.append(sum(1 << u for u in range(len(adj)) if u // 56 != v // 56 and u not in near))
    br = [((1 << 56) - 1) << 56 * q for q in range(t)]

    def rec(left, mask):
        if not left:
            return 1
        q = min(left, key=lambda r: (mask & br[r]).bit_count())
        c = mask & br[q]
        rest = left - {q}
        tot = 0
        while c:
            low = c & -c
            c ^= low
            tot += rec(rest, mask & allowed[low.bit_length() - 1])
        return tot

    mask = (1 << len(adj)) - 1
    for v in start:
        mask &= allowed[v]
    return rec(frozenset(range(t)) - {v // 56 for v in start}, mask)


def check_pair(adj, x, y, name):
    """two leaves that are far apart and lie in no common transversal"""
    assert y not in adj[x] and not adj[x] & adj[y]
    assert transversals(adj, x, y) == 0
    print(
        f"{name}: leaf {x % 56} of branch {x // 56} and leaf {y % 56} of branch {y // 56}"
        " are in no common transversal"
    )


def check_lean_table(adj, n):
    """the table of translations in the Lean file describes the same graph"""
    path = Path(__file__).parent / "lean" / "PotentialSubgraphs" / f"X{n}.lean"
    u = int(re.search(rf"def u{n} : ℕ := (0x[0-9a-f]+)", path.read_text(encoding="utf-8"))[1], 16)
    for v, nb in enumerate(adj):
        q, h = divmod(v, 56)
        assert nb == {56 * r + add(h, u >> 6 * (n * q + r) & 63) for r in range(n) if r != q}
    print(f"X{n}: the Lean file has the same graph")


def quad(full, f):
    return sum(f), sum(x * x for x in f), sum(f[v] * f[w] for v, nb in enumerate(full) for w in nb)


# X23
a23 = x23()
g23 = is_potential(a23, "X23")
u = (-4, 1, 2, -5, -2, -2, -2, -1, -3, -2, -3, 2, 1, 2, 5, -3, 4, 3, 1, 3, 5)
f = [0] * 1311
for q in range(21):
    for h in range(56):
        f[56 * q + h] = (-1) ** (h & 1) * u[q]
s, n2, val = quad(g23, f)
assert (s, n2, val) == (0, 10304, 72576) and val == 7 * n2 + 448
print("X23: zero-sum f with f'Af - 7|f|^2 = 448, so X23 embeds in no Moore graph")
n = transversals(a23, 0)
print("X23: transversals through leaf 0:", n)
assert n == 0
check_pair(a23, 56 * 2, 56 * 15 + 11, "X23")
check_lean_table(a23, 23)

# semiplane
a30 = semiplane()
g30 = is_potential(a30, "X30")
f = [1 if h % 56 < 28 else -1 for h in range(1680)] + [0] * 30
assert all(sum(f[w] for w in nb) == -29 * f[v] for v, nb in enumerate(g30))
s, n2, val = quad(g30, f)
assert val == -29 * n2
print("X30: f'Af = -29|f|^2")

# X22
up = json.loads(Path(__file__).with_name("x22.json").read_text(encoding="utf-8"))["a"]
assert [len(row) for row in up] == list(range(21, 0, -1))
assert all(type(x) is int and 0 <= x < 56 for row in up for x in row)
a22 = from_matchings(22, lambda q, r, h: add(h, up[q][r - q - 1]))
g22 = is_potential(a22, "X22")
M = np.zeros((1254, 1254))
for v, nb in enumerate(g22):
    M[v, list(nb)] = 1
ev = np.linalg.eigvalsh(M)
rest = ev[(abs(ev - 7) > 1e-7) & (abs(ev + 8) > 1e-7)][:-1]
assert (abs(ev - 7) <= 1e-7).sum() == (abs(ev + 8) <= 1e-7).sum() == 21
print(
    f"X22: 7 and -8 with multiplicity 21; other non-principal eigenvalues in [{rest[0]:.4f}, {rest[-1]:.4f}]"
)
assert ev[-1] > 7 and len(rest) == 1211
assert -7.884 <= rest[0] <= rest[-1] <= 6.985
n = transversals(a22, 0)
print(f"X22: transversals through leaf 0: {n}; total {56 * n}; needed {56 * 35}")
assert n == 4
check_pair(a22, 56 * 2, 56 * 20 + 20, "X22")
check_lean_table(a22, 22)
print("ALL CHECKS PASSED")
