#!/usr/bin/env python3
"""Checks for paper 49: the six cubic coverings, two signed graphs, and small level three matrices.

Standard library only, whole numbers throughout.
"""
import itertools
import re
import sys
from math import comb
from pathlib import Path

VERBOSE = "-v" in sys.argv
HERE = Path(__file__).resolve().parent


def say(*a):
    if VERBOSE:
        print(*a)


def lcf(n, code):
    g = [set() for _ in range(n)]
    for i in range(n):
        for j in ((i + 1) % n, (i + code[i % len(code)]) % n):
            g[i].add(j)
            g[j].add(i)
    return g


def petersen():
    g = [set() for _ in range(10)]
    for i in range(5):
        for a, b in ((i, (i + 1) % 5), (i, i + 5), (5 + i, 5 + (i + 2) % 5)):
            g[a].add(b)
            g[b].add(a)
    return g


def girth(g):
    best = len(g) + 1
    for s in range(len(g)):
        dist, parent, queue = {s: 0}, {s: None}, [s]
        for x in queue:
            for y in g[x]:
                if y not in dist:
                    dist[y], parent[y] = dist[x] + 1, x
                    queue.append(y)
                elif parent[x] != y:
                    best = min(best, dist[x] + dist[y] + 1)
    return best


def ends(g, x, m):
    """ends of the walks of length m from x that never turn back"""
    walks = [(None, x)]
    for _ in range(m):
        walks = [(b, c) for a, b in walks for c in g[b] if c != a]
    return [b for _, b in walks]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(r, c) if x and y) for c in cols] for r in a]


def coverings():
    Q3, K33 = lcf(8, [3, -3]), lcf(6, [3, -3])
    desargues, f40 = lcf(20, [5, -5, 9, -9]), lcf(40, [15, 9, -9, -15])
    tutte = lcf(30, [-13, -9, 7, -7, 9, 13])
    rows = [
        ("Q3_mobiusKantor", 2, 2, Q3, lcf(16, [5, -5])),
        ("K33_pappus", 2, 3, K33, lcf(18, [5, 7, -7, 7, -7, -5])),
        ("petersen_dodecahedron", 3, 2, petersen(), lcf(20, [10, 7, 4, -4, -7, 10, -4, 7, -7, 4])),
        ("desargues_f40", 3, 2, desargues, f40),
        ("f40_f80", 4, 2, f40, lcf(80, [-25, 9, -9, 25])),
        ("tutte_foster", 4, 3, tutte, lcf(90, [17, -9, 37, -37, 9, -17])),
    ]
    text = (HERE / "lean/regular/ExtremalCovers/Cubic/Named.lean").read_text()
    for name, m, r, g, h in rows:
        found = re.search(r"def " + name + r" : Item := .*?\[([\d, ]+)\]", text, re.S)
        proj = [int(x) for x in found.group(1).split(",")]
        assert len(proj) == len(h) == r * len(g)
        assert all(proj.count(v) == r for v in range(len(g)))
        for x in range(len(h)):
            assert len(h[x]) == 3 and {proj[y] for y in h[x]} == g[proj[x]]
        assert girth(g) >= 2 * m - 1
        for x in range(len(h)):
            e = ends(h, x, m)
            assert len(e) == len(set(e)), "two walks meet"
            fibres = {proj[y] for y in e}
            assert set(e) == {y for y in range(len(h)) if proj[y] in fibres}, "walks are not spread evenly"
        say(f"{name}: level {m}, {r} sheets, girths {girth(g)} and {girth(h)}, walks of length {m} spread evenly")


def signed():
    S = [[0] * 10 for _ in range(10)]
    edges = [(0, 1, 1), (0, 5, -1), (0, 9, -1), (1, 2, 1), (1, 8, 1), (2, 3, 1), (2, 6, 1), (3, 4, 1), (3, 9, -1),
             (4, 5, 1), (4, 8, -1), (5, 6, 1), (6, 7, 1), (7, 8, 1), (7, 9, 1)]
    for a, b, s in edges:
        S[a][b] = S[b][a] = s
    five = [[5 * x for x in row] for row in S]
    assert mul(mul(S, S), S) == five
    g = [{j for j in range(10) if S[i][j]} for i in range(10)]
    assert all(len(x) == 3 for x in g) and girth(g) == 5
    zero = [0] * 10
    D = [zero + row for row in S] + [row + zero for row in S]
    assert mul(mul(D, D), D) == [[5 * x for x in row] for row in D]
    gd = [{j for j in range(20) if D[i][j]} for i in range(20)]
    assert all(len(x) == 3 for x in gd) and girth(gd) == 6
    say("signed graphs on 10 and 20 vertices: cubic, girths 5 and 6, S^3 = 5S")


def boundary():
    for k, l in ((2, 2), (3, 3), (4, 3), (3, 4), (4, 4), (5, 3)):
        N = k + l - 1
        pts = list(itertools.combinations(range(N), l - 1))
        lines = list(itertools.combinations(range(N), l))
        M = [[0] * len(lines) for _ in pts]
        index = {p: i for i, p in enumerate(pts)}
        for j, b in enumerate(lines):
            for t in range(l):
                M[index[b[:t] + b[t + 1:]]][j] = (-1) ** t
        assert len(pts) == comb(N, l - 1) and len(lines) == comb(N, l)
        Mt = [list(c) for c in zip(*M)]
        assert mul(mul(M, Mt), M) == [[N * x for x in row] for row in M]
        say(f"subsets, type ({k},{l}): {len(pts)} points, {len(lines)} lines, M M^T M = {N} M")


def roots():
    def system(t, n):
        if t == "A":
            return [tuple(2 * ((k == i) - (k == j)) for k in range(n + 1)) for i in range(n + 1) for j in range(n + 1) if i != j]
        if t == "D":
            return [tuple(2 * (a * (k == i) + b * (k == j)) for k in range(n))
                    for i in range(n) for j in range(i) for a in (1, -1) for b in (1, -1)]
        e8 = system("D", 8) + [x for x in itertools.product((1, -1), repeat=8) if x.count(-1) % 2 == 0]
        return [x for x in e8 if len(set(x[n - 1:])) == 1]

    for t, n, h in (("A", 3, 4), ("A", 4, 5), ("D", 4, 6), ("D", 5, 8), ("E", 6, 12), ("E", 7, 18)):
        rs = system(t, n)
        pos = [x for x in rs if x > tuple(-c for c in x)]
        sign = {x: (i, 1) for i, x in enumerate(pos)}
        sign.update({tuple(-c for c in x): (i, -1) for i, x in enumerate(pos)})
        triples = {}
        for a, b in itertools.combinations(pos, 2):
            for s in (1, -1):
                c = tuple(-(x + s * y) for x, y in zip(a, b))
                if c in sign:
                    v = [sign[a], (sign[b][0], s), sign[c]]
                    v.sort()
                    e = v[0][1]
                    triples[tuple((i, e * q) for i, q in v)] = 1
        col = list(triples)
        M = [[0] * len(col) for _ in pos]
        for j, v in enumerate(col):
            for i, q in v:
                M[i][j] = q
        assert all(sum(map(abs, row)) == h - 2 for row in M)
        Mt = [list(c) for c in zip(*M)]
        assert mul(mul(M, Mt), M) == [[h * x for x in row] for row in M]
        say(f"{t}{n}: {len(pos)} points, {len(col)} lines, degrees ({h - 2},3), M M^T M = {h} M")


if __name__ == "__main__":
    coverings()
    signed()
    boundary()
    roots()
    print("all checks passed")
