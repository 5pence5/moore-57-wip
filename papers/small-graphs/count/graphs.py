"""Helpers: all graphs of girth at least 5 on a few vertices (with geng), canonical forms (with pynauty),
and the ways to add a vertex. Graphs are tuples of neighbour bitmasks."""
import os
import subprocess
import pynauty

GENG = os.environ.get("GENG", "geng")


def parse_g6(s):
    s = s.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        v = ord(ch) - 63
        for b in range(5, -1, -1):
            bits.append((v >> b) & 1)
    adj = [0] * n
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return tuple(adj)


def to_pynauty(adj):
    n = len(adj)
    d = {}
    for i in range(n):
        a = adj[i]
        lst = [j for j in range(i + 1, n) if (a >> j) & 1]
        if lst:
            d[i] = lst
    return pynauty.Graph(n, adjacency_dict=d)


def cert(adj):
    if len(adj) == 0:
        return (0, b"")
    return (len(adj), pynauty.certificate(to_pynauty(adj)))


def gen_all(maxn):
    out = {}
    for m in range(1, maxn + 1):
        r = subprocess.run([GENG, "-tfq", str(m)], capture_output=True, text=True, check=True)
        out[m] = [parse_g6(l) for l in r.stdout.split()]
    return out


def popcount(x):
    return bin(x).count("1")


def dist2_masks(adj):
    """B[x] = vertices at distance <= 2 from x (including x)."""
    n = len(adj)
    B = []
    for x in range(n):
        m = (1 << x) | adj[x]
        a = adj[x]
        while a:
            low = a & -a
            y = low.bit_length() - 1
            m |= adj[y]
            a ^= low
        B.append(m)
    return B


def admissible_sets(adj, T=()):
    """All S (bitmasks) with S ⊇ T, pairwise distance >= 3 in the graph,
    i.e. a new vertex adjacent exactly to S creates no triangle and no C4.
    Assumes T itself admissible."""
    n = len(adj)
    B = dist2_masks(adj)
    base = 0
    blocked = 0
    for t in T:
        base |= 1 << t
        blocked |= B[t]
    cands = [x for x in range(n) if not (blocked >> x) & 1]
    res = []

    def rec(i, S, blk):
        res.append(S)
        for j in range(i, len(cands)):
            x = cands[j]
            if not (blk >> x) & 1:
                rec(j + 1, S | (1 << x), blk | B[x])

    rec(0, base, blocked)
    return res


def extend(adj, S):
    n = len(adj)
    new = list(adj)
    for i in range(n):
        if (S >> i) & 1:
            new[i] |= 1 << n
    new.append(S)
    return tuple(new)


def remove_vertex(adj, v):
    n = len(adj)
    keep = [i for i in range(n) if i != v]
    pos = {u: i for i, u in enumerate(keep)}
    new = []
    for u in keep:
        a = adj[u]
        m = 0
        for w in keep:
            if (a >> w) & 1:
                m |= 1 << pos[w]
        new.append(m)
    return tuple(new), pos
