"""Construct and audit the labelled design in Extension I by parts.
No appeal to the prime distribution estimates. We check local OAs, supports,
and ranks in successive quotients, without storing 637 million full words.
"""

import functools
import operator
from collections import defaultdict
from itertools import combinations, product

import numpy as np
from weighted import (
    alt,
    check,
    field,
    idem,
    ingredient,
    local,
    pairs,
    profile,
    puncture,
    sign,
)

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

k, h, a, p, s, t = 4, 4, 28, 47, 2, 19
A = a * p + s * h
units, groups = 4, 22
m = units + groups * h
n = t * A + m
ref = [1, 0, 0, 0]
types = [(i, j) for i in range(k) for j in range(k) if j not in (i, ref[i])]


class Basis:
    def __init__(self):
        self.d = {}

    def reduce(self, v):
        while v and v.bit_length() in self.d:
            v ^= self.d[v.bit_length()]
        return v

    def add(self, v):
        v = self.reduce(v)
        if v:
            self.d[v.bit_length()] = v
        return bool(v)

    def __len__(self):
        return len(self.d)


def bits(targets):
    mask = 0
    for x in targets:
        mask ^= 1 << int(x)
    return mask


def switch(supports, j, size):
    # Transpose two symbols of coordinate j within an order-four block.
    return sum(
        bits(supports[i]) << (b * size)
        for b, (i, l) in enumerate(types)
        if j in (ref[i], l)
    )


def line_profile(W, q):
    out = 0
    for b, (i, j) in enumerate(types):
        for x in range(q):
            L = W[W[:, i] == x]
            out |= sign(L[np.argsort(L[:, ref[i]]), j]) << (b * q + x)
    return out


def check_linear():
    F = np.array(idem(h))
    check(F, h)
    base = line_profile(F, h)
    for z in range(1 << k):
        G = F.copy()
        effect = 0
        for j in range(k):
            if z >> j & 1:
                G[:, j] = np.array([1, 0, 2, 3])[G[:, j]]
                effect ^= switch([range(h)] * k, j, h)
        check(G, h)
        assert line_profile(G, h) ^ base == effect
        assert profile(G, h) == profile(F, h)
    for i, j in pairs:
        first, second = alt(p, i, j)
        check(first, p)
        check(second, p)
        delta = line_profile(first, p) ^ line_profile(second, p)
        for b, (v, q) in enumerate(types):
            assert ((delta >> (b * p)) & ((1 << p) - 1)).bit_count() % 2 == (
                {v, q} == {i, j} or {v, ref[v]} == {i, j}
            )
    print(
        "Verified all 16 simultaneous field switches and six prime edge switches by permutation signs."
    )


def unit_array():
    # An OA(4,1325) from an order-331 master, group size 4 and one extra point.
    w = field(331, k + 1)
    assert 4 * 331 == A
    blocks = (w[w[:, -1] != 0, :k] * 4)[:, None, :k] + np.array(idem(h))[None, :, :]
    holes = puncture(field(5), 5)
    marked = (w[w[:, -1] == 0, :k] * 4)[:, None, :k] + holes[None, :, :]
    marked[:, holes == 4] = A
    F = np.concatenate(
        [blocks.reshape(-1, k), marked.reshape(-1, k), np.full((1, k), A)]
    )
    check(F, A + 1)
    # The very first block is intact. Delete a word meeting it in just i.
    for i in range(k):
        meets = np.column_stack([np.isin(F[:, j], blocks[0, :, j]) for j in range(k)])
        options = np.flatnonzero(meets[:, i] & (meets.sum(axis=1) == 1))
        assert len(options) > 0
        chosen = options[0]
        if i == 0:
            G = (np.delete(F, chosen, axis=0) - F[chosen] - 1) % (A + 1)
            check(G, A + 1, [[A]])
    print(
        "Verified order 1325 and a puncture meeting the retained block only in each specified part."
    )


def geometry():
    check(ingredient(s, 0, p), A)
    check(ingredient(s, groups, p), A + groups * h, [list(range(A, A + groups * h))])
    zero, one, _ = local()
    # At least k disjoint all-ordinary words must be available for embedding
    # the odd subarrays. This explicit selection is used in every such slot.
    for D in [zero, one]:
        used = [set() for _ in range(k)]
        chosen = []
        for row in D:
            if max(row) < a and all(z not in U for z, U in zip(row, used)):
                chosen.append(row.tolist())
                for z, U in zip(row, used):
                    U.add(z)
                if len(chosen) == k:
                    break
        assert len(chosen) == k
    # A whole h-section in S1, and one coarse word per part in the one-hole array.
    check(zero[(zero < 4).all(axis=1)], 4)
    for i in range(k):
        C = next(w for w in idem(8) if w[i] == 7 and w.count(7) == 1)
        local_one = one[(one // 4 == np.array(C)).all(axis=1)]
        check(local_one % 4, 4)
        assert all(np.all(local_one[:, j] >= a) == (i == j) for j in range(k))
    # Unmarked inner words for the regular switch basis.
    sq = sorted({x * x % p for x in range(1, p)})
    slopes = [x for x in range(1, p) if x not in sq][:k]
    intercepts = [x for x in range(1, p) if -x % p not in sq][:groups]
    clean = []
    singles = defaultdict(int)
    for u, v in product(range(p), repeat=2):
        if any((u * x + v - x * x) % p == 0 for x in sq[:s]):
            continue
        clean.append(tuple((u * x + v) % p for x in slopes))
        if v in intercepts:
            singles[v] += 1
    assert len(singles) == groups and min(singles.values()) >= p - s
    for i, j in pairs:
        assert len({(w[i], w[j]) for w in clean}) == len(clean)
    W = field(t, k + 1)
    for i, j in combinations(range(k + 1), 2):
        assert len(set(zip(W[:, i], W[:, j]))) == t * t
    weights = [1] * units + [groups * h] + [0] * (t - units - 1)
    assert sum(weights) == m
    assert sum(t * ((A + v) ** 2 - v * v) for v in weights) + m * m == n * n
    print(
        f"Verified ingredients of orders {A} and {A + groups * h}, the master, and {len(clean)} clean inner words."
    )
    return clean


def exceptional():
    # A product with an order-23 factor supplies 23 disjoint subarrays.
    outer = field(23)
    fill = (outer[:, None, :] * 4 + np.array(idem(h))[None, :, :]).reshape(-1, k)
    check(fill, m)
    assert len(set(outer[outer[:, 0] == outer[:, 1], 0])) == 23
    b = Basis()
    for i in range(k):
        U = [[] for _ in range(k)]
        U[i] = [0]
        for j in range(k):
            b.add(switch(U, j, m))
    assert len(b) == 8
    # Allocate disjoint supports in the filler. One per part and singleton.
    used = [set() for _ in range(k)]
    for i, x in product(range(k), range(units)):
        U = []
        for l in range(k):
            here = [x] if l == i else []
            here += sorted(set(range(units, m)) - used[l])[: h - len(here)]
            assert len(here) == h and used[l].isdisjoint(here)
            used[l].update(here)
            U.append(here)
        for j in range(k):
            b.add(switch(U, j, m))
    # Only the sums are being controlled here. Inside the central bucket
    # these choices can also produce extra, even-weight variations.
    totals = Basis()
    for vec in b.d.values():
        flat = 0
        for idx in range(len(types)):
            v = (vec >> (m * idx)) & ((1 << m) - 1)
            flat |= (
                (v & ((1 << units) - 1)) | (((v >> units).bit_count() % 2) << units)
            ) << ((units + 1) * idx)
        totals.add(flat)
    assert len(totals) == 8 * (units + 1)
    print(
        f"Bucket totals rank {len(totals)}. Before projecting to sums the rank is {len(b)}."
    )
    # Construct the partitions used in independent slots in the class of weight 88.
    base = [list(range(units + g * h, units + (g + 1) * h)) for g in range(groups)]
    partitions = [base]
    tree = [(0, x) for x in range(h)] + [(x, 0) for x in range(1, h)]
    for parity in (0, 1):
        for x, y in tree:
            blocks = [row.copy() for row in base]
            for g in range(parity, groups - 1, 2):
                blocks[g][x], blocks[g + 1][y] = blocks[g + 1][y], blocks[g][x]
            partitions.append(blocks)
    assert len(partitions) <= t
    for blocks in partitions:
        assert sorted(functools.reduce(operator.iadd, blocks, [])) == list(
            range(units, m)
        )
        for g, i in product(blocks, range(k)):
            U = [[] for _ in range(k)]
            U[i] = g
            for j in range(k):
                b.add(switch(U, j, m))
    assert len(b) == len(types) * m
    print(
        f"Exceptional rank {len(b)} via {len(partitions)} explicit partitions and {k * units} disjoint filler blocks."
    )
    return len(b)


def group_sums():
    # Allocate two prime-master classes per batch of k edges.
    b = Basis()
    used = defaultdict(int)
    for r, (i, j) in enumerate(pairs):
        for y in (2 * (r // k), 2 * (r // k) + 1):
            for x in range(t):
                used[x, y] += 1
                mask = 0
                for l, (v, q) in enumerate(types):
                    if {v, q} == {i, j} or {v, ref[v]} == {i, j}:
                        mask |= 1 << (l * t + (x + v * y) % t)
                b.add(mask)
    assert max(used.values()) <= k
    assert len({y for x, y in used}) + 2 * k + units + 1 <= t
    assert len(b) == len(types) * (t - 1) + len(pairs) - 1
    print(
        f"Rank on the regular group sums {len(b)} from {len(pairs) * 2 * t} switches."
    )
    return len(b)


def regular(clean):
    # Check the default-support simulation, then the effective pair changes.
    basis = Basis()
    spare = []
    for w in clean:
        v = bits(c * p + x for c, x in enumerate(w))
        if not basis.add(v):
            spare.append(w)
    r = 3 * A // (4 * a)
    assert r == 35
    families = [[], []]
    u, v = divmod(2 * r * a - A, r)
    for i in range(r):
        families[0].append(list(range(i * a, (i + 1) * a)))
    nxt = r * a
    for i in range(r):
        G = families[0][i][1 : u + (i < v)] + [families[0][(i - 1) % r][0]]
        G += list(range(nxt, nxt + a - len(G)))
        nxt = G[-1] + 1
        families[1].append(G)
    assert nxt == A
    for family in families:
        assert len(set(functools.reduce(operator.iadd, family, []))) == r * a
    tree = [(0, y) for y in range(h, a)] + [(x, h) for x in range(1, h)]
    good = []
    for i in range(k):
        available = defaultdict(list)
        for w in spare:
            available[w[i]].append(w)
        good_i = [x for x in available if len(available[x]) >= a - 1]
        assert len(good_i) >= r
        good.append(len(good_i))
        edges = Basis()
        for family in families:
            sites = set()
            for x, G in zip(good_i, family):
                for (left, right), w in zip(tree, available[x]):
                    assert w not in sites
                    sites.add(w)
                    assert basis.reduce(bits(c * p + z for c, z in enumerate(w))) == 0
                    U = set(G[:h])
                    V = U ^ {G[left], G[right]}
                    assert len(V) == h
                    edges.add(bits(V) ^ bits(U))
        assert len(edges) == A - 1
    rank = (A - 1) * len(types) * t
    print(f"Inner incidence rank {len(basis)}, usable groups by part {good}.")
    print(
        f"Regular rank after fixing sums {rank} by direct sums of verified rank-{A - 1} spaces."
    )
    return rank


if __name__ == "__main__":
    check_linear()
    unit_array()
    clean = geometry()
    result = exceptional() + group_sums() + regular(clean)
    assert result == k * (k - 2) * (n - 1) + len(pairs) - 1
    print(f"Order {n}, {n * n} words by parts. Labelled rank {result} of {result}.")
    print("Passed.")
