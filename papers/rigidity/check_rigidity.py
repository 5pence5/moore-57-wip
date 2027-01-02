"""Test the lemmas of the rigidity note on relabelled copies of the
Hoffman-Singleton graph, and the arithmetic in the proofs of Propositions 3.5 and 4.2.

Python standard library only. The proofs do not depend on this script.
"""

import random
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run without -O. The checks use assertions.")


def check_arithmetic():
    """The numbers in the proofs of Propositions 3.5 and 4.2."""
    # No vertex loses 40 or more neighbours.
    def h(t):
        return t * t * (50 - t) - 100 * t + 51

    assert all(t * t * (50 - t) >= 143 * t - 94 for t in range(40))
    for total in range(3185, 5968):
        if total * total - 9295 * total + 19857500 >= 0:
            assert total <= 3327 and (total - 3250) ** 2 + 65 * 3250 < 65 * 3342
    assert h(1) == 0 and all(h(t) >= 43 for t in range(40) if t != 1)
    assert all(h(t) >= 3342 for t in range(11, 40)) and 3342 < 43 * 78
    assert all(5 * t * (t + 1) ** 2 <= 20 * t + 2 * h(t) for t in range(11))
    assert 20 * 3327 + 2 * 3342 < 5 * 14645
    size = 3173 - 3327 // 2
    assert size == 1510 and size * size > 50 * (8 * size + 2 * 14645)

    # Some vertex loses 40 or more neighbours.
    def own(t):
        return t + max(0, t * (57 - t) - 57)

    assert all(own(t) >= 50 * (t - 1) for t in range(8))
    assert all(own(t) >= 343 for t in range(8, 40)) and 40 + 365 - 57 >= 343
    assert min(q * (57 - q) for q in range(8, 39)) - 17 >= 365
    assert 57 * 56 - 17 * 16 >= 7 * 365
    bounds = [40 + 343 * 18]
    for b in range(18):
        few = 57 - b
        block = min(q * (few - q) - 17 for q in range(5, 39))
        pair = (few * (few - 1) - 17 * 16) / 4
        bounds += [50 * block + 393 * b - 2810, 50 * pair + 393 * b - 2810]
    assert min(bounds) >= 5968
    print(f"Some vertex loses 40 or more: S >= {min(bounds)}.")

    # The end of the proof of the theorem.
    assert all(m * (49 * 65 - m) > 2983 * 65 for m in range(63, 2983))


def hoffman_singleton():
    near = [set() for _ in range(50)]

    def edge(x, y):
        near[x].add(y)
        near[y].add(x)

    for i, x in product(range(5), repeat=2):
        edge(5 * i + x, 5 * i + (x + 1) % 5)
        edge(25 + 5 * i + x, 25 + 5 * i + (x + 2) % 5)
        for j in range(5):
            edge(5 * i + x, 25 + 5 * j + (i * j + x) % 5)
    for x, y in product(range(50), repeat=2):
        assert len(near[x] & near[y]) == (7 if x == y else int(y not in near[x]))
    return near


def relabel(near, p):
    out = [None] * len(near)
    for x, row in enumerate(near):
        out[p[x]] = {p[y] for y in row}
    return out


def difference(a, b):
    return [len(s - t) for s, t in zip(a, b)]


def check_moved_points(a, rng):
    """Lemma 5.1: moving m points breaks at least m(k-1) - 2e(M) edges.

    The lemmas of Section 3 are tested on the same copies."""
    close = 0
    for m in range(2, 15):
        for _ in range(30):
            moved = rng.sample(range(50), m)
            p = list(range(50))
            for x, y in zip(moved, moved[1:] + moved[:1]):
                p[x] = y
            b = relabel(a, p)
            close += check_pairs(a, b)
            broken = sum(difference(a, b)) // 2
            inside = sum(len(a[x] & set(moved)) for x in moved)
            assert broken >= 6 * m - inside
            if m == 2:
                assert broken == 12
    print(f"Close copies: {close} adjacent pairs tested for Lemma 3.3.")


def check_local(a, b):
    """The block lemma and the pair lemma for every x, every v and every set."""
    f = difference(a, b)
    for x in range(50):
        row = sorted(a[x])
        kept = 7 - f[x]
        mask = [sum(1 << i for i, y in enumerate(row) if y in b[v]) for v in range(50)]
        others = {mask[v] for v in range(50) if v != x}
        for part in range(1 << 7):
            size = part.bit_count()
            lost = sum(f[y] for i, y in enumerate(row) if part >> i & 1)
            own = (part & mask[x]).bit_count()
            assert lost >= own * (size - own)
            most = 0
            for m in others:
                q = (part & m).bit_count()
                assert lost >= q * (size - q) - kept
                most = max(most, q)
            assert size * (size - 1) <= kept * (kept - 1) + most * lost


def check_pairs(a, b):
    """Lemmas 3.1, 3.3 and 3.4. Returns the number of adjacent pairs in P."""
    n = range(50)
    f = difference(a, b)
    lost = [a[v] - b[v] for v in n]
    gained = [b[v] - a[v] for v in n]
    p = [sum(w in a[y] for y in lost[v] for w in gained[v]) for v in n]
    assert all(p[v] <= f[v] for v in n) and 2 * sum(p) >= sum(f)
    exceptional = {
        (v, x) for v in n for x in a[v]
        if any(x == y or x in gained[y] or any(x in a[u] | b[u] for u in gained[y])
               for y in lost[v])
    }
    assert len(exceptional) <= sum(t * (t + 1) ** 2 for t in f)
    good = {v for v in n if f[v] == p[v] == 1}
    close = [(v, x) for v in good for x in a[v] & good]
    assert all((v, x) in exceptional or (x, v) in exceptional for v, x in close)
    return len(close)


def check_lemmas(a, rng, trials):
    """The lemmas at random copies and at well-labelled copies."""
    seen = set()
    close = 0
    for _ in range(trials):
        p = list(range(50))
        moved = rng.sample(p, rng.randrange(4, 51))
        for x, y in zip(moved, rng.sample(moved, len(moved))):
            p[x] = y
        b = relabel(a, p)
        check_local(a, b)
        close += check_pairs(a, b)
        while True:
            f = difference(a, b)
            for x, u in combinations(range(50), 2):
                saved = (len(a[x] & b[u]) + len(a[u] & b[x]) + 2 * (u in a[x] & b[x])
                         - len(a[x] & b[x]) - len(a[u] & b[u]))
                if saved >= 2:
                    swap = list(range(50))
                    swap[x], swap[u] = u, x
                    b = relabel(b, swap)
                    assert sum(difference(a, b)) == sum(f) - 2 * saved
                    break
            else:
                break
        check_local(a, b)
        close += check_pairs(a, b)
        seen.add(sum(f) // 2)
    print(f"Lemmas hold at {trials} copies of Hoffman-Singleton, before and after exchanges;")
    print(f"numbers of lost edges after exchanges: {sorted(seen)}.")
    print(f"Adjacent pairs tested for Lemma 3.3: {close}.")


if __name__ == "__main__":
    check_arithmetic()
    graph = hoffman_singleton()
    generator = random.Random(57)
    check_moved_points(graph, generator)
    check_lemmas(graph, generator, 20)
