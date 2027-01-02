"""Test the lemmas of the rigidity note on relabelled copies of the
Hoffman-Singleton graph, and the arithmetic in the proof of Proposition 3.2.

Python standard library only. The proofs do not depend on this script.
"""

import random
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run without -O. The checks use assertions.")


def check_arithmetic():
    """The numbers in the case with a heavy vertex, for every delta and q."""
    def phi(t):
        return t + max(0, t * (57 - t) - 57)

    assert all(phi(t) >= 8 * (t - 1) for t in range(50))
    assert all(phi(t) >= 108 for t in range(3, 50))
    first = second = 10**9
    for delta in range(8):
        base = 50 + 50 * delta
        for q in range(11, 34):
            lost = q * (57 - delta - q) - 7
            first = min(first, base + 8 * lost - 8 * (57 - delta))
        few = max(n for n in range(58) if n * (n - 1) <= 42 + 20 * n)
        second = min(second, base + 108 * (57 - delta - few))
    assert min(first, second, 65 * 50) >= 3185
    print(f"Heavy case: S >= {first} or S >= {second} or S >= {65 * 50}.")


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
    """Lemma 4.1: moving m points breaks at least m(k-1) - 2e(M) edges."""
    for m in range(2, 15):
        for _ in range(30):
            moved = rng.sample(range(50), m)
            p = list(range(50))
            for x, y in zip(moved, moved[1:] + moved[:1]):
                p[x] = y
            broken = sum(difference(a, relabel(a, p))) // 2
            inside = sum(len(a[x] & set(moved)) for x in moved)
            assert broken >= 6 * m - inside
            if m == 2:
                assert broken == 12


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


def check_lemmas(a, rng, trials):
    """The lemmas at random copies and at well-labelled copies."""
    seen = set()
    for _ in range(trials):
        p = list(range(50))
        moved = rng.sample(p, rng.randrange(4, 51))
        for x, y in zip(moved, rng.sample(moved, len(moved))):
            p[x] = y
        b = relabel(a, p)
        check_local(a, b)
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
        seen.add(sum(f) // 2)
    print(f"Lemmas hold at {trials} copies of Hoffman-Singleton, before and after exchanges;")
    print(f"numbers of lost edges after exchanges: {sorted(seen)}.")


if __name__ == "__main__":
    check_arithmetic()
    graph = hoffman_singleton()
    generator = random.Random(57)
    check_moved_points(graph, generator)
    check_lemmas(graph, generator, 20)
