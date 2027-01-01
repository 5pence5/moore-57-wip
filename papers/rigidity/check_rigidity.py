"""Verify the certificate in the rigidity note with exact integers, and test
the lemmas on relabelled copies of the Hoffman-Singleton graph.

Python standard library only. certificate.json holds, for each number h of
heavy vertices from 1 to 193, a row (h, 10^9 y0, ..., 10^9 y7) with the
multipliers of relations (R0), ..., (R7).
"""

import json
import random
from itertools import combinations, product
from math import isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O. The checks use assertions.")

LIMIT = 2130          # S = 2|A - B| is assumed to be at most this
LIGHT = 10            # a vertex is heavy if it loses more than LIGHT neighbours
SCALE = 10**9


def lost_near(k, r, size, kept):
    """Lemma 3.1 as an integer: least f-sum over `size` neighbours, `kept` kept."""
    top = 2 * (size * (size - 1) - kept * (kept - 1))
    return -(-top // (2 * k + 2 - r))


def heavy_bound(r, delta):
    """Least f-sum over the light neighbours of a heavy vertex."""
    size = 57 - delta
    labelled = min(lost_near(57, r, size, kept)
                 for kept in range(max(0, size - r), min(size, 57 - r) + 1))
    return max(0, labelled, r * (57 - r) - 57 * delta)


def vertex_types(h):
    """Yield (f, column), the contributions of one vertex to (R0)-(R7)."""
    for r, delta in product(range(LIGHT + 1, 58), range(min(h - 1, 57) + 1)):
        yield r, (1, delta, delta**2, NEAR[r, delta], 0, r - delta, delta,
                  65 * r * r * (50 - r) - LIMIT * r)
    for d, f in product(range(min(h, 57) + 1), range(LIGHT + 1)):
        z = max(0, f * (57 - f) - 57 * d)
        yield f, (0, d, d * (d - 1), -d * f, d * z + d * f - h * f, -f, 0,
                  65 * f * f * (50 - f) - LIMIT * f)


def right_side(h):
    heavy_pairs = min(isqrt(h * h * (h - 1)), 7 * h + h * h // 65)
    return (h, 57 * h, h * (h - 1), 0, 0, 0, heavy_pairs, 0)


def dot(y, column):
    return sum(a * b for a, b in zip(y, column))


def check_certificate():
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    last = LIMIT // (LIGHT + 1)
    assert [row[0] for row in data] == list(range(1, last + 1))
    weakest = None
    for h, *y in data:
        assert len(y) == 8 and all(type(a) is int for a in y)
        assert all(a <= 0 for a in y[3:])
        assert all(dot(y, column) <= SCALE * f for f, column in vertex_types(h))
        bound = dot(y, right_side(h))
        assert bound > SCALE * LIMIT
        weakest = min(weakest or (bound, h), (bound, h))
    print(f"{last} certificates verified: S > {LIMIT} for h = 1, ..., {last}.")
    print(f"Weakest: S >= {weakest[0] / SCALE:.3f} at h = {weakest[1]}.")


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
    """Lemma 5.1: moving m points breaks at least m(k-1) - 2e(M) edges."""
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


def check_lemmas(a, rng, trials):
    """Lemma 2.1 and Lemma 3.1 at well-labelled copies."""
    seen = set()
    for trial in range(trials):
        p = list(range(50))
        moved = rng.sample(p, rng.randrange(4, 51))
        for x, y in zip(moved, rng.sample(moved, len(moved))):
            p[x] = y
        b = relabel(a, p)
        while True:
            f = difference(a, b)
            for x in range(50):
                for g in (a, b):
                    assert sum(f[y] for y in g[x]) >= f[x] * (7 - f[x])
            for x, u in combinations(range(50), 2):
                if len(a[x] & b[u]) + len(a[u] & b[x]) + 2 * (u in a[x] & b[x]) \
                        > 14 - f[x] - f[u]:
                    swap = list(range(50))
                    swap[x], swap[u] = u, x
                    b = relabel(b, swap)
                    assert sum(difference(a, b)) < sum(f)
                    break
            else:
                break
        seen.add(sum(f) // 2)
        for x in range(50):
            for size in range(1, 8):
                for part in combinations(sorted(a[x]), size):
                    kept = len(b[x].intersection(part))
                    assert sum(f[y] for y in part) >= lost_near(7, f[x], size, kept)
    print(f"Lemmas hold at {trials} well-labelled copies of Hoffman-Singleton;")
    print(f"numbers of lost edges there: {sorted(seen)}.")


NEAR = {(r, d): heavy_bound(r, d) for r in range(LIGHT + 1, 58) for d in range(58)}

if __name__ == "__main__":
    check_certificate()
    graph = hoffman_singleton()
    generator = random.Random(57)
    check_moved_points(graph, generator)
    check_lemmas(graph, generator, 20)
