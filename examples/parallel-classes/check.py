"""Check all pairs in the seven-fibre certificate using only integer arithmetic."""

import json
from collections import defaultdict
from itertools import combinations
from math import lcm
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O. The checks use assertions.")

DATA = Path(__file__).with_name("classes.json")
N = 7 * 56


def group(generators, order):
    """Close a small set of permutations under composition."""
    for g in generators:
        assert sorted(g) == list(range(N))
    elements = [tuple(range(N))]
    seen = set(elements)
    for g in elements:
        for s in generators:
            h = tuple(s[x] for x in g)
            if h not in seen:
                seen.add(h)
                elements.append(h)
                assert len(elements) <= order
    assert len(elements) == order
    return elements


def orbit(row, elements):
    return {tuple(sorted(g[x] for x in row)) for g in elements}


def pairs(row):
    assert len(row) == 7 and sorted(x // 56 for x in row) == list(range(7))
    return combinations(sorted(row), 2)


def uncovered(edges, generators):
    """Validate the matching pattern, short routes and zero pentagon count."""
    neighbours = [set() for _ in range(N)]
    for x, y in edges:
        assert 0 <= x < N and 0 <= y < N
        neighbours[x].add(y)
        neighbours[y].add(x)
    assert len(edges) == 21 * 56
    edge_set = {frozenset(e) for e in edges}
    for g in generators:
        assert {frozenset((g[x], g[y])) for x, y in edges} == edge_set

    free = {(x, y) for x, y in combinations(range(N), 2) if x // 56 != y // 56}
    for x, adjacent in enumerate(neighbours):
        assert sorted(v // 56 for v in adjacent) == [i for i in range(7) if i != x // 56]
        reached = list(adjacent) + [z for y in adjacent for z in neighbours[y] if z != x]
        assert len(reached) == len(set(reached)) == 36
        assert all(z // 56 != x // 56 for z in reached)
        for z in reached:
            free.discard(tuple(sorted((x, z))))
        # A pentagon cannot visit a fibre twice. A repeated fibre would
        # contradict the matching rule at distance one or two.
        for a in adjacent:
            for b in neighbours[a] - {x}:
                for c in neighbours[b] - {a, x}:
                    assert not ((neighbours[c] - {b}) & adjacent)
    assert len(free) == 58800
    return free


def class_pairs(rows):
    """A class partitions the leaves and covers each of its pairs once."""
    assert len(rows) == 56
    assert sorted(x for row in rows for x in row) == list(range(N))
    return {p for row in rows for p in pairs(row)}


def verify_weights(data, elements, left, kind):
    # Clear the denominators once. Then every sum can use exact integers.
    if kind == "rational":
        assert all(type(a) is type(b) is int and a > 0 and b > 0 for _, (a, b) in data)
        unit = lcm(*(b for _, (_, b) in data))
        weighted = [(row, a * (unit // b)) for row, (a, b) in data]
    else:
        assert all(type(w) is int for _, w in data) and any(w < 0 for _, w in data)
        unit, weighted = 1, data
    total = defaultdict(int)
    for row, weight in weighted:
        for image in orbit(row, elements):
            for pair in pairs(image):
                total[pair] += weight
    assert set(total) == left
    assert all(value == unit for value in total.values())
    print(kind, "weights cover every remaining pair with total 1")


def main():
    data = json.loads(DATA.read_text(encoding="utf-8"))
    h = group(data["H_generators"], 28)
    p = group(data["P_generators"], 196)
    assert set(h) <= set(p)
    left = uncovered(data["inside"], data["P_generators"])
    print("Verified the inside pattern with no pentagons and 58,800 uncovered pairs.")
    classes = set()
    for a, b in data["classes"]:
        base = orbit(a, h) | orbit(b, h)
        for g in p:
            classes.add(frozenset(tuple(sorted(g[x] for x in r)) for r in base))
    assert len(classes) == 21
    for rows in classes:
        used = class_pairs(rows)
        assert used <= left
        left -= used
    assert len(left) == 34104
    print("Verified 21 disjoint classes of pairs with 34,104 pairs left.")
    a, b = data["extra_class"]
    assert class_pairs(orbit(a, h) | orbit(b, h)) <= left
    print("One further class is available on the remaining pairs.")
    for kind in ("rational", "integer"):
        verify_weights(data[kind], p, left, kind)


if __name__ == "__main__":
    main()
