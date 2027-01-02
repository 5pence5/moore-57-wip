"""Checks for paper 14. Python standard library only."""

import json
from collections import Counter
from itertools import combinations
from pathlib import Path


def hoffman_singleton():
    """Robertson's construction. Vertices 0-24 form one half, 25-49 the other."""
    nbrs = [set() for _ in range(50)]

    def join(a, b):
        nbrs[a].add(b)
        nbrs[b].add(a)

    for h in range(5):
        for j in range(5):
            join(5 * h + j, 5 * h + (j + 1) % 5)
            join(25 + 5 * h + j, 25 + 5 * h + (j + 2) % 5)
            for i in range(5):
                join(5 * h + j, 25 + 5 * i + (h * i + j) % 5)
    return nbrs


def canonical(c):
    i = c.index(min(c))
    c = c[i:] + c[:i]
    return c if c[1] < c[4] else (c[0],) + c[:0:-1]


def five_cycles(nbrs):
    found = set()
    for c in range(len(nbrs)):
        for a, b in combinations(nbrs[c], 2):
            for x in nbrs[a] - {c}:
                for y in nbrs[b] & nbrs[x]:
                    if y not in (c, a) and x != b:
                        found.add(canonical((c, a, x, y, b)))
    return sorted(found)


def paths(c):
    return [(c[j], frozenset((c[j - 1], c[(j + 1) % 5]))) for j in range(5)]


def all_paths(nbrs):
    return [(v, frozenset(p)) for v in range(len(nbrs)) for p in combinations(nbrs[v], 2)]


def check_system(nbrs, system, times):
    assert len({canonical(tuple(c)) for c in system}) == len(system)
    for c in system:
        assert len(set(c)) == 5 and all(c[(j + 1) % 5] in nbrs[c[j]] for j in range(5))
    count = Counter(p for c in system for p in paths(c))
    assert set(count) == set(all_paths(nbrs)) and set(count.values()) == {times}


BASE = [
    "P10 P11 P12 L24 L22",
    "P10 P11 L12 P34 L33",
    "P10 P11 L34 P42 L11",
    "P10 P11 L40 L42 L44",
    "P10 L11 L13 P21 L44",
    "P10 L11 L14 P22 L33",
]


def formula_system():
    """The images of six 5-cycles under (x, y) -> (ax, a^2 y + t).

    The point (x, y) is vertex 5x + y and the line [m, b] is vertex 25 + 5m + b.
    """
    return [
        [
            25 * (v[0] == "L") + 5 * (a * int(v[1]) % 5) + (a * a * int(v[2]) + t) % 5
            for v in line.split()
        ]
        for line in BASE
        for a in range(1, 5)
        for t in range(5)
    ]


def all_systems(nbrs):
    """Every set of 5-cycles using each two-edge path once, by complete search."""
    cycles = five_cycles(nbrs)
    of = [paths(c) for c in cycles]
    options = {p: set() for p in all_paths(nbrs)}
    for i, ps in enumerate(of):
        for p in ps:
            options[p].add(i)
    out, chosen = [], []

    def search():
        if not options:
            out.append(frozenset(cycles[i] for i in chosen))
            return
        p = min(options, key=lambda q: len(options[q]))
        for i in list(options[p]):
            chosen.append(i)
            saved = [(q, options.pop(q)) for q in of[i]]
            gone = {k for _, s in saved for k in s}
            touched = [(k, q) for k in gone for q in of[k] if q in options]
            for k, q in touched:
                options[q].discard(k)
            search()
            for k, q in touched:
                options[q].add(k)
            for q, s in saved:
                options[q] = s
            chosen.pop()

    search()
    return out


def automorphisms(nbrs):
    """All automorphisms, by placing vertices in breadth-first order."""
    n = len(nbrs)
    order, seen = [0], {0}
    for v in order:
        for w in sorted(nbrs[v]):
            if w not in seen:
                seen.add(w)
                order.append(w)
    image, used, out = {}, set(), []

    def place(k):
        if k == n:
            out.append([image[v] for v in range(n)])
            return
        v = order[k]
        before = order[:k]
        pool = range(n) if k == 0 else nbrs[image[next(u for u in before if u in nbrs[v])]]
        for x in pool:
            if x not in used and all((u in nbrs[v]) == (image[u] in nbrs[x]) for u in before):
                image[v] = x
                used.add(x)
                place(k + 1)
                used.discard(x)
                del image[v]

    place(0)
    return out


def orbits(items, maps, act):
    left, count = set(items), 0
    while left:
        x = left.pop()
        left -= {act(g, x) for g in maps}
        count += 1
    return count


def main():
    data = json.loads((Path(__file__).parent / "systems.json").read_text())
    g = hoffman_singleton()
    assert all(len(s) == 7 for s in g)
    for a, b in combinations(range(50), 2):
        assert len(g[a] & g[b]) == (0 if b in g[a] else 1)

    def crossing(p):
        return all((x < 25) != (p[0] < 25) for x in p[1])

    split = Counter(sum(map(crossing, paths(c))) for c in five_cycles(g))
    total = sum(map(crossing, all_paths(g)))
    assert split == {0: 260, 3: 1000} and total == 500
    print("Hoffman-Singleton: 1,260 five-cycles, 260 with no crossing path and 1,000 with three")
    print("Crossing paths: 500, which leaves remainder", total % 3, "modulo 3")
    check_system(g, data["hs_threefold"], 3)
    print("The stored 630 five-cycles use every path exactly three times")

    keep = list(range(20)) + list(range(25, 45))
    label = {v: i for i, v in enumerate(keep)}
    h = [{label[w] for w in g[v] if w in label} for v in keep]
    rest = [v for v in range(50) if v not in label]
    assert all(len(s) == 6 for s in h)
    # A cubic graph on 10 vertices in which every two vertices are at distance
    # at most two, with no 3- or 4-cycle, is the Petersen graph.
    for a, b in combinations(rest, 2):
        assert b in g[a] or g[a] & g[b] & set(rest)
    assert all(len(g[v] & set(rest)) == 3 for v in rest)

    for key in ("forty_stabiliser_240", "forty_stabiliser_40"):
        check_system(h, data[key], 1)
    # Here the points with x = 0 and the lines with m = 0 are left out.
    outside = [v for v in range(50) if v % 25 >= 5]
    place = {v: i for i, v in enumerate(outside)}
    h0 = [{place[w] for w in g[v] if w in place} for v in outside]
    check_system(h0, [[place[v] for v in c] for c in formula_system()], 1)
    print("The 120 five-cycles given by the formula use every path of the 40-vertex graph once")
    systems = all_systems(h)
    group = automorphisms(h)
    assert len(systems) == len(set(systems)) == 14 and len(group) == 480
    print("40-vertex graph: 480 symmetries and exactly", len(systems), "systems of 120 five-cycles")

    def move(s, c):
        return canonical(tuple(s[v] for v in c))

    sizes = Counter()
    for system in systems:
        fixed = [s for s in group if all(move(s, c) in system for c in system)]
        sizes[len(fixed)] += 1
        assert orbits(range(40), fixed, lambda s, v: s[v]) == 1
        if len(fixed) == 240:
            edges = [frozenset((v, w)) for v in range(40) for w in h[v] if v < w]
            assert orbits(edges, fixed, lambda s, e: frozenset(s[v] for v in e)) == 1
            assert orbits(system, fixed, move) == 1
    assert sizes == {240: 2, 40: 12}
    print("Symmetry groups of the systems: order 240 twice, order 40 twelve times")
    print("All checks passed.")


if __name__ == "__main__":
    main()
