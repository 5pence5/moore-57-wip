"""Verify the four labelled windows directly, without the search that found them."""

import json
from array import array
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O. The checks use assertions.")

HERE = Path(__file__).resolve().parent
LABELS = range(56)
FIBRES = range(57)


def matchings(data):
    """Read P and Q, verify the sets of keys, and add inverse maps."""
    t = data["t"]
    assert (data["k"], data["n"], data["s"]) == (57, 56, 57 - t)
    inner = list(combinations(range(t), 2))
    outside = [(o, i) for o in range(57 - t) for i in range(t)]
    assert set(data["P"]) == {f"{i},{j}" for i, j in inner}
    assert set(data["Q"]) == {f"{o},{i}" for o, i in outside}
    maps = {(i, j): data["P"][f"{i},{j}"] for i, j in inner}
    maps.update({(o + t, i): data["Q"][f"{o},{i}"] for o, i in outside})
    for (i, j), p in list(maps.items()):
        assert sorted(p) == list(LABELS) and all(type(x) is int for x in p)
        maps[j, i] = [p.index(x) for x in LABELS]
    return maps


def count_routes(t, maps):
    """Exhaust all 56 routes from each leaf into every other inside fibre."""
    total = 0
    for i, j in combinations(range(t), 2):
        via = [k for k in FIBRES if k not in (i, j)]
        for x in LABELS:
            targets = [maps[i, j][x]] + [maps[k, j][maps[i, k][x]] for k in via]
            assert sorted(targets) == list(LABELS), (i, j, x)
            total += len(targets)
    return total


def exchange(t, maps):
    """Score each visible triple and evaluate every one-fibre exchange."""
    weights = {}
    cycle_lengths = Counter()
    for i, j in combinations(range(t), 2):
        for k in range(j + 1, 57):
            p = [maps[k, i][maps[j, k][y]] for y in maps[i, j]]
            assert all(p[x] != x for x in LABELS)
            weights[i, j, k] = sum(p[p[x]] == x for x in LABELS) // 2
            seen = set()
            for x in LABELS:
                if x in seen:
                    continue
                start = len(seen)
                while x not in seen:
                    seen.add(x)
                    x = p[x]
                cycle_lengths[len(seen) - start] += 1
    inside = sum(w for (_, _, k), w in weights.items() if k < t)
    mixed = sum(weights.values()) - inside
    changes = []
    for i in range(t):
        pairs = list(combinations([a for a in range(t) if a != i], 2))
        for b in range(t, 57):
            changes.append(
                sum(weights[j, k, b] - weights[tuple(sorted((i, j, k)))] for j, k in pairs)
            )
    assert sum(changes) == (t - 2) * mixed - 3 * (57 - t) * inside
    return inside, mixed, sum(d < 0 for d in changes), min(changes), cycle_lengths[3]


def pentagons(t, maps):
    """Count undirected 5-cycles on inside leaves in five distinct fibres."""
    total = 0
    for a, b, c, d, e in permutations(range(t), 5):
        if a != min(a, b, c, d, e) or b > e:
            continue  # choose one start and orientation
        for x in LABELS:
            y = maps[b, c][maps[a, b][x]]
            total += maps[e, a][maps[d, e][maps[c, d][y]]] == x
    return total


def connected_five(maps):
    adj = [set() for _ in range(3250)]

    def edge(x, y):
        assert x != y and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)

    for i in range(57):
        edge(0, 1 + i)
        for x in range(56):
            edge(1 + i, 58 + 56 * i + x)
    for (i, j), p in maps.items():
        if i < j:
            for x, y in enumerate(p):
                edge(58 + 56 * i + x, 58 + 56 * j + y)
    assert list(map(len, adj)) == [57] * 338 + [6] * 2912
    assert sum(map(len, adj)) == 2 * 18369
    inside = set(range(58, 338))
    todo = [58]
    seen = set(todo)
    for x in todo:
        for y in (adj[x] & inside) - seen:
            seen.add(y)
            todo.append(y)
    assert seen == inside
    print("All 280 inside leaves connected using only the ten inside matchings.")
    return adj


def petersen_free(adj):
    # -1 means no common neighbour. Any repetition would give a square.
    common = [array("h", [-1]) * len(adj) for _ in adj]
    for v, nb in enumerate(adj):
        for x, y in combinations(nb, 2):
            assert y not in adj[x] and common[x][y] == -1
            common[x][y] = common[y][x] = v

    # Every possible centre, no symmetry assumptions. In a Petersen graph
    # the six second neighbours form a cycle with parent order i,j,k,i,j,k.
    # Try the lowest degree parent first to reduce the number of starts.
    for v, nb in enumerate(adj):
        for i, j, k in combinations(sorted(nb, key=lambda u: len(adj[u])), 3):
            ci, cj, ck = common[i], common[j], common[k]
            for x in adj[i]:
                if x == v:
                    continue
                a = cj[x]
                if a < 0:
                    continue
                b = ck[a]
                if b < 0:
                    continue
                c = ci[b]
                if c < 0 or c == x:
                    continue
                d = cj[c]
                if d < 0:
                    continue
                e = ck[d]
                if e >= 0 and ci[e] == x:
                    raise AssertionError(("Petersen", v, i, j, k, x, a, b, c, d, e))
    print("Girth at least five. No Petersen subgraph at any of the 3,250 centres.")


# t, cross pairs, (inside, mixed, improving swaps, least change, 3-cycles), pentagons
EXPECTED = {
    "five-a": (5, 31360, (0, 0, 0, 0, 140), 0),
    "five-b": (5, 31360, (0, 0, 0, 0, 70), 0),
    "six": (6, 47040, (60, 795, 300, -21, 50), 144),
    "seven": (7, 65856, (980, 0, 350, -420, 350), 504),
}


def main():
    for name, expected in EXPECTED.items():
        data = json.loads((HERE / f"{name}.json").read_text(encoding="utf-8"))
        t = data["t"]
        assert t == expected[0]
        maps = matchings(data)
        pairs = count_routes(t, maps)
        stats = exchange(t, maps)
        pent = pentagons(t, maps)
        assert (t, pairs, stats, pent) == expected
        inside, mixed, better, least, threes = stats
        print(f"{name}: {pairs:,} cross pairs, {pent} inside pentagons, {threes} return 3-cycles")
        print(
            f"I = {inside}, M = {mixed}, {better}/{t * (57 - t)} improving swaps, least change {least}"
        )
        if t == 5:
            petersen_free(connected_five(maps))


if __name__ == "__main__":
    main()
