"""Which graphs are forced? The computed part of paper 50.

A class is the set of edges with b(u)+b(v)=1, for b with b(u)+b(v) in {0,1} on every edge, if it is a matching.
We list all classes, then look for a split of the edges into classes whose functions separate the vertices.
Values of b are doubled, so they are integers. Uses only the standard library.
"""
from itertools import combinations


def graph(edges):
    nb = {}
    for u, v in edges:
        nb.setdefault(u, set()).add(v)
        nb.setdefault(v, set()).add(u)
    return nb


def lcf(n, shifts):
    return graph([(i, (i + 1) % n) for i in range(n)] + [(i, (i + shifts[i % len(shifts)]) % n) for i in range(n)])


def gp(n, k):
    return graph([e for i in range(n) for e in ((i, (i + 1) % n), (i, n + i), (n + i, n + (i + k) % n))])


def disjoint(sets):
    return graph([(a, b) for a, b in combinations(sets, 2) if not set(a) & set(b)])


def distances(nb, r):
    dist, queue = {r: 0}, [r]
    for u in queue:
        for v in nb[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def classes(nb):
    root = next(iter(nb))
    dist = distances(nb, root)
    order = sorted(nb, key=dist.get)
    assert len(order) == len(nb)
    bipartite = all((dist[u] + dist[v]) % 2 for u in nb for v in nb[u])
    # An odd closed walk of length at most 2n+1 from the root bounds the doubled value there.
    # For a bipartite graph the value at the root does not change the class.
    bound = 0 if bipartite else min(dist[u] + dist[v] + 1 for u in nb for v in nb[u] if (dist[u] + dist[v]) % 2 == 0)
    found = {}

    def go(i, b, used):
        if i == len(order):
            m = frozenset(frozenset((u, v)) for u in nb for v in nb[u] if b[u] + b[v] == 2)
            if m:
                found[m] = dict(b)
            return
        v = order[i]
        before = [u for u in nb[v] if u in b]
        for s in (0, 2):
            x = s - b[before[0]]
            hit = [u for u in before if b[u] + x == 2]
            if all(b[u] + x in (0, 2) for u in before) and len(hit) <= 1 and not used.intersection(hit):
                b[v] = x
                go(i + 1, b, used | set(hit) | ({v} if hit else set()))
                del b[v]

    for r in range(-bound, bound + 1):
        go(1, {root: r}, frozenset())
    return found, bipartite, dist


def split(nb):
    """A list of functions b that gives different vectors, or None."""
    found, bipartite, dist = classes(nb)
    edges = {frozenset((u, v)) for u in nb for v in nb[u]}

    def separated(chosen):
        seen = set()
        for v in nb:
            key = tuple(found[m][v] for m in chosen) + ((dist[v] % 2,) if bipartite else ())
            if key in seen:
                return False
            seen.add(key)
        return True

    def go(left, chosen):
        if not left:
            return list(chosen) if separated(chosen) else None
        e = min(left, key=lambda e: sorted(map(str, e)))
        for m in found:
            if e in m and m <= left:
                r = go(left - m, chosen + [m])
                if r:
                    return r
        return None

    return found, go(edges, [])


def hexagons_clash(nb):
    """Do opposite edges of 6-cycles lead from some edge to an edge that meets it?"""
    parent = {frozenset((u, v)): frozenset((u, v)) for u in nb for v in nb[u]}

    def find(e):
        while parent[e] != e:
            e = parent[e]
        return e

    def paths(p):
        if len(p) == 6:
            if p[0] in nb[p[5]]:
                yield p
            return
        for v in nb[p[-1]]:
            if v not in p:
                yield from paths(p + [v])

    for a in nb:
        for p in paths([a]):
            for i in range(3):
                parent[find(frozenset((p[i], p[i + 1])))] = find(frozenset((p[i + 3], p[(i + 4) % 6])))
    return any(find(frozenset((v, a))) == find(frozenset((v, b))) for v in nb for a, b in combinations(nb[v], 2))


fano = [{i, (i + 1) % 7, (i + 3) % 7} for i in range(7)]
GRAPHS = {  # graph, vertices, girth, forced, number of classes
    "Petersen": (disjoint(list(combinations(range(5), 2))), 10, 5, True, 5),
    "Desargues": (gp(10, 3), 20, 6, True, 5),
    "Coxeter": (disjoint([t for t in combinations(range(7), 3) if set(t) not in fano]), 28, 7, True, 14),
    "Heawood": (lcf(14, [5, -5]), 14, 6, False, 0),
    "Pappus": (lcf(18, [5, 7, -7, 7, -7, -5]), 18, 6, False, 0),
    "Moebius-Kantor": (gp(8, 3), 16, 6, False, 0),
    "dodecahedron": (gp(10, 2), 20, 5, False, 5),
    "generalised Petersen (7,2)": (gp(7, 2), 14, 5, False, 0),
    "McGee": (lcf(24, [12, 7, -7]), 24, 7, False, 0),
    "Nauru": (gp(12, 5), 24, 6, False, 0),
    "Tutte-Coxeter": (lcf(30, [-13, -9, 7, -7, 9, 13]), 30, 8, False, 10),
    "F26A": (lcf(26, [-7, 7]), 26, 6, False, 0),
}


def girth(nb):
    best = len(nb) + 1
    for u in nb:
        for v in nb[u]:
            # shortest path from u to v without the edge uv
            dist, queue = {u: 0}, [u]
            for x in queue:
                for y in nb[x]:
                    if y not in dist and {x, y} != {u, v}:
                        dist[y] = dist[x] + 1
                        queue.append(y)
            best = min(best, dist.get(v, best) + 1)
    return best


for name, (nb, n, g, forced, count) in GRAPHS.items():
    assert len(nb) == n and all(len(a) == 3 for a in nb.values()) and girth(nb) == g, name
    found, answer = split(nb)
    if (answer is not None) != forced or len(found) != count:
        raise SystemExit(f"{name}: {len(found)} classes, forced {answer is not None}")
    print(f"{name}: {len(found)} classes, {'forced' if forced else 'not forced'}")

for name in ("Heawood", "Pappus", "Moebius-Kantor"):
    if not hexagons_clash(GRAPHS[name][0]):
        raise SystemExit(f"{name}: no clash from hexagons")
print("hexagon argument: holds for Heawood, Pappus and Moebius-Kantor")

nb = GRAPHS["dodecahedron"][0]
found, _, _ = classes(nb)
if sorted(map(len, found)) != [6] * 5 or len(frozenset().union(*found)) != 30:
    raise SystemExit("dodecahedron: classes do not split the edges")
for v in nb:
    far = [u for u, d in distances(nb, v).items() if d == 5]
    if len(far) != 1 or any(b[v] != b[far[0]] for b in found.values()):
        raise SystemExit("dodecahedron: opposite vertices differ")
print("dodecahedron: five classes of six edges, equal at opposite vertices")
print("all checks passed")
