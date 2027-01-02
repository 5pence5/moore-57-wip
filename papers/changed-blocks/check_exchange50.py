"""Exchange the points of PG(3, 2) for its planes inside the Hoffman-Singleton graph, and check the result."""

from itertools import combinations


def hoffman_singleton():
    graph = [set() for _ in range(50)]

    def join(a, b):
        graph[a].add(b)
        graph[b].add(a)

    for i in range(5):
        for x in range(5):
            join(5 * i + x, 5 * i + (x + 1) % 5)
            join(25 + 5 * i + x, 25 + 5 * i + (x + 2) % 5)
            for j in range(5):
                join(5 * i + x, 25 + 5 * j + (i * j + x) % 5)
    return graph


def is_moore(graph):
    return all(len(a) == 7 for a in graph) and all(
        len(graph[u] & graph[v]) == (0 if v in graph[u] else 1) for u, v in combinations(range(50), 2)
    )


def independent(graph, chosen, candidates, size):
    if len(chosen) == size:
        return chosen
    for i, v in enumerate(candidates):
        if len(chosen) + len(candidates) - i < size:
            return None
        rest = [w for w in candidates[i + 1 :] if w not in graph[v]]
        found = independent(graph, chosen + [v], rest, size)
        if found:
            return found
    return None


graph = hoffman_singleton()
assert is_moore(graph)
points = set(independent(graph, [], list(range(50)), 15))
lines = {v: graph[v] & points for v in range(50) if v not in points}
assert all(len(line) == 3 for line in lines.values())
# A plane consists of the lines that lie in the union of three lines forming a triangle, closed under joins.
planes = set()
for a, b, c in combinations(lines, 3):
    x, y, z = lines[a], lines[b], lines[c]
    if len(x & y) == len(y & z) == len(x & z) == 1 and not x & y & z:
        span = x | y | z
        while True:
            bigger = span.union(*(line for line in lines.values() if len(line & span) >= 2))
            if bigger == span:
                break
            span = bigger
        assert len(span) == 7
        planes.add(frozenset(v for v, line in lines.items() if line <= span))
assert len(planes) == 15 and all(len(plane) == 7 for plane in planes)
new = [set() if v in points else graph[v] - points for v in range(50)]
for p, plane in zip(sorted(points), planes):
    for v in plane:
        new[p].add(v)
        new[v].add(p)
assert is_moore(new)
old_blocks = {frozenset(graph[p]) for p in points}
assert not old_blocks & planes
print("all checks passed")
