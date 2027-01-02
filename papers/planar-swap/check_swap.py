"""Checks for "An explicit planar formula for swapping two vertices of a Moore graph".

Python 3.10+. Standard library only; networkx, if installed, is used for one
extra planarity test. "python3 check_swap.py list" prints the 27 patterns. Runs in about a minute.

A pattern is (fixed, edges): the labels x,y,z,w sit on vertices fixed[label],
the other vertices are summed over. Polynomials in k are tuples of integers,
constant term first.
"""
import itertools, random, sys

# ------------------------------------------------------------ target graphs
def graph(n, edges):
    A = [set() for _ in range(n)]
    for a, b in edges:
        A[a].add(b); A[b].add(a)
    return A

def cycle(n): return graph(n, [(i, (i + 1) % n) for i in range(n)])

def petersen():
    P = list(itertools.combinations(range(5), 2))
    return graph(10, [(i, j) for i in range(10) for j in range(i) if not set(P[i]) & set(P[j])])

def hoffman_singleton():
    E = []
    for h, j in itertools.product(range(5), repeat=2):
        E += [(5*h + j, 5*h + (j + 1) % 5), (25 + 5*h + j, 25 + 5*h + (j + 2) % 5)]
        E += [(5*h + j, 25 + 5*i + (h*i + j) % 5) for i in range(5)]
    return graph(50, E)

def dodecahedron():
    E = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
    E += [(5 + i, 10 + i) for i in range(5)] + [(5 + i, 10 + (i + 1) % 5) for i in range(5)]
    E += [(10 + i, 15 + i) for i in range(5)] + [(15 + i, 15 + (i + 1) % 5) for i in range(5)]
    return graph(20, E)

def random_girth_five(n, rng):
    """Greedy random graph without triangles or 4-cycles (not regular)."""
    A = [set() for _ in range(n)]
    pairs = list(itertools.combinations(range(n), 2)); rng.shuffle(pairs)
    for a, b in pairs:
        if b in A[a] or A[a] & A[b] or any(A[c] & A[b] for c in A[a]): continue
        A[a].add(b); A[b].add(a)
    return A

def girth_at_least_five(A):
    n = range(len(A))
    return all(not (A[a] & A[b]) if b in A[a] else len(A[a] & A[b]) < 2
               for a, b in itertools.combinations(n, 2))

# ------------------------------------------------------------ the 27 patterns
# strands: m = m1 m2 m3, y = y y1, z = z1 z, f = f1 f2, b = b1 b2
ARMS = [('x', 'm1'), ('x', 'f1'), ('y1', 'b1'), ('z1', 'f2'), ('w', 'm3'), ('w', 'b2')]
CROSSINGS = [('m1', 'y', 'm2', 'y1'), ('m2', 'z1', 'm3', 'z'), ('f1', 'b1', 'f2', 'b2')]

def glue(vertices, edges, equal):
    """Identify vertices; a label wins over an unlabelled name."""
    rep = {v: v for v in vertices}
    def find(v):
        while rep[v] != v: v = rep[v]
        return v
    for a, b in equal:
        a, b = find(a), find(b)
        if a in 'xyzw' and b in 'xyzw' and a > b or b in 'xyzw' and a not in 'xyzw': a, b = b, a
        if a != b: rep[b] = a
    return {t: find(t) for t in 'xyzw'}, {frozenset((find(a), find(b))) for a, b in edges}

def patterns():
    for choice in itertools.product((1, 2, 3), repeat=3):
        sign, E, same = 1, list(ARMS), []
        for c, (p, q, p1, q1) in zip(choice, CROSSINGS):
            # (1) [p=p1] A(p,q)A(p,q1)  (2) [q=q1] A(p,q)A(q,p1)  (3) -A(p,q)A(q,p1)A(p1,q1)A(q1,p)
            if c == 1: same.append((p, p1)); E += [(p, q), (p, q1)]
            if c == 2: same.append((q, q1)); E += [(p, q), (q, p1)]
            if c == 3: sign = -sign; E += [(p, q), (q, p1), (p1, q1), (q1, p)]
        V = {v for e in E + same for v in e} | set('xyzw')
        yield (sign, *glue(V, E, same))

def value(fixed, edges, A, point):
    """Number of edge-preserving maps with the labelled vertices sent to point."""
    at = {}
    for t, v in fixed.items():
        if at.setdefault(v, point[t]) != point[t]: return 0
    nb = {}
    for e in edges:
        a, b = e; nb.setdefault(a, set()).add(b); nb.setdefault(b, set()).add(a)
    for a in at:
        for b in nb.get(a, ()):
            if b in at and at[b] not in A[at[a]]: return 0
    def go(at, rest):
        if not rest: return 1
        v = max(rest, key=lambda u: len(nb[u] & at.keys()))
        near = [A[at[u]] for u in nb[v] if u in at]
        options = set.intersection(*near) if near else range(len(A))
        return sum(go({**at, v: p}, rest - {v}) for p in options)
    return go(at, frozenset(nb) - at.keys())

def pentagon_count(A, x, y):
    """p(x,y): pentagons containing the path x - m - y, for x,y at distance two."""
    if x == y or y in A[x] or not A[x] & A[y]: return 0
    (m,) = A[x] & A[y]
    return sum(1 for b in A[y] - {m} for f in A[x] - {m} if f in A[b])

def planar_in_disc(fixed, edges):
    import networkx as nx
    G = nx.Graph([tuple(e) for e in edges])
    for i, t in enumerate('xyzw'):
        G.add_edge('rim' + t, 'rim' + 'xyzw'[(i + 1) % 4]); G.add_edge('rim' + t, 'outside')
        G.add_edge('rim' + t, fixed[t])
    return nx.check_planarity(G)[0]

# ------------------------------------------------------------ the swap and one crossing
def swap_patterns(k):
    """The 31 planar patterns of the corollary, with their coefficients."""
    from fractions import Fraction
    yield Fraction(1), dict.fromkeys('xyzw', 'x'), set()
    e = lambda *pairs: {frozenset(p) for p in pairs}
    yield Fraction(1), dict(x='x', y='y', z='x', w='w'), e('xy', 'xw')
    yield Fraction(1), dict(x='x', y='y', z='z', w='y'), e('xy', 'yz')
    yield Fraction(-1), dict(x='x', y='y', z='z', w='w'), e('xy', 'yz', 'zw', 'wx')
    for s, f, E in patterns(): yield Fraction(s, k - 1), f, E

def short_patterns(k):
    """The 20 planar patterns of the shorter formula, with their coefficients."""
    from fractions import Fraction
    e = lambda text: {frozenset(p.split('-')) for p in text.split()}
    def pattern(c, labels, text=''):
        fixed = dict(zip('xyzw', labels))
        return Fraction(c), fixed, {frozenset(fixed.get(v, v) for v in p) for p in e(text)}
    star = 'x-m y-m z-m w-m'
    yield pattern(1, 'xyxw', 'x-y x-w')
    yield pattern(1, 'xyzy', 'x-y y-z')
    yield pattern(-1, 'xyzw', 'x-y y-z z-w w-x')
    for c, labels in [(1, 'xyzw'), (1, 'xxzw'), (1, 'xyzz'), (5 - 2*k, 'xyzx'), (-1, 'xxxw'),
                      (-1, 'xyyy'), (k - 4, 'xxzx'), (k - 4, 'xyxx')]:
        yield pattern(c, labels, star)
    yield pattern(k - 3, 'xyzw', 'x-m y-m z-m x-n z-n w-n')
    yield pattern(3 - k, 'xyxw', 'x-m y-m x-n w-n')
    yield pattern(k - 3, 'xyzw', 'y-m z-m w-m x-n y-n w-n')
    yield pattern(3 - k, 'xyzy', 'x-m y-m y-n z-n')
    yield pattern(2*k + 1, 'xxxx')
    arms = 'x-m1 y-m1 y-m2 z-m2 z-m3 w-m3 f1-b1 b1-f2 f2-b2 b2-f1 x-f1 w-b2 '
    for y_end, z_end in itertools.product((0, 1), repeat=2):
        more = 'y1-m1 y1-m2 y1-b1 ' if y_end else 'y-b1 '
        more += 'z1-m2 z1-m3 z1-f2' if z_end else 'z-f2'
        sign = 1 if y_end == z_end else -1
        yield pattern(Fraction(-sign, k - 1), 'xyzw', arms + more)

def crossed_cycle(A, k, n, rule):
    """hom(C_n, A) from planar counts only, with C_n drawn so that edges ab and cd cross.
    The cycle is a b c d (path of length n-3 back to a)."""
    total = 0
    for c, fixed, E in rule(k):
        name = lambda v: ('s', v)
        rest = {('u', i) for i in range(n - 4)}
        # x, y are a, c; z, w are their far ends, joined to b, d
        a, cc, a1, c1 = (name(fixed[t]) for t in 'xyzw')
        path = [('d',)] + [('u', i) for i in range(n - 4)] + [a]
        F = {frozenset(map(name, e)) for e in E} | {frozenset((a1, ('b',))), frozenset((c1, ('d',))), frozenset((('b',), cc))}
        F |= {frozenset(p) for p in zip(path, path[1:])}
        if any(len(e) == 1 for e in F): continue
        total += c * value({}, F, A, {})
    return total

if __name__ == '__main__':
    if sys.argv[1:] == ['list']:
        for s, f, E in patterns():
            print('+' if s > 0 else '-', 'labels', ' '.join(f'{t}:{v}' for t, v in f.items()),
                  '| edges', ' '.join(sorted('-'.join(sorted(e)) for e in E)))
        sys.exit()
    rng = random.Random(1)
    pats = list(patterns())
    vertices = lambda f, E: {v for e in E for v in e} | set(f.values())
    print('patterns:', len(pats), ' most vertices:', max(len(vertices(f, E)) for _, f, E in pats))
    try: planar = all(planar_in_disc(f, E) for _, f, E in pats)
    except ImportError: print('planar in the disc: not tested (networkx missing)')
    else:
        planar = planar and all(planar_in_disc(f, E) for _, f, E in short_patterns(7))
        print('planar in the disc:', planar)
        assert planar

    targets = [('pentagon', cycle(5), None), ('Petersen', petersen(), None),
               ('heptagon', cycle(7), None),
               ('dodecahedron', dodecahedron(), 2500), ('Hoffman-Singleton', hoffman_singleton(), 2500)]
    targets += [(f'random girth five, n={n}', random_girth_five(n, rng), 2500) for n in (14, 20, 26)]
    for name, A, sample in targets:
        assert girth_at_least_five(A)
        n = len(A); hits = bad = 0
        near = lambda v: rng.choice(sorted(set().union(*(A[u] for u in A[v]), A[v], {v})))
        if sample is None: tuples = itertools.product(range(n), repeat=4)
        else:
            def sampled():
                for _ in range(sample):
                    x = rng.randrange(n); y = near(x)
                    yield x, y, rng.choice((x, near(y))), rng.choice((y, near(x)))
            tuples = sampled()
        seen = set()
        for x, y, z, w in tuples:
            if (x, y, z, w) in seen: continue
            seen.add((x, y, z, w))
            want = pentagon_count(A, x, y) if x == z and y == w else 0
            got = sum(s * value(f, E, A, dict(x=x, y=y, z=z, w=w)) for s, f, E in pats)
            bad += got != want; hits += want > 0
        print(f'{name}: {len(seen)} boundary choices, {hits} nonzero, {bad} failures')
        assert not bad

    def is_swap(rule, A, k, points):
        net = list(rule(k))
        return all(sum(c * value(f, E, A, dict(zip('xyzw', p))) for c, f, E in net)
                   == (p[0] == p[2] and p[1] == p[3]) for p in points)

    rules = [(31, swap_patterns), (20, short_patterns)]
    for name, A, k in [('pentagon', cycle(5), 2), ('Petersen', petersen(), 3)]:
        for count, rule in rules:
            assert len(list(rule(k))) == count
            assert max(len(vertices(f, E)) for _, f, E in rule(k)) == 13
            assert is_swap(rule, A, k, itertools.product(range(len(A)), repeat=4))
            print(f'{name}: full swap from {count} planar patterns, 0 failures')
            for n in (5, 6):
                C = {frozenset((i, (i + 1) % n)) for i in range(n)}
                want, got = value({}, C, A, {}), crossed_cycle(A, k, n, rule)
                print(f'{name}: maps from the {n}-cycle, directly {want}, from a drawing with one crossing {got}')
                assert want == got
    A = hoffman_singleton()
    points = [tuple(rng.randrange(50) for _ in range(4)) for _ in range(150)]
    for _ in range(250):
        m = rng.randrange(50)
        points.append(tuple(rng.choice(sorted(A[m] | {m})) for _ in range(4)))
    assert is_swap(short_patterns, A, 7, points)
    print('Hoffman-Singleton: swap from 20 planar patterns, 400 sampled choices, 0 failures')
